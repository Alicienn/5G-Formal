import FiveG.Nas.Events
import Std.Data.TreeMap

/-! How a course of events is read: what a message says, what is known of a node when something happens, and the situations that the watches of NAS find. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## What a message says -/

def octetAt (o : Octets) (i : Nat) : Nat := (o.getD i 0).toNat
/-- The message type of a 5GMM message (24.501 9.7). `none`: it is not one, or it is cut before its type. -/
def Message.type (m : Message) : Option Nat := match m with | 0x7e :: _ :: t :: _ => some t.toNat | _ => none

/-- The optional IEs, each with its IEI and its contents without length. IEI 0x80 and above: one octet, format TV; 0x58, 0x12 and 0x46: two octets, format TV; 0x47: eight octets, format TV; 0x70 to 0x7f: TLV-E; the others: TLV. An IE that is cut has 256 instead of its IEI. `fuel` is any number not below the number of octets. -/
def optionalIes : Nat → Octets → List (Nat × Octets)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, i :: r =>
    let take (header length : Nat) : List (Nat × Octets) :=
      if r.length < header + length then [(256, i :: r)] else (i.toNat, (r.drop header).take length) :: optionalIes fuel (r.drop (header + length))
    if i ≥ 0x80 then ((i.toNat / 16) * 16, [i % 16]) :: optionalIes fuel r
    else if i = 0x58 || i = 0x12 || i = 0x46 then take 0 1
    else if i = 0x47 then take 0 7
    else if i ≥ 0x70 then if r.length < 2 then [(256, i :: r)] else take 2 (octetAt r 0 * 256 + octetAt r 1)
    else if r.length < 1 then [(256, i :: r)] else take 1 (octetAt r 0)

def accessesOf (bits : Nat) : List Access := (if bits % 2 = 1 then [.gpp] else []) ++ (if bits / 2 % 2 = 1 then [.non] else [])
/-- The accesses that a DEREGISTRATION REQUEST is for: Access type, bits 1 and 2 of octet 4 (24.501 9.11.3.20). -/
def Message.accesses (m : Message) : List Access := accessesOf (octetAt m 3 % 4)
/-- "Switch off", bit 4 of the De-registration type, in the UE to network direction. -/
def Message.switchOff (m : Message) : Bool := octetAt m 3 / 8 % 2 == 1
/-- "Re-registration required", bit 3 of the De-registration type, in the network to UE direction. -/
def Message.reregister (m : Message) : Bool := octetAt m 3 / 4 % 2 == 1
/-- The contents of the 5GS mobile identity IE of a DEREGISTRATION REQUEST from the UE or of a REGISTRATION REQUEST. -/
def Message.identity (m : Message) : Octets := (m.drop 6).take (octetAt m 4 * 256 + octetAt m 5)
/-- The octets after the mandatory part. -/
def Message.optional (m : Message) : Octets := match m.type with
    | some 0x47 | some 0x4d | some 0x4f => m.drop 4
    | some 0x4e | some 0x54 | some 0x55 | some 0x66 => m.drop 3
    | some 0x65 => []
    | some 0x42 => m.drop (4 + octetAt m 3)
    | _ => (m.drop 6).drop (octetAt m 4 * 256 + octetAt m 5)
def Message.ies (m : Message) : List (Nat × Octets) := optionalIes m.optional.length m.optional
def Message.ie (m : Message) (iei : Nat) : Option Octets := m.ies.lookup iei
/-- The whole message: the one in the NAS message container if there is one, else the message itself (24.501 4.4.6). -/
def Message.entire (m : Message) : Message := match m.ie 0x71 with
  | some c => if Message.type c = m.type then c else m
  | none => m
/-- The 5GMM cause: an optional IE of a DEREGISTRATION REQUEST, octet 4 of a SERVICE REJECT. -/
def Message.cause (m : Message) : Option Nat := if m.type = some 0x4d then m[3]?.map (·.toNat) else (m.ie 0x58).map (octetAt · 0)

/-- A GPRS timer 2 or 3 value that is zero, or that says that the timer is deactivated (24.008 10.5.7.3, 10.5.7.4a). -/
def timerIsZero (v : Nat) : Bool := v % 32 == 0 && v / 32 != 7
def timerIsDeactivated (v : Nat) : Bool := v / 32 == 7

/-- An S-NSSAI that the network rejects: SST and SD without the mapped ones, whether a mapped S-NSSAI comes with it, the cause value (0 current PLMN or SNPN, 1 registration area, 2 NSSAA, 3 maximum number of UEs), the back-off timer value.
From: 24.501 9.11.3.46, 24.501 9.11.3.75
Also: rejected S-NSSAI -/
structure RejectedSlice where
  slice : Octets
  mapped : Bool
  why : Nat
  backOff : Option Nat := none
deriving DecidableEq

/-- So many rejected S-NSSAIs from here, and what follows them. -/
def rejectedFrom (backOff : Option Nat) : Nat → Octets → List RejectedSlice × Octets
  | 0, r => ([], r)
  | _, [] => ([], [])
  | n + 1, h :: r =>
    let length := h.toNat / 16; let own := r.take length
    let (l, r) := rejectedFrom backOff n (r.drop length)
    (⟨own.take (if length ≤ 2 then 1 else 4), length == 2 || length ≥ 5, h.toNat % 16, backOff⟩ :: l, r)
/-- The partial lists of an Extended rejected NSSAI. -/
def partialRejected : Nat → Octets → List RejectedSlice
  | 0, _ => []
  | _, [] => []
  | fuel + 1, h :: r =>
    let n := min (h.toNat % 16) 7 + 1; let timed := h.toNat / 16 % 8 == 1
    let (l, r) := rejectedFrom (if timed then some (octetAt r 0) else none) n (if timed then r.drop 1 else r)
    l ++ partialRejected fuel r
/-- The rejected S-NSSAIs of the Extended rejected NSSAI IE. The first eight count. -/
def Message.extendedRejected (m : Message) : List RejectedSlice := match m.ie 0x68 with | some o => (partialRejected o.length o).take 8 | none => []
/-- The rejected S-NSSAIs of a DEREGISTRATION REQUEST or a CONFIGURATION UPDATE COMMAND, in either IE. The first eight count. -/
def Message.rejected (m : Message) : List RejectedSlice :=
  (match m.ie (if m.type = some 0x54 then 0x11 else 0x6d) with | some o => (rejectedFrom none 8 o).1 | none => []) ++ m.extendedRejected

def tacAfter (tac : Octets) (n : Nat) : Octets := FiveG.NrRlc.octets 3 (octetAt tac 0 * 65536 + octetAt tac 1 * 256 + octetAt tac 2 + n)
/-- The TAIs of a 5GS tracking area identity list (24.501 9.11.3.9). -/
def taisOf : Nat → Octets → List Octets
  | 0, _ => []
  | _, [] => []
  | fuel + 1, h :: r =>
    let n := min (h.toNat % 32) 15 + 1; let plmn := r.take 3
    match h.toNat / 32 % 4 with
    | 0 => (List.range n).map (fun i => plmn ++ (r.drop (3 + 3 * i)).take 3) ++ taisOf fuel (r.drop (3 + 3 * n))
    | 1 => (List.range n).map (fun i => plmn ++ tacAfter ((r.drop 3).take 3) i) ++ taisOf fuel (r.drop 6)
    | _ => (List.range n).map (fun i => (r.drop (6 * i)).take 6) ++ taisOf fuel (r.drop (6 * n))
def Message.tais (m : Message) (iei : Nat) : List Octets := match m.ie iei with | some o => ((taisOf o.length o).take 16).filter (·.length == 6) | none => []

/-! ### The messages of the service request procedure -/

def Message.isServiceRequest (m : Message) : Bool := m.type == some 0x4c || m.type == some 0x4f
def Message.isServiceAnswer (m : Message) : Bool := m.type == some 0x4d || m.type == some 0x4e
/-- The bit of a PDU session in an IE with one bit for each PDU session identity, from bit 1 of its first octet on (24.501 9.11.3.13, 9.11.3.42, 9.11.3.44, 9.11.3.57). `false` also when the IE is not there. -/
def Message.marks (m : Message) (iei : Nat) (session : Octets) : Bool := match m.ie iei with
  | some o => let n := octetAt session 0; octetAt o (n / 8) / 2 ^ (n % 8) % 2 == 1
  | none => false
/-- The number of PDU sessions with their bit set. -/
def Message.marked (m : Message) (iei : Nat) : Nat := ((List.range 16).filter fun n => m.marks iei [n.toUInt8]).length
/-- The service type value, or the control plane service type value. -/
def Message.serviceType (m : Message) : Nat := if m.type = some 0x4f then octetAt m 3 % 8 else octetAt m 3 / 16
/-- Request type: 1 NAS signalling connection release, 2 rejection of paging (24.301 9.9.3.65). -/
def Message.requestType (m : Message) : Nat := match m.ie 0x29 with | some o => octetAt o 0 % 16 | none => 0
/-- The uplink data of a CONTROL PLANE SERVICE REQUEST, as a Data type value: 0 CIoT user data, 1 SMS, 2 location services message. It is in the CIoT small data container (24.501 9.11.3.18B) or in the Payload container (24.501 9.11.3.40). -/
def Message.dataType (m : Message) : Option Nat := match m.ie 0x6f, m.ie 0x80 with
  | some o, _ => some (octetAt o 0 / 32)
  | none, some o => match octetAt o 0 with | 8 => some 0 | 2 => some 1 | 7 => some 2 | _ => none
  | none, none => none
/-- Routing information comes with it: the additional information field is not empty, or the Additional information IE is there. -/
def Message.hasRouting (m : Message) : Bool := match m.ie 0x6f with | some o => octetAt o 0 / 32 == 2 && octetAt o 1 != 0 | none => (m.ie 0x24).isSome
/-- The PDU session of the CIoT user data. -/
def Message.dataSession (m : Message) : Option Nat := if m.dataType != some 0 then none else match m.ie 0x6f with | some o => some (octetAt o 0 % 8) | none => (m.ie 0x12).map (octetAt · 0)
/-- Downlink data expected, in the CIoT small data container or the Release assistance indication (24.301 9.9.4.25). -/
def Message.ddx (m : Message) : Nat := match m.ie 0x6f, m.ie 0xf0 with | some o, _ => octetAt o 0 / 8 % 4 | none, some o => octetAt o 0 % 4 | none, none => 0

/-! ### The messages of the generic UE configuration update, and the notification

What a CONFIGURATION UPDATE COMMAND says, by names: the values of its elements, and what several of them say together. -/

def isPresent (iei : Nat) (o : Option Octets) (p : Octets → Bool) : Bool := iei != 256 && o.any p
def bitOf (o : Octets) (n : Nat) : Bool := octetAt o 0 / 2 ^ (n - 1) % 2 == 1
def acknowledgementRequested := "acknowledgement requested"
def registrationRequested := "registration requested"
def noReleaseRequired := "release of N1 NAS signalling connection not required"
/-- "registration requested", with "release of N1 NAS signalling connection not required"; with the Allowed NSSAI IE, the Partially allowed NSSAI IE, the Configured NSSAI IE, the NSSRG information IE; with no other parameter. -/
def registrationWithoutRelease := "registration requested without release"
def registrationWithAllowed := "registration requested with an allowed NSSAI"
def registrationWithPartial := "registration requested with a partially allowed NSSAI"
def registrationWithConfigured := "registration requested with a configured NSSAI"
def registrationWithNssrg := "registration requested with NSSRG information"
def registrationAlone := "registration requested alone"
/-- There is a parameter that is not NITZ information; one of the parameters of 5.4.4.2 a), or "registration requested"; nothing but the Configuration update indication IE. -/
def beyondNitz := "a parameter other than NITZ information"
def somethingToDo := "a parameter or a registration"
def noOtherElement := "no other information element"
def sliceSubscriptionChanged := "network slicing subscription changed"
def deletionRequested := "network-assigned UE radio capability IDs deletion requested"
def smsAvailable := "SMS over NAS available"
def smsNotAvailable := "SMS over NAS not available"
def emergencyRegistered := "registered for emergency services"
/-- The MPS indicator (1) or MCS indicator (2) bit of the Priority indicator IE; the same, or "registration requested". -/
def indicatorValid (n : Nat) : String := if n = 1 then "MPS indicator valid" else "MCS indicator valid"
def indicatorNotValid (n : Nat) : String := if n = 1 then "MPS indicator not valid" else "MCS indicator not valid"
def orRegistration (s : String) : String := s ++ " or registration requested"
/-- The SLAR field, the C2AR field, the UAS field in the Service-level-AA container: 1 successful, 2 not successful or revoked. -/
def slarSuccess := "service level authorization successful"
def slarFailure := "service level authorization not successful or revoked"
def c2Success := "C2 authorization successful"
def c2Failure := "C2 authorization not successful or revoked"
def reconnectionRequested := "reconnection requested"
def mbsrRefused := "not authorized to operate as MBSR but allowed to operate as a UE"
def mbsrAuthorized := "authorized to operate as MBSR"
/-- An IE with contents, or with contents of length zero. -/
def withContents (item : String) : String := item ++ " with contents"
def withoutContents (item : String) : String := item ++ " with length zero"
/-- The T3447 value is neither zero nor deactivated; it is one of them. -/
def t3447Usable := "T3447 value to use"
def t3447Off := "T3447 value zero or deactivated"
/-- Each rejected S-NSSAI of the Extended rejected NSSAI IE has a mapped one. No more than four NSAG entries have a TAI list. -/
def allMapped := "mapped S-NSSAIs for the rejected ones"
def fewNsagAreas := "at most four NSAG entries with a TAI list"

/-- Deeds read in the message: the S-NSSAIs of the allowed NSSAI, and the pending ones, share an NSSRG value; each S-NSSAI of the configured NSSAI has all the NSSRG values of the default S-NSSAIs, or these are all the subscribed ones and the UDM lets them be given. -/
def sharesNssrg := "S-NSSAIs of the allowed NSSAI and pending ones with a common NSSRG value"
def fitsNssrg := "configured NSSAI that fits the NSSRG values"

/-- The IEs of table 8.2.19.1.1, by IEI: first those of the list a) of 5.4.4.2, then RAN timing synchronization, Additional configuration indication and Configuration update indication. NITZ information is in five of them. -/
def nitzIeis : List Nat := [0x43, 0x45, 0x46, 0x47, 0x49]
def parameterIeis : List Nat := [0x77, 0x54, 0x15, 0x27] ++ nitzIeis ++ [0x79, 0xb0, 0x90, 0x31, 0x11, 0x76, 0xf0, 0x6c, 0x75, 0x67, 0xa0, 0x44, 0x1b, 0x68, 0x72, 0x70, 0x14, 0x2c, 0x13, 0x71, 0x1f, 0x73, 0xe0, 0x78, 0x4c, 0x7b, 0x5b, 0x4f, 0x74, 0x7a, 0x5c, 0x61, 0x63, 0x64, 0x80]
def commandIeis : List Nat := parameterIeis ++ [0x4b, 0xc0, 0xd0]
/-- The IEs that can have contents of length zero, with the names of what they give. -/
def erasableIes : List (Nat × String) := [(0x76, accessCategories), (0x79, ladnInformation), (0x78, extendedLadn), (0x4c, alternativeNssai), (0x63, utilizationInformation), (0x64, lpWuspsInformation)]

/-- How many entries of an NSAG information have a TAI list: something after the identifier, the S-NSSAIs and the priority. -/
def nsagAreas : Nat → Octets → Nat
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, h :: r => (if h.toNat > 3 + octetAt r 1 then 1 else 0) + nsagAreas fuel (r.drop h.toNat)

def Message.commandSays (m : Message) : List (String × Bool) :=
  let ies := m.ies; let kinds := ies.map (·.1); let has (i : Nat) := kinds.contains i; let at_ (i : Nat) (p : Octets → Bool) := (ies.lookup i).any p
  let registration := at_ 0xd0 (bitOf · 2); let noRelease := at_ 0xc0 (bitOf · 1)
  let aa := match ies.lookup 0x72 with | some o => optionalIes o.length o | none => []; let inAa (i : Nat) (p : Octets → Bool) := (aa.lookup i).any p
  let identity (n : Nat) := at_ 0xe0 (bitOf · n); let priority := has 0xe0; let t3447 := (ies.lookup 0x6c).map (octetAt · 0)
  let rejected := match ies.lookup 0x68 with | some o => partialRejected o.length o | none => []
  [(acknowledgementRequested, at_ 0xd0 (bitOf · 1)), (registrationRequested, registration), (noReleaseRequired, noRelease), (registrationWithoutRelease, registration && noRelease), (registrationWithAllowed, registration && has 0x15), (registrationWithPartial, registration && has 0x74),
    (registrationWithConfigured, registration && has 0x31), (registrationWithNssrg, registration && has 0x70), (registrationAlone, registration && kinds.all (· == 0xd0)), (beyondNitz, kinds.any fun i => i != 0xd0 && !nitzIeis.contains i), (somethingToDo, registration || kinds.any parameterIeis.contains),
    (noOtherElement, kinds.all (· == 0xd0)), (sliceSubscriptionChanged, at_ 0x90 (bitOf · 1)), (deletionRequested, at_ 0xa0 (octetAt · 0 % 8 == 1)), (smsAvailable, at_ 0xf0 (bitOf · 1)), (smsNotAvailable, at_ 0xf0 (!bitOf · 1)), (emergencyRegistered, at_ 0x44 (bitOf · 6)),
    (slarSuccess, inAa 0x30 (octetAt · 0 % 4 == 1)), (slarFailure, inAa 0x30 (octetAt · 0 % 4 == 2)), (c2Success, inAa 0x30 (octetAt · 0 / 4 % 4 == 1)), (c2Failure, inAa 0x30 (octetAt · 0 / 4 % 4 == 2)), (uasEnabled, inAa 0x50 (bitOf · 1)),
    (reconnectionRequested, at_ 0x4b (bitOf · 1)), (mbsrRefused, at_ 0x5c (octetAt · 0 % 4 == 1)), (mbsrAuthorized, at_ 0x5c (octetAt · 0 % 4 == 2)), (t3447Usable, t3447.any fun v => !timerIsZero v && !timerIsDeactivated v), (t3447Off, t3447.any fun v => timerIsZero v || timerIsDeactivated v),
    (wusDisabledStatus, at_ 0x80 (bitOf · 1)), (wusEnabledStatus, at_ 0x80 (!bitOf · 1)), (allMapped, rejected.all (·.mapped)), (fewNsagAreas, (ies.lookup 0x73).all fun o => nsagAreas o.length o ≤ 4)]
  ++ [1, 2].flatMap (fun n => [(indicatorValid n, priority && identity n), (indicatorNotValid n, priority && !identity n), (orRegistration (indicatorValid n), registration || priority && identity n), (orRegistration (indicatorNotValid n), registration || priority && !identity n)])
  ++ erasableIes.flatMap fun (i, s) => [(withContents s, at_ i (· != [])), (withoutContents s, at_ i (· == []))]

/-- The S-NSSAIs of an NSSAI, each with its length before it, without the mapped ones. -/
def nssaiFrom : Nat → Octets → List Octets
  | 0, _ => []
  | _, [] => []
  | fuel + 1, h :: r => (r.take h.toNat).take (if h.toNat ≤ 2 then 1 else 4) :: nssaiFrom fuel (r.drop h.toNat)
/-- The same in a partial NSSAI, where a TAI list with its length follows each; in an alternative NSSAI, where the alternative one follows each: `second` takes what follows. -/
def pairedNssaiFrom (second : Bool) : Nat → Octets → List Octets
  | 0, _ => []
  | _, [] => []
  | fuel + 1, h :: r =>
    let r' := r.drop h.toNat; let k := octetAt r' 0; let own (n : Nat) (o : Octets) := (o.take n).take (if n ≤ 2 then 1 else 4)
    (if second then own k (r'.drop 1) else own h.toNat r) :: pairedNssaiFrom second fuel (r'.drop (1 + k))
/-- Those of an on-demand NSSAI: after each length the S-NSSAI, SST with SD or not, and the value of the timer or not, of one or three octets (24.501 9.11.3.108). -/
def onDemandFrom : Nat → Octets → List Octets
  | 0, _ => []
  | _, [] => []
  | fuel + 1, h :: r => (let o := r.take h.toNat; if o.length ≤ 2 then o.take 1 else o.take 4) :: onDemandFrom fuel (r.drop h.toNat)
/-- The S-NSSAIs that an IE of a CONFIGURATION UPDATE COMMAND lists: Allowed NSSAI, Configured NSSAI, Partially allowed NSSAI, Partially rejected NSSAI; the replaced ones, the alternative ones of Alternative NSSAI. -/
def Message.slicesIn (m : Message) (iei : Nat) : List Octets := match m.ie iei with
  | some o => if iei == 0x15 || iei == 0x31 then nssaiFrom o.length o else pairedNssaiFrom false o.length o
  | none => []
/-- The CONFIGURATION UPDATE COMMAND deletes this S-NSSAI from the on-demand NSSAI: it gives another one without it, or a new configured NSSAI and no on-demand NSSAI. -/
def Message.dropsOnDemand (m : Message) (s : Octets) : Bool := match m.ie 0x61 with
  | some o => !(onDemandFrom o.length o).contains s
  | none => (m.ie 0x31).isSome
def Message.alternatives (m : Message) : List Octets := match m.ie 0x4c with | some o => pairedNssaiFrom true o.length o | none => []
/-- The value of a parameter of the Service-level-AA container. -/
def Message.serviceLevel (m : Message) (type : Nat) : Option Octets := (m.ie 0x72).bind fun o => (optionalIes o.length o).lookup type
/-- The contents of the 5G-GUTI IE. -/
def Message.newGuti (m : Message) : Option Octets := if m.type = some 0x54 then m.ie 0x77 else none
/-- The temporary identity of a SERVICE REQUEST or REGISTRATION REQUEST is that of this 5G-GUTI; it is a temporary identity. -/
def Message.isFrom (m : Message) (guti : Octets) : Bool := let i := m.identity; i == guti || (octetAt i 0 % 8 == 4 && i.drop 1 == guti.drop 5)
def Message.fromTemporary (m : Message) : Bool := (m.type == some 0x4c || m.type == some 0x41) && (octetAt m.identity 0 % 8 == 4 || octetAt m.identity 0 % 8 == 2)

/-! ## What is known of a node -/

/-- A substate of 5GMM-DEREGISTERED: `5GMM-DEREGISTERED.PLMN-SEARCH`. -/
def isSubstate (state : String) : Bool := "5GMM-DEREGISTERED.".toList.isPrefixOf state.toList

/-- What is known: true or false. What is not there is unknown. The first entry about an act is the one that counts.
From: none, it is the memory of the reader of a course of events -/
abbrev Facts := List (Act × Bool)
def Facts.put (f : Facts) (a : Act) (b : Bool) : Facts := (a, b) :: f.filter (·.1 != a)

/-- What the events themselves say, so that nobody has to write it. The first ones are about the DEREGISTRATION REQUEST in question: the one just received or sent or, if there is none, the one of the node's own procedure.
`requestFor x`: its access type includes this access. `asksSwitchOff`, `asksReregistration`: its de-registration type. `causeIs n`: its 5GMM cause. `carries iei`: it has this IE. `over x`: the message just received or sent goes over this access. -/
def requestFor (x : Access) : Act := { verb := "request for", access := some x }
def asksSwitchOff : Act := { verb := "request with switch off" }
def asksReregistration : Act := { verb := "request with re-registration required" }
def causeIs (n : Nat) : Act := { verb := "request with 5GMM cause", about := [n.toUInt8] }
def carries (iei : Nat) : Act := { verb := "request with IE", about := [iei.toUInt8] }
def over (x : Access) : Act := { verb := "message over", access := some x }
/-- T3346 value is there, and neither zero nor deactivated. -/
def backOffUsable : Act := { verb := "request with a T3346 value to use" }
/-- The own de-registration procedure is under way: requested, and not completed. `ownFor x`, `ownSwitchOff`, `ownCauseIs n`: what its DEREGISTRATION REQUEST says. `peerUnderWay`: a request of the other side waits for its DEREGISTRATION ACCEPT. -/
def underWay : Act := { verb := "own de-registration under way" }
def ownFor (x : Access) : Act := { verb := "own request for", access := some x }
def ownSwitchOff : Act := { verb := "own request with switch off" }
def ownCauseIs (n : Nat) : Act := { verb := "own request with 5GMM cause", about := [n.toUInt8] }
def peerUnderWay : Act := { verb := "de-registration of the other side under way" }
def runs (timer : String) : Act := { verb := "timer running", name := timer }
/-- The timer of the own procedure, T3521 or T3522, expires for the fifth time. False: for the first, second, third or fourth time. -/
def fifthExpiry : Act := { verb := "fifth expiry" }
/-- A DEREGISTRATION REQUEST with "re-registration required" came for this access, and no registration was completed over it since. `connectionReleased`: the N1 NAS signalling connection was released since. -/
def reregistrationDue (x : Access) : Act := { verb := "re-registration due", access := some x }
def connectionReleased : Act := { verb := "connection released since the request" }
/-- The procedure was aborted because the TAI changed, and is to be initiated again. -/
def deregistrationDue : Act := { verb := "de-registration due again" }
/-- The current PLMN de-registered the UE with 5GMM cause #79. -/
def uasRefused : Act := { verb := "UAS services refused by the current PLMN" }
/-- What the message received is: CONFIGURATION UPDATE COMMAND; DL NAS TRANSPORT with a Service-level-AA container; a REGISTRATION REQUEST with this 5GS registration type value. -/
def isConfigurationUpdate : Act := { verb := "message is CONFIGURATION UPDATE COMMAND" }
def isServiceLevelAa : Act := { verb := "message is DL NAS TRANSPORT with Service-level-AA container" }
def registrationType (n : Nat) : Act := { verb := "message with 5GS registration type", about := [n.toUInt8] }
/-- About one rejected S-NSSAI: its cause value, and its back-off timer value. -/
def rejectedWhy (n : Nat) : Act := { verb := "S-NSSAI rejected with cause", about := [n.toUInt8] }
def backOffGiven : Act := { verb := "S-NSSAI with a back-off timer value" }
def backOffZero : Act := { verb := "S-NSSAI with a back-off timer value of zero" }
def backOffDeactivated : Act := { verb := "S-NSSAI with a deactivated back-off timer" }
/-- About one TAI: it is in the IE for the list for roaming, or for regional provision of service; it belongs to the serving PLMN or an equivalent one. -/
def listedForRoaming : Act := { verb := "TAI for the list for roaming" }
def listedForRegional : Act := { verb := "TAI for the list for regional provision of service" }
def ofOwnPlmns : Act := { verb := "TAI of the serving or an equivalent PLMN" }

/-- An emergency PDU session exists. -/
def hasEmergency : Act := { verb := "emergency PDU session exists" }
/-- The optional IEs of a DEREGISTRATION REQUEST from the network that rules ask about. -/
def networkIeis : List Nat := [0x58, 0x5f, 0x6d, 0x75, 0x68, 0x2c, 0x71, 0x3a, 0x1d, 0x1e, 0x63]

/-- About the service request procedure. Its own message, SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, that is under way, or that is just sent or received: `servicePending`: there is one. `asksControlPlane`: it is a CONTROL PLANE SERVICE REQUEST. `serviceTypeIs n`, `controlPlaneTypeIs n`: its service type value, in the one, in the other.
`forFallback`: this value is "emergency services fallback". `urgent`: it is that, or "emergency services". `serviceCarries iei`: it has this IE. `requestTypeIs n`: its UE request type. `dataTypeIs n`, `carriesRouting`, `ddxIs n`: its uplink data. `uplinkForEmergency`: its Uplink data status indicates an emergency PDU session.
`fromIdle`: it was sent in 5GMM-IDLE mode. `lastAttempt`: the service request attempt counter was 4 or more before this attempt; `attemptsUsedUp`: 5 or more. `againstPending`: another one is under way; `differsFromPending`: with other information elements. -/
def servicePending : Act := { verb := "service request under way" }
/-- About the last service request that was accepted, until the next wish for service: it was a CONTROL PLANE SERVICE REQUEST; it asked for the release of the connection or for the rejection of paging, with the Paging restriction IE; T3540 was started since. -/
def acceptedAsControlPlane : Act := { verb := "accepted request was CONTROL PLANE SERVICE REQUEST" }
def acceptedWithRestriction : Act := { verb := "accepted request asked for restriction of paging" }
def startedT3540 : Act := { verb := "T3540 started since the service was accepted" }
def asksControlPlane : Act := { verb := "service request is CONTROL PLANE SERVICE REQUEST" }
def serviceTypeIs (n : Nat) : Act := { verb := "service request with service type", about := [n.toUInt8] }
def controlPlaneTypeIs (n : Nat) : Act := { verb := "service request with control plane service type", about := [n.toUInt8] }
def forFallback : Act := { verb := "service request for emergency services fallback" }
def urgent : Act := { verb := "service request for emergency services or their fallback" }
def serviceCarries (iei : Nat) : Act := { verb := "service request with IE", about := [iei.toUInt8] }
def requestTypeIs (n : Nat) : Act := { verb := "service request with UE request type", about := [n.toUInt8] }
def dataTypeIs (n : Nat) : Act := { verb := "service request with data of type", about := [n.toUInt8] }
def carriesRouting : Act := { verb := "service request with routing information" }
def ddxIs (n : Nat) : Act := { verb := "service request with downlink data expected", about := [n.toUInt8] }
def uplinkForEmergency : Act := { verb := "service request with an emergency PDU session in Uplink data status" }
def fromIdle : Act := { verb := "service request from 5GMM-IDLE mode" }
def lastAttempt : Act := { verb := "fifth service request attempt" }
def attemptsUsedUp : Act := { verb := "service request attempt counter at 5 or more" }
def againstPending : Act := { verb := "service request received while another is under way" }
def differsFromPending : Act := { verb := "service request with other information elements than the one under way" }
/-- The answer just received or sent is a SERVICE REJECT; it is a SERVICE ACCEPT when this is false. Unknown for all other messages, such as the DEREGISTRATION REQUEST. `t3448Usable`: its T3448 value is there, and neither zero nor deactivated. -/
def serviceRefused : Act := { verb := "message is SERVICE REJECT" }
def t3448Usable : Act := { verb := "answer with a T3448 value to use" }
/-- An always-on PDU session, one associated with a multicast MBS session, exists. -/
def hasAlwaysOn : Act := { verb := "always-on PDU session exists" }
def hasMulticast : Act := { verb := "PDU session with a multicast MBS session exists" }
/-- About one PDU session. The request indicates it in Uplink data status, in Allowed PDU session status; its PDU session status says that it is not active; its CIoT user data is for it. -/
def requestedUp : Act := { verb := "PDU session in Uplink data status of the request" }
def allowedUp : Act := { verb := "PDU session in Allowed PDU session status of the request" }
def requestInactive : Act := { verb := "PDU session inactive in the request" }
def dataForIt : Act := { verb := "PDU session of the CIoT user data" }
/-- The answer says that it is not active; that its user-plane resources could not be re-established. -/
def answerInactive : Act := { verb := "PDU session inactive in the answer" }
def answerFailed : Act := { verb := "PDU session not re-established in the answer" }

/-- About the CONFIGURATION UPDATE COMMAND in question: the one just received or sent or, at the network, the one whose completion or failure is the cause; at the UE, the one that asked for a registration. `carries iei`: it has this IE. `commandSays`: it says this. It is also a deed of the node that sends it. -/
def commandSays (what : String) : Act := { verb := "says in the CONFIGURATION UPDATE COMMAND", value := what }
def factsOfCommand (m : Message) : Facts := let ies := m.ies.map (·.1); commandIeis.map (fun i => (carries i, ies.contains i)) ++ m.commandSays.map fun (s, b) => (commandSays s, b)
/-- The configuration update of the network is under way: sent, and not completed. `stillBoth`: it failed with a new 5G-GUTI, and the old one is not yet considered as invalid. `unanswered`: a NOTIFICATION sent over this access waits for its answer. -/
def updateUnderWay : Act := { verb := "generic UE configuration update under way" }
/-- The UE has received a CONFIGURATION UPDATE COMMAND with "acknowledgement requested", and not yet sent the CONFIGURATION UPDATE COMPLETE. -/
def completeOwed : Act := { verb := "CONFIGURATION UPDATE COMPLETE owed" }
/-- After a failed update with a new 5G-GUTI: the CONFIGURATION UPDATE COMMAND also had a new TAI list. -/
def newAreaGiven : Act := { verb := "new TAI list given with the new 5G-GUTI" }
def stillBoth : Act := { verb := "old and new 5G-GUTI both valid" }
def unanswered (x : Access) : Act := { verb := "notification unanswered", access := some x }
/-- The MPS indicator (1) or MCS indicator (2) that the UE received for all NG-RAN, `.over .gpp`, or for non-3GPP access, `.over .non`, is valid: it said so, and nothing has ended it since. False: it was ended. -/
def givenIdentity (n : Nat) : Act := { verb := "access identity given by an indicator", value := toString n }

/-- The optional IEs of the four messages that rules ask about. -/
def serviceIeis : List Nat := [0x40, 0x50, 0x25, 0x71, 0x29, 0x28, 0x6f, 0x80, 0x7b, 0x12, 0x24]
def answerIeis : List Nat := [0x50, 0x26, 0x72, 0x78, 0x6b, 0x34, 0x1d, 0x1e, 0x5f, 0x75, 0x2c, 0x71, 0x3a, 0x63]
def gprsTimerUsable (o : Option Octets) : Bool := match o with | some [v] => !timerIsZero v.toNat && !timerIsDeactivated v.toNat | _ => false

/-- What a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST says. `known`: what is known of the PDU sessions. -/
def factsOfService (known : Facts) (o : Message) : Facts :=
  let m := o.entire; let cp := m.type == some 0x4f; let t := m.serviceType; let ies := (if (o.ie 0x71).isSome then [0x71] else []) ++ m.ies.map (·.1); let d := m.dataType
  [(servicePending, true), (asksControlPlane, cp), (forFallback, if cp then t == 3 else t == 4), (urgent, if cp then t == 2 || t == 3 else t == 3 || t == 4), (carriesRouting, m.hasRouting),
    (uplinkForEmergency, known.any fun (a, b) => b && a.name == emergencySession.name && m.marks 0x40 a.about)]
    ++ (List.range 7).map (fun n => (serviceTypeIs n, !cp && t == n)) ++ (List.range 4).map (fun n => (controlPlaneTypeIs n, cp && t == n)) ++ serviceIeis.map (fun i => (serviceCarries i, ies.contains i))
    ++ [1, 2].map (fun n => (requestTypeIs n, m.requestType == n)) ++ [0, 1, 2].map (fun n => (dataTypeIs n, d == some n)) ++ [1, 2].map (fun n => (ddxIs n, m.ddx == n))
/-- What a SERVICE ACCEPT or SERVICE REJECT says, over this access. For a SERVICE REJECT, the access takes the place of the access type of a DEREGISTRATION REQUEST. -/
def factsOfAnswer (x : Option Access) (m : Message) : Facts :=
  let ies := m.ies; let kinds := ies.map (·.1); let refusal := m.type == some 0x4d
  [(serviceRefused, refusal), (t3448Usable, gprsTimerUsable (ies.lookup 0x6b)), (backOffUsable, gprsTimerUsable (ies.lookup 0x5f))] ++ answerIeis.map (fun i => (carries i, kinds.contains i))
    ++ (if refusal then Access.all.map (fun y => (requestFor y, x == some y)) else []) ++ (match m.cause with | some n => [(causeIs n, true)] | none => [])

def factsOfNetworkRequest (m : Message) : Facts :=
  let c := m.cause; let ies := m.ies.map (·.1)
  (match c with | some n => [(causeIs n, true)] | none => []) ++ Access.all.map (fun x => (requestFor x, m.accesses.contains x)) ++ (asksReregistration, m.reregister) :: networkIeis.map (fun i => (carries i, ies.contains i))
    ++ [(backOffUsable, match m.ie 0x5f with | some [v] => !timerIsZero v.toNat && !timerIsDeactivated v.toNat | _ => false)]
def factsOfUeRequest (m : Message) : Facts := (asksSwitchOff, m.switchOff) :: Access.all.map (fun x => (requestFor x, m.accesses.contains x))
def factsOfRequest (m : Message) : Facts := if m.type = some 0x47 then factsOfNetworkRequest m else factsOfUeRequest m

/-- What the reader of a course of events remembers of a node. `own`: the DEREGISTRATION REQUEST of its own procedure while it is under way; `peer`: the one of the other side, not yet accepted. `reason`: why the node de-registers. `expiries`: of T3521 or T3522 since its request.
`accepted`: the last service request that was accepted, and whether T3540 was started since. `service`: the SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST under way; `idle`: it was sent in 5GMM-IDLE mode; `case`: the case of 5.6.1.1 of the last wish for service; `wants`: this wish is not yet answered; `attempts`: the service request attempt counter.
`due`: the accesses for which a re-registration is due; `released`: the connection was released since. `again`: a de-registration aborted because of the TAI is to be initiated again. `suci`: the SUCI stored. `uas`: UAS services were refused. `former`: what was known of the PDU sessions when a re-registration was asked.
`command`: at the network, the CONFIGURATION UPDATE COMMAND under way; `commandExpiries`: of T3555 since; `commandLost`: a lower layer failure came since; `unsure`: the one that failed while old and new 5G-GUTI are both valid. `notice`: the access of the NOTIFICATION that waits for its answer; `noticeExpiries`: of T3565 since.
At the UE, `asked`: the CONFIGURATION UPDATE COMMAND with "registration requested", until the registration; `owed`: its CONFIGURATION UPDATE COMPLETE is not yet sent; `askedReleased`: the N1 NAS signalling connection was released since. `reached`: the paging or the NOTIFICATION that came while a procedure was ongoing.
From: none, it is the memory of the reader of a course of events -/
structure Knowledge where
  facts : Facts := usually ++ usuallyInService ++ usuallyReached ++ (timers ++ serviceTimers ++ reachTimers).map fun t => (runs t, false)
  own : Option Message := none
  peer : Option Message := none
  reason : String := ""
  expiries : Nat := 0
  due : List Access := []
  released : Bool := false
  again : Bool := false
  suci : Option Octets := none
  uas : Bool := false
  former : Facts := []
  service : Option Message := none
  accepted : Option (Message × Bool) := none
  idle : Option Bool := none
  case : String := ""
  wants : Bool := false
  attempts : Nat := 0
  command : Option Message := none
  commandExpiries : Nat := 0
  commandLost : Bool := false
  unsure : Option Message := none
  notice : Option Access := none
  noticeExpiries : Nat := 0
  asked : Option Message := none
  owed : Bool := false
  askedReleased : Bool := false
  reached : String := ""

def Knowledge.is (k : Knowledge) (a : Act) : Bool := k.facts.lookup a == some true

/-- What is known of the service request procedure of the node. -/
def Knowledge.ofService (k : Knowledge) : Facts :=
  (if k.case == "" then [] else serviceCases.map fun c => (serviceFor c, c == k.case)) ++ match k.service with
    | some m => factsOfService k.facts m ++ (match k.idle with | some b => [(fromIdle, b)] | none => [])
    | none => (servicePending, false) :: match k.accepted with
      | some (m, t) => let m := m.entire; [(acceptedAsControlPlane, m.type == some 0x4f), (acceptedWithRestriction, (m.requestType == 1 || m.requestType == 2) && m.ies.any (·.1 == 0x28)), (startedT3540, t)]
      | none => []
/-- Whether some PDU session has this. -/
def Facts.some (f : Facts) (a : Act) : Bool := f.any fun (b, v) => v && b.name == a.name

/-- All that is known of the node itself. -/
def Knowledge.all (k : Knowledge) : Facts :=
  (match k.own with
    | some m => [(underWay, true), (ownSwitchOff, m.type != some 0x47 && m.switchOff)] ++ Access.all.map (fun x => (ownFor x, m.accesses.contains x)) ++ (match m.cause with | some n => [(ownCauseIs n, true)] | none => []) ++ factsOfRequest m
    | none => [(underWay, false)])
  ++ [(peerUnderWay, k.peer.isSome), (connectionReleased, k.released), (deregistrationDue, k.again), (uasRefused, k.uas), (hasEmergency, k.facts.some emergencySession), (hasAlwaysOn, k.facts.some alwaysOn), (hasMulticast, k.facts.some inMulticast), (lastAttempt, k.attempts ≥ 4), (attemptsUsedUp, k.attempts ≥ 5), (completeOwed, k.owed), (newAreaGiven, k.unsure.any fun m => (m.ie 0x54).isSome), (updateUnderWay, k.command.isSome), (stillBoth, k.unsure.isSome)] ++ Access.all.map (fun x => (reregistrationDue x, k.due.contains x)) ++ Access.all.map (fun x => (unanswered x, k.notice == some x)) ++ k.ofService ++ k.facts

def Knowledge.leave (k : Knowledge) (l : List Access) : Knowledge := { k with facts := l.foldl (fun f x => (f.put (registered x) false).put (registering x) false) k.facts }

/-- 5GMM causes after which a mobility or periodic registration takes over from the network-initiated procedure (24.501 5.5.2.3.5 e). -/
def causesThatYield : List Nat := [11, 12, 13, 15, 62, 74, 75, 78]
/-- A SUCI in a message, if its identity is one. -/
def Message.suci (m : Message) : Option Octets := if (m.type = some 0x45 || m.type = some 0x41) && octetAt m.identity 0 % 8 == 1 then some m.identity else none

/-- The service request procedure of the node is over, or aborted. -/
def Knowledge.noService (k : Knowledge) : Knowledge := { k with service := none, idle := none }
/-- What a cause changes for the service request procedure. After SERVICE REJECT with #28, the UE remembers that elevated signalling, or high priority access without exemption, is refused in this area. -/
def Knowledge.serviceAfterCause (k : Knowledge) (a : Act) : Knowledge :=
  match a.verb with
  | "is to request service" => { k with case := a.name, wants := true, accepted := none }
  | "expires" => if a.name == t3517 then k.noService else k
  | "receives" => match Message.type a.about with
    | some 0x4c | some 0x4f => { k with service := some a.about, idle := none }
    | some 0x4e => { k.noService with wants := false, attempts := 0, accepted := k.service.map (·, false) }
    | some 0x4d =>
      -- the UE discards it
      if (Message.cause a.about == some 76 || Message.cause a.about == some 78) && k.facts.lookup integrityProtected == some false then k else
      let type := k.service.map fun m => (m.type == some 0x4c, (Message.entire m).serviceType)
      let f := if Message.cause a.about != some 28 then k.facts else if type == some (true, 6) then k.facts.put refusedElevated true else if type == some (true, 5) && k.is highPriorityNotExempt then k.facts.put refusedHighPriority true else k.facts
      { k.noService with wants := false, attempts := 0, facts := f }
    | some 0x47 => if Access.all.any fun x => a.access == some x && (Message.accesses a.about).contains x then k.noService else k
    | _ => k
  | "is told" =>
    if [lowerLayerFailure, n1Released, rrcSuspended, rrcReleased, changesToS1, changesToEutraN1, updateTriggered, localizedServicesOver].contains a then k.noService
    else if a == entersAllowedArea then { k with facts := (k.facts.put refusedElevated false).put refusedHighPriority false }
    else if a.name == (registrationSucceeds .gpp).name then { k with attempts := 0 } else k
  | _ => k
def Knowledge.serviceAfterDeed (k : Knowledge) (a : Act) : Knowledge :=
  match a.verb with
  | "increments" => if a.name == serviceCounter then { k with attempts := k.attempts + 1 } else k
  | "resets" => if a.name == serviceCounter then { k with attempts := 0 } else k
  | "starts" => if a.name == t3540 then { k with accepted := k.accepted.map fun (m, _) => (m, true) } else k
  | "aborts" => if a.name == serviceProcedure then k.noService else k
  | "sets the 5GS update status" => if a.access == some .non then k else { k with facts := k.facts.put updated (a.value == "5U1 UPDATED") }
  | "sends" =>
    if Message.isServiceRequest a.about then { k with service := some a.about, idle := (k.facts.lookup (connected (a.access.getD .gpp))).map (!·) } else if Message.isServiceAnswer a.about then { k.noService with accepted := if Message.type a.about == some 0x4e then k.service.map (·, false) else none } else k
  | _ => k

/-- The UE has to ignore a CONFIGURATION UPDATE COMMAND: its service request asks for the release of the NAS signalling connection (5.4.4.5 e). While its own de-registration is under way, 5.5.2.2.6 says so too, and 5.4.4.5 c) when it is for the same access. -/
def Knowledge.ignoresCommand (k : Knowledge) : Bool := k.own.isSome || k.service.any fun m => m.type == some 0x4c && (Message.entire m).requestType == 1
/-- The UE is over 3GPP access in this state: not in the others. Nothing of the kind is known if it is none of them. -/
def Facts.moveTo (f : Facts) (state : String) : Facts :=
  let l := [registeredNormal, registeredNonAllowed, attemptingUpdate, registeredLimited, registeredPlmnSearch, noCellAvailable, updateNeeded]
  (if l.contains state then l.map fun s => (inSubstate s, s == state) else []) ++ f.filter (·.1.name != (inSubstate "").name)
/-- Facts with a name of which one only can be true: this one takes the place of the others. -/
def Facts.replace (f : Facts) (a : Act) : Facts := (a, true) :: f.filter (·.1.name != a.name)
/-- What the indicators for access identities 1 and 2 of a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND received over this access change (5.4.4.3): for this access, and for the other one if the UE is registered to the same PLMN or SNPN over both. -/
def Knowledge.indicators (k : Knowledge) (x : Option Access) (m : Message) : Knowledge := match m.ie 0xe0 with
  | none => k
  | some o =>
    let l := Access.all.filter fun y => x == some y || k.is samePlmnOnBoth
    { k with facts := l.foldl (fun f y => [1, 2].foldl (fun f n => if bitOf o n then f.put ((givenIdentity n).over y) true else if f.lookup ((givenIdentity n).over y) == some true then f.put ((givenIdentity n).over y) false else f) f) k.facts }
/-- What the UE knows once it has followed a CONFIGURATION UPDATE COMMAND. -/
def Knowledge.configured (k : Knowledge) (x : Option Access) (m : Message) : Knowledge :=
  let has (i : Nat) := (m.ie i).isSome; let registration := (m.ie 0xd0).any (bitOf · 2)
  let k := k.indicators x m
  let k := match m.newGuti with | some g => { k with suci := none, facts := ((k.facts.replace (gutiIs g)).put hasValidGuti true).filter (·.1.name != (storedSuciIs []).name) } | none => k
  let f := if has 0x15 then k.facts.put hasAllowedNssai true else k.facts
  let f := if has 0x31 then f.put hasConfiguredNssai true else f
  let f := if (m.ie 0x44).any (bitOf · 6) then f.put registeredForEmergency true else f
  let f := if k.service.isSome then f.put gotConfigurationUpdate true else f
  { k with facts := f, asked := if registration then some m else k.asked, owed := k.owed || (m.ie 0xd0).any (bitOf · 1), askedReleased := if registration then false else k.askedReleased }
/-- What a cause changes for the generic UE configuration update, the paging and the notification. -/
def Knowledge.reachAfterCause (k : Knowledge) (a : Act) : Knowledge :=
  match a.verb with
  | "receives" =>
    let answered : Knowledge := if k.notice.isSome then { k with notice := none, noticeExpiries := 0 } else k
    let overtaken (k : Knowledge) : Knowledge := if k.command.isSome then { k with command := none, commandExpiries := 0, commandLost := false } else k
    let settled (k : Knowledge) : Knowledge := match k.unsure.bind Message.newGuti with | some g => if Message.isFrom a.about g then { k with unsure := none } else k | none => k
    match Message.type a.about with
    | some 0x54 => if k.ignoresCommand then k else k.configured a.access a.about
    | some 0x42 => k.indicators a.access a.about
    | some 0x55 => overtaken k
    | some 0x45 | some 0x41 => settled (overtaken answered)
    | some 0x4c => let k := settled answered; if (Message.entire a.about).requestType == 1 then overtaken k else k
    | some 0x4f | some 0x66 => answered
    | some 0x65 => if a.access == some .non && octetAt a.about 3 % 4 == 1 && (k.service.isSome || k.is specificProcedure) then { k with reached := theNotification } else k
    | _ => k
  | "expires" =>
    if a.name == t3555 && k.command.isSome then
      if k.commandExpiries ≥ 4 then { k with command := none, commandExpiries := 0, commandLost := false, unsure := if (k.command.bind Message.newGuti).isSome then k.command else k.unsure } else { k with commandExpiries := k.commandExpiries + 1 }
    else if a.name == t3565 && k.notice.isSome then if k.noticeExpiries ≥ 4 then { k with notice := none, noticeExpiries := 0 } else { k with noticeExpiries := k.noticeExpiries + 1 }
    else k
  | "is told" =>
    if a == lowerLayerFailure then
      if (k.command.bind Message.newGuti).isSome then { k with unsure := k.command, command := none, commandExpiries := 0, askedReleased := true } else { k with commandLost := k.command.isSome, askedReleased := true }
    else if a == n1Released then { k with askedReleased := true, facts := if k.facts.lookup gotConfigurationUpdate == some true then k.facts.put gotConfigurationUpdate false else k.facts }
    else if a == resumeRequested then if k.notice.isSome then { k with notice := none, noticeExpiries := 0 } else k
    else if a == connectionEstablished || a == accessBarred then { k with reached := "" }
    else if a == emergencySessionReleased then { k with facts := k.facts.filter (·.1.name != emergencySession.name) }
    else if a == selectsOtherPlmn then { k with facts := k.facts.map fun (b, v) => (b, v && b.verb != (givenIdentity 1).verb) }
    else if a.name == (isPagedFor .gpp).name then
      let k := { k with facts := k.facts.put pagedForNon3gpp (a.access == some .non) }
      if a.access == some .gpp && (k.service.isSome || k.is specificProcedure) then { k with reached := thePaging } else k
    else k
  | _ => k
def Knowledge.reachAfterDeed (k : Knowledge) (a : Act) : Knowledge :=
  match a.verb with
  | "enters the state" => if a.access == some .non then k else { k with facts := k.facts.moveTo a.value }
  | "sends" => match Message.type a.about with
    | some 0x54 => { k with command := some a.about, commandExpiries := if k.command == some a.about then k.commandExpiries else 0, commandLost := k.command == some a.about && k.commandLost, unsure := none }
    | some 0x65 => { k with notice := a.access, noticeExpiries := if k.notice == a.access then k.noticeExpiries else 0 }
    | some 0x55 => { k with owed := false }
    | some 0x41 => { k with asked := none, owed := false }
    | _ => k
  | "aborts" => if a.name == configurationUpdate then { k with command := none, commandExpiries := 0, commandLost := false } else k
  | "requests the start of paging" => { k with facts := k.facts.put pagingUnderWay true }
  | "stops" => if a.name == t3513 then { k with facts := k.facts.put pagingUnderWay false } else k
  | "considers itself registered for emergency services" => { k with facts := k.facts.put registeredForEmergency true }
  | "considers the old one as invalid" => if a.name == guti5g then { k with unsure := none } else k
  | _ => k

/-- What a cause changes in what is known, once the node has done what 24.501 prescribes. -/
def Knowledge.afterCause (k : Knowledge) (a : Act) : Knowledge :=
  let k := (k.reachAfterCause a).serviceAfterCause a
  match a.verb with
  | "is to de-register" => { k with reason := a.name }
  | "expires" =>
    let k := { k with facts := k.facts.put ((runs a.name).of a.about) false }
    if a.name == t3521 || a.name == t3522 then if k.expiries ≥ 4 then { k with own := none, expiries := 0 } else { k with expiries := k.expiries + 1 } else k
  | "receives" => match Message.type a.about with
    | some 0x46 => match k.own with | some m => { k.leave m.accesses with own := none, expiries := 0, reason := "" } | none => k
    | some 0x48 => match k.own with | some m => { k.leave m.accesses with own := none, expiries := 0 } | none => k
    | some 0x47 =>
      if k.own.any (·.switchOff) then k else
      let k := { k with peer := some a.about }
      if Message.reregister a.about then { k with due := (Message.accesses a.about).filter fun x => !k.own.any (·.accesses.contains x), released := false, former := k.facts.filter fun (b, _) => b.about != [] } else if Message.cause a.about == some 79 then { k with uas := true } else k
    | some 0x45 => if Message.switchOff a.about then let k := k.leave (Message.accesses a.about); { k with peer := none, own := none } else { k with peer := some a.about }
    | some 0x41 =>
      let t := octetAt a.about 3 % 8
      if t == 1 || t == 4 then { k with own := none, peer := none, expiries := 0 }
      else if (t == 2 || t == 3) && (k.own.bind (·.cause)).any causesThatYield.contains then { k with own := none, expiries := 0 } else k
    | _ => k
  | "is told" =>
    if a == lowerLayerFailure || a == n1Released then { k with own := none, released := true, expiries := 0, reason := "" }
    else if a.name == (registrationSucceeds .gpp).name then
      let k := match a.access with | some x => { k with due := k.due.filter (· != x), facts := k.facts.put (registered x) true } | none => k
      { k with again := false }
    else if a == leavesTaiList || (a == requestNotTransmitted && k.facts.lookup inTaiList == some false) then
      { k with own := none, facts := k.facts.put inTaiList false, again := k.own.isSome && !(k.reason ∈ [switchOff, usimRemoval, steering]) }
    else if a == rrcSuspended then { k with own := none, expiries := 0 }
    else if a == emergencySessionAsked then if k.own.any (·.switchOff) then k else { k with own := none, expiries := 0 }
    else if a == changesPlmn then { k with uas := false } else k
  | _ => k

/-- What a deed changes in what is known. -/
def Knowledge.afterDeed (k : Knowledge) (a : Act) : Knowledge :=
  let k := (k.reachAfterDeed a).serviceAfterDeed a
  match a.verb with
  | "starts" | "starts with the received value" | "starts with its own value" | "starts with a random value" => { k with facts := k.facts.put ((runs a.name).of a.about) true }
  | "stops" => { k with facts := k.facts.put ((runs a.name).of a.about) false }
  | "aborts" => if a.name == ueDeregistration || a.name == networkDeregistration then { k with own := none, expiries := 0 } else k
  | "enters the state" =>
    if a.value != deregistered && !isSubstate a.value && a.value != nullState then k
    else let l := match a.access with | some x => [x] | none => []; let k := k.leave l
      if k.own.any fun m => m.accesses.all (· ∈ l) then { k with own := none, expiries := 0 } else k
  | "stores" => if a.name == suciSent && a.about != [] then { k with suci := some a.about } else k
  | "releases the PDU session" => { k with facts := k.facts.filter fun (b, _) => b.about != a.about || a.about == [] || b.verb != "is" }
  | "sends" =>
    let k := match Message.suci a.about with | some s => { k with suci := some s } | none => k
    match Message.type a.about with
    | some 0x45 | some 0x47 => { k with own := some a.about, again := false, expiries := if k.own == some a.about then k.expiries else 0 }
    | some 0x46 | some 0x48 => match k.peer with | some m => { k.leave m.accesses with peer := none } | none => k
    | _ => k
  | _ => k

def Knowledge.hear (k : Knowledge) (s : Saying) (a : Act) : Knowledge := match s with
  | .cause => k.afterCause a
  | .deed => k.afterDeed a
  | .fact => { k with facts := if a.name == (inSubstate "").name then k.facts.moveTo a.value else k.facts.put a true, suci := if a.name == (storedSuciIs []).name then some a.about else k.suci }
  | .noFact => { k with facts := k.facts.put a false }
  | _ => k

/-! ## What a rule can ask of a message or a cause -/

def ueRequestName := "DEREGISTRATION REQUEST of the UE"
def networkRequestName := "DEREGISTRATION REQUEST of the network"
def networkAcceptName := "DEREGISTRATION ACCEPT of the network"
def ueAcceptName := "DEREGISTRATION ACCEPT of the UE"
def registrationRequestName := "REGISTRATION REQUEST"
/-- SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST; one of the two. -/
def serviceRequestName := "SERVICE REQUEST"
def controlPlaneRequestName := "CONTROL PLANE SERVICE REQUEST"
def anyServiceRequest := "SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST"
def serviceAcceptName := "SERVICE ACCEPT"
def serviceRejectName := "SERVICE REJECT"
def notificationName := "NOTIFICATION"
def configurationCompleteName := "CONFIGURATION UPDATE COMPLETE"

/-- Deed: the node sends this kind of message, now. `comesToSend`: now, or before the next `settles`. `sendsAgain`: it sends once more the very message of its own procedure. -/
def sendsKind (kind : String) : Act := { verb := "sends the message", name := kind }
def comesToSend (kind : String) : Act := { verb := "comes to send the message", name := kind }
def sendsAgain (kind : String) : Act := { verb := "sends again the message", name := kind }
/-- A DEREGISTRATION REQUEST of the network with this 5GMM cause; a REGISTRATION REQUEST for "initial registration", or "mobility registration updating". For an access, add `.over`: the one over which the REGISTRATION REQUEST goes, one that the DEREGISTRATION REQUEST of the network is for. -/
def withCause (a : Act) (n : Nat) : Act := { a with about := [n.toUInt8] }
def initial (a : Act) : Act := { a with value := "initial registration" }
def mobility (a : Act) : Act := { a with value := "mobility registration updating" }
/-- A REGISTRATION REQUEST for "mobility registration updating" or "periodic registration updating". -/
def updating (a : Act) : Act := { a with value := "mobility or periodic registration updating" }

/-- Cause: the node gets this kind of message. -/
def gets (kind : String) : Act := { verb := "gets the message", name := kind }
/-- Cause: the UE gets a DEREGISTRATION REQUEST while its own procedure for switch off is under way. In all the other causes about this message, it is not. -/
def getsWhileSwitchingOff : Act := { verb := "gets DEREGISTRATION REQUEST while switching off" }
/-- Cause: the UE gets a DEREGISTRATION REQUEST with "re-registration not required" and one of these 5GMM causes. `[]`: with any, or with none.
With a list that is not empty, it is also a SERVICE REJECT with one of these causes, where 5.6.1.5 treats it and the UE does not discard it: the two clauses ask nearly the same. The fact `serviceRefused` tells them apart. -/
def refused (causes : List Nat) : Act := { verb := "gets DEREGISTRATION REQUEST without re-registration", about := causes.map (·.toUInt8) }
/-- Cause: the UE gets a message used in a 5GMM common procedure; the network gets SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. The facts of the service request are then those of this message. -/
def getsCommon : Act := { verb := "gets a message of a 5GMM common procedure" }
def getsServiceRequest : Act := { verb := "gets SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST" }
/-- Cause: the UE-initiated procedure is completed at the UE. It gets DEREGISTRATION ACCEPT for it or, for switch off, it has sent the request. -/
def ueCompletes : Act := { verb := "completes the UE-initiated de-registration" }
/-- Cause: access barring applies to all access categories but 0 and 2, or but 0. The fact says whether the access attempt is one of the exceptions. -/
def mostBarred : Act := { verb := "access barred but for categories 0 and 2 or 0" }
def categoryExempt : Act := { verb := "access category not barred" }
/-- Cause: the node is to de-register the UE, whatever the reason. `Step.reason` gives it. -/
def toDeregister : Act := isToDeregister ""
/-- Cause: lower layer failure, or release of the N1 NAS signalling connection. -/
def connectionLost : Act := { verb := "loses the N1 NAS signalling connection" }
/-- Cause: a registration procedure is successfully completed. The access is the fact `over`. -/
def registrationDone : Act := { verb := "completes a registration" }

/-! ### Causes of the service request procedure -/

def casesOf (l : List String) : Octets := l.map fun c => (serviceCases.idxOf c).toUInt8
/-- Cause: the UE meets the criterion of one of these cases of 5.6.1.1. `[]`: of any. -/
def toRequestService (cases : List String) : Act := { verb := "is to request service in one of the cases", about := casesOf cases }
/-- Cause: the UE sends SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, or one of them, in one of these cases. `[]`: in any, or in an unknown one. -/
def sendsService (cases : List String) : Act := { verb := "sends SERVICE REQUEST in one of the cases", about := casesOf cases }
def sendsControlPlane (cases : List String) : Act := { verb := "sends CONTROL PLANE SERVICE REQUEST in one of the cases", about := casesOf cases }
def sendsEither (cases : List String) : Act := { verb := "sends SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST in one of the cases", about := casesOf cases }
/-- Cause: the UE gets a SERVICE REJECT with one of these 5GMM causes, and 5.6.1.5 treats it here. `[]`: with another cause, or one that is considered here as an abnormal case, as 5.6.1.7 i) says. It is not one that the UE has to discard. -/
def rejectedService (causes : List Nat) : Act := { verb := "gets SERVICE REJECT with one of the causes", about := causes.map (·.toUInt8) }
/-- Cause: the UE gets SERVICE ACCEPT or SERVICE REJECT; the network sends one of them. The fact `serviceRefused` says which one. -/
def getsServiceAnswer : Act := { verb := "gets SERVICE ACCEPT or SERVICE REJECT" }
def answersService : Act := { verb := "sends SERVICE ACCEPT or SERVICE REJECT" }
/-- Cause: the UE gets one of the messages that can give forbidden TAIs: DEREGISTRATION REQUEST, SERVICE ACCEPT, SERVICE REJECT. -/
def getsForbiddenTais : Act := { verb := "gets a message that can give forbidden TAIs" }
/-- Cause: the access attempt of a service request is barred. The request may have been sent before, as the fact `servicePending` says. -/
def serviceBarred : Act := { verb := "service request barred" }
/-- Cause: what kept a service request from starting is over: T3346 or T3447 expires or is stopped, T3448 expires, the barring is alleviated. -/
def barrierGone : Act := { verb := "barrier to the service request gone" }
/-- Cause: while a service request is under way, a lower layer failure, the release of the N1 NAS signalling connection or the suspension of the RRC connection. -/
def serviceLost : Act := { verb := "loses the connection of the service request" }
/-- Cause: the UE has changed to S1 mode or to E-UTRA connected to 5GCN. `toS1`: to S1 mode. -/
def changesToEutra : Act := { verb := "changes to E-UTRA" }
def toS1 : Act := { verb := "change is to S1 mode" }
/-- Cause: the service request under way fails, in one of the ways of the fact `failedBy`. -/
def serviceFails : Act := { verb := "service request fails" }
def failedBy (way : String) : Act := { verb := "service request failed by", value := way }
/-- A SERVICE REJECT that 5.6.1.7 i) treats as an abnormal case; `serviceRejectName` stands for the others. -/
def byAbnormalReject := "SERVICE REJECT that is an abnormal case"
def byAuthentication := "AUTHENTICATION REJECT"
def byExpiry := "expiry of T3517"
def byCollision := "de-registration procedure collision"
def byLowerLayers := "lower layer failure, release or suspension"
def byTransmission := "transmission failure"
def byBarring := "access barring"
def failureWays : List String := [serviceRejectName, byAbnormalReject, byAuthentication, byExpiry, byCollision, byLowerLayers, byTransmission, byBarring]
/-- Cause: the UE moves to 5GMM-DEREGISTERED, in any of its substates. -/
def movesToDeregistered : Act := { verb := "moves to 5GMM-DEREGISTERED" }
/-- The NOTIFICATION received has this access type. -/
def notifiedFor (x : Access) : Act := { verb := "notification for", access := some x }

/-! ### Deeds that are read in the messages of the service request procedure

They come with the message that the node sends, done or omitted: nobody writes them. -/

/-- The message has this optional IE. A CONTROL PLANE or SERVICE REQUEST is the one in its NAS message container, if there is one. -/
def includes (iei : Nat) : Act := { verb := "includes the IE", about := [iei.toUInt8] }
def setsServiceType (n : Nat) : Act := { verb := "sets the service type", about := [n.toUInt8] }
def setsControlPlaneType (n : Nat) : Act := { verb := "sets the control plane service type", about := [n.toUInt8] }
def setsRequestType (n : Nat) : Act := { verb := "sets the UE request type", about := [n.toUInt8] }
/-- In the CIoT small data container: the Data type, the DDX, a length of additional information other than zero. In the Payload container type IE: its value. -/
def setsDataType (n : Nat) : Act := { verb := "sets the data type of the CIoT small data container", about := [n.toUInt8] }
def setsDdx (n : Nat) : Act := { verb := "sets the downlink data expected", about := [n.toUInt8] }
def givesRouting : Act := { verb := "gives the additional information in the CIoT small data container" }
def setsPayloadType (n : Nat) : Act := { verb := "sets the payload container type", about := [n.toUInt8] }
/-- The 5G-S-TMSI is a 5G-S-TMSI, and that of the 5G-GUTI of the UE if this is known. -/
def givesValidTmsi : Act := { verb := "gives a valid 5G-S-TMSI" }
/-- With those that it has, the UE would have user-plane resources for more PDU sessions than its maximum. -/
def asksTooMany : Act := { verb := "asks for more user-plane resources than the maximum" }
/-- The answer has this 5GMM cause; this paging restriction decision (1 accepted, 2 rejected); it says that this access technology is restricted: NG-RAN, or satellite NG-RAN. -/
def givesCause (n : Nat) : Act := { verb := "gives the 5GMM cause", about := [n.toUInt8] }
def decidesRestriction (n : Nat) : Act := { verb := "gives the paging restriction decision", about := [n.toUInt8] }
def restrictsNgRan (satellite : Bool) : Act := { verb := "restricts NG-RAN", name := if satellite then "satellite NG-RAN" else "NG-RAN" }
/-- The answer indicates as active, in its PDU session status, the PDU session of the CIoT user data of the request. -/
def saysDataSessionActive : Act := { verb := "indicates the PDU session of the CIoT user data as active" }
/-- About one PDU session. The request indicates it in Uplink data status, in Allowed PDU session status; the message says in PDU session status that it is active; the request carries CIoT user data for it. -/
def asksUserPlane : Act := { verb := "indicates the PDU session in Uplink data status" }
def allowsUserPlane : Act := { verb := "indicates the PDU session in Allowed PDU session status" }
def saysActive : Act := { verb := "indicates the PDU session as active" }
def sendsCiotData : Act := { verb := "sends CIoT user data of the PDU session" }
/-- SERVICE ACCEPT says that its user-plane resources could not be re-established, and gives this 5GMM cause for it. -/
def saysFailed : Act := { verb := "indicates the user-plane resources as not re-established" }
def setsErrorCause (n : Nat) : Act := { verb := "gives the reactivation error cause", value := toString n }

def errorCauses : List Nat := [28, 43, 69, 92]
def rejectCauses : List Nat := [3, 6, 7, 9, 10, 11, 12, 13, 15, 22, 27, 28, 31, 36, 72, 73, 74, 75, 76, 77, 78, 96, 99, 100, 111]
/-- The pairs of the PDU session reactivation result error cause IE: PDU session ID, cause (24.501 9.11.3.43). -/
def errorPairs : Octets → List (Nat × Nat)
  | a :: b :: r => (a.toNat, b.toNat) :: errorPairs r
  | _ => []

/-- What a message of the service request procedure contains, for the message as a whole. -/
def contentOf (k : Knowledge) (o : Message) : List (Act × Bool) :=
  if o.isServiceRequest then
    let m := o.entire; let ies := (if (o.ie 0x71).isSome then [0x71] else []) ++ m.ies.map (·.1); let small := m.ie 0x6f; let t := m.serviceType
    let number (a : Act) : Option Nat := k.facts.findSome? fun (b, v) => if v && b.name == a.name then some (octetAt b.about 0) else none
    serviceIeis.map (fun i => (includes i, ies.contains i)) ++ [1, 2].map (fun n => (setsRequestType n, m.requestType == n))
      ++ (match number (establishedUserPlanes 0), number (maximumUserPlanes 0) with | some a, some b => [(asksTooMany, decide (a + m.marked 0x40 > b))] | _, _ => [])
      ++ (if m.type == some 0x4f then
          (List.range 4).map (fun n => (setsControlPlaneType n, t == n)) ++ [8, 2, 7].map (fun n => (setsPayloadType n, (m.ie 0x80).any (octetAt · 0 == n)))
            ++ (match small with | some c => [0, 1, 2].map (fun n => (setsDataType n, octetAt c 0 / 32 == n)) ++ [(givesRouting, m.hasRouting)] | none => []) ++ if small.isSome || (m.ie 0xf0).isSome then [1, 2].map (fun n => (setsDdx n, m.ddx == n)) else []
        else
          let i := m.identity; let own := k.facts.findSome? fun (b, v) => if v && b.name == (gutiIs []).name then some b.about else none
          (List.range 7).map (fun n => (setsServiceType n, t == n)) ++ [(givesValidTmsi, octetAt i 0 % 8 == 4 && i.length == 7 && own.all fun g => g.drop 5 == i.drop 1)])
  else if o.isServiceAnswer then
    let ies := o.ies.map (·.1); let restricted := (o.ie 0x63).map (octetAt · 1)
    answerIeis.map (fun i => (includes i, ies.contains i)) ++ (match k.service.bind (·.entire.dataSession), o.ie 0x50 with | some n, some _ => [(saysDataSessionActive, o.marks 0x50 [n.toUInt8])] | _, _ => []) ++ if o.type == some 0x4d then rejectCauses.map (fun n => (givesCause n, o.cause == some n)) ++ [(restrictsNgRan false, restricted.any (· / 8 % 2 == 1)), (restrictsNgRan true, restricted.any (· / 32 % 2 == 1))]
      else [1, 2].map (fun n => (decidesRestriction n, (o.ie 0x34).any (octetAt · 0 % 4 == n)))
  else if o.type == some 0x66 then [(includes 0x50, (o.ie 0x50).isSome)]
  else if o.type == some 0x54 then
    let ies := o.ies.map (·.1); let values (s : Octets) : List String := k.facts.filterMap fun (b, v) => if v && b.name == (nssrgValue 0).name && b.about == s then some b.value else none
    let those (f : Act) : List Octets := k.facts.filterMap fun (b, v) => if v && b.name == f.name then some b.about else none
    let shared (l : List Octets) : Bool := match l with | s :: r => (values s).any fun v => r.all fun t => (values t).contains v | [] => true
    commandIeis.map (fun i => (includes i, ies.contains i)) ++ o.commandSays.map (fun (s, b) => (commandSays s, b))
      ++ if k.is subscribedNssrg then
          (if ies.contains 0x15 then [(commandSays sharesNssrg, shared (o.slicesIn 0x15 ++ those pendingSlice))] else [])
          ++ (let l := o.slicesIn 0x31; if l == [] then [] else [(commandSays fitsNssrg, (l.all fun s => ((those defaultSlice).flatMap values).all (values s).contains) || (k.is allSubscribedAllowed && (those subscribedSlice).all l.contains))]) else []
  else []
/-- What it contains about one PDU session. -/
def contentAbout (session : Octets) (o : Message) : List (Act × Bool) :=
  let status (m : Message) : List (Act × Bool) := if (m.ie 0x50).isSome then [(saysActive, m.marks 0x50 session)] else []
  if o.isServiceRequest then let m := o.entire
    [(asksUserPlane, m.marks 0x40 session), (sendsCiotData, m.dataSession == some (octetAt session 0))] ++ (if (m.ie 0x25).isSome then [(allowsUserPlane, m.marks 0x25 session)] else []) ++ status m
  else if o.isServiceAnswer then
    let pairs := match o.ie 0x72 with | some c => errorPairs c | none => []
    status o ++ if o.type == some 0x4e then (saysFailed, o.marks 0x26 session) :: errorCauses.map (fun n => (setsErrorCause n, pairs.contains (octetAt session 0, n))) else []
  else if o.type == some 0x66 then status o
  else []
/-- What the request and the answer of the procedure say of one PDU session. -/
def requestAbout (session : Octets) (o : Message) : Facts := let m := o.entire
  [(requestedUp, m.marks 0x40 session), (allowedUp, m.marks 0x25 session), (requestInactive, (m.ie 0x50).isSome && !m.marks 0x50 session), (dataForIt, m.dataSession == some (octetAt session 0))]
def answerAbout (session : Octets) (m : Message) : Facts := [(answerInactive, (m.ie 0x50).isSome && !m.marks 0x50 session), (answerFailed, m.marks 0x26 session)]

/-- Three-valued: `none` when it depends on something unknown. -/
def both : Option Bool → Option Bool → Option Bool | some false, _ => some false | _, some false => some false | some true, some true => some true | _, _ => none
def either : Option Bool → Option Bool → Option Bool | some true, _ => some true | _, some true => some true | some false, some false => some false | _, _ => none
/-- Whether 5.6.1.5 treats this 5GMM cause of a SERVICE REJECT here, or leaves it to 5.6.1.7 i) because it does not list it or considers it as an abnormal case. -/
def treatedInReject (f : Facts) (cause : Nat) : Option Bool :=
  let is (a : Act) : Option Bool := f.lookup a; let not (a : Act) : Option Bool := (f.lookup a).map (!·)
  let outsideSnpn := either (not snpnCell) (not snpnMode)
  match cause with
  | 11 | 73 => outsideSnpn
  | 15 => is (over .gpp)
  | 22 => is backOffUsable
  | 28 => either (is (over .gpp)) (is wirelineAccess)
  | 31 => both (is indicatedCiot) (both (is (over .gpp)) outsideSnpn)
  | 36 => both (is (over .gpp)) (is iabNode)
  | 72 => is (over .non)
  | 74 => is snpnCell
  | 75 => both (is snpnCell) (is globallyUniqueSnpn)
  | 76 => both (is (over .gpp)) outsideSnpn
  | 77 => both (is wirelineAccess) (not actsForFnBrg)
  | 78 => either (is satelliteAccess) (is satelliteFeatures)
  | n => some ([3, 6, 7, 9, 10, 12, 13, 27].contains n)
/-- It is left to 5.6.1.7 i). For #22 this is so too when a UE using control plane CIoT 5GS optimization gets no T3448 value. -/
def abnormalInReject (f : Facts) (cause : Nat) : Bool := treatedInReject f cause == some false || (cause == 22 && f.lookup usesControlPlane == some true && f.lookup (carries 0x6b) == some false)
/-- SERVICE REJECT with #76 or #78 that is known to come without integrity protection: the UE discards it (24.501 5.6.1.5). -/
def discardedReject (f : Facts) (cause : Nat) : Bool := (cause == 76 || cause == 78) && f.lookup integrityProtected == some false

/-- Any cause. -/
def whatever : Act := { verb := "whatever happens" }

def commonTypes : List Nat := [0x54, 0x56, 0x58, 0x5a, 0x5b, 0x5d, 0x68, 0x50, 0x52]

/-- How a cause makes the service request under way fail, if it does. -/
def failureBy (k : Knowledge) (a : Act) : Option String :=
  if k.service.isNone && !(k.wants && a == accessBarred) then none else
  match a.verb with
  | "receives" => match Message.type a.about with
    | some 0x4d =>
      let f := factsOfAnswer a.access a.about ++ k.all; let n := (Message.cause a.about).getD 111
      if discardedReject f n then none else if abnormalInReject f n then some byAbnormalReject else some serviceRejectName
    | some 0x58 => some byAuthentication
    | some 0x47 => if Access.all.any fun x => a.access == some x && (Message.accesses a.about).contains x then some byCollision else none
    | _ => none
  | "expires" => if a.name == t3517 then some byExpiry else none
  | _ => if [lowerLayerFailure, n1Released, rrcSuspended].contains a then some byLowerLayers else if a == serviceNotTransmitted then some byTransmission else if [accessBarred, allBarredBut02, allBarredBut0].contains a then some byBarring else none
/-- The causes of the service request procedure that gather several things; `none` when `c` is not one of them, or does not happen. -/
def serviceCause (c : Act) (k : Knowledge) (a : Act) : Option Facts :=
  if c.verb == (toRequestService []).verb then if a.verb == (isToRequestService "").verb && (c.about == [] || c.about.contains (serviceCases.idxOf a.name).toUInt8) then some (serviceCases.map fun d => (serviceFor d, d == a.name)) else none
  else if c == serviceBarred then
    if a == accessBarred then if k.wants && k.service.isNone then some [] else none
    else if a == allBarredBut02 || a == allBarredBut0 then
      let exempt := (accessCategory 0) :: if a == allBarredBut02 then [accessCategory 2] else []
      if (k.wants || k.service.isSome) && (k.facts.any fun (b, v) => v && b.name == (accessCategory 0).name) && !exempt.any k.is then some [] else none
    else none
  else if c == barrierGone then if a == barringAlleviated || [t3346, t3447, t3448].any (a == expires ·) || [t3346, t3447].any (a == stops ·) then some [] else none
  else if c == serviceLost then if k.service.isSome && [lowerLayerFailure, n1Released, rrcSuspended].contains a then some [] else none
  else if c == changesToEutra then if a == changesToS1 || a == changesToEutraN1 then some [(toS1, a == changesToS1)] else none
  else if c == serviceFails then (failureBy k a).map fun w => failureWays.map (fun v => (failedBy v, v == w)) ++ Access.all.map fun x => (over x, a.access == some x)
  else none

/-- The facts that the message received adds, if this cause is `c`. -/
def causeFacts (c : Act) (k : Knowledge) (a : Act) : Option Facts :=
  if c == whatever then some [] else
  if let some f := serviceCause c k a then some f else
  if a.verb != "receives" then
    if (c == toDeregister && a.verb == c.verb) || (c == connectionLost && (a == lowerLayerFailure || a == n1Released)) then some [] else
    if c == registrationDone && a.name == (registrationSucceeds .gpp).name then some (Access.all.map fun x => (over x, a.access == some x)) else
    if c == a then some (if a.verb == (expires "").verb then [(fifthExpiry, k.expiries ≥ 4)] else []) else if c == mostBarred && (a == allBarredBut02 || a == allBarredBut0) then
      match k.facts.find? fun (b, v) => v && b.verb == "is" && b.name == (accessCategory 0).name with
      | some (b, _) => some [(categoryExempt, b == accessCategory 0 || (a == allBarredBut02 && b == accessCategory 2))]
      | none => some []
    else none
  else
  let m := a.about; let way := Access.all.map fun x => (over x, a.access == some x)
  match Message.type m with
  | some 0x47 =>
    if k.own.any (·.switchOff) then if c == getsWhileSwitchingOff then some way else none else
    if c == gets networkRequestName then some (way ++ factsOfNetworkRequest m)
    else if c == getsForbiddenTais then some (way ++ factsOfNetworkRequest m)
    else if c.verb == (refused []).verb && !Message.reregister m && (c.about == [] || (Message.cause m).any fun n => n.toUInt8 ∈ c.about) then some (way ++ factsOfNetworkRequest m) else none
  | some 0x46 => if c == gets networkAcceptName || (c == ueCompletes && k.own.isSome) then some way else none
  | some 0x45 => if c == gets ueRequestName then some (way ++ factsOfUeRequest m) else none
  | some 0x48 => if c == gets ueAcceptName then some way else none
  | some 0x41 => if c == gets registrationRequestName then some ((registrationType (octetAt m 3 % 8), true) :: way) else none
  | some 0x4e => if c == gets serviceAcceptName || c == getsServiceAnswer || c == getsForbiddenTais then some (way ++ factsOfAnswer a.access m) else none
  | some 0x4d =>
    let own := way ++ factsOfAnswer a.access m
    if c == gets serviceRejectName then some own else
    let n := (Message.cause m).getD 111; let f := own ++ k.all
    if discardedReject f n then none
    else if c == getsServiceAnswer || c == getsForbiddenTais then some own
    else if c == rejectedService [] then if abnormalInReject f n then some own else none
    else if (c.verb == (refused []).verb || c.verb == (rejectedService []).verb) && n.toUInt8 ∈ c.about && treatedInReject f n == some true then some own else none
  | some 0x65 => if c == gets notificationName then some (way ++ Access.all.map fun x => (notifiedFor x, octetAt m 3 % 4 == (if x == .gpp then 1 else 2))) else none
  | some 0x55 => if c == gets configurationCompleteName then some way else none
  | some t =>
    if c == getsServiceRequest && (t == 0x4c || t == 0x4f) then some (way ++ factsOfService k.facts m ++ [(againstPending, k.service.isSome), (differsFromPending, k.service.any (· != m))])
    else if c == getsCommon && commonTypes.contains t then some ([(isConfigurationUpdate, t == 0x54), (isServiceLevelAa, t == 0x68 && octetAt m 3 % 16 == 9)] ++ way) else none
  | none => none

/-! ### Causes and deeds of the generic UE configuration update, the paging and the notification -/

def configurationCommandName := "CONFIGURATION UPDATE COMMAND"
def notificationResponseName := "NOTIFICATION RESPONSE"
/-- `gets configurationCommandName`: the UE gets a CONFIGURATION UPDATE COMMAND that it does not have to ignore: neither its own de-registration is under way nor its service request for the release of the NAS signalling connection. For those, see `getsCommon`.
Cause: the AMF is to update the configuration of the UE, for the item that the fact `forItem` gives. -/
def toUpdate : Act := { verb := "is to update the UE configuration for some item" }
def forItem (item : String) : Act := { verb := "is", name := "to be updated with", value := item }
/-- Deeds: a CONFIGURATION UPDATE COMMAND with this IE, or with one of these IEs, comes now or before the next `settles`; one that says this. -/
def comesToGive (ieis : List Nat) : Act := { verb := "comes to give in a CONFIGURATION UPDATE COMMAND", about := ieis.map (·.toUInt8) }
def comesToSay (what : String) : Act := { verb := "comes to say in a CONFIGURATION UPDATE COMMAND", value := what }
/-- About one S-NSSAI, for an item that is about it: a CONFIGURATION UPDATE COMMAND comes that has it there: in `allowedNssai`, `configuredNssai`; in `forArea`, the Rejected NSSAI IE with cause 1; in `forNssaa`, one of the two IEs of rejected S-NSSAIs with cause 2; or in what follows. -/
def comesToList (where_ : String) : Act := { verb := "comes to list the S-NSSAI in a CONFIGURATION UPDATE COMMAND", value := where_ }
/-- In the allowed NSSAI, over the access given with `.over`, or in the partially allowed NSSAI over 3GPP access; the same over any access. -/
def inEither := "allowed or partially allowed NSSAI"
def asAlternative := "alternative S-NSSAI"
/-- In the Extended rejected NSSAI IE for the maximum number of UEs (cause 3); the same, with a back-off timer value. -/
def inRejected3 := "extended rejected NSSAI for the maximum number of UEs"
def withTimer := "extended rejected NSSAI for the maximum number of UEs, with a back-off timer value"
/-- The message has the allowed NSSAI, the allowed or the partially allowed NSSAI, the alternative NSSAI, and this S-NSSAI is not in it. -/
def outOfAllowed := "out of the allowed NSSAI given"
def outOfEither := "out of the allowed and partially allowed NSSAI given"
def outOfAlternative := "out of the alternative NSSAI given"

/-- Cause: T3346 is to be stopped: the UE gets a CONFIGURATION UPDATE COMMAND that it does not ignore, a paging, or a NOTIFICATION. -/
def endsT3346 : Act := { verb := "gets what stops T3346" }
/-- Cause, about one S-NSSAI: the UE gets a DEREGISTRATION REQUEST or a CONFIGURATION UPDATE COMMAND that rejects it. -/
def getsRejection : Act := { verb := "gets a message that rejects S-NSSAIs" }
/-- Cause: the UE gets a message that can update its "CAG information list": `refused [76]`, or a CONFIGURATION UPDATE COMMAND, as the fact `isConfigurationUpdate` says. -/
def getsCagList : Act := { verb := "gets a message that can update the CAG information list" }
/-- Cause: the registration that a CONFIGURATION UPDATE COMMAND asked for has no longer to wait: the N1 NAS signalling connection is released, and there is no emergency PDU session, or no longer. The facts of the command are known. -/
def readyToRegister : Act := { verb := "has no longer to wait for the registration requested" }
/-- Cause: the UE is paged, or notified, and has to answer: no 5GMM specific procedure nor service request is ongoing over 3GPP access for a paging or a NOTIFICATION for 3GPP access, or it is, but lower layers now bar its access attempt. `byTmgi`: the paging identity is a TMGI. -/
def isPaged : Act := { verb := "is paged" }
def isNotified : Act := { verb := "is notified" }
def byTmgi : Act := { verb := "paging identity is a TMGI" }
/-- Cause: the paging, or the NOTIFICATION over non-3GPP access, is for 3GPP access and comes while such a procedure is ongoing; the signalling connection is then established. `byPaging`: it is a paging, not a NOTIFICATION. -/
def reachedMeanwhile : Act := { verb := "is reached while a procedure is ongoing" }
def establishedMeanwhile : Act := { verb := "gets its connection after being reached meanwhile" }
def byPaging : Act := { verb := "reached by paging" }
/-- Any cause, with what is known once it has come: what the node does as long as something is so. -/
def standing : Act := { verb := "whatever happens, from then on" }
/-- Cause, at the network: it gets a PDU session status, in a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, or in a NOTIFICATION RESPONSE, `byResponse`. `over x`: the access that this status is about, which for a NOTIFICATION RESPONSE is 3GPP access. -/
def getsSessionStatus : Act := { verb := "gets a message that can give the PDU session status" }
def byResponse : Act := { verb := "status in a NOTIFICATION RESPONSE" }
/-- Deed: SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST or REGISTRATION REQUEST for mobility or periodic updating comes, now or before the next `settles`. -/
def answersReach : Act := { verb := "answers by a service request or a registration" }

/-- Causes at the network. The new configuration is taken: CONFIGURATION UPDATE COMPLETE comes, `byCompletion`; or the UE, after a failure, answers with the new 5G-GUTI. The facts of the command are known. -/
def configurationTaken : Act := { verb := "learns that the UE has the new configuration" }
def byCompletion : Act := { verb := "learned by CONFIGURATION UPDATE COMPLETE" }
/-- After a failure, the UE answers with the old 5G-GUTI. -/
def answersWithOld : Act := { verb := "gets an answer with the old 5G-GUTI" }
/-- After a failure with a new 5G-GUTI, the UE is to be paged; `noAnswer`: T3513 has expired without a response to the paging. -/
def reachesUnsure : Act := { verb := "is to page after a failed configuration update" }
def noAnswer : Act := { verb := "paging without response" }
/-- The update fails: a lower layer failure before CONFIGURATION UPDATE COMPLETE, or the fifth expiry of T3555, `byFifthExpiry`. -/
def configurationFails : Act := { verb := "sees the configuration update fail" }
def byFifthExpiry : Act := { verb := "failure by the fifth expiry of T3555" }
/-- While the update is under way, the network gets a DEREGISTRATION REQUEST, a REGISTRATION REQUEST or a SERVICE REQUEST: `cameBy` its message type. -/
def getsWhileUpdating : Act := { verb := "gets a request during the configuration update" }
def cameBy (type : Nat) : Act := { verb := "request of message type", about := [type.toUInt8] }
/-- What ends the wait for the answer to a NOTIFICATION, `cameBy` its message type; 0 for `resumeRequested`. -/
def answersNotice : Act := { verb := "gets an answer to the NOTIFICATION" }
/-- A timer that guards a message sent expires while its procedure is under way: T3522, T3555 or T3565, as `guards` says. `failedBefore`: a lower layer failure came since the message was sent. -/
def guardExpires : Act := { verb := "timer guarding a message expires" }
def guards (timer : String) : Act := { verb := "guarding timer", name := timer }
def failedBefore : Act := { verb := "lower layer failure before the expiry" }
/-- Deed: the network aborts the procedure or sends the message again, one of the two. -/
def abortsOrRepeats : Act := { verb := "aborts the configuration update or sends the command again" }
/-- Something is pending for the UE: `pendingIs`. The network gets a response to its paging, `byResume` when lower layers tell it so. -/
def toReach : Act := { verb := "is to reach the UE for something" }
def pendingIs (kind : String) : Act := { verb := "is", name := "waited for by", value := kind }
def forNon3gppAccess : Act := { verb := "pending for non-3GPP access" }
def pagingAnswered : Act := { verb := "gets a response to paging" }
def byResume : Act := { verb := "response by an NGAP request" }
/-- About one S-NSSAI: the CONFIGURATION UPDATE COMMAND takes it out of the on-demand NSSAI. -/
def noLongerOnDemand : Act := { verb := "S-NSSAI deleted from the on-demand NSSAI" }

def isUpdate (t : Option Nat) : Bool := t == some 0x54
/-- The facts that these causes add; `none` when `c` is not one of them, or does not happen. -/
def reachCause (c : Act) (k : Knowledge) (a : Act) : Option Facts :=
  let m := a.about; let way := Access.all.map fun x => (over x, a.access == some x)
  let t := if a.verb == "receives" then Message.type m else none
  let ongoing := k.service.isSome || k.is specificProcedure
  let paging := a.name == (isPagedFor .gpp).name && a.verb == (isPagedFor .gpp).verb
  let noticed (x : Access) : (Act × Bool) := (notifiedFor x, octetAt m 3 % 4 == (if x == .gpp then 1 else 2))
  let meanwhile := ongoing && ((paging && a.access == some .gpp) || (t == some 0x65 && a.access == some .non && octetAt m 3 % 4 == 1))
  if c == gets configurationCommandName then if isUpdate t && !k.ignoresCommand then some (way ++ factsOfCommand m) else none
  else if c == gets notificationResponseName then if t == some 0x66 then some way else none
  else if c == endsT3346 then if (isUpdate t && !k.ignoresCommand) || t == some 0x65 || paging || a == isPagedByTmgi then some way else none
  else if c == getsRejection then if (isUpdate t && !k.ignoresCommand) || (t == some 0x47 && !k.own.any (·.switchOff)) then some ((isConfigurationUpdate, isUpdate t) :: way) else none
  else if c == readyToRegister then match k.asked with
    | some o => if (a == n1Released && !k.facts.some emergencySession) || (a == emergencySessionReleased && k.askedReleased) then some (factsOfCommand o) else none
    | none => none
  else if c == isPaged then
    if (paging && !meanwhile) || a == isPagedByTmgi then some [(pagedForNon3gpp, a.access == some .non), (byTmgi, a == isPagedByTmgi)]
    else if a == accessBarred && k.reached == thePaging then some [(pagedForNon3gpp, false), (byTmgi, false), (servicePending, false), (specificProcedure, false)] else none
  else if c == isNotified then
    if t == some 0x65 && !meanwhile then some (way ++ Access.all.map noticed)
    else if a == accessBarred && k.reached == theNotification then some [(over .gpp, false), (over .non, true), (notifiedFor .gpp, true), (notifiedFor .non, false)] else none
  else if c == reachedMeanwhile then if meanwhile then some [(byPaging, paging)] else none
  else if c == establishedMeanwhile then if a == connectionEstablished && k.reached != "" then some [(byPaging, k.reached == thePaging)] else none
  else if c == toUpdate then if a.verb == (isToUpdate "").verb && (a.about == [] || [uavIdGiven, payloadGiven, payloadTypeGiven].contains a.name) then some (updateItems.map fun i => (forItem i, i == a.name)) else none
  else if c == configurationTaken then
    if t == some 0x55 then k.command.map fun o => (byCompletion, true) :: factsOfCommand o
    else if t == some 0x4c || t == some 0x41 then k.unsure.bind fun o => if o.newGuti.any (Message.isFrom m) then some ((byCompletion, false) :: factsOfCommand o) else none
    else none
  else if c == answersWithOld then
    if t == some 0x4c || t == some 0x41 then k.unsure.bind fun o => if Message.fromTemporary m && !o.newGuti.any (Message.isFrom m) then some (factsOfCommand o) else none else none
  else if c == reachesUnsure then
    if a.verb == (isToReach "").verb || a == expires t3513 then k.unsure.map fun o => (noAnswer, a == expires t3513) :: factsOfCommand o else none
  else if c == configurationFails then
    if a == lowerLayerFailure || (a == expires t3555 && k.commandExpiries ≥ 4) then k.command.map fun o => (byFifthExpiry, a != lowerLayerFailure) :: factsOfCommand o else none
  else if c == getsWhileUpdating then
    if k.command.isSome && [some 0x45, some 0x41, some 0x4c].contains t then some ([0x45, 0x41, 0x4c].map (fun n => (cameBy n, t == some n)) ++ if t == some 0x4c then factsOfService k.facts m else []) else none
  else if c == answersNotice then
    if k.notice.isSome && (a == resumeRequested || [some 0x45, some 0x41, some 0x4c, some 0x4f, some 0x66].contains t) then some ([0x45, 0x41, 0x4c, 0x4f, 0x66, 0].map fun n => (cameBy n, t.getD 0 == n)) else none
  else if c == guardExpires then
    if a.verb != (expires "").verb then none else
    let l : List (String × Bool × Nat × Bool) := [(t3522, k.own.isSome, k.expiries, false), (t3555, k.command.isSome, k.commandExpiries, k.commandLost), (t3565, k.notice.isSome, k.noticeExpiries, false)]
    match l.find? (·.1 == a.name) with
    | some (_, true, n, lost) => some ([(fifthExpiry, decide (n ≥ 4)), (failedBefore, lost)] ++ l.map fun x => (guards x.1, x.1 == a.name))
    | _ => none
  else if c == toReach then if a.verb == (isToReach "").verb then some ((forNon3gppAccess, a.access == some .non) :: pendingKinds.map fun p => (pendingIs p, p == a.name)) else none
  else if c == pagingAnswered then
    if k.is pagingUnderWay && (a == resumeRequested || [some 0x41, some 0x4c, some 0x4f].contains t) then some ((byResume, a == resumeRequested) :: [2, 3].map fun n => (registrationType n, t == some 0x41 && octetAt m 3 % 8 == n)) else none
  else none

/-- The facts that the cause of a moment adds, if this cause is `c`. -/
def factsOfCause (c : Act) (k : Knowledge) (a : Act) : Option Facts :=
  if c == standing then some (k.hear .cause a).all else
  if c == getsSessionStatus then
    if a.verb == "receives" && Message.type a.about == some 0x66 then some [(over .gpp, true), (over .non, false), (byResponse, true), (serviceCarries 0x50, (Message.ie a.about 0x50).isSome), (asksControlPlane, false)] else (causeFacts getsServiceRequest k a).map ((byResponse, false) :: ·) else
  if c == getsCagList then if a.verb == "receives" && isUpdate (Message.type a.about) then (reachCause (gets configurationCommandName) k a).map ((isConfigurationUpdate, true) :: ·) else (causeFacts (refused [76]) k a).map ((isConfigurationUpdate, false) :: ·)
  else (reachCause c k a).orElse fun _ => causeFacts c k a

/-- What a message sent is, as deeds. -/
def kindsSent (k : Knowledge) (x : Option Access) (m : Message) : List Act :=
  let one (n : String) := if k.own == some m then [sendsKind n, sendsAgain n] else [sendsKind n]
  match Message.type m with
  | some 0x45 => one ueRequestName
  | some 0x46 => [sendsKind networkAcceptName]
  | some 0x47 => one networkRequestName ++ (Message.accesses m).map (sendsKind networkRequestName).over ++ match Message.cause m with | some n => [withCause (sendsKind networkRequestName) n] | none => []
  | some 0x48 => [sendsKind ueAcceptName]
  | some 0x41 =>
    let any := sendsKind registrationRequestName; let r := match octetAt m 3 % 8 with | 1 => initial any | 2 => mobility any | _ => any
    any :: (if r == any then [] else [r]) ++ (match x with | some x => [r.over x] | none => []) ++ if octetAt m 3 % 8 == 2 || octetAt m 3 % 8 == 3 then updating any :: (match x with | some x => [(updating any).over x] | none => []) else []
  | some 0x4c | some 0x4f => let l := [sendsKind anyServiceRequest, sendsKind (if Message.type m == some 0x4c then serviceRequestName else controlPlaneRequestName)]; l ++ match x with | some x => l.map (·.over x) | none => []
  | some 0x4e => [sendsKind serviceAcceptName]
  | some 0x54 => let n := sendsKind configurationCommandName; (if k.command == some m then [n, sendsAgain configurationCommandName] else [n]) ++ match x with | some x => [n.over x] | none => []
  | some 0x55 => [sendsKind configurationCompleteName]
  | some 0x65 => let n := sendsKind notificationName; (if k.notice.isSome && k.notice == x then [n, sendsAgain notificationName] else [n]) ++ match x with | some x => [n.over x] | none => []
  | some 0x66 => let n := sendsKind notificationResponseName; n :: match x with | some x => [n.over x] | none => []
  | some 0x4d => sendsKind serviceRejectName :: match Message.cause m with | some n => [withCause (sendsKind serviceRejectName) n] | none => []
  | _ => []

/-- The answers that show that a message was not ignored. -/
def answersTo (type : Nat) : List Nat := match type with
  | 0x56 => [0x57, 0x59] | 0x5b => [0x5c] | 0x5d => [0x5e, 0x5f] | 0x54 => [0x55] | 0x50 => [0x51] | 0x47 => [0x48] | 0x41 => [0x42, 0x44] | 0x4c | 0x4f => [0x4d, 0x4e] | _ => []

/-- The messages that a rule may expect: they are said to be omitted once `settles` comes without them. -/
def expected : List Act :=
  let r := sendsKind registrationRequestName
  [sendsKind ueRequestName, sendsKind networkRequestName, sendsKind networkAcceptName, sendsKind ueAcceptName, r, initial r, mobility r] ++ Access.all.map (initial r).over ++ Access.all.map (sendsKind networkRequestName).over ++ [15, 74, 75, 76].map (withCause (sendsKind networkRequestName))
    ++ [anyServiceRequest, serviceRequestName, controlPlaneRequestName, serviceAcceptName, serviceRejectName].map sendsKind ++ Access.all.map (sendsKind anyServiceRequest).over ++ [withCause (sendsKind serviceRejectName) 28]
    ++ updating r :: Access.all.map (updating r).over ++ [configurationCommandName, configurationCompleteName, notificationName, notificationResponseName].map sendsKind ++ Access.all.map (sendsKind notificationName).over ++ Access.all.map (sendsKind notificationResponseName).over

/-- One of several values that exclude each other: these are the others. The states of 24.501 5.1.3, the update statuses. -/
def rivals (verb : String) : List String :=
  if verb == (enters "").verb then states ++ serviceStates else if verb == (setsUpdateStatus "").verb then ["5U1 UPDATED", notUpdated, roamingNotAllowed] else if verb == (setsEpsStatus "").verb then ["EU1 UPDATED", epsNotUpdated, epsRoamingNotAllowed] else []

/-! ## Situations -/

/-- What a step is about: the node as a whole, or one PDU session, one S-NSSAI or one TAI. In the last three, the thing itself is left out of the facts and of the deed.
From: none, it says how a course of events is cut into situations
Differs: FiveG.Pfcp.Part, the parts of a PFCP message -/
inductive Part where
  | whole
  | session
  | slice
  | trackingArea
deriving DecidableEq

/-- After this cause, one deed of the node, done or omitted. `facts`: what is known when the cause comes. `reason`: why the node de-registers, `""` when nobody said it.
When a cause is itself a deed of the node, such as a message that it sends, the facts are those that hold then, and the deed is another one that the node does because of the same thing.
From: none, it is the common form of "if this happens, the node shall do that"
Differs: FiveG.Aper.Step, one line of a capture -/
structure Step (cause : Act) (part : Part := .whole) where
  facts : Facts
  reason : String := ""
  deed : Act
  done : Bool

/-- Known to be so; known not to be so. When neither, nobody knows. -/
abbrev Step.is {c : Act} {p : Part} (x : Step c p) (a : Act) : Prop := x.facts.lookup a = some true
abbrev Step.isNot {c : Act} {p : Part} (x : Step c p) (a : Act) : Prop := x.facts.lookup a = some false
/-- The reason is known, and is none of these. -/
abbrev Step.notDueTo {c : Act} {p : Part} (x : Step c p) (l : List String) : Prop := x.reason ≠ "" ∧ x.reason ∉ l
/-- The deed is one of these. One of them given without an access stands for each access that the DEREGISTRATION REQUEST is for. -/
abbrev Step.concerns {c : Act} {p : Part} (x : Step c p) (l : List Act) : Prop :=
  x.deed ∈ l ∨ ∃ a ∈ Access.all, x.deed.access = some a ∧ x.is (requestFor a) ∧ { x.deed with access := none } ∈ l

/-- One case of a rule that states several: what has to be so, what has to be known not to be so, and the deeds that the case is about.
From: none, it is how a rule over a list of cases is written -/
abbrev StepCase := List Act × List Act × List Act
/-- The situation is one of these cases, and the deed is one of its deeds. -/
abbrev Step.inCase {c : Act} {p : Part} (x : Step c p) (cases : List StepCase) : Prop := ∃ r ∈ cases, (∀ a ∈ r.1, x.is a) ∧ (∀ a ∈ r.2.1, x.isNot a) ∧ x.concerns r.2.2
theorem Step.inCase.deeds {c : Act} {p : Part} {x : Step c p} {cases : List StepCase} (h : x.inCase cases) : x.concerns (cases.flatMap (·.2.2)) := by
  obtain ⟨r, m, _, _, h⟩ := h
  rcases h with h | ⟨a, i, j, k, h⟩
  · exact .inl (List.mem_flatMap.mpr ⟨r, m, h⟩)
  · exact .inr ⟨a, i, j, k, List.mem_flatMap.mpr ⟨r, m, h⟩⟩
/-- The case of 5.6.1.1 is one of these. -/
abbrev Step.isFor {c : Act} {p : Part} (x : Step c p) (l : List String) : Prop := ∃ d ∈ l, x.is (serviceFor d)
/-- A SERVICE REJECT does not ask for these deeds, while the DEREGISTRATION REQUEST with the same 5GMM cause does. `[]` stands for all deeds: the rule is about the DEREGISTRATION REQUEST only. -/
abbrev Step.exceptService {c : Act} {p : Part} (x : Step c p) (l : List Act) : Prop := ¬ x.is serviceRefused ∨ (l ≠ [] ∧ { x.deed with access := none } ∉ l)
/-- After a SERVICE REJECT, only if the message was successfully integrity checked. -/
abbrev Step.checkedIfService {c : Act} {p : Part} (x : Step c p) : Prop := ¬ x.is serviceRefused ∨ x.is integrityProtected
/-- Some of these facts holds, or the case is one of these; none of these facts holds, and the case is none of these. -/
abbrev Step.exempt {c : Act} {p : Part} (x : Step c p) (l : List Act) (cases : List String) : Prop := (∃ a ∈ l, x.is a) ∨ x.isFor cases
abbrev Step.notExempt {c : Act} {p : Part} (x : Step c p) (l : List Act) (cases : List String) : Prop := (∀ a ∈ l, x.isNot a) ∧ ∀ d ∈ cases, x.isNot (serviceFor d)
/-- The request is, or is not, for elevated signalling (24.501 5.6.1.2.1); for user data of an exceptional event that the UE in NB-N1 mode may report. -/
abbrev Step.elevated {c : Act} {p : Part} (x : Step c p) : Prop := x.is (serviceFor caseC) ∧ x.is nonAllowedArea ∧ x.is dataOffChange
abbrev Step.notElevated {c : Act} {p : Part} (x : Step c p) : Prop := x.isNot (serviceFor caseC) ∨ x.isNot nonAllowedArea ∨ x.isNot dataOffChange
abbrev Step.exceptional {c : Act} {p : Part} (x : Step c p) : Prop := x.is nbN1 ∧ x.is exceptionData
abbrev Step.notExceptional {c : Act} {p : Part} (x : Step c p) : Prop := x.isNot nbN1 ∨ x.isNot exceptionData
/-- The situations whose deed is one of these, whatever its access: the only ones that a rule about these deeds can judge. -/
def onlyAbout {c : Act} {p : Part} (l : List Act) (s : List (Nat × Step c p)) : List (Nat × Step c p) := s.filter fun (_, x) => l.contains x.deed || l.contains { x.deed with access := none }
/-- The deed is not this one, whatever its access. -/
abbrev Step.otherThan {c : Act} {p : Part} (x : Step c p) (d : Act) : Prop := { x.deed with access := none } ≠ d
/-- So for the access of the message, which is one only. -/
abbrev Step.onItsAccess {c : Act} {p : Part} (x : Step c p) (so : Access → Prop) : Prop := (x.is (over .gpp) ∧ so .gpp) ∨ (¬ x.is (over .gpp) ∧ x.is (over .non) ∧ so .non)
/-- About one PDU session: it has user plane resources, or exists, on the access of the message; on the other access. -/
abbrev Step.here {c : Act} {p : Part} (x : Step c p) : Prop := x.onItsAccess fun a => x.is (sessionOn a)
abbrev Step.elsewhere {c : Act} {p : Part} (x : Step c p) : Prop := x.onItsAccess fun a => x.is (sessionOn a.other)
abbrev Step.notHere {c : Act} {p : Part} (x : Step c p) : Prop := x.onItsAccess fun a => x.isNot (sessionOn a)
abbrev Step.notElsewhere {c : Act} {p : Part} (x : Step c p) : Prop := x.onItsAccess fun a => x.isNot (sessionOn a.other)

/-- The 5GMM causes that 5.5.2.3.2 treats, and whether it treats this one here, or considers it as an abnormal case. -/
def treatedCauses : List Nat := [3, 6, 7, 11, 12, 13, 15, 22, 27, 36, 62, 72, 74, 75, 76, 77, 78, 79, 93]
def treated (f : Facts) (cause : Nat) : Bool :=
  let is (a : Act) : Bool := f.lookup a == some true
  let inSnpn := is snpnCell && is snpnMode
  match cause with
  | 11 => !inSnpn
  | 15 => !(is (over .non) && !is (requestFor .gpp))
  | 22 => is backOffUsable
  | 36 => is (over .gpp) && is iabNode
  | 72 => !(is (over .gpp) && !is (requestFor .non))
  | 74 => is snpnCell
  | 75 => is snpnCell && is globallyUniqueSnpn
  | 76 => is (over .gpp) && !inSnpn
  | 77 => is wirelineAccess && !is actsForFnBrg
  | 78 => is satelliteAccess || is satelliteFeatures
  | 79 => is supportsUas
  | 93 => is registeredForOnboarding || !inSnpn
  | n => treatedCauses.contains n
/-- The DEREGISTRATION REQUEST has no 5GMM cause, one that 5.5.2.3.2 does not treat, or one that it considers here as an abnormal case. -/
abbrev Step.abnormal {c : Act} {p : Part} (x : Step c p) : Prop := ∀ n ∈ treatedCauses, x.is (causeIs n) → treated x.facts n = false

/-- A DEREGISTRATION REQUEST that a UE sends. `way`: the access over which it goes. `accesses`: its access type. `identity`: the contents of its 5GS mobile identity. `ies`: its optional IEs, those in the NAS message container if there is one. `container`: there is one.
`guti`, `suci`: the valid 5G-GUTI and the stored SUCI of the UE, when they are known.
From: 24.501 8.2.12, 24.501 5.5.2.2.1 -/
structure SentByUe where
  facts : Facts
  reason : String := ""
  switchOff : Bool := false
  way : Access := .gpp
  accesses : List Access := [.gpp]
  identity : Octets := []
  ies : List (Nat × Octets) := []
  container : Bool := false
  guti : Option Octets := none
  suci : Option Octets := none

/-- A DEREGISTRATION REQUEST that the network sends. `way`: the access over which it goes. `accesses`: its access type. `cause`: its 5GMM cause. `extended`: the S-NSSAIs of its Extended rejected NSSAI.
From: 24.501 8.2.14, 24.501 5.5.2.3.1 -/
structure SentByNetwork where
  facts : Facts
  reason : String := ""
  way : Access := .gpp
  reregister : Bool := false
  accesses : List Access := [.gpp]
  cause : Option Nat := none
  ies : List (Nat × Octets) := []
  extended : List RejectedSlice := []

abbrev SentByUe.is (x : SentByUe) (a : Act) : Prop := x.facts.lookup a = some true
abbrev SentByUe.isNot (x : SentByUe) (a : Act) : Prop := x.facts.lookup a = some false
abbrev SentByUe.notDueTo (x : SentByUe) (l : List String) : Prop := x.reason ≠ "" ∧ x.reason ∉ l
abbrev SentByNetwork.is (x : SentByNetwork) (a : Act) : Prop := x.facts.lookup a = some true
abbrev SentByNetwork.isNot (x : SentByNetwork) (a : Act) : Prop := x.facts.lookup a = some false
/-- It has this optional IE. -/
abbrev SentByUe.has (x : SentByUe) (iei : Nat) : Prop := iei ∈ x.ies.map (·.1)
abbrev SentByNetwork.has (x : SentByNetwork) (iei : Nat) : Prop := iei ∈ x.ies.map (·.1)

/-- Type of identity, bits 1 to 3 of its first octet.
From: 24.501 9.11.3.4
Also: Type of identity -/
inductive IdentityKind where
  | none
  | suci
  | guti
  | imei
  | sTmsi
  | imeisv
  | mac
  | eui64
deriving DecidableEq
def SentByUe.identityKind (x : SentByUe) : IdentityKind := match octetAt x.identity 0 % 8 with
  | 1 => .suci | 2 => .guti | 3 => .imei | 4 => .sTmsi | 5 => .imeisv | 6 => .mac | 7 => .eui64 | _ => .none

/-- A UE that was to be switched off is now off. `sent`: it sent the DEREGISTRATION REQUEST before. `tried`: for how many microseconds it was to be switched off.
From: 24.501 5.5.2.2.1 -/
structure SwitchedOff where
  sent : Bool
  tried : Nat
deriving DecidableEq

/-- Something that the UE considered as invalid because of a DEREGISTRATION REQUEST is considered as valid again. `since`: what happened in between.
From: 24.501 5.5.2.3.2 -/
structure Revalidation where
  item : String
  since : List Act
deriving DecidableEq

/-- The UE attempts to use an S-NSSAI that a DEREGISTRATION REQUEST or a CONFIGURATION UPDATE COMMAND rejected. `why`: the cause value of the rejection. `sameAccess`: over the access through which the request came. `since`: what happened in between. The PLMN or SNPN is the same.
From: 24.501 5.5.2.3.2, 24.501 5.4.4.3 -/
structure RejectedSliceUse where
  why : Nat
  sameAccess : Bool
  since : List Act
deriving DecidableEq

/-! ## From a course of events to situations -/

/-- Something said of one node: number of the event, time, what is said.
From: none, it is an event of `Events.lean` once it is read -/
abbrev Said := Nat × Nat × Saying × Act

/-- What is said of each node, in order. -/
def byNode (es : List Event) : Std.TreeMap String (List Said) :=
  let add (t : Std.TreeMap String (List Said)) (n : String) (s : Said) := t.insert n (s :: t.getD n [])
  es.foldr (init := ∅) fun e t => match e with
    | .inside n time node verb o => match Act.read verb o with | some (s, a) => add t node (n, time, s, a) | none => t
    | .packet p =>
      let x? : Option Access := if p.proto == "nas-5gs" then some .gpp else if p.proto == "nas-5gs-n3gpp" then some .non else none
      match x? with
      | some x => let m := p.plain.getD p.data; add (add t p.src (p.number, p.time, .deed, sends x m)) p.dst (p.number, p.time, .cause, receives x m)
      | none => t

/-- What is said of each node of this side: `isUe` or `isNetwork`. -/
def nodesOf (side : Act) (es : List Event) : List (List Said) := (byNode es).toList.filterMap fun (_, l) => if l.any fun (_, _, s, a) => s == .fact && a == side then some l else none

/-- A cause with all that the node does before the next one. `before`, `after`: what is known before and after the cause. `ahead`: the kinds of messages that it sends before the next `settles`, and as they are the CONFIGURATION UPDATE COMMANDs; `closed`: this `settles` comes, and before it no message of the other side and no indication that could change what is due.
From: none, it says how a course of events is cut into pieces
Differs: FiveG.NrPdcp.Moment, a moment of a PDCP entity -/
structure Moment where
  number : Nat
  cause : Act
  before : Knowledge
  after : Knowledge
  deeds : List (Nat × Bool × Act) := []
  ahead : List Act := []
  closed : Bool := false

/-- To each thing said, the kinds of messages sent after it and before the next `settles`, and whether this comes. -/
def withAhead (l : List Said) : List (Said × List Act × Bool) :=
  (l.foldr (init := (([] : List (Said × List Act × Bool)), ([] : List Act), false)) fun e (done, sent, closed) =>
    let (_, _, s, a) := e; let done := (e, sent, closed) :: done
    match s with
    | .settled => (done, [], true)
    | .cause => (done, sent, closed && a.verb != "receives" && a.verb != "is told")
    | .deed => if a.verb == "sends" then (done, (kindsSent {} a.access a.about ++ if Message.type a.about == some 0x54 then [a] else []).foldl (fun l b => if b ∈ l then l else b :: l) sent, closed) else (done, sent, closed)
    | _ => (done, sent, closed)).1

/-- The cause of what a node does before any cause is recorded, as at the start of a capture. -/
def unrecorded : Act := { verb := "unrecorded" }

def momentsFrom (k : Knowledge) (now : Option Moment) : List (Said × List Act × Bool) → List Moment
  | [] => now.toList
  | ((n, _, s, a), sent, closed) :: r =>
    let next := k.hear s a
    match s with
    | .cause => let rest := momentsFrom next (some ⟨n, a, k, next, [], sent, closed⟩) r; match now with | some m => m :: rest | none => rest
    | .deed | .omission =>
      let m := now.getD ⟨n, unrecorded, k, k, [], if s == .deed && a.verb == "sends" then kindsSent {} a.access a.about ++ sent else sent, closed⟩
      momentsFrom next (some { m with deeds := (n, s == .deed, a) :: m.deeds }) r
    | _ => momentsFrom next now r

def momentsOf (l : List Said) : List Moment := momentsFrom {} none (withAhead l)

/-- The CONFIGURATION UPDATE COMMANDs that come, now or before the next `settles`. -/
def Moment.commands (m : Moment) : List (Access × Message) := (m.ahead.filter (·.verb == "sends")).map fun (a : Act) => (a.access.getD .gpp, a.about)
/-- What they give and say, when the AMF is to update something: omitted only if this `settles` comes. The answers to a paging or a NOTIFICATION, and to an expiry of T3555, as a whole. -/
def Moment.toCome (m : Moment) : List (Nat × Act × Bool) :=
  let tell (a : Act) (b : Bool) : List (Nat × Act × Bool) := if b || m.closed then [(m.number, a, b)] else []
  if m.cause.verb == (isToUpdate "").verb then
    let given := m.commands.map fun (_, o) => (o.ies.map (·.1), o.commandSays); let one (l : List Nat) := tell (comesToGive l) (given.any fun (g : List Nat × List (String × Bool)) => l.any g.1.contains)
    commandIeis.flatMap (fun (i : Nat) => one [i]) ++ one [0x75, 0x71] ++ (Message.commandSays (configurationCommand)).flatMap (fun (s, _) => tell (comesToSay s) (given.any fun (g : List Nat × List (String × Bool)) => g.2.lookup s == some true))
      ++ match [(uavIdGiven, 0x10), (payloadGiven, 0x70), (payloadTypeGiven, 0x40)].lookup m.cause.name with
        | some t => tell (comesToSay m.cause.name) (m.commands.any fun (_, o) => o.serviceLevel t == some m.cause.about)
        | none => []
  else if m.cause.name == (isPagedFor .gpp).name || m.cause == isPagedByTmgi || m.cause == accessBarred || (m.cause.verb == "receives" && Message.type m.cause.about == some 0x65) then
    tell answersReach (m.ahead.any fun a => a == sendsKind anyServiceRequest || a == updating (sendsKind registrationRequestName))
  else if m.cause == expires t3555 then tell abortsOrRepeats (m.ahead.contains (sendsKind configurationCommandName) || m.deeds.any fun (_, b, a) => b && a == aborts configurationUpdate)
  else []
/-- The same about one S-NSSAI, with which the cause is concerned. -/
def Moment.toList (m : Moment) (s : Octets) : List (Nat × Act × Bool) :=
  let l := m.commands; let has (o : Message) (i : Nat) : Bool := (o.ie i).isSome; let allowed (o : Message) : Bool := (o.slicesIn 0x15).contains s; let partly (o : Message) : Bool := (o.slicesIn 0x74).contains s
  let rejected (o : Message) (iei why : Nat) (timed : Bool) : Bool := has o iei && o.rejected.any fun r => r.slice == s && r.why == why && (!timed || r.backOff.isSome)
  let tell (w : String) (x : Option Access) (p : Access → Message → Bool) : List (Nat × Act × Bool) := let b := l.any fun (y, o) => p y o; if b || m.closed then [(m.number, { comesToList w with access := x }, b)] else []
  tell allowedNssai none (fun _ => allowed) ++ tell inEither none (fun _ o => allowed o || partly o) ++ Access.all.flatMap (fun x => tell inEither (some x) fun y o => (y == x && allowed o) || (y == .gpp && partly o))
    ++ tell configuredNssai none (fun _ o => (o.slicesIn 0x31).contains s) ++ tell asAlternative none (fun _ o => o.alternatives.contains s) ++ tell forNssaa none (fun _ o => rejected o 0x11 2 false || rejected o 0x68 2 false) ++ tell inRejected3 none (fun _ o => rejected o 0x68 3 false)
    ++ tell withTimer none (fun _ o => rejected o 0x68 3 true) ++ tell forArea none (fun _ o => rejected o 0x11 1 false) ++ tell outOfAllowed none (fun _ o => has o 0x15 && !allowed o) ++ tell outOfEither none (fun _ o => (has o 0x15 || has o 0x74) && !allowed o && !partly o)
    ++ tell outOfAlternative none (fun _ o => has o 0x4c && !(o.slicesIn 0x4c).contains s && !o.alternatives.contains s)

/-- The deeds of a moment that are about the node as a whole, done or omitted. -/
def Moment.whole (m : Moment) : List (Nat × Act × Bool) :=
  let own := m.deeds.flatMap fun (n, b, a) =>
    if a.verb == "sends" then
      (kindsSent m.after a.access a.about).map (n, ·, b) ++ (match m.cause.verb == "receives", Message.type m.cause.about, Message.type a.about with
        | true, some t, some u => if b && u ∈ answersTo t then [(n, ignores theMessage, false)] else []
        | _, _, _ => [])
        ++ (if b then (contentOf m.after a.about).map fun (d, v) => (n, d, v) else [])
        ++ (if b && m.after.own.any fun o => Message.type o == Message.type a.about && o != a.about then (kindsSent {} a.access a.about).take 1 |>.map fun d => (n, sendsAgain d.name, false) else [])
    else if a.about != [] then [] else
      (n, a, b) :: (if b && a.verb == (enters "").verb then if isSubstate a.value then [(n, { a with value := deregistered }, true)] else if a.value ∈ serviceStates then [(n, { a with value := registeredState }, true)] else [] else [])
  let chosen := own.foldl (fun l (_, a, b) => if b && !(rivals a.verb).isEmpty && !l.contains a then a :: l else l) []
  let others := own.flatMap fun (n, a, b) => if !b then [] else
    ((rivals a.verb).filter fun v => !(a.value == deregistered && isSubstate v) && !(a.value == registeredState && v ∈ serviceStates) && !chosen.contains { a with value := v }).map fun v => (n, { a with value := v }, false)
  let later (a : Act) : Act := { a with verb := (comesToSend "").verb }
  own ++ others ++ m.toCome ++ (m.ahead.filter (·.verb != "sends")).map (fun a => (m.number, later a, true)) ++ if m.closed then (expected.filter (· ∉ m.ahead)).map (fun a => (m.number, later a, false)) else []

/-- Whether sending this message, for this case of 5.6.1.1, is the cause `c`. -/
def isServiceSending (c : Act) (case : String) (m : Message) : Bool :=
  if m.isServiceAnswer then c == answersService else
  m.isServiceRequest && (c.verb == (sendsEither []).verb || c.verb == (if m.type == some 0x4c then sendsService [] else sendsControlPlane []).verb) && (c.about == [] || c.about.contains (serviceCases.idxOf case).toUInt8)
/-- What is known when `c` happens, if it happens in this moment: as its cause, or as a deed. -/
def Moment.known (m : Moment) (c : Act) : List Facts :=
  (match factsOfCause c m.before m.cause with | some f => [f ++ m.before.all] | none => []) ++
  -- if it did `c` several times, the last one counts
  (m.deeds.findSome? fun (_, b, a) =>
    if !b then none else if a.verb == "sends" then
      if (c == ueCompletes && Message.type a.about == some 0x45 && Message.switchOff a.about) || c ∈ kindsSent m.after a.access a.about || isServiceSending c m.after.case a.about then
        some ((if Message.type a.about = some 0x45 || Message.type a.about = some 0x47 then factsOfRequest a.about else if Message.isServiceAnswer a.about then factsOfAnswer a.access a.about
          else if Message.type a.about == some 0x54 then factsOfCommand a.about else if Message.type a.about == some 0x65 then Access.all.map fun x => (notifiedFor x, octetAt a.about 3 % 4 == (if x == .gpp then 1 else 2))
          else if Message.isServiceRequest a.about then factsOfService m.after.facts a.about ++ (match m.after.facts.lookup (connected (a.access.getD .gpp)) with | some b => [(fromIdle, !b)] | none => []) else []) ++ Access.all.map (fun x => (over x, a.access == some x)) ++ m.after.all) else none
    else if a == c || (c == barrierGone && (a == stops t3346 || a == stops t3447)) || (c == movesToDeregistered && a.verb == (enters "").verb && (a.value == deregistered || isSubstate a.value)) then some m.after.all else none).toList

/-- The PDU sessions, S-NSSAIs or TAIs that a moment is about, each with what is known of it. -/
def Moment.things (m : Moment) (p : Part) : List (Octets × Facts) := match p with
  | .whole => []
  | .session =>
    let sent (kind : Message → Bool) : Option Message := m.deeds.findSome? fun (_, b, a) => if b && a.verb == "sends" && kind a.about then some a.about else none
    let received (kind : Message → Bool) : Option Message := if m.cause.verb == "receives" && kind m.cause.about then some m.cause.about else none
    let request := ((received Message.isServiceRequest).orElse fun _ => sent Message.isServiceRequest).orElse fun _ => m.before.service.orElse fun _ => m.after.service
    let told := (sent (·.type == some 0x66)).isSome
    let answer := (received Message.isServiceAnswer).orElse fun _ => sent Message.isServiceAnswer
    let f := if m.cause.name == (registrationSucceeds .gpp).name then m.before.former else m.before.facts
    ((f.filterMap fun (a, b) => if (b || told) && a.verb == "is" && a.name == (sessionOn .gpp).name then some a.about else none).eraseDups).map fun i =>
      (i, (match received (·.type == some 0x66) with | some o => [(requestInactive, (o.ie 0x50).isSome && !o.marks 0x50 i)] | none => []) ++ (match request with | some o => requestAbout i o | none => []) ++ (match answer with | some o => answerAbout i o | none => []) ++ f.filterMap fun (a, b) => if a.about == i then some ({ a with about := [] }, b) else none)
  | .slice =>
    if m.cause.verb == "receives" then ((Message.rejected m.cause.about).map fun s =>
      (s.slice, [(rejectedWhy s.why, true), (backOffGiven, s.backOff.isSome), (backOffZero, s.backOff.any timerIsZero), (backOffDeactivated, s.backOff.any timerIsDeactivated)]
        ++ m.before.facts.filterMap fun (a, b) => if a.about == s.slice then some ({ a with about := [] }, b) else none))
      ++ if !isUpdate (Message.type m.cause.about) then [] else m.before.facts.filterMap fun (a, b) => if b && a == (runs sliceTimer).of a.about then some (a.about, [(runs sliceTimer, true), (noLongerOnDemand, Message.dropsOnDemand m.cause.about a.about)]) else none
    else if m.cause.about == [] then [] else if m.cause.verb == (isToUpdate "").verb then
      [(m.cause.about, Access.all.map (fun x => (over x, m.cause.access == some x)) ++ m.before.facts.filterMap fun (a, b) => if a.about == m.cause.about then some ({ a with about := [] }, b) else none)]
    else [(m.cause.about, [])]
  | .trackingArea =>
    if m.cause.verb != "receives" then [] else
    let a := Message.tais m.cause.about 0x1d; let b := Message.tais m.cause.about 0x1e
    (a ++ b).eraseDups.map fun t =>
      let own := m.before.is (servingPlmn (t.take 3)) || m.before.is (equivalentPlmn (t.take 3)); let known := m.before.facts.any fun (a, b) => b && a.name == (servingPlmn []).name
      (t, [(listedForRoaming, a.contains t), (listedForRegional, b.contains t)] ++ if known then [(ofOwnPlmns, own)] else [])

/-- Why the node de-registers, as known when the cause comes; a cause that says it counts. -/
def Moment.why (m : Moment) : String := if m.cause.verb == toDeregister.verb then m.after.reason else m.before.reason

/-- The deeds after `c`, one situation for each, with the number of the event. -/
def Moment.steps (c : Act) (p : Part) (m : Moment) : List (Nat × Step c p) :=
  -- a cause about one S-NSSAI, such as the expiry of its T3526
  let known := if p == .slice && m.cause.verb != "receives" then (if { m.cause with about := [], access := none } == c then [m.before.all] else if c == toUpdate && m.cause.verb == (isToUpdate "").verb then [(updateItems ++ sliceItems).map (fun i => (forItem i, i == m.cause.name)) ++ m.before.all] else []) else m.known c
  if known.isEmpty then [] else match p with
  | .whole => let deeds := m.whole; known.flatMap fun f => deeds.map fun (n, d, b) => (n, ⟨f, m.why, d, b⟩)
  | _ => (m.things p).flatMap fun (i, own) => known.flatMap fun f =>
      (if p == .slice && m.cause.verb == (isToUpdate "").verb then (m.toList i).map fun (n, d, b) => (n, ⟨own ++ f, m.why, d, b⟩) else if p == .slice && m.cause == (expires localSliceTimer).of i && !m.commands.isEmpty then [(m.number, ⟨own ++ f, m.why, comesToSend configurationCommandName, true⟩)] else []) ++
      m.deeds.flatMap fun (n, b, d) =>
        if d.verb == "sends" then if b && p == .session then (contentAbout i d.about).map fun (d, v) => (n, ⟨own ++ f, m.why, d, v⟩) else []
        else if d.about == i then [(n, ⟨own ++ f, m.why, { d with about := [] }, b⟩)] else []

/-- The watches of the rules about causes and deeds. -/
def ueSteps (c : Act) (p : Part := .whole) (es : List Event) : List (Nat × Step c p) := (nodesOf isUe es).flatMap fun l => (momentsOf l).flatMap (·.steps c p)
def networkSteps (c : Act) (p : Part := .whole) (es : List Event) : List (Nat × Step c p) := (nodesOf isNetwork es).flatMap fun l => (momentsOf l).flatMap (·.steps c p)

/-- The messages of this type that a node sends, with what is known then. -/
def Moment.sent (m : Moment) (type : Nat) : List (Nat × Access × Message × Knowledge) :=
  m.deeds.filterMap fun (n, b, a) => if b && a.verb == "sends" && Message.type a.about == some type then some (n, a.access.getD .gpp, a.about, m.after) else none

def requestsOfUe (es : List Event) : List (Nat × SentByUe) := (nodesOf isUe es).flatMap fun l => (momentsOf l).flatMap fun m => (m.sent 0x45).map fun (n, x, o, k) =>
  let e := Message.entire o
  let guti := k.facts.findSome? fun (a, b) => if b && a.name == (gutiIs []).name then some a.about else none
  (n, ⟨k.all, k.reason, Message.switchOff e, x, Message.accesses e, Message.identity e, Message.ies e, (Message.ie o 0x71).isSome, guti, k.suci⟩)
def requestsOfNetwork (es : List Event) : List (Nat × SentByNetwork) := (nodesOf isNetwork es).flatMap fun l => (momentsOf l).flatMap fun m => (m.sent 0x47).map fun (n, x, o, k) =>
  (n, ⟨k.all, k.reason, x, Message.reregister o, Message.accesses o, Message.cause o, Message.ies o, Message.extendedRejected o⟩)

def switchedOffFrom (start : Option (Nat × Bool)) : List Said → List (Nat × SwitchedOff)
  | [] => []
  | (n, t, s, a) :: r =>
    if s == .cause && a == isToDeregister switchOff then switchedOffFrom (some (t, false)) r
    else if s == .cause && a == isOff then (match start with | some (u, b) => [(n, ⟨b, t - u⟩)] | none => []) ++ switchedOffFrom none r
    else if s == .deed && a.verb == "sends" && Message.type a.about == some 0x45 then switchedOffFrom (start.map fun (u, _) => (u, true)) r
    else switchedOffFrom start r
def switchedOffUes (es : List Event) : List (Nat × SwitchedOff) := (nodesOf isUe es).flatMap (switchedOffFrom none)

/-- What can end an invalidity or a rejection. -/
def endings : List Act := [isOff, uiccRemoved, subscriberDataUpdated, leavesRegistrationArea, expires t3245]
/-- When each ending came last. -/
def endedAfter (last : List (Act × Nat)) (n : Nat) : List Act := last.filterMap fun (a, k) => if k > n then some a else none

/-- `held`: what is considered as invalid, and since when. -/
def revalidationsFrom (last : List (Act × Nat)) (held : List (String × Nat)) : List Said → List (Nat × Revalidation)
  | [] => []
  | (n, _, s, a) :: r =>
    if s == .cause && a ∈ endings then revalidationsFrom ((a, n) :: last.filter (·.1 != a)) held r
    else if s == .deed && a.verb == (invalidates "").verb then revalidationsFrom last ((a.name, n) :: held.filter (·.1 != a.name)) r
    else if s == .deed && a.verb == (revalidates "").verb then
      (match held.lookup a.name with | some k => [(n, ⟨a.name, endedAfter last k⟩)] | none => []) ++ revalidationsFrom last (held.filter (·.1 != a.name)) r
    else revalidationsFrom last held r
def revalidations (es : List Event) : List (Nat × Revalidation) := (nodesOf isUe es).flatMap (revalidationsFrom [] [])

/-- An S-NSSAI rejected by a DEREGISTRATION REQUEST or a CONFIGURATION UPDATE COMMAND. `at_`: the number of the event; `gone`: it was taken out of the rejected NSSAI, or its T3526 expired.
From: none, it is the memory of the reader of a course of events -/
structure RejectionKept where
  slice : Octets
  why : Nat
  access : Option Access
  at_ : Nat
  gone : Bool := false
def rejectedUsesFrom (last : List (Act × Nat)) (kept : List RejectionKept) (off : Bool) : List Said → List (Nat × RejectedSliceUse)
  | [] => []
  | (n, _, s, a) :: r =>
    if s == .cause && a ∈ endings then rejectedUsesFrom ((a, n) :: last.filter (·.1 != a)) kept false r
    else if s == .cause && a == changesPlmn then rejectedUsesFrom last [] off r
    else if s == .cause && a.verb == "receives" && (Message.type a.about == some 0x47 || Message.type a.about == some 0x54) && !off then
      let new := (Message.rejected a.about).filterMap fun x => if x.why == 3 && x.backOff.any timerIsZero then none else some (⟨x.slice, x.why, a.access, n, false⟩ : RejectionKept)
      rejectedUsesFrom last (new ++ kept.filter fun k => !new.any fun x => x.slice == k.slice && x.why == k.why) off r
    else if (s == .deed && a.verb == (removesRejected "").verb) || (s == .cause && a.verb == "expires" && a.name == t3526) then rejectedUsesFrom last (kept.map fun k => if k.slice == a.about then { k with gone := true } else k) off r
    else if s == .deed && a.verb == (attemptsToUse .gpp).verb then
      (kept.filterMap fun k => if k.slice == a.about then some (n, ⟨k.why, a.access == k.access, (if k.gone then [removesRejected ""] else []) ++ endedAfter last k.at_⟩) else none) ++ rejectedUsesFrom last kept off r
    else if s == .deed && a.verb == "sends" && Message.type a.about == some 0x45 then rejectedUsesFrom last kept (Message.switchOff a.about) r
    else rejectedUsesFrom last kept off r
def rejectedUses (es : List Event) : List (Nat × RejectedSliceUse) := (nodesOf isUe es).flatMap (rejectedUsesFrom [] [] false)

/-- A message of the de-registration, of the service request, of the generic UE configuration update or of the notification procedure as it is written. `byUe`: a UE sends it, or else the network.
From: 24.501 8.2.12.1, 24.501 8.2.13.1, 24.501 8.2.14.1, 24.501 8.2.15.1, 24.501 8.2.16.1, 24.501 8.2.17.1, 24.501 8.2.18.1, 24.501 8.2.19.1, 24.501 8.2.20.1, 24.501 8.2.23.1, 24.501 8.2.24.1 -/
structure WrittenMessage where
  byUe : Bool
  octets : Octets
deriving DecidableEq
def writtenMessages (es : List Event) : List (Nat × WrittenMessage) :=
  let of (side : Act) (b : Bool) := (nodesOf side es).flatMap fun l => l.filterMap fun (n, _, s, a) =>
    if s == .deed && a.verb == "sends" && [0x45, 0x46, 0x47, 0x48, 0x4c, 0x4d, 0x4e, 0x54, 0x55, 0x65, 0x66].contains ((Message.type a.about).getD 0) then some (n, (⟨b, a.about⟩ : WrittenMessage)) else none
  of isUe true ++ of isNetwork false

/-! ### Situations of the generic UE configuration update that span several causes -/

/-- The N1 NAS signalling connection of a UE that answered a paging is released, or suspended. `resumed`: the answer was a resumption, not a service request. `assigned`: a new 5G-GUTI was given by the generic UE configuration update procedure since.
From: 24.501 5.4.4.1 -/
structure PagedConnection where
  resumed : Bool
  assigned : Bool
deriving DecidableEq
/-- `accepted`: a service request answers the paging, and waits for its SERVICE ACCEPT. `now`: the paged connection. -/
def pagedFrom (k : Knowledge) (accepted : Bool) (now : Option PagedConnection) : List Said → List (Nat × PagedConnection)
  | [] => []
  | (n, _, s, a) :: r =>
    let next := k.hear s a
    if s == .cause && a.verb == "receives" && Message.isServiceRequest a.about then pagedFrom next (k.is pagingUnderWay) now r
    else if s == .cause && a == resumeRequested then pagedFrom next false (if k.is pagingUnderWay then some ⟨true, false⟩ else now) r
    else if s == .deed && a.verb == "sends" && Message.type a.about == some 0x4e then pagedFrom next false (if accepted then some ⟨false, false⟩ else now) r
    else if s == .deed && a.verb == "sends" && (Message.newGuti a.about).isSome then pagedFrom next accepted (now.map fun p => { p with assigned := true }) r
    else if (s == .cause && (a == n1Released || a == rrcSuspended)) || (s == .deed && a == performs connectionRelease) then (match now with | some p => [(n, p)] | none => []) ++ pagedFrom next false none r
    else if s == .cause && a == lowerLayerFailure then pagedFrom next false none r
    else pagedFrom next accepted now r
def pagedConnections (es : List Event) : List (Nat × PagedConnection) := (nodesOf isNetwork es).flatMap (pagedFrom {} false none)

/-- A UE sends a REGISTRATION REQUEST for mobility or periodic updating after a CONFIGURATION UPDATE COMMAND with "registration requested". `facts`: what this command says, and what is known. `completed`: the CONFIGURATION UPDATE COMPLETE was sent before, or not asked for. `released`: the N1 NAS signalling connection was released in between.
From: 24.501 5.4.4.3 -/
structure AskedRegistration where
  facts : Facts
  completed : Bool
  released : Bool
abbrev AskedRegistration.is (x : AskedRegistration) (a : Act) : Prop := x.facts.lookup a = some true
abbrev AskedRegistration.isNot (x : AskedRegistration) (a : Act) : Prop := x.facts.lookup a = some false
def askedFrom (k : Knowledge) : List Said → List (Nat × AskedRegistration)
  | [] => []
  | (n, _, s, a) :: r => (match s == .deed && a.verb == "sends" && Message.type a.about == some 0x41 && (octetAt a.about 3 % 8 == 2 || octetAt a.about 3 % 8 == 3), k.asked with
      | true, some m => [(n, ⟨factsOfCommand m ++ k.all, !k.owed, k.askedReleased⟩)]
      | _, _ => []) ++ askedFrom (k.hear s a) r
def askedRegistrations (es : List Event) : List (Nat × AskedRegistration) := (nodesOf isUe es).flatMap (askedFrom {})

/-- A CONFIGURATION UPDATE COMMAND gives, in its allowed NSSAI, an S-NSSAI subject to NSAC. `eac`: EAC mode is activated for it. `before`, `after`: the AMF performed NSAC for it before this message, since the beginning; after it, until the next `settles`.
From: 24.501 5.4.4.2 -/
structure Admission where
  eac : Bool
  before : Bool
  after : Bool
deriving DecidableEq
/-- `done`: the S-NSSAIs for which NSAC was performed. `open_`: those given, that wait for `settles`. -/
def admissionsFrom (f : Facts) (done : List Octets) (open_ : List (Nat × Octets × Admission)) : List Said → List (Nat × Admission)
  | [] => []
  | (n, _, s, a) :: r =>
    match s with
    | .fact | .noFact => admissionsFrom (if a.name == eacMode.name || a.name == subjectToNsac.name then f.put a (s == .fact) else f) done open_ r
    | .settled => (open_.reverse.map fun (x : Nat × Octets × Admission) => (x.1, x.2.2)) ++ admissionsFrom f done [] r
    | .deed =>
      if a.verb == performsNsac.verb then admissionsFrom f (a.about :: done) (open_.map fun (n, i, x) => (n, i, if i == a.about then { x with after := true } else x)) r
      else if a.verb == "sends" && Message.type a.about == some 0x54 then
        admissionsFrom f done (((Message.slicesIn a.about 0x15).filterMap fun i => if f.lookup (subjectToNsac.of i) == some true then (f.lookup (eacMode.of i)).map fun b => (n, i, (⟨b, done.contains i, false⟩ : Admission)) else none).reverse ++ open_) r
      else admissionsFrom f done open_ r
    | _ => admissionsFrom f done open_ r
def admissions (es : List Event) : List (Nat × Admission) := (nodesOf isNetwork es).flatMap (admissionsFrom [] [] [])

end FiveG.Nas
