import FiveG.Nas.Reading

/-! How a course of events is read for the primary authentication, the security mode control, the identification, the 5GMM status, the network slice-specific authentication and authorization, and the faulty messages (24.501 5.4.1, 5.4.2, 5.4.3, 5.4.6, 5.4.7, 7). `Reading.lean` keeps what is known of a node; this file adds what these procedures need. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Names of messages -/

def securityCommandName := "SECURITY MODE COMMAND"
def securityCompleteName := "SECURITY MODE COMPLETE"
def securityRejectName := "SECURITY MODE REJECT"
def identityRequestName := "IDENTITY REQUEST"
def identityResponseName := "IDENTITY RESPONSE"
def nssaaCommandName := "NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND"
def nssaaCompleteName := "NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE"
def nssaaResultName := "NETWORK SLICE-SPECIFIC AUTHENTICATION RESULT"
def mmStatusName := "5GMM STATUS"
def authenticationRequestName := "AUTHENTICATION REQUEST"
def authenticationResponseName := "AUTHENTICATION RESPONSE"
/-- The name of the message.
Differs: FiveG.Nas.byAuthentication, one of the ways in which a service request fails -/
def authenticationRejectName := "AUTHENTICATION REJECT"
def authenticationFailureName := "AUTHENTICATION FAILURE"
def authenticationResultName := "AUTHENTICATION RESULT"
/-- A SECURITY MODE COMMAND with this IE. -/
def epsCommandName := "SECURITY MODE COMMAND with the Selected EPS NAS security algorithms IE"
def commonNames : List (Nat × String) :=
  [(0x5b, identityRequestName), (0x5c, identityResponseName), (0x5d, securityCommandName), (0x5e, securityCompleteName), (0x5f, securityRejectName), (0x64, mmStatusName), (0x50, nssaaCommandName), (0x51, nssaaCompleteName), (0x52, nssaaResultName),
    (0x56, authenticationRequestName), (0x57, authenticationResponseName), (0x58, authenticationRejectName), (0x59, authenticationFailureName), (0x5a, authenticationResultName)]
def Message.commonName (m : Message) : Option String := m.type.bind (commonNames.lookup ·)

/-! ## What a message says -/

/-- The optional IEs of `optionalIes`, where the IEIs of `fixed` have contents of this length and no length octet (format TV, type 3). -/
def iesWith (fixed : List (Nat × Nat)) : Nat → Octets → List (Nat × Octets)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, i :: r =>
    let take (header length : Nat) : List (Nat × Octets) :=
      if r.length < header + length then [(256, i :: r)] else (i.toNat, (r.drop header).take length) :: iesWith fixed fuel (r.drop (header + length))
    if i ≥ 0x80 then ((i.toNat / 16) * 16, [i % 16]) :: iesWith fixed fuel r
    else match fixed.lookup i.toNat with
      | some n => take 0 n
      | none => if i ≥ 0x70 then if r.length < 2 then [(256, i :: r)] else take 2 (octetAt r 0 * 256 + octetAt r 1) else if r.length < 1 then [(256, i :: r)] else take 1 (octetAt r 0)
/-- The optional IEs of SECURITY MODE COMMAND and COMPLETE, UL and DL NAS TRANSPORT, and the five messages of the primary authentication. The others of these procedures have none. -/
def Message.commonIes (m : Message) : List (Nat × Octets) :=
  let of (fixed : List (Nat × Nat)) (r : Octets) := iesWith fixed r.length r
  match m.type with
  | some 0x5d => of [(0x57, 1)] (m.drop (6 + octetAt m 5))
  | some 0x5e | some 0x57 | some 0x58 => of [] (m.drop 3)
  | some 0x56 => of [(0x21, 16)] (m.drop (5 + octetAt m 4))
  | some 0x59 => of [] (m.drop 4)
  | some 0x5a => of [] (m.drop (6 + octetAt m 4 * 256 + octetAt m 5))
  | some 0x67 | some 0x68 => of [(0x12, 1), (0x59, 1), (0x58, 1)] (m.drop (6 + octetAt m 4 * 256 + octetAt m 5))
  | _ => []

/-- The S-NSSAI and the EAP message of the three NSSAA messages. -/
def Message.nssaaSlice (m : Message) : Octets := (m.drop 4).take (octetAt m 3)
def Message.nssaaEap (m : Message) : Octets := let r := m.drop (4 + octetAt m 3); (r.drop 2).take (octetAt r 0 * 256 + octetAt r 1)
def eapKinds : List String := [eapRequest, eapResponse, eapSuccess, eapFailure]
def eapKind (o : Octets) : String := if octetAt o 0 = 0 then "" else eapKinds.getD (octetAt o 0 - 1) ""

/-! ### EAP messages -/

/-- EAP messages of the primary authentication, more exactly than `eapKinds`. The types and subtypes are those of RFC 3748 5 and RFC 4187 11. -/
def akaChallenge := "EAP-request/AKA'-challenge message"
def akaNotification := "EAP-request/AKA'-notification message"
def identityOfEap := "EAP-Request/Identity message"
def identityOfAka := "EAP-Request/AKA'-Identity message"
def challengeResponse := "EAP-response/AKA'-challenge message"
def authenticationRefusal := "EAP-response/AKA'-authentication-reject message"
def synchronizationFailure := "EAP-response/AKA'-synchronization-failure message"
def clientError := "EAP-response/AKA'-client-error message"
def akaNotificationResponse := "EAP-response/AKA'-notification message"
def identityResponseOfEap := "EAP-Response/Identity message"
def identityResponseOfAka := "EAP-Response/AKA'-Identity message"
/-- Code, type, subtype (0: none), name. -/
def eapNames : List ((Nat × Nat × Nat) × String) :=
  [((1, 50, 1), akaChallenge), ((1, 50, 12), akaNotification), ((1, 1, 0), identityOfEap), ((1, 50, 5), identityOfAka), ((2, 50, 1), challengeResponse), ((2, 50, 2), authenticationRefusal), ((2, 50, 4), synchronizationFailure), ((2, 50, 14), clientError),
    ((2, 50, 12), akaNotificationResponse), ((2, 1, 0), identityResponseOfEap), ((2, 50, 5), identityResponseOfAka)]
/-- The exact name, `""` for a message that has none. -/
def eapName (o : Octets) : String := let t := octetAt o 4; (eapNames.lookup (octetAt o 0, t, if t = 50 then octetAt o 5 else 0)).getD ""
/-- The attributes of an EAP-AKA' message: type, and value without type and length (RFC 4187 8.1). -/
def attributesFrom : Nat → Octets → List (Nat × Octets)
  | fuel + 1, t :: l :: r => let n := 4 * l.toNat - 2; (t.toNat, r.take n) :: attributesFrom fuel (r.drop n)
  | _, _ => []
def eapAttributes (o : Octets) : List (Nat × Octets) := if octetAt o 4 = 50 then attributesFrom o.length (o.drop 8) else []
/-- The EAP message of a NAS message. -/
def Message.eap (m : Message) : Option Octets := if m.type == some 0x5a then some ((m.drop 6).take (octetAt m 4 * 256 + octetAt m 5)) else match m.commonName with | some _ => m.commonIes.lookup 0x78 | none => m.ie 0x78
/-- The same message, more exactly: with this value. An AUTHENTICATION FAILURE with a cause, another message with an EAP message of this kind. -/
def telling (a : Act) (what : String) : Act := { a with value := what }
def causeValue (n : Nat) : String := "#" ++ toString n

/-! ### Security mode control -/

/-- What a SECURITY MODE COMMAND gives: a deed of the AMF that sends it, a fact when it comes. -/
def commandGives (what : String) : Act := { verb := "gives in the SECURITY MODE COMMAND", value := what }
def nullProtection := "ngKSI 000 with 5G-IA0 and 5G-EA0 as the selected NAS security algorithms"
def nullIntegrity := "5G-IA0 as the selected NAS integrity algorithm"
def nativeFlag := "the type of security context flag native security context"
def mappedFlag := "the type of security context flag mapped security context"
def mappedOrNull := "either the flag mapped security context, or ngKSI 000 with 5G-IA0 and 5G-EA0"
def imeisvRequest := "a request for the IMEISV"
def epsIe := "the Selected EPS NAS security algorithms IE"
def epsNull := "EIA0 and EEA0 as the selected EPS NAS security algorithms"
def additionalIe := "the Additional 5G security information IE"
def retransmissionBit := "RINMR set to retransmission of the initial NAS message requested"
def derivationBit := "horizontal derivation parameter KAMF derivation is required"
def eapSuccessIe := "an EAP message IE set to an EAP-success message"
def abbaIe := "the ABBA IE"
def aun3KeyIe := "the AUN3 device security key IE"
def algorithmsAndKsi := "the selected 5GS ciphering and integrity algorithms and the ngKSI"
/-- Compared with what is known. -/
def replayedCapabilities := "the UE security capabilities as the UE sent them"
def nativeKsi := "the ngKSI of the native 5G NAS security context"
def sourceKsi := "the KSI value of the security context of the source system"
def sameKsi := "the same ngKSI as in the SECURITY MODE COMMAND over the other access"

def Message.gives (m : Message) : List (Act × Bool) :=
  let ies := m.commonIes; let has (i : Nat) := ies.any (·.1 == i); let at_ (i : Nat) (p : Nat → Bool) := (ies.lookup i).any fun o => p (octetAt o 0)
  let null := octetAt m 3 == 0 && octetAt m 4 % 16 == 0; let mapped := octetAt m 4 / 8 % 2 == 1
  [(nullProtection, null), (nullIntegrity, octetAt m 3 % 16 == 0), (nativeFlag, !mapped), (mappedFlag, mapped), (mappedOrNull, mapped || null), (imeisvRequest, at_ 0xe0 (· % 8 == 1)), (epsIe, has 0x57), (epsNull, at_ 0x57 (· == 0)), (additionalIe, has 0x36),
    (retransmissionBit, at_ 0x36 (· / 2 % 2 == 1)), (derivationBit, at_ 0x36 (· % 2 == 1)), (eapSuccessIe, at_ 0x78 (· == 3)), (abbaIe, has 0x38), (replayedS1, has 0x19), (aun3KeyIe, has 0x55), (algorithmsAndKsi, decide (5 ≤ m.length))].map fun (s, b) => (commandGives s, b)

/-- What a SECURITY MODE COMPLETE gives. -/
def completeGives (what : String) : Act := { verb := "gives in the SECURITY MODE COMPLETE", value := what }
def itsImeisv := "the IMEISV in the IMEISV IE"
def itsEui64 := "the EUI-64 in the non-IMEISV PEI IE"
def itsMac := "the MAC address and the MAC address usage restriction indication in the non-IMEISV PEI IE"
def entireRequest := "the entire initial NAS message in the NAS message container IE"
def uplinkStatusIe := "the Uplink data status IE in the CONTROL PLANE SERVICE REQUEST of the container"
def otherIes := "a non-cleartext IE other than Uplink data status in the CONTROL PLANE SERVICE REQUEST of the container"
/-- Fact: its NAS message container has a message of this name. `containedS1`: a REGISTRATION REQUEST whose 5GMM capability indicates "S1 mode supported". -/
def containerHolds (kind : String) : Act := { verb := "NAS message container holds", name := kind }
def containedS1 : Act := { verb := "REGISTRATION REQUEST of the container indicates S1 mode supported" }
def requestNames : List (Nat × String) := [(0x41, registrationRequestName), (0x45, ueRequestName), (0x4c, serviceRequestName), (0x4f, controlPlaneRequestName)]
def Message.s1Mode (m : Message) : Option Bool := (m.ie 0x10).map (bitOf · 1)
/-- `m` is the whole message of which the UE had sent `a`, perhaps with its cleartext IEs only (24.501 4.4.6): the same mandatory part, and each IE of `a` among its own. -/
def Message.completed (a m : Message) : Bool := m.take (a.length - a.optional.length) == a.take (a.length - a.optional.length) && a.ies.all m.ies.contains
/-- `asked`: the initial NAS message of the UE. A CONTROL PLANE SERVICE REQUEST comes back without its non-cleartext IEs. -/
def Message.completes (m : Message) (asked : Option Message) : List (Act × Bool) :=
  let ies := m.commonIes; let pei (i n : Nat) := (ies.lookup i).any (octetAt · 0 % 8 == n); let held : Option Message := ies.lookup 0x71
  [(itsImeisv, pei 0x77 5), (itsEui64, pei 0x78 7), (itsMac, pei 0x78 6)].map (fun (s, b) => (completeGives s, b)) ++ (match asked with
    | some a => [(completeGives entireRequest, held.any fun h => if a.type == some 0x4f then h.take 4 == a.take 4 else a.entire.completed h)]
    | none => []) ++ match held with
      | some h => if h.type != some 0x4f then [] else [(completeGives uplinkStatusIe, h.ies.any (·.1 == 0x40)), (completeGives otherIes, h.ies.any (·.1 != 0x40))]
      | none => []

/-- The identity that an IDENTITY REQUEST asks for, 1 to 7; a value that is not used means SUCI (24.501 9.11.3.3). -/
def Message.asksIdentity (m : Message) : Nat := let n := octetAt m 3 % 8; if n = 0 then 1 else n
/-- Facts and deeds about the identity. -/
def asksSuci : Act := { verb := "IDENTITY REQUEST asks for the SUCI" }
def givesRequested : Act := { verb := "gives in the IDENTITY RESPONSE the requested identity" }
def givesStored : Act := { verb := "gives in the IDENTITY RESPONSE the stored SUCI" }
def givesNoIdentity : Act := { verb := "encodes the identity type in the IDENTITY RESPONSE as No identity" }
/-- The NSSAA message has this EAP message; it has the S-NSSAI to which this EAP message is related, and the EAP message itself as given. -/
def givesEap (kind : String) : Act := { verb := "sets the EAP message IE to an", value := kind }
def givesItsSlice : Act := { verb := "sets the S-NSSAI IE to the S-NSSAI to which the EAP message is related" }

/-! ## What is remembered -/

/-- A common procedure under way. At the network, from its request to its end; at the UE, the last one that came. `trigger`: the request of the UE that was under way when it started.
From: none, it is the memory of the reader of a course of events -/
structure Running where
  kind : String
  access : Access
  slice : Octets
  message : Message
  expiries : Nat := 0
  trigger : Option Message := none

/-- What the reader remembers beside `Knowledge`. `asked`: the REGISTRATION, DEREGISTRATION or SERVICE REQUEST of the UE that waits for its answer, over each access. `ksi`: the ngKSI last sent over each access. `secured`: the last security mode control was completed; false: it was rejected. `since`: one was completed since the last request of the UE.
`suci`: the SUCI last sent or stored. `eap`: the EAP message last given for an S-NSSAI. `facts`: what a REGISTRATION REQUEST said.
For the primary authentication: `method`, 0 for 5G AKA, the EAP type of the last EAP-request, 256 if it does not say the method. At the UE, `rand`: the RAND stored; `waiting`: T3520 runs; `consecutive`: it did when the last challenge came; `answering`: this challenge is the last cause; `failures`: how many consecutive challenges failed; `stopped`: the timers stopped at a failure. `repeated`: the last challenge had the RAND stored; `resStar`: the RES* last sent. At the network, `selected`: the ngKSI selected for the EAP based procedure under way; `handed`: the EAP message last given to transport; `refusals`: how many AUTHENTICATION FAILURE came in this procedure. At an EAP server, `indicated`: its last challenge had AT_RESULT_IND.
From: none, it is the memory of the reader of a course of events -/
structure CommonMemory where
  asked : List (Access × Message) := []
  running : List Running := []
  ksi : List (Access × Nat) := []
  secured : Option Bool := none
  since : Bool := false
  suci : Option Octets := none
  eap : Option (Octets × String) := none
  facts : Facts := []
  method : Option Nat := none
  rand : Option Octets := none
  waiting : Bool := false
  consecutive : Bool := false
  answering : Bool := false
  failures : Nat := 0
  stopped : List String := []
  selected : Option Nat := none
  indicated : Bool := false
  handed : Option Octets := none
  repeated : Bool := false
  resStar : Option Octets := none
  refusals : Nat := 0

/-- The common procedures: message type of the request, procedure, timer of the network. -/
def commonProcedures : List (Nat × String × String) := [(0x56, primaryAuthentication, t3560), (0x5d, securityModeControl, t3560), (0x5b, identificationProcedure, t3570), (0x50, nssaaProcedure, t3575)]
def Running.timer (r : Running) : String := ((commonProcedures.find? (·.2.1 == r.kind)).map (·.2.2)).getD ""

def releaseAsked (m : Message) : Bool := m.entire.requestType == 1
/-- The Unavailability information IE is there; it gives the start of the unavailability period (24.301 9.9.3.69). -/
def Message.unavailable (m : Message) : Bool := (m.entire.ie 0x3c).isSome
def Message.unavailableLater (m : Message) : Bool := (m.entire.ie 0x3c).any (octetAt · 0 / 16 % 2 == 1)
/-- What the network then aborts; nothing is said for a primary authentication. As 5.4.2.7, 5.4.3.6 and 5.4.7.2.3 say. -/
def Running.endsWith (r : Running) (x : Access) (m : Message) : Bool :=
  let off := m.type == some 0x45 && m.switchOff
  if r.kind == primaryAuthentication then false else if r.kind == securityModeControl then r.access == x && !off else if r.kind == identificationProcedure then r.access == x && off
  else match m.type with
    | some 0x45 => m.accesses.contains r.access
    | some 0x41 => (m.unavailable && !m.unavailableLater) || releaseAsked m
    | _ => releaseAsked m

def CommonMemory.without (c : CommonMemory) (p : Running → Bool) : CommonMemory := { c with running := c.running.filter (!p ·) }
def CommonMemory.start (c : CommonMemory) (x : Access) (m : Message) : CommonMemory :=
  match commonProcedures.find? fun p => m.type == some p.1 with
  | some (_, kind, _) =>
    let slice := if kind == nssaaProcedure then m.nssaaSlice else []; let same (r : Running) := r.kind == kind && r.access == x && r.slice == slice
    if c.running.any fun r => same r && r.message == m then c else { c.without same with running := { kind, access := x, slice, message := m, trigger := c.asked.lookup x } :: (c.without same).running }
  | none => c
def CommonMemory.ask (c : CommonMemory) (x : Access) (m : Message) : CommonMemory := { c with asked := (x, m) :: c.asked.filter (·.1 != x) }
def CommonMemory.answer (c : CommonMemory) (x : Access) : CommonMemory := { c with asked := c.asked.filter (·.1 != x) }
def CommonMemory.finish (c : CommonMemory) (kind : String) (x : Access) : CommonMemory := c.without fun r => r.kind == kind && r.access == x
def isInitial (t : Option Nat) : Bool := t == some 0x41 || t == some 0x45 || t == some 0x4c || t == some 0x4f

/-- The timers of a request of the UE that it stops when a challenge fails. -/
def requestTimers : List String := [t3510, t3517, t3521]
/-- An EAP-response that says that the UE did not accept the network. -/
def refusesNetwork (o : Octets) : Bool := [authenticationRefusal, synchronizationFailure, clientError].contains (eapName o)
def methodOf (o : Option Octets) (before : Option Nat) : Option Nat := match o with
  | none => some 0
  | some o => if octetAt o 0 != 1 then before else if [1, 2, 3].contains (octetAt o 4) then (if before.any fun n => n != 0 then before else some 256) else some (octetAt o 4)
/-- What an AUTHENTICATION REQUEST, or the end of a procedure, changes in what is remembered of the primary authentication. -/
def CommonMemory.challenged (c : CommonMemory) (network : Bool) (m : Message) : CommonMemory :=
  let c := { c with method := methodOf m.eap c.method }
  if network then { c with selected := if m.eap.isSome then some (octetAt m 3 % 16) else none } else { c with consecutive := c.waiting, answering := true, repeated := c.rand.isSome && c.rand == m.commonIes.lookup 0x21, rand := if m.eap.isSome then c.rand else m.commonIes.lookup 0x21 }
def CommonMemory.failed (c : CommonMemory) : CommonMemory := { c with failures := if c.consecutive then c.failures + 1 else 1, rand := none }
def CommonMemory.authenticationAfterCause (c : CommonMemory) (network : Bool) (a : Act) : CommonMemory :=
  let c := { c with answering := false }
  match a.verb with
  | "receives" => let m : Message := a.about; match m.type with
    | some 0x56 => if network then c else c.challenged false m
    | some 0x59 => if network then { c with refusals := c.refusals + 1, selected := if octetAt m 3 == 71 then none else c.selected } else c
    | some 0x57 => if network then { c with refusals := 0 } else c
    | some 0x5d | some 0x58 => if network then c else { c with rand := none }
    | some 0x42 | some 0x44 | some 0x4d | some 0x4e => if network then c else { c with rand := none, stopped := [] }
    | _ => c
  | "expires" => if a.name == t3516 then { c with rand := none } else if a.name == t3520 then { c with waiting := false } else c
  | "is told" => if [lowerLayerFailure, n1Released, becomesIdle].contains a then { c with rand := none, selected := none, waiting := false } else c
  | "is to initiate" => { c with selected := none, refusals := 0 }
  | "is given the EAP message" => { c with handed := some a.about }
  | _ => c
def CommonMemory.authenticationAfterDeed (c : CommonMemory) (network : Bool) (a : Act) : CommonMemory :=
  match a.verb with
  | "sends" => let m : Message := a.about; match m.type with
    | some 0x56 => if network then c.challenged true m else c
    | some 0x5a | some 0x58 | some 0x5d => if network then { c with selected := none } else c
    | some 0x59 => if network then c else c.failed
    | some 0x57 => if network then c else if m.eap.any refusesNetwork then c.failed else { c with resStar := m.commonIes.lookup 0x2d, failures := 0 }
    | _ => c
  | "sends the EAP message" => { c with method := methodOf (some a.about) c.method, indicated := if eapName a.about == akaChallenge then (eapAttributes a.about).any (·.1 == 135) else c.indicated }
  | "starts" => if a.name == t3520 then { c with waiting := true } else { c with stopped := c.stopped.filter (· != a.name) }
  | "stops" => if a.name == t3520 then { c with waiting := false } else if c.answering && requestTimers.contains a.name && !c.stopped.contains a.name then { c with stopped := a.name :: c.stopped } else c
  | "enters the state" => if isSubstate a.value || a.value == deregistered || a.value == nullState then { c with rand := none } else c
  | _ => c

def CommonMemory.afterCause (c : CommonMemory) (network : Bool) (a : Act) : CommonMemory :=
  let c := c.authenticationAfterCause network a
  match a.verb with
  | "receives" =>
    let x := a.access.getD .gpp; let m : Message := a.about; let t := m.type
    if network then
      if isInitial t then
        let c := { (c.ask x m).without (·.endsWith x m) with since := false }; let e := m.entire
        if t != some 0x41 then c else { c with facts := (match e.s1Mode with | some b => [(ueS1Mode, b)] | none => []) ++ (match e.ie 0x2e with | some o => [(capabilitiesAre o, true)] | none => []) ++ c.facts.filter fun (b, _) => !(b == ueS1Mode && e.s1Mode.isSome) && !(b.name == (capabilitiesAre []).name && (e.ie 0x2e).isSome) }
      else match t with
        | some 0x5e => { c.finish securityModeControl x with secured := some true, since := true }
        | some 0x5f => { (c.finish securityModeControl x).answer x with secured := some false }
        | some 0x5c => c.finish identificationProcedure x
        | some 0x57 | some 0x59 => c.finish primaryAuthentication x
        | some 0x51 => c.without fun r => r.kind == nssaaProcedure && r.slice == m.nssaaSlice
        | _ => c
    else match t with
      | some 0x42 | some 0x44 | some 0x46 | some 0x4d | some 0x4e => c.answer x
      | _ => c.start x m
  | "expires" => if !network || !commonTimers.contains a.name then c else
    let mine (r : Running) : Bool := r.timer == a.name && (a.about == [] || r.slice == a.about) && (a.access == none || a.access == some r.access)
    { c with running := c.running.filterMap fun r => if !mine r then some r else if r.expiries ≥ 4 then none else some { r with expiries := r.expiries + 1 } }
  | "is told" => if a == lowerLayerFailure || a == n1Released then { c with asked := [], running := [], secured := none } else c
  | "is given" => { c with eap := some (a.about, a.name) }
  | _ => c

def CommonMemory.afterDeed (c : CommonMemory) (network : Bool) (a : Act) : CommonMemory :=
  let c := c.authenticationAfterDeed network a
  match a.verb with
  | "sends" =>
    let x := a.access.getD .gpp; let m : Message := a.about; let t := m.type
    if network then match t with
      | some 0x42 | some 0x44 | some 0x46 | some 0x4d | some 0x4e => c.answer x
      | some 0x5d => { c.start x m with ksi := (x, octetAt m 4 % 16) :: c.ksi.filter (·.1 != x) }
      | _ => c.start x m
    else if isInitial t then c.ask x m else match t with
      | some 0x5e => { c with secured := some true }
      | some 0x5f => { c with secured := some false }
      | _ => c
  | "aborts" =>
    let c := c.without fun r => r.kind == a.name && (a.about == [] || r.slice == a.about) && (a.access == none || a.access == some r.access)
    let gone := match requestNames.find? fun (_, n) => a.name == (if n == ueRequestName then ueDeregistration else if n == registrationRequestName then registrationProcedure else serviceProcedure) with
      | some (t, _) => fun (m : Message) => m.type == some t || (a.name == serviceProcedure && m.isServiceRequest)
      | none => fun _ => a.name == triggerProcedure || a.name == anyProcedure
    { c with asked := c.asked.filter fun (_, m) => !gone m }
  | _ => c

/-- The SUCI stored: the last one sent in any message. -/
def CommonMemory.keepSuci (c : CommonMemory) (before after : Knowledge) (s : Saying) (a : Act) : CommonMemory :=
  if after.suci != before.suci then { c with suci := after.suci }
  else if s == .deed && a.verb == "sends" && Message.type a.about == some 0x5c && octetAt a.about 5 % 8 == 1 then { c with suci := some (a.about.drop 5) } else c

/-! ## What is known -/

/-- A request of the UE is under way: at the UE, it sent it; at the AMF, it received it and did not answer yet. -/
def during (what : String) : Act := { verb := "during", name := what }
def aRegistration := "a registration procedure"
def emergencyRegistration := "an initial registration procedure for emergency services"
def anUpdate := "a registration procedure for mobility and periodic registration update"
def aDeregistration := "a UE-initiated de-registration procedure"
def aService := "a service request procedure"
def aControlPlaneService := "a service request procedure with a CONTROL PLANE SERVICE REQUEST"
def aFallbackService := "a service request procedure for emergency services fallback"
/-- The new context comes from a primary authentication completed before the security mode control. -/
def authenticatedBefore : Act := { verb := "primary authentication completed before the security mode control" }
/-- For the AMF: it took a context into use by a security mode control since the last request of the UE. -/
def securedSince : Act := { verb := "security mode control completed since the last request of the UE" }
/-- The node is in 5GMM-CONNECTED mode over the access that is not the current one. False: 5GMM-IDLE mode. -/
def connectedElsewhere : Act := { verb := "5GMM-CONNECTED mode over the non-current access" }

/-- The method of the primary authentication, one of these. For an N5GC device or an AUN3 device, only that it is for such a device. -/
def byMethod (name : String) : Act := { verb := "authentication method is", value := name }
def fiveGAka := "5G AKA"
def eapTls := "EAP-TLS"
def otherMethod := "an EAP method other than EAP-AKA' and EAP-TLS"
def n5gcMethod := "an EAP method for an N5GC device"
def aun3Method := "an EAP method for an AUN3 device"
def ueMethods : List String := [eapAkaPrime, eapTls, otherMethod]
def deviceMethods : List String := [n5gcMethod, aun3Method]
def methods : List String := fiveGAka :: (ueMethods ++ deviceMethods)
def CommonMemory.methodIs (c : CommonMemory) (k : Knowledge) : Facts :=
  let one (m : String) := methods.map fun n => (byMethod n, n == m)
  if k.is actsForN5gc || k.is servesN5gc then one n5gcMethod else if k.is actsForAun3 || k.is servesAun3 then one aun3Method else match c.method with
    | some 0 => one fiveGAka
    | some 50 => one eapAkaPrime
    | some 13 => one eapTls
    | some 256 => [(byMethod fiveGAka, false)]
    | some _ => one otherMethod
    | none => []

/-- What is known, for an access; a fact about the S-NSSAI `slice` counts as one about the common procedure for it. -/
def CommonMemory.now (c : CommonMemory) (k : Knowledge) (x : Option Access) (slice : Octets := []) : Facts :=
  let ms := c.asked.filterMap fun (y, m) => if x == none || x == some y then some m else none
  let registration (l : List Nat) (m : Message) : Bool := m.type == some 0x41 && l.contains (octetAt m 3 % 8)
  let any (p : Message → Bool) := ms.any p; let is (a : Act) := k.is a
  let authenticated := is newFrom5gAka || is newFromEap || is justAuthenticated
  [(during aRegistration, any (·.type == some 0x41)), (during emergencyRegistration, any (registration [4])), (during anUpdate, any (registration [2, 3])), (during aDeregistration, any (·.type == some 0x45)), (during aService, any (·.isServiceRequest)),
    (during aControlPlaneService, any (·.type == some 0x4f)), (during aFallbackService, any fun m => m.isServiceRequest && let e := m.entire; if e.type == some 0x4f then e.serviceType == 3 else e.serviceType == 4), (authenticatedBefore, authenticated), (securedSince, c.since)]
  ++ (if is newFrom5gAka || is newFromEap || is needsMapped || is needsNative || is forOtherContext then [(bringsNew, true)] else [])
  ++ (match x.bind fun x => k.facts.lookup (connected x.other) with | some b => [(connectedElsewhere, b)] | none => [])
  ++ (if slice == [] then [] else k.facts.filterMap fun (a, b) => if a.about == slice then some ({ a with about := [] }, b) else none) ++ c.methodIs k ++ c.facts ++ k.all ++ usuallyCommon ++ [t3247, t3516, t3520].map fun t => (runs t, false)

/-! ## Causes -/

/-- The AMF has one of the reasons of 5.4.2.1 to perform a security mode control; the network initiates a common procedure; the AMF or the UE is given an EAP message for an S-NSSAI. -/
def reasonToSecure : Act := { verb := "has a reason for security mode control" }
def reasonIs (why : String) : Act := { verb := "reason is", value := why }
def initiation : Act := { verb := "initiates a common procedure" }
def toInitiate (procedure : String) : Act := { verb := "procedure to initiate is", value := procedure }
def eapGiven : Act := { verb := "is given an EAP message for an S-NSSAI" }
def eapIs (kind : String) : Act := { verb := "EAP message is an", value := kind }
/-- The network sends, not for a retransmission, the request of a common procedure; it receives an answer; the timer that guards the request expires (`guardExpires`). -/
def sendsCommonRequest : Act := { verb := "sends for the first time the request of a common procedure" }
def getsCommonAnswer : Act := { verb := "receives the answer of a common procedure" }
def messageIs (kind : String) : Act := { verb := "message is", value := kind }
/-- A new context is taken into use over an access: the UE sends SECURITY MODE COMPLETE, the AMF receives it. -/
def securityCompletes : Act := { verb := "completes a security mode control procedure" }
/-- The node sends a NAS message after a SECURITY MODE COMPLETE or, when the fact is false, a SECURITY MODE REJECT. -/
def sendsAfterSecurity : Act := { verb := "sends a NAS message after a security mode control procedure" }
def securityWasCompleted : Act := { verb := "security mode control procedure was completed" }
/-- The AMF receives a REGISTRATION REQUEST, and has the valid current context that the UE indicated. -/
def getsKnownRegistration : Act := { verb := "receives a REGISTRATION REQUEST and has the valid current 5G NAS security context that the UE indicated" }
/-- The UE, or the network, gets one of the three NSSAA messages; one of them is sent. -/
def getsNssaa : Act := { verb := "receives an NSSAA message" }
def sendsNssaa : Act := { verb := "sends an NSSAA message" }
/-- The network receives a message of the UE while this common procedure is under way. -/
def collides : Act := { verb := "receives a message of the UE before the common procedure has been completed" }
def ongoing (procedure : String) : Act := { verb := "ongoing common procedure is", value := procedure }
def collidesWith (what : String) : Act := { verb := "the message received is", value := what }
def anyRegistration := "a REGISTRATION REQUEST"
def initialRegistration := "a REGISTRATION REQUEST for initial registration or emergency registration"
def updateRegistration := "a REGISTRATION REQUEST for mobility registration updating or periodic registration updating"
def anyService := "a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST"
def switchOffRequest := "a DEREGISTRATION REQUEST indicating switch off"
def normalRequest := "a DEREGISTRATION REQUEST not indicating switch off"
def anyDeregistration := "a DEREGISTRATION REQUEST"
def otherMessageOfUe := "a message of another 5GMM procedure"
def forSameAccess : Act := { verb := "DEREGISTRATION REQUEST is for the access of the common procedure" }
def wantsRelease : Act := { verb := "request with the request type NAS signalling connection release" }
def givesUnavailability : Act := { verb := "REGISTRATION REQUEST with the Unavailability information IE" }
def givesItsStart : Act := { verb := "Unavailability information IE with the start of the unavailability period" }
def registrationPending : Act := { verb := "registration procedure for initial registration pending on the network" }
def anyRegistrationPending : Act := { verb := "registration procedure pending on the network" }
def differsFromPrevious : Act := { verb := "REGISTRATION REQUEST with information elements that differ from the previous one" }
/-- The connection of a common procedure of the network fails; a handover ends; an answer of the UE could not be transmitted. -/
def losesCommon : Act := { verb := "lower layer failure during a common procedure" }
def handoverEnds : Act := { verb := "handover ends during a common procedure" }
def handoverSucceeded : Act := { verb := "handover was successfully completed" }
def answerLost : Act := { verb := "transmission failure of the answer to a common procedure" }
def triggeredBy (what : String) : Act := { verb := "common procedure was triggered by", value := what }
/-- The UE gets a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND: a fact of the cause `getsCommon`. -/
def isNssaaCommand : Act := { verb := "message is NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND" }
/-- The UE has to ignore this COMMAND: its own de-registration for the same access, or for switch off, a service request for the release of the connection, or an update before an unavailability period is under way. -/
def commandIgnored : Act := { verb := "COMMAND received during a procedure of the UE for which it is ignored" }
/-- Whatever happens, for what a node does at any time. -/
def anyTime : Act := { verb := "at any time" }

/-! ### Primary authentication -/

/-- An EAP server starts something, or gets an EAP message; the AMF gets one to transport. -/
def startsEap : Act := { verb := "is to start something in EAP" }
def toStart (what : String) : Act := { verb := "starts in EAP the", value := what }
def serverGets : Act := { verb := "gets as an EAP server the EAP message" }
def eapReaches : Act := { verb := "gets as the AMF the EAP message to transport to the UE" }
/-- The AMF sends an AUTHENTICATION REQUEST, RESULT or REJECT, or a SECURITY MODE COMMAND with an EAP-success message; the UE sends an AUTHENTICATION RESPONSE or FAILURE. -/
def sendsAuthentication : Act := { verb := "sends a message of the primary authentication" }
def sendsAuthenticationAnswer : Act := { verb := "sends AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE" }
/-- The UE gets an EAP-success or EAP-failure message in any message. -/
def getsEapOutcome : Act := { verb := "gets an EAP-success or EAP-failure message" }
/-- One of the six messages of 5.4.1.3.3 a) comes, T3516 expires, the UE enters 5GMM-DEREGISTERED, 5GMM-NULL or 5GMM-IDLE mode. -/
def endsChallenge : Act := { verb := "gets what ends the use of the stored RAND" }
def goesIdle : Act := { verb := "enters 5GMM-IDLE mode with this" }
/-- The EAP message has this attribute; the last challenge of the server had AT_RESULT_IND; the request that the UE answers had it. -/
def eapHas (what : String) : Act := { verb := "EAP message has", value := what }
def resultInd := "AT_RESULT_IND"
def permanentReq := "AT_PERMANENT_REQ"
def kdfOne := "AT_KDF of value 1"
def askedForResult : Act := { verb := "challenge of the EAP server had AT_RESULT_IND" }
def requestHadResultInd : Act := { verb := "EAP-request to answer had AT_RESULT_IND" }
/-- What the UE makes of the challenge: it finds nothing wrong, and has the USIM that 5G AKA and EAP-AKA' need; it finds something wrong, or has no USIM for an EAP-request/AKA'-challenge. -/
def challengeAccepted : Act := { verb := "challenge is accepted" }
def challengeRefused : Act := { verb := "challenge is refused" }
/-- Two consecutive challenges failed before this one, which came while T3520 was running. -/
def thirdInARow : Act := { verb := "challenge is the third consecutive one, and the first two failed" }
/-- The EAP-request results in the generation of MSK or EMSK: an EAP-request/AKA'-challenge that is accepted, or as `generatesKeys` says. -/
def yieldsKeys : Act := { verb := "EAP-request results in the generation of MSK or EMSK" }
def sameRand : Act := { verb := "RAND is the stored one" }
def holdsRand : Act := { verb := "holds a stored RAND" }
/-- The UE stopped this timer when it received a failed challenge, and nothing completed the procedure since. -/
def stoppedBefore (timer : String) : Act := { verb := "stopped at a failed challenge", name := timer }
/-- An emergency service is started or ongoing; the UE is registered or registering for onboarding services in SNPN. -/
def inEmergency : Act := { verb := "emergency service started or ongoing" }
def inOnboarding : Act := { verb := "registered or performing initial registration for onboarding services in SNPN" }
/-- The identity in the initial NAS message of the UE. -/
def usedGuti : Act := { verb := "UE used the 5G-GUTI in the initial NAS message" }
def usedSuci : Act := { verb := "UE used the SUCI in the initial NAS message" }
/-- The 5GMM cause of an AUTHENTICATION FAILURE; another one came before in this procedure; an IDENTITY RESPONSE has a SUCI. -/
def failureIs (n : Nat) : Act := { verb := "cause of the AUTHENTICATION FAILURE is", value := causeValue n }
def failureCauses : List Nat := [20, 21, 26, 71]
def refusedBefore : Act := { verb := "received an AUTHENTICATION FAILURE before in this procedure" }
def bringsSuci : Act := { verb := "IDENTITY RESPONSE has a SUCI" }
/-- What an authentication message gives: deeds read in it. -/
def givesIn (what : String) : Act := { verb := "gives in the authentication message", value := what }
def theSelectedKsi := "the ngKSI selected"
def anotherKsi := "another ngKSI than the initial NAS message"
def notStoredKsi := "another ngKSI than the one stored"
def zeroAbba := "an ABBA of 2 octets with the value 0000H"
def randIe := "the Authentication parameter RAND IE"
def autnIe := "the Authentication parameter AUTN IE"
def resStarIe := "the Authentication response parameter IE"
def storedResStar := "the stored RES*"
def autsIe := "the Authentication failure parameter IE with AUTS"
def theHandedEap := "the EAP message to be sent to the UE"
def snnInput := "the SNN in AT_KDF_INPUT"
/-- An EAP server sends a message of this name. -/
def comesToSendEap (what : String) : Act := { verb := "comes to send the EAP message", value := what }
def akaFailureNotification := "EAP-request/AKA'-notification message that implies failure"
def eitherIdentity := "EAP-Request/Identity or EAP-Request/AKA'-Identity message"
def unableToProcess := "EAP-response/AKA'-client-error message with the error code unable to process packet"
/-- The AMF transports an EAP-failure message in one of the ways of 5.4.1.2.1. -/
def transportsFailure : Act := { verb := "transports the EAP-failure message in an AUTHENTICATION RESULT, an AUTHENTICATION REJECT or a response of the initial 5GMM procedure" }
/-- The AMF sends the challenge again with another ngKSI. -/
def sendsSameChallenge : Act := { verb := "sends the same challenge with another ngKSI" }

/-! ### Faulty messages -/

/-- A node receives a message and checks it. A 5GSM message inside a NAS TRANSPORT is a message of its own. `atUe`: the node is the UE; if not, the network. -/
def checksMessage : Act := { verb := "receives a message and checks it" }
def atUe : Act := { verb := "receiver is the UE" }
/-- It is too short for a message type; it is a 5GSM message, or else a 5GMM one; its type is none of those that the receiver can get. -/
def tooShort : Act := { verb := "message is too short to contain a complete message type information element" }
def is5gsm : Act := { verb := "message is a 5GSM message" }
def typeUnknown : Act := { verb := "message type is not defined for the extended protocol discriminator" }
def ptiIs (value : String) : Act := { verb := "PTI value is", value := value }
def sessionIs (value : String) : Act := { verb := "PDU session identity value is", value := value }
def unassigned := "unassigned"
def assigned := "assigned"
def reservedValue := "a reserved value"
/-- The PDU session identity is an assigned value that matches no PDU session, in a message that does not ask for a new one. -/
def sessionUnforeseen : Act := { verb := "PDU session identity value is assigned and does not match an existing PDU session, in a message that does not request a new one" }
def asksNewSession : Act := { verb := "UL NAS TRANSPORT with the request type initial request or initial emergency request" }
/-- The network has chosen to ignore the message, and not to try to treat it. -/
def choseToIgnore : Act := { verb := "message is ignored rather than treated" }
/-- The checks of the clauses before this one found nothing wrong. -/
def passesUntil (clause : String) : Act := { verb := "message passes the checks that come before clause", value := clause }
def checkClauses : List String := ["7.2.1", "7.3.1", "7.3.2", "7.4", "7.5", "7.6", "7.7", "7.8"]
/-- Deeds: an answer with a cause value, or without one when the message has none; the 5GSM STATUS is in an UL NAS TRANSPORT with the PDU session ID that was received. -/
def comesToAnswer (message : String) (cause : Nat) : Act := { verb := "comes to answer with the message", name := message, value := if cause = 0 then "" else "cause #" ++ toString cause }
def givesReceivedSession : Act := { verb := "comes to send the 5GSM STATUS in an UL NAS TRANSPORT with the received PDU session ID" }

def smNames : List (Nat × String) :=
  [(0xc1, "PDU SESSION ESTABLISHMENT REQUEST"), (0xc2, "PDU SESSION ESTABLISHMENT ACCEPT"), (0xc3, "PDU SESSION ESTABLISHMENT REJECT"), (0xc5, "PDU SESSION AUTHENTICATION COMMAND"), (0xc6, "PDU SESSION AUTHENTICATION COMPLETE"), (0xc7, "PDU SESSION AUTHENTICATION RESULT"),
    (0xc9, "PDU SESSION MODIFICATION REQUEST"), (0xca, "PDU SESSION MODIFICATION REJECT"), (0xcb, "PDU SESSION MODIFICATION COMMAND"), (0xcc, "PDU SESSION MODIFICATION COMPLETE"), (0xcd, "PDU SESSION MODIFICATION COMMAND REJECT"), (0xd1, "PDU SESSION RELEASE REQUEST"),
    (0xd2, "PDU SESSION RELEASE REJECT"), (0xd3, "PDU SESSION RELEASE COMMAND"), (0xd4, "PDU SESSION RELEASE COMPLETE"), (0xd6, "5GSM STATUS"), (0xd8, "SERVICE-LEVEL AUTHENTICATION COMMAND"), (0xd9, "SERVICE-LEVEL AUTHENTICATION COMPLETE"), (0xda, "REMOTE UE REPORT"), (0xdb, "REMOTE UE REPORT RESPONSE")]
def smName (t : Nat) : String := (smNames.lookup t).getD ""
def smStatusName := smName 0xd6
def ulTransportName := "UL NAS TRANSPORT"
def dlTransportName := "DL NAS TRANSPORT"
/-- The message types that the UE, and the network, can receive (24.501 9.7 and the directions of 8.2 and 8.3). -/
def mmToUe : List Nat := [0x42, 0x44, 0x46, 0x47, 0x4d, 0x4e, 0x50, 0x52, 0x54, 0x56, 0x58, 0x5a, 0x5b, 0x5d, 0x64, 0x65, 0x68, 0x6a, 0x6b, 0x6c]
def mmToNetwork : List Nat := [0x41, 0x43, 0x45, 0x48, 0x4c, 0x4f, 0x51, 0x55, 0x57, 0x59, 0x5c, 0x5e, 0x5f, 0x64, 0x66, 0x67, 0x69, 0x6d]
def smToUe : List Nat := [0xc2, 0xc3, 0xc5, 0xc7, 0xca, 0xcb, 0xd2, 0xd3, 0xd6, 0xd8, 0xdb]
def smToNetwork : List Nat := [0xc1, 0xc6, 0xc9, 0xcc, 0xcd, 0xd1, 0xd4, 0xd6, 0xd9, 0xda]

/-- The 5GSM message that a NAS TRANSPORT carries. -/
def Message.payload (m : Message) : Option Message := if (m.type == some 0x67 || m.type == some 0x68) && octetAt m 3 % 16 == 1 then some ((m.drop 6).take (octetAt m 4 * 256 + octetAt m 5)) else none
def Message.isSm (m : Message) : Bool := m.head? == some 0x2e
def classOf (last n : Nat) : String := if n = 0 then unassigned else if n ≤ last then assigned else reservedValue

/-- The messages for which 7.3.1 treats an assigned PTI that matches none in use, an unassigned one, an assigned one: at the UE, at the network. -/
def ptiToMatch (ue : Bool) : List Nat := if ue then [0xcb, 0xca, 0xd3, 0xd2, 0xc2, 0xc3] else [0xcc, 0xd4, 0xcd]
def ptiToAssign (ue : Bool) : List Nat := if ue then [0xc2, 0xc3, 0xca, 0xd2] else [0xc1, 0xc9, 0xd1]
def ptiToLeave (ue : Bool) : List Nat := if ue then [0xc5, 0xc7, 0xd8] else [0xc6, 0xd9]

/-- Each fault that is said by a fact. When a NAS TRANSPORT carries a 5GSM message, the fault is that of the 5GSM message. -/
def allFaults : List String := let ies := [unknownIe, outOfSequenceIe, incorrectOptional, repeatedIe, specifiedRepetition, beyondLimit]; mandatoryFaults ++ [semanticFault, notImplemented, wrongState] ++ (conditionalFaults ++ ies).flatMap fun f => [f, inContainer f]
/-- What a message shows to its receiver. `f`: what is known. -/
def factsOfCheck (ue : Bool) (f : Facts) (m : Message) : Facts :=
  let is (a : Act) : Bool := f.lookup a == some true
  let sm := m.isSm; let short := m.length < (if sm then 4 else 3)
  if short then [(atUe, ue), (tooShort, true)] ++ checkClauses.map (fun c => (passesUntil c, c == "7.2.1")) else
  let t := octetAt m (if sm then 3 else 2); let kinds := smNames.map (·.2) ++ [ulTransportName, dlTransportName]; let kind := if sm then smName t else if t == 0x67 then ulTransportName else if t == 0x68 then dlTransportName else ""
  let pti := classOf 254 (octetAt m 2); let id : Option Nat := if sm then some (octetAt m 1) else (m.commonIes.lookup 0x12).map (octetAt · 0); let session := match id with | some n => classOf 15 n | none => ""
  let request := (m.commonIes.lookup 0x80).map (octetAt · 0 % 8); let fresh := request == some 1 || request == some 3
  let unknown := !(if sm then (if ue then smToUe else smToNetwork) else (if ue then mmToUe else mmToNetwork)).contains t || is (hasFault notImplemented)
  let unforeseen := session == assigned && !is sessionExists && !fresh && !(sm && t == 0xc1)
  let badPti := sm && (pti == reservedValue || (pti == assigned && ((!is ptiInUse && (ptiToMatch ue).contains t) || (ptiToLeave ue).contains t)) || (pti == unassigned && ((ptiToAssign ue).contains t || (!ue && !is ptiInUse && (ptiToMatch ue).contains t))))
  let badSession := if ue then (sm && (session == unassigned || session == reservedValue)) || ((sm || t == 0x68) && is sessionInactive)
    else if sm then session == reservedValue || unforeseen || (session == unassigned && (t == 0xc9 || t == 0xd1)) else t == 0x67 && (session == unassigned || session == reservedValue || unforeseen)
  let found : List Bool := [false, badPti, badSession, unknown || is (hasFault wrongState), mandatoryFaults.any (is <| hasFault ·), false, conditionalFaults.any fun c => is (hasFault c) || is (hasFault (inContainer c))]
  [(atUe, ue), (tooShort, false), (is5gsm, sm), (typeUnknown, unknown), (sessionUnforeseen, unforeseen), (asksNewSession, fresh)] ++ kinds.map (fun n => (messageIs n, n == kind))
    ++ (if sm then [unassigned, assigned, reservedValue].map fun s => (ptiIs s, s == pti) else []) ++ [unassigned, assigned, reservedValue].map (fun s => (sessionIs s, s == session))
    ++ checkClauses.zipIdx.map fun (c, i) => (passesUntil c, !(found.take i).any (· == true))

/-- The cause that a message gives: its 5GMM or 5GSM cause, 0 when it has none. -/
def Message.anyCause (m : Message) : Nat :=
  if m.isSm then match octetAt m 3 with
    | 0xc3 | 0xca | 0xcd | 0xd2 | 0xd3 | 0xd6 => octetAt m 4
    | 0xd1 | 0xd4 => if octetAt m 4 = 0x59 then octetAt m 5 else 0
    | _ => 0
  else match m.type with
    | some 0x64 => octetAt m 3
    | some 0x68 => ((m.commonIes.lookup 0x58).map (octetAt · 0)).getD 0
    | _ => 0

/-- The answers that clause 7 asks for: they are said to be omitted once `settles` comes without them. -/
def answersOfClause7 : List Act :=
  [(0xd6, [43, 47, 81, 95, 96, 97, 98, 100]), (0xcc, [0]), (0xcd, [0]), (0xd4, [0, 96]), (0xca, [43, 96]), (0xd2, [43, 96]), (0xd1, [96]), (0xc3, [96])].flatMap (fun (t, l) => l.map (comesToAnswer (smName t))) ++ [95, 96, 97, 98, 100].map (comesToAnswer mmStatusName) ++ [comesToAnswer dlTransportName 90]
/-- An AUTHENTICATION FAILURE with its cause, an AUTHENTICATION RESPONSE, RESULT or REJECT with its EAP message. -/
def answersOfAuthentication : List Act :=
  [20, 21, 26, 71].map (fun n => telling (comesToSend authenticationFailureName) (causeValue n)) ++ (eapNames.filter (·.1.1 == 2)).map (fun x => telling (comesToSend authenticationResponseName) x.2) ++ [eapSuccess, eapFailure].map (telling (comesToSend authenticationResultName))
    ++ [telling (comesToSend authenticationRejectName) eapFailure, telling (comesToSend securityCommandName) eapSuccess, telling (comesToSend securityCommandName) nullProtection, telling (comesToSend authenticationRequestName) eapRequest, telling (comesToSend authenticationResponseName) eapResponse, telling (comesToSend authenticationResponseName) unableToProcess]
def commonExpected : List Act :=
  let r := comesToSend registrationRequestName
  answersOfAuthentication ++ (eapSuccess :: eapFailure :: akaFailureNotification :: eitherIdentity :: (eapNames.filter (·.1.1 == 1)).map (·.2)).map comesToSendEap ++ [r, initial r, mobility r, updating r] ++ (epsCommandName :: commonNames.map (·.2)).map comesToSend ++ answersOfClause7

/-! ## From a course of events to situations -/

/-- What a message sent is, when it is awaited: its name, with the S-NSSAI for NSSAA, alone and with its access; as an answer, with its cause. -/
def comesAs (x : Option Access) (m : Message) : List Act :=
  let answer (m : Message) : List Act := (if m.anyCause = 0 then [0] else [m.anyCause, 0]).flatMap fun n => let a := comesToAnswer (if m.isSm then smName (octetAt m 3) else if m.type == some 0x64 then mmStatusName else dlTransportName) n; if answersOfClause7.contains a then [a] else []
  let inner := match m.payload with | some p => answer p ++ (if p.isSm && octetAt p 3 == 0xd6 && m.type == some 0x67 then match m.commonIes.lookup 0x12 with | some o => [givesReceivedSession.of o] | none => [] else []) | none => []
  (if m.isSm || m.type == some 0x64 || m.type == some 0x68 then answer m else []) ++ inner ++
  match m.commonName with
  | some n =>
    let slice := if m.type == some 0x50 || m.type == some 0x51 || m.type == some 0x52 then m.nssaaSlice else []
    let one := (comesToSend n).of slice
    let more := if m.type == some 0x59 then [telling one (causeValue (octetAt m 3))] else if [some 0x56, some 0x57, some 0x58, some 0x5a, some 0x5d].contains m.type then (if m.type == some 0x5d && m.gives.any (· == (commandGives nullProtection, true)) then [telling one nullProtection] else []) ++ match m.eap with | some o => [eapName o, eapKind o, if eapName o == clientError && (eapAttributes o).any (fun (t, v) => t == 22 && octetAt v 0 == 0 && octetAt v 1 == 0) then unableToProcess else ""].filterMap fun e => if e == "" then none else some (telling one e) | none => [] else []
    [one] ++ more ++ (match x with | some x => [one.over x] | none => []) ++ if m.type == some 0x5d && m.commonIes.any (·.1 == 0x57) then [comesToSend epsCommandName] else []
  | none => if m.type == some 0x41 then (kindsSent {} none m).map fun a => { a with verb := (comesToSend "").verb } else []

/-- What an EAP server sends, when it is awaited. -/
def eapComesAs (o : Octets) : List Act :=
  let n := eapName o
  ([n, eapKind o, if n == akaNotification && (eapAttributes o).any (fun (t, v) => t == 12 && octetAt v 0 < 128) then akaFailureNotification else "", if n == identityOfEap || n == identityOfAka then eitherIdentity else ""].filter (· != "")).map comesToSendEap

/-- The AMF sends another SECURITY MODE COMMAND before it answers the registration. -/
def secondDuringRegistration : Act := { verb := "initiates the other security mode control as part of the 5GMM common procedures of the ongoing registration procedure" }

/-- What comes after a thing said, before the next `settles`. `closed`: this comes, and before it no message of the other side and no indication. `second`: of the SECURITY MODE COMMAND and the answers to a registration, the first one is the command.
From: none, it says how a course of events is read -/
structure Ahead where
  sent : List Act := []
  closed : Bool := false
  second : Option Bool := none

/-- What is sent after this cause answers it, not what came before it: a new AUTHENTICATION REQUEST at the UE, an answer of the UE at the AMF, a new EAP message at an EAP server or, for what a message has in it, at the AMF. -/
def answersLater (cause sent : Act) : Bool :=
  let answers := [authenticationResponseName, authenticationFailureName].contains sent.name
  let requests := [authenticationRequestName, authenticationResultName, authenticationRejectName].contains sent.name
  if cause.verb == "receives" then let t := Message.type cause.about; if t == some 0x56 then answers else (t == some 0x57 || t == some 0x59) && (requests || (sent.name == securityCommandName && sent.value != ""))
  else (cause.verb == (isGivenEapMessage []).verb || cause.verb == (startsMethod "").verb) && (sent.verb == (comesToSendEap "").verb || ((requests || sent.name == securityCommandName) && sent.value != ""))

def aheadOf (l : List Said) : List (Said × Ahead) :=
  (l.foldr (init := (([] : List (Said × Ahead)), ({} : Ahead))) fun e (done, now) =>
    let (_, _, s, a) := e; let done := (e, now) :: done
    match s with
    | .settled => (done, { closed := true })
    | .cause => (done, { now with sent := now.sent.filter fun b => !answersLater a b, closed := now.closed && a.verb != "receives" && a.verb != "is told" && a.verb != (isGivenEapMessage []).verb && a.verb != (startsMethod "").verb })
    | .deed => if a.verb == (sendsEap []).verb then (done, { now with sent := eapComesAs a.about ++ now.sent }) else if a.verb != "sends" then (done, now) else
      let t := Message.type a.about
      (done, { now with sent := (comesAs a.access a.about).foldl (fun l b => if b ∈ l then l else b :: l) now.sent, second := if t == some 0x5d then some true else if t == some 0x42 || t == some 0x44 then some false else now.second })
    | _ => (done, now)).1

/-- A deed with what is known before it.
From: none, it says how a course of events is read -/
structure CommonDeed where
  number : Nat
  done : Bool
  act : Act
  known : Knowledge
  memory : CommonMemory
/-- A cause with what the node does before the next one, the last deed first; what is known when the cause comes.
From: none, it says how a course of events is cut into pieces -/
structure CommonPiece where
  number : Nat
  cause : Act
  known : Knowledge
  memory : CommonMemory
  ahead : Ahead
  deeds : List CommonDeed := []

def piecesFrom (k : Knowledge) (c : CommonMemory) (now : Option CommonPiece) : List (Said × Ahead) → List CommonPiece
  | [] => now.toList
  | ((n, _, s, a), ahead) :: r =>
    let network := k.is isNetwork; let next := k.hear s a
    let c' := (match s with | .cause => c.afterCause network a | .deed => c.afterDeed network a | _ => c).keepSuci k next s a
    match s with
    | .cause => let rest := piecesFrom next c' (some ⟨n, a, k, c, ahead, []⟩) r; match now with | some p => p :: rest | none => rest
    | .deed | .omission => let p := now.getD ⟨n, unrecorded, k, c, ahead, []⟩; piecesFrom next c' (some { p with deeds := ⟨n, s == .deed, a, k, c⟩ :: p.deeds }) r
    | _ => piecesFrom next c' now r

/-- Deeds that come from others: one of two; the UE processes a security mode command that it answers. -/
def passesEapOn : Act := { verb := "passes the EAP message with its S-NSSAI to the upper layers, or provides it to the AAA-S via the NSSAAF" }
def treatsOrIgnores : Act := { verb := "either tries to treat the message or ignores it" }
def processesCommand : Act := { verb := "processes the SECURITY MODE COMMAND" }
/-- A message comes now or before the next `settles`, over the access that is not the current one. -/
def comesElsewhere (kind : String) : Act := { verb := "comes to send over the non-current access the message", name := kind }

/-- The deeds of a piece that matter for one access and one S-NSSAI, `[]` if there is none. `awaited`: the messages that are said to be omitted when they do not come. -/
def CommonPiece.deedsOf (p : CommonPiece) (awaited : List Act) (x : Option Access) (slice : Octets) : List (Nat × Act × Bool) :=
  let own := p.deeds.filterMap fun d => if d.act.verb == "sends" then none else if d.act.about == [] || d.act.about == slice || d.act.verb == "stores" then some (d.number, { d.act with about := [] }, d.done) else none
  let either (new a b : Act) : List (Nat × Act × Bool) := match own.find? (fun (_, d, v) => v && (d == a || d == b)), own.find? (fun (_, d, _) => d == a), own.find? (fun (_, d, _) => d == b) with
    | some (n, _, _), _, _ => [(n, new, true)]
    | none, some (n, _, _), some _ => [(n, new, false)]
    | _, _, _ => []
  let headers := own.flatMap fun (n, d, v) => if v && d.verb == (setsHeader "").verb then (headerTypes.filter (· != d.value)).map fun t => (n, setsHeader t, false) else []
  let isSliced (a : Act) : Bool := a.name == nssaaCommandName || a.name == nssaaCompleteName || a.name == nssaaResultName
  let ahead := p.ahead.sent.filterMap fun a =>
    if a.verb == givesReceivedSession.verb then none else if a.about != slice && isSliced a then none else match a.access with
      | none => some { a with about := [] }
      | some y => if x.any (· != y) then some (comesElsewhere a.name) else none
  let missing := if p.ahead.closed then (awaited.filter fun a => !ahead.contains a && (slice != [] || !isSliced a)) ++ (if ahead.contains (comesElsewhere securityCommandName) then [] else [comesElsewhere securityCommandName]) else []
  let failure := own.any (fun (_, d, v) => v && d == performs eapInResponse) || [authenticationResultName, authenticationRejectName].any fun n => ahead.contains (telling (comesToSend n) eapFailure)
  let answered := ahead.contains (comesToSend securityCompleteName) || ahead.contains (comesToSend securityRejectName)
  own ++ either passesEapOn (tellsUpper eapAndSlice) providesToServer ++ either treatsOrIgnores triesToTreat (ignores theMessage) ++ headers ++ ahead.map (p.number, ·, true) ++ missing.map (p.number, ·, false)
    ++ (if answered then [(p.number, processesCommand, true)] else if p.ahead.closed || own.any fun (_, d, v) => v && d == ignores theMessage then [(p.number, processesCommand, false)] else [])
    ++ (if failure then [(p.number, transportsFailure, true)] else if p.ahead.closed then [(p.number, transportsFailure, false)] else [])
    ++ match p.ahead.second with | some b => [(p.number, secondDuringRegistration, b)] | none => if p.ahead.closed then [(p.number, secondDuringRegistration, false)] else []

/-- What a message of these procedures contains, compared with what is known. -/
def contentOfCommon (k : Knowledge) (c : CommonMemory) (x : Access) (m : Message) : List (Act × Bool) :=
  let known (a : Act) : Option Octets := (c.facts ++ k.facts).findSome? fun (b, v) => if v && b.name == a.name then some b.about else none
  match m.type with
  | some 0x5d =>
    let ksi := octetAt m 4 % 16; let matching (a : Act) : Bool := (known a).all fun o => octetAt o 0 == ksi
    m.gives ++ ([(nativeKsi, ksi < 8 && matching (nativeKsiIs 0)), (sourceKsi, ksi ≥ 8 && matching (sourceKsiIs 0))] ++ (match known (capabilitiesAre []) with | some o => [(replayedCapabilities, (m.drop 6).take (octetAt m 5) == o)] | none => [])
      ++ match c.ksi.lookup x.other with | some n => [(sameKsi, n == ksi)] | none => []).map fun (s, b) => (commandGives s, b)
  | some 0x5e => m.completes (c.asked.lookup x)
  | some 0x5f => [23, 24].map fun n => (givesCause n, octetAt m 3 == n)
  | some 0x5c =>
    let t := octetAt m 5 % 8
    (givesNoIdentity, t == 0) :: (match c.running.find? (·.kind == identificationProcedure) with | some r => [(givesRequested, t == r.message.asksIdentity)] | none => []) ++ match c.suci with | some s => [(givesStored, m.drop 5 == s)] | none => []
  | some 0x50 | some 0x51 | some 0x52 => eapKinds.map (fun e => (givesEap e, eapKind m.nssaaEap == e)) ++ match c.eap with | some (s, e) => if e == eapKind m.nssaaEap then [(givesItsSlice, s == m.nssaaSlice)] else [] | none => []
  | _ => []

/-- One of several, for facts: this one is so, the others are not. -/
def oneOf {α : Type} [BEq α] (f : α → Act) (l : List α) (x : α) : Facts := l.map fun y => (f y, y == x)
def procedureNames : List String := commonProcedures.map (·.2.1)
def requestOf (kind : String) : String := if kind == securityModeControl then securityCommandName else if kind == identificationProcedure then identityRequestName else if kind == primaryAuthentication then authenticationRequestName else nssaaCommandName

/-- What a message received while a common procedure is under way says of the collision. -/
def factsOfCollision (r : Running) (pending : Option Message) (m : Message) : Facts :=
  let t := m.type; let n := octetAt m 3 % 8; let off := t == some 0x45 && m.switchOff
  [(anyRegistration, t == some 0x41), (initialRegistration, t == some 0x41 && (n == 1 || n == 4)), (updateRegistration, t == some 0x41 && (n == 2 || n == 3)), (anyService, m.isServiceRequest), (anyDeregistration, t == some 0x45), (switchOffRequest, off), (normalRequest, t == some 0x45 && !off),
    (otherMessageOfUe, !isInitial t)].map (fun (s, b) => (collidesWith s, b))
  ++ (if t == some 0x45 then [(forSameAccess, m.accesses.contains r.access)] else []) ++ [(wantsRelease, isInitial t && t != some 0x45 && releaseAsked m), (givesUnavailability, t == some 0x41 && m.unavailable), (givesItsStart, t == some 0x41 && m.unavailableLater),
    (anyRegistrationPending, pending.any (·.type == some 0x41)), (registrationPending, pending.any fun (p : Message) => p.type == some 0x41 && (octetAt p 3 % 8 == 1 || octetAt p 3 % 8 == 4)), (differsFromPrevious, pending.any fun p => p.entire != m.entire)]

/-- What an EAP message says; `none`: there is none. -/
def factsOfEap (o : Option Octets) : Facts := match o with
  | none => eapKinds.map fun e => (eapIs e, false)
  | some o => oneOf eapIs eapKinds (eapKind o) ++ oneOf eapIs (eapNames.map (·.2)) (eapName o) ++ let l := eapAttributes o; [(eapHas resultInd, l.any (·.1 == 135)), (eapHas permanentReq, l.any (·.1 == 10))] ++ if l.any (·.1 == 24) then [(eapHas kdfOne, l.any fun (t, v) => t == 24 && octetAt v 0 == 0 && octetAt v 1 == 1)] else []
/-- What is known in a primary authentication beside the rest. `f`: the rest. -/
def CommonMemory.factsOfAuthentication (c : CommonMemory) (f : Facts) (x : Option Access) : Facts :=
  let is (a : Act) : Bool := f.lookup a == some true
  let initial : Option Message := match x with | some x => c.asked.lookup x | none => c.asked.head?.map fun (_, m) => m
  let identity := initial.map fun (m : Message) => if m.isServiceRequest then 4 else octetAt m.entire.identity 0 % 8
  [(inEmergency, is hasEmergency || is establishingEmergency || is emergencyOngoing || is (during emergencyRegistration) || is (during aFallbackService) || (is (during anUpdate) && is updateForFallback)), (inOnboarding, is registeredForOnboarding || is registeringForOnboarding), (refusedBefore, decide (c.refusals ≥ 1)), (holdsRand, c.rand.isSome)]
  ++ requestTimers.map (fun t => (stoppedBefore t, c.stopped.contains t)) ++ (match identity with | some n => [(usedGuti, n == 2 || n == 4), (usedSuci, n == 1)] | none => []) ++ (match x with | some x => Access.all.map fun y => (over y, y == x) | none => [])
/-- What a message of the primary authentication says to the node that receives it, compared with what it knows. -/
def factsOfReceived (network : Bool) (k : Knowledge) (c : CommonMemory) (x : Option Access) (m : Message) : Facts :=
  let t := m.type
  if t == some 0x5c then let f := c.now k x; (bringsSuci, octetAt m 5 % 8 == 1) :: c.factsOfAuthentication f x else
  if !([some 0x56, some 0x57, some 0x58, some 0x59, some 0x5a].contains t) then [] else
  let eap := m.eap; let c' := if t == some 0x56 then c.challenged network m else if t == some 0x58 && eap.isNone then { c with method := some 0 } else c
  let f := c'.methodIs k ++ factsOfEap eap ++ c.now k x; let is (a : Act) : Bool := f.lookup a == some true
  let more := if t == some 0x59 then failureCauses.map fun n => (failureIs n, octetAt m 3 == n) else if t != some 0x56 then [] else
    let wrong := challengeFaults.any (is <| finds ·); let without := f.lookup hasUsim == some false; let challenge := is (eapIs akaChallenge) && is (byMethod eapAkaPrime)
    let judged := if is hidesItsFindings && !wrong && !without then [] else [(challengeAccepted, !wrong && !(without && (is (byMethod fiveGAka) || challenge))), (challengeRefused, wrong || (without && challenge))]
    (sameRand, c'.repeated) :: judged ++ [(thirdInARow, c.waiting && c.failures ≥ 2)]
  let yields := (yieldsKeys, is generatesKeys || more.contains (challengeAccepted, true) && is (eapIs akaChallenge) && is (byMethod eapAkaPrime))
  yields :: more ++ c'.methodIs k ++ factsOfEap eap ++ (if eap.isSome then [(byMethod fiveGAka, false)] else []) ++ c.factsOfAuthentication f x
/-- What the messages of the primary authentication give, compared with what is known: those of the AMF, those of the UE. -/
def contentOfAuthentication (k : Knowledge) (c : CommonMemory) (x : Access) (m : Message) : List (Act × Bool) :=
  let t := m.type; let ies := m.commonIes; let has (i : Nat) := ies.any (·.1 == i)
  let eap := match m.eap with | some o => eapKinds.map (fun e => (givesEap e, eapKind o == e)) ++ [(givesIn resultInd, (eapAttributes o).any (·.1 == 135))] | none => eapKinds.map fun e => (givesEap e, false)
  match t with
  | some 0x57 => eap ++ [(givesIn resStarIe, has 0x2d)] ++ if c.repeated then [(givesIn storedResStar, c.resStar.isSome && ies.lookup 0x2d == c.resStar)] else []
  | some 0x59 => [(givesIn autsIe, has 0x30)]
  | _ =>
    let ksi := octetAt m (if t == some 0x5d then 4 else 3) % 16
    let initial : List Nat := match c.asked.lookup x with | some a => let n := (if a.type == some 0x4c then octetAt a 3 % 16 else octetAt a 3 / 16) % 8; if n = 7 then [] else [n] | none => []
    let stored : List Octets := k.facts.filterMap fun (a, b) => if b && a.name == (nativeKsiIs 0).name then some a.about else none
    eap ++ (match m.eap, c.handed with | some o, some h => [(givesIn theHandedEap, o == h)] | _, _ => [])
    ++ (if m.eap.isSome && t != some 0x58 then match c.selected with | some n => [(givesIn theSelectedKsi, ksi == n)] | none => [] else [])
    ++ (if t != some 0x56 then [] else [(givesIn zeroAbba, (m.drop 4).take 3 == [2, 0, 0]), (givesIn randIe, has 0x21), (givesIn autnIe, has 0x20)] ++ (if c.selected.isNone then initial.map fun n => (givesIn anotherKsi, ksi != n) else [])
        ++ (if m.eap.isNone then stored.map fun o => (givesIn notStoredKsi, ksi != octetAt o 0) else []))
    ++ if t == some 0x5a || t == some 0x5d then [(givesIn abbaIe, has 0x38), (givesIn aun3KeyIe, has 0x55)] else []

/-- The situations of a piece for the cause `c`: what is known, the access, the S-NSSAI, and deeds that are read in the message. -/
def CommonPiece.happening (c : Act) (p : CommonPiece) : List (Facts × Option Access × Octets × List (Nat × Act × Bool)) :=
  let k := p.known; let memory := p.memory; let a := p.cause; let network := k.is isNetwork
  let m : Message := if a.verb == "receives" then a.about else []; let t := m.type; let x := a.access
  let slice := if t == some 0x50 || t == some 0x51 || t == some 0x52 then m.nssaaSlice else []
  let as (f : Facts) (x : Option Access) (slice : Octets) := [(f ++ memory.now k x slice, x, slice, ([] : List (Nat × Act × Bool)))]
  -- the last message of these kinds that the node sends
  let sent (l : List Nat) (f : CommonDeed → Access → Message → Option Facts) := match p.deeds.find? fun d => d.done && d.act.verb == "sends" && (l == [] || (Message.type d.act.about).any l.contains) with
    | some d =>
      let x := d.act.access.getD .gpp; let m : Message := d.act.about
      match f d x m with
      | some f =>
        let slice := if m.type == some 0x50 || m.type == some 0x51 || m.type == some 0x52 then m.nssaaSlice else []
        [(f ++ d.memory.now d.known (some x) slice, some x, slice, (contentOfCommon d.known d.memory x m).map fun (e, b) => (d.number, e, b))]
      | none => []
    | none => []
  let lastCommand (memory : CommonMemory) (x : Access) : Facts := match memory.running.find? fun r => r.kind == securityModeControl && r.access == x with | some r => r.message.gives | none => []
  let ignored := k.own.any (fun o => o.switchOff || x.any o.accesses.contains) || memory.asked.any (fun (_, o) => (o.isServiceRequest && releaseAsked o) || (o.type == some 0x41 && o.unavailable && !o.unavailableLater))
  if c == reasonToSecure then if a.verb == reasonToSecure.verb then as (oneOf reasonIs [changeOfAlgorithms, changeOfUplinkCount, provisionOfEps] a.name) x [] else []
  else if c == initiation then if a.verb == (isToInitiate "").verb then as (oneOf toInitiate procedureNames a.name) x a.about else []
  else if c == eapGiven then if a.verb == (isGivenEap "").verb then as (oneOf eapIs eapKinds a.name) x a.about else []
  else if c == getsCommonAnswer then if network && [some 0x5e, some 0x5f, some 0x5c, some 0x51, some 0x57, some 0x59].contains t then as (oneOf messageIs [securityCompleteName, securityRejectName, identityResponseName, nssaaCompleteName, authenticationResponseName, authenticationFailureName] (m.commonName.getD "")) x slice else []
  else if c.verb == (gets "").verb then match m.commonName with
    | some n => if c != gets n then [] else
      let held : Option Message := if t == some 0x5e then m.commonIes.lookup 0x71 else none
      let again := if t != some 0x59 || !network then [] else match p.deeds.find? fun d => d.done && d.act.verb == "sends" && Message.type d.act.about == some 0x56 with
        | some d => let n : Message := d.act.about; [(d.number, sendsSameChallenge, memory.running.any fun r => r.kind == primaryAuthentication && (Message.commonIes r.message) == n.commonIes && octetAt r.message 3 != octetAt n 3)]
        | none => if p.ahead.closed then [(p.number, sendsSameChallenge, false)] else []
      (fun l => l.map fun (f, x, s, d) => (factsOfReceived network k memory x m ++ f, x, s, again ++ d)) <| as ((if t == some 0x5d then m.gives else if t == some 0x5b then [(asksSuci, m.asksIdentity == 1)] else []) ++ (if t != some 0x5e then [] else requestNames.map (fun (u, n) => (containerHolds n, held.any (·.type == some u))) ++ [(containedS1, held.any (·.s1Mode == some true))])) x slice
    | none => []
  else if c == getsNssaa then if (!network && (t == some 0x50 || t == some 0x52)) || (network && t == some 0x51) then as (oneOf messageIs [nssaaCommandName, nssaaCompleteName, nssaaResultName] (m.commonName.getD "") ++ [(commandIgnored, t == some 0x50 && ignored)]) x slice else []
  else if c == getsKnownRegistration then if network && t == some 0x41 && k.is hasIndicatedContext then as (match m.entire.s1Mode with | some b => [(ueS1Mode, b)] | none => []) x [] else []
  else if c == securityCompletes then
    if network then if t == some 0x5e then as (lastCommand memory (x.getD .gpp)) x [] else [] else sent [0x5e] fun d x _ => some (lastCommand d.memory x)
  else if c == getsCommon then if !network && t == some 0x50 then
      let asked := x.bind (memory.asked.lookup ·)
      as ((isNssaaCommand, true) :: (wantsRelease, asked.any fun o => o.type != some 0x45 && releaseAsked o) :: (givesUnavailability, asked.any fun o => o.type == some 0x41 && o.unavailable) :: (givesItsStart, asked.any fun o => o.type == some 0x41 && o.unavailableLater) :: (causeFacts getsCommon k a).getD []) x slice else []
  else if c == endsT3346 then if network || t != some 0x50 || ignored then [] else as [] x slice
  else if c == collides then if !network || a.verb != "receives" || !(isInitial t || [some 0x43, some 0x55, some 0x66, some 0x67].contains t) then [] else
    memory.running.flatMap fun r => if r.kind != nssaaProcedure && x != some r.access then [] else as (oneOf ongoing procedureNames r.kind ++ factsOfCollision r (memory.asked.lookup (x.getD .gpp)) m) x r.slice
  else if c == losesCommon then if network && a == lowerLayerFailure then memory.running.flatMap fun r => as (oneOf ongoing procedureNames r.kind) (some r.access) r.slice else []
  else if c == handoverEnds then if !network || !(a == handoverCompleted || a == handoverFailed) then [] else memory.running.flatMap fun r => as ((handoverSucceeded, a == handoverCompleted) :: oneOf ongoing procedureNames r.kind) (some r.access) r.slice
  else if c == guardExpires then if !network || a.verb != (expires "").verb then [] else
    (memory.running.filter fun r => r.timer == a.name && (a.about == [] || r.slice == a.about) && (x == none || x == some r.access)).flatMap fun r => [((fifthExpiry, decide (r.expiries ≥ 4)) :: (failedBefore, false) :: oneOf ongoing procedureNames r.kind ++ oneOf guards [t3522, t3555, t3565, t3560, t3570, t3575] a.name ++ memory.now k (some r.access) r.slice, some r.access, r.slice,
      match p.deeds.find? fun d => d.done && d.act.verb == "sends" && d.act.about == r.message with | some d => [(d.number, sendsAgain (requestOf r.kind), true)] | none => [])]
  else if c == answerLost then
    let kind := if a == securityAnswerLost then securityModeControl else if a == identityAnswerLost then identificationProcedure else if a == nssaaAnswerLost then nssaaProcedure else if a == authenticationAnswerLost then primaryAuthentication else ""
    if network || kind == "" then [] else match memory.running.find? (·.kind == kind) with
      | some r => as (oneOf ongoing procedureNames kind ++ [(triggeredBy aRegistration, r.trigger.any (·.type == some 0x41)), (triggeredBy aService, r.trigger.any (·.isServiceRequest))]) (some r.access) r.slice
      | none => as (oneOf ongoing procedureNames kind) none []
  else if c == anyTime then p.deeds.flatMap fun d => if d.act.verb == (deletes "").verb && d.act.name == nssaaOutcome then [(memory.now k none d.act.about, none, d.act.about, [])] else []
  else if c == checksMessage then if a.verb != "receives" then [] else
    let now := memory.now k x
    -- a message without any fault says nothing about clause 7, but for the diagnosis of a container
    let diagnosed := p.deeds.any (·.act == diagnosesContainer)
    (a.about :: (Message.payload a.about).toList).filterMap fun m =>
      let faults := if (Message.payload m).isSome then allFaults.map (fun f => (hasFault f, false)) else now.filter (·.1.verb == (hasFault "").verb)
      let f := factsOfCheck (!network) (faults ++ now) m
      if !diagnosed && f.lookup (passesUntil "7.8") == some true && faults.all (!·.2) then none else
      let id := if m.isSm then some (octetAt m 1) else (m.commonIes.lookup 0x12).map (octetAt · 0)
      let same := match id with | some n => p.ahead.sent.contains (givesReceivedSession.of [n.toUInt8]) | none => false
      let chosen := match p.deeds.find? fun d => d.act == ignores theMessage || (d.done && d.act == triesToTreat) with | some d => [(choseToIgnore, d.done && d.act == ignores theMessage)] | none => []
      some (faults ++ f ++ chosen ++ now, x, [], if same then [(p.number, givesReceivedSession, true)] else if p.ahead.closed then [(p.number, givesReceivedSession, false)] else [])
  else if c == sendsCommonRequest then sent [0x5d, 0x5b, 0x50, 0x56] fun d x m => if d.memory.running.any fun r => r.access == x && r.message == m then none else some (oneOf messageIs [securityCommandName, identityRequestName, nssaaCommandName, authenticationRequestName] (m.commonName.getD ""))
  else if c == sendsNssaa then sent [0x50, 0x51, 0x52] fun _ _ m => some (oneOf messageIs [nssaaCommandName, nssaaCompleteName, nssaaResultName] (m.commonName.getD ""))
  else if c == sendsAfterSecurity then sent [] fun d _ m => if m.type == some 0x5f then some [(securityWasCompleted, false)] else d.memory.secured.map fun b => [(securityWasCompleted, b)]
  else if c.verb == (sendsKind "").verb then match commonNames.find? fun (_, n) => c == sendsKind n with
    | some (t, _) => sent [t] fun d x m => if t == 0x5d then if d.memory.running.any fun r => r.access == x && r.message == m then none else some m.gives else if t == 0x5e then some (lastCommand d.memory x) else if t == 0x5c then
        some (match d.memory.running.find? (·.kind == identificationProcedure) with | some r => [(asksSuci, r.message.asksIdentity == 1)] | none => []) else some []
    | none => []
  else if c == startsEap then if a.verb != (startsMethod "").verb then [] else
    let snn := k.facts.findSome? fun (b, v) => if v && b.name == (snnIs []).name then some b.about else none
    let content := match p.deeds.find? fun d => d.done && d.act.verb == (sendsEap []).verb with
      | some d => let l := eapAttributes d.act.about; (d.number, givesIn resultInd, l.any (·.1 == 135)) :: match snn with | some s => [(d.number, givesIn snnInput, l.any fun (t, v) => t == 23 && (v.drop 2).take (octetAt v 0 * 256 + octetAt v 1) == s)] | none => []
      | none => []
    [(oneOf toStart [eapAkaPrime, eapIdentification] a.name ++ memory.now k none, none, [], content)]
  else if c == serverGets then if network || k.is isUe || a.verb != (isGivenEapMessage []).verb then [] else [(factsOfEap (some a.about) ++ (askedForResult, memory.indicated) :: memory.now k none, none, [], [])]
  else if c == eapReaches then if !network || a.verb != (isGivenEapMessage []).verb then [] else let f := memory.now k x; [(factsOfEap (some a.about) ++ memory.factsOfAuthentication f x ++ f, x, [], [])]
  else if c == sendsAuthentication || c == sendsAuthenticationAnswer then if network != (c == sendsAuthentication) then [] else
    match p.deeds.find? fun d => d.done && d.act.verb == "sends" && let m : Message := d.act.about; if network then [some 0x56, some 0x5a, some 0x58].contains m.type || (m.type == some 0x5d && (m.eap.map eapKind) == some eapSuccess) else m.type == some 0x57 || m.type == some 0x59 with
    | some d =>
      let x := d.act.access.getD .gpp; let m : Message := d.act.about; let c := if network then { d.memory with method := methodOf m.eap d.memory.method } else d.memory; let f := c.now d.known (some x)
      let asked := match c.running.find? (·.kind == primaryAuthentication) with | some r => ((Message.eap r.message).map factsOfEap).getD [] | none => []
      [(oneOf messageIs [authenticationRequestName, authenticationResultName, authenticationRejectName, securityCommandName, authenticationResponseName, authenticationFailureName] (m.commonName.getD "") ++ (if m.type == some 0x59 then failureCauses.map fun n => (failureIs n, octetAt m 3 == n) else [])
        ++ factsOfEap m.eap ++ (requestHadResultInd, asked.any (· == (eapHas resultInd, true))) :: (sameRand, c.repeated) :: c.factsOfAuthentication f (some x) ++ f, some x, [], (contentOfAuthentication d.known c x m).map fun (e, b) => (d.number, e, b))]
    | none => []
  else if c == getsEapOutcome then if network || a.verb != "receives" then [] else match m.eap with
    | some o => if octetAt o 0 != 3 && octetAt o 0 != 4 then [] else let f := memory.now k x; [((commandGives aun3KeyIe, m.commonIes.any (·.1 == 0x55)) :: factsOfEap (some o) ++ memory.factsOfAuthentication f x ++ f, x, [], [])]
    | none => []
  else if c == endsChallenge then
    let idle := [lowerLayerFailure, n1Released, becomesIdle].contains a
    if network || !(idle || a == expires t3516 || [some 0x5d, some 0x4d, some 0x44, some 0x42, some 0x58, some 0x4e].contains t || p.deeds.any fun d => d.done && d.act.verb == (enters "").verb && (isSubstate d.act.value || d.act.value == deregistered || d.act.value == nullState)) then [] else as [(goesIdle, idle), (holdsRand, memory.rand.isSome)] x []
  else if a == c then let f := memory.now k x a.about; [(memory.factsOfAuthentication f x ++ f, x, a.about, [])] else []

/-- The watches of the rules of these procedures: one situation for each deed after the cause that is one of `about`, whatever its access; `[]` stands for all deeds. -/
def commonAbout (about : List Act) (side : Act) (c : Act) (es : List Event) : List (Nat × Step c) :=
  let about := about.eraseDups; let wanted (d : Act) : Bool := about.isEmpty || about.contains d || (d.access.isSome && about.contains { d with access := none }); let awaited := commonExpected.filter wanted
  (nodesOf side es).flatMap fun l => (piecesFrom {} {} none (aheadOf l)).flatMap fun p => (p.happening c).flatMap fun (f, x, slice, more) =>
    (more ++ p.deedsOf awaited x slice).filterMap fun (n, d, b) => if wanted d then some (n, { facts := f, deed := d, done := b }) else none
def commonSteps := commonAbout []
/-- The same at the UE and at the network. -/
def commonOnBoth (l : List Act) (c : Act) (es : List Event) : List (Nat × Step c) := commonAbout l isUe c es ++ commonAbout l isNetwork c es
/-- The same at the EAP servers; at every node. -/
def onServers (l : List Act) (c : Act) (es : List Event) : List (Nat × Step c) := commonAbout l isAusf c es ++ commonAbout l isAaaServer c es
def onAllNodes (l : List Act) (c : Act) (es : List Event) : List (Nat × Step c) := commonOnBoth l c es ++ onServers l c es

/-- The situation is none of these cases: in each of them, something that has to be so is known not to be, or the contrary. -/
abbrev Step.outside {c : Act} {p : Part} (x : Step c p) (cases : List (List Act × List Act)) : Prop := ∀ r ∈ cases, (∃ a ∈ r.1, x.isNot a) ∨ ∃ a ∈ r.2, x.is a

end FiveG.Nas
