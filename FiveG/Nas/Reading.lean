import FiveG.Nas.Events
import Std.Data.TreeMap

/-! How a course of events is read: what a message says, what is known of a node when something happens, and the situations that the watches of NAS find. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## What a message says -/

def octetAt (o : Octets) (i : Nat) : Nat := (o.getD i 0).toNat
/-- The message type of a 5GMM message (24.501 9.7). `none`: it is not one, or it is cut before its type. -/
def Message.type (m : Message) : Option Nat := match m with | 0x7e :: _ :: t :: _ => some t.toNat | _ => none

/-- The optional IEs, each with its IEI and its contents without length. IEI 0x80 and above: one octet, format TV; 0x58: two octets, format TV; 0x70 to 0x7f: TLV-E; the others: TLV. An IE that is cut has 256 instead of its IEI. `fuel` is any number not below the number of octets. -/
def optionalIes : Nat → Octets → List (Nat × Octets)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, i :: r =>
    let take (header length : Nat) : List (Nat × Octets) :=
      if r.length < header + length then [(256, i :: r)] else (i.toNat, (r.drop header).take length) :: optionalIes fuel (r.drop (header + length))
    if i ≥ 0x80 then ((i.toNat / 16) * 16, [i % 16]) :: optionalIes fuel r
    else if i = 0x58 then take 0 1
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
def Message.ies (m : Message) : List (Nat × Octets) :=
  let r := if m.type = some 0x47 then m.drop 4 else (m.drop 6).drop (octetAt m 4 * 256 + octetAt m 5)
  optionalIes r.length r
def Message.ie (m : Message) (iei : Nat) : Option Octets := m.ies.lookup iei
/-- The whole message: the one in the NAS message container if there is one, else the message itself (24.501 4.4.6). -/
def Message.entire (m : Message) : Message := match m.ie 0x71 with
  | some c => if Message.type c = m.type then c else m
  | none => m
def Message.cause (m : Message) : Option Nat := (m.ie 0x58).map (octetAt · 0)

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
/-- The rejected S-NSSAIs of a DEREGISTRATION REQUEST, in either IE. The first eight count. -/
def Message.rejected (m : Message) : List RejectedSlice :=
  (match m.ie 0x6d with | some o => (rejectedFrom none 8 o).1 | none => []) ++ m.extendedRejected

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

def factsOfNetworkRequest (m : Message) : Facts :=
  let c := m.cause; let ies := m.ies.map (·.1)
  (match c with | some n => [(causeIs n, true)] | none => []) ++ Access.all.map (fun x => (requestFor x, m.accesses.contains x)) ++ (asksReregistration, m.reregister) :: networkIeis.map (fun i => (carries i, ies.contains i))
    ++ [(backOffUsable, match m.ie 0x5f with | some [v] => !timerIsZero v.toNat && !timerIsDeactivated v.toNat | _ => false)]
def factsOfUeRequest (m : Message) : Facts := (asksSwitchOff, m.switchOff) :: Access.all.map (fun x => (requestFor x, m.accesses.contains x))
def factsOfRequest (m : Message) : Facts := if m.type = some 0x47 then factsOfNetworkRequest m else factsOfUeRequest m

/-- What the reader of a course of events remembers of a node. `own`: the DEREGISTRATION REQUEST of its own procedure while it is under way; `peer`: the one of the other side, not yet accepted. `reason`: why the node de-registers. `expiries`: of T3521 or T3522 since its request.
`due`: the accesses for which a re-registration is due; `released`: the connection was released since. `again`: a de-registration aborted because of the TAI is to be initiated again. `suci`: the SUCI stored. `uas`: UAS services were refused. `former`: what was known of the PDU sessions when a re-registration was asked.
From: none, it is the memory of the reader of a course of events -/
structure Knowledge where
  facts : Facts := usually ++ timers.map fun t => (runs t, false)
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

def Knowledge.is (k : Knowledge) (a : Act) : Bool := k.facts.lookup a == some true

/-- All that is known of the node itself. -/
def Knowledge.all (k : Knowledge) : Facts :=
  (match k.own with
    | some m => [(underWay, true), (ownSwitchOff, m.type != some 0x47 && m.switchOff)] ++ Access.all.map (fun x => (ownFor x, m.accesses.contains x)) ++ (match m.cause with | some n => [(ownCauseIs n, true)] | none => []) ++ factsOfRequest m
    | none => [(underWay, false)])
  ++ [(peerUnderWay, k.peer.isSome), (connectionReleased, k.released), (deregistrationDue, k.again), (uasRefused, k.uas), (hasEmergency, k.facts.any fun (a, b) => b && a.name == emergencySession.name)] ++ Access.all.map (fun x => (reregistrationDue x, k.due.contains x)) ++ k.facts

def Knowledge.leave (k : Knowledge) (l : List Access) : Knowledge := { k with facts := l.foldl (fun f x => (f.put (registered x) false).put (registering x) false) k.facts }

/-- 5GMM causes after which a mobility or periodic registration takes over from the network-initiated procedure (24.501 5.5.2.3.5 e). -/
def causesThatYield : List Nat := [11, 12, 13, 15, 62, 74, 75, 78]
/-- A SUCI in a message, if its identity is one. -/
def Message.suci (m : Message) : Option Octets := if (m.type = some 0x45 || m.type = some 0x41) && octetAt m.identity 0 % 8 == 1 then some m.identity else none

/-- What a cause changes in what is known, once the node has done what 24.501 prescribes. -/
def Knowledge.afterCause (k : Knowledge) (a : Act) : Knowledge :=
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
  match a.verb with
  | "starts" | "starts with the received value" | "starts with its own value" => { k with facts := k.facts.put ((runs a.name).of a.about) true }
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
  | .fact => { k with facts := k.facts.put a true, suci := if a.name == (storedSuciIs []).name then some a.about else k.suci }
  | .noFact => { k with facts := k.facts.put a false }
  | _ => k

/-! ## What a rule can ask of a message or a cause -/

def ueRequestName := "DEREGISTRATION REQUEST of the UE"
def networkRequestName := "DEREGISTRATION REQUEST of the network"
def networkAcceptName := "DEREGISTRATION ACCEPT of the network"
def ueAcceptName := "DEREGISTRATION ACCEPT of the UE"
def registrationRequestName := "REGISTRATION REQUEST"

/-- Deed: the node sends this kind of message, now. `comesToSend`: now, or before the next `settles`. `sendsAgain`: it sends once more the very message of its own procedure. -/
def sendsKind (kind : String) : Act := { verb := "sends the message", name := kind }
def comesToSend (kind : String) : Act := { verb := "comes to send the message", name := kind }
def sendsAgain (kind : String) : Act := { verb := "sends again the message", name := kind }
/-- A DEREGISTRATION REQUEST of the network with this 5GMM cause; a REGISTRATION REQUEST for "initial registration", or "mobility registration updating". For an access, add `.over`: the one over which the REGISTRATION REQUEST goes, one that the DEREGISTRATION REQUEST of the network is for. -/
def withCause (a : Act) (n : Nat) : Act := { a with about := [n.toUInt8] }
def initial (a : Act) : Act := { a with value := "initial registration" }
def mobility (a : Act) : Act := { a with value := "mobility registration updating" }

/-- Cause: the node gets this kind of message. -/
def gets (kind : String) : Act := { verb := "gets the message", name := kind }
/-- Cause: the UE gets a DEREGISTRATION REQUEST while its own procedure for switch off is under way. In all the other causes about this message, it is not. -/
def getsWhileSwitchingOff : Act := { verb := "gets DEREGISTRATION REQUEST while switching off" }
/-- Cause: the UE gets a DEREGISTRATION REQUEST with "re-registration not required" and one of these 5GMM causes. `[]`: with any, or with none. -/
def refused (causes : List Nat) : Act := { verb := "gets DEREGISTRATION REQUEST without re-registration", about := causes.map (·.toUInt8) }
/-- Cause: the UE gets a message used in a 5GMM common procedure; the network gets SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. -/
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
/-- Any cause. -/
def whatever : Act := { verb := "whatever happens" }

def commonTypes : List Nat := [0x54, 0x56, 0x58, 0x5a, 0x5b, 0x5d, 0x68, 0x50, 0x52]

/-- The facts that the message received adds, if this cause is `c`. -/
def causeFacts (c : Act) (k : Knowledge) (a : Act) : Option Facts :=
  if c == whatever then some [] else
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
    else if c.verb == (refused []).verb && !Message.reregister m && (c.about == [] || (Message.cause m).any fun n => n.toUInt8 ∈ c.about) then some (way ++ factsOfNetworkRequest m) else none
  | some 0x46 => if c == gets networkAcceptName || (c == ueCompletes && k.own.isSome) then some way else none
  | some 0x45 => if c == gets ueRequestName then some (way ++ factsOfUeRequest m) else none
  | some 0x48 => if c == gets ueAcceptName then some way else none
  | some 0x41 => if c == gets registrationRequestName then some ((registrationType (octetAt m 3 % 8), true) :: way) else none
  | some t =>
    if c == getsServiceRequest && (t == 0x4c || t == 0x4f) then some way
    else if c == getsCommon && commonTypes.contains t then some ([(isConfigurationUpdate, t == 0x54), (isServiceLevelAa, t == 0x68 && octetAt m 3 % 16 == 9)] ++ way) else none
  | none => none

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
    any :: (if r == any then [] else [r]) ++ match x with | some x => [r.over x] | none => []
  | _ => []

/-- The answers that show that a message was not ignored. -/
def answersTo (type : Nat) : List Nat := match type with
  | 0x56 => [0x57, 0x59] | 0x5b => [0x5c] | 0x5d => [0x5e, 0x5f] | 0x54 => [0x55] | 0x50 => [0x51] | 0x47 => [0x48] | 0x41 => [0x42, 0x44] | _ => []

/-- The messages that a rule may expect: they are said to be omitted once `settles` comes without them. -/
def expected : List Act :=
  let r := sendsKind registrationRequestName
  [sendsKind ueRequestName, sendsKind networkRequestName, sendsKind networkAcceptName, sendsKind ueAcceptName, r, initial r, mobility r] ++ Access.all.map (initial r).over ++ Access.all.map (sendsKind networkRequestName).over ++ [15, 74, 75, 76].map (withCause (sendsKind networkRequestName))

/-- One of several values that exclude each other: these are the others. The states of 24.501 5.1.3, the update statuses. -/
def rivals (verb : String) : List String :=
  if verb == (enters "").verb then states else if verb == (setsUpdateStatus "").verb then ["5U1 UPDATED", notUpdated, roamingNotAllowed] else if verb == (setsEpsStatus "").verb then ["EU1 UPDATED", epsNotUpdated, epsRoamingNotAllowed] else []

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

/-- The UE attempts to use an S-NSSAI that a DEREGISTRATION REQUEST rejected. `why`: the cause value of the rejection. `sameAccess`: over the access through which the request came. `since`: what happened in between. The PLMN or SNPN is the same.
From: 24.501 5.5.2.3.2 -/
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

/-- A cause with all that the node does before the next one. `before`, `after`: what is known before and after the cause. `ahead`: the kinds of messages that it sends before the next `settles`; `closed`: this `settles` comes, and before it no message of the other side and no indication that could change what is due.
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
    | .deed => if a.verb == "sends" then (done, (kindsSent {} a.access a.about).foldl (fun l b => if b ∈ l then l else b :: l) sent, closed) else (done, sent, closed)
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

/-- The deeds of a moment that are about the node as a whole, done or omitted. -/
def Moment.whole (m : Moment) : List (Nat × Act × Bool) :=
  let own := m.deeds.flatMap fun (n, b, a) =>
    if a.verb == "sends" then
      (kindsSent m.after a.access a.about).map (n, ·, b) ++ (match m.cause.verb == "receives", Message.type m.cause.about, Message.type a.about with
        | true, some t, some u => if b && u ∈ answersTo t then [(n, ignores theMessage, false)] else []
        | _, _, _ => [])
        ++ (if b && m.after.own.any fun o => Message.type o == Message.type a.about && o != a.about then (kindsSent {} a.access a.about).take 1 |>.map fun d => (n, sendsAgain d.name, false) else [])
    else if a.about != [] then [] else
      (n, a, b) :: (if b && a.verb == (enters "").verb && isSubstate a.value then [(n, { a with value := deregistered }, true)] else [])
  let chosen := own.foldl (fun l (_, a, b) => if b && !(rivals a.verb).isEmpty && !l.contains a then a :: l else l) []
  let others := own.flatMap fun (n, a, b) => if !b then [] else
    ((rivals a.verb).filter fun v => !(a.value == deregistered && isSubstate v) && !chosen.contains { a with value := v }).map fun v => (n, { a with value := v }, false)
  let later (a : Act) : Act := { a with verb := (comesToSend "").verb }
  own ++ others ++ m.ahead.map (fun a => (m.number, later a, true)) ++ if m.closed then (expected.filter (· ∉ m.ahead)).map (fun a => (m.number, later a, false)) else []

/-- What is known when `c` happens, if it happens in this moment: as its cause, or as a deed. -/
def Moment.known (m : Moment) (c : Act) : List Facts :=
  (match causeFacts c m.before m.cause with | some f => [f ++ m.before.all] | none => []) ++
  -- if it did `c` several times, the last one counts
  (m.deeds.findSome? fun (_, b, a) =>
    if !b then none else if a.verb == "sends" then
      if (c == ueCompletes && Message.type a.about == some 0x45 && Message.switchOff a.about) || c ∈ kindsSent m.after a.access a.about then
        some ((if Message.type a.about = some 0x45 || Message.type a.about = some 0x47 then factsOfRequest a.about else []) ++ Access.all.map (fun x => (over x, a.access == some x)) ++ m.after.all) else none
    else if a == c then some m.after.all else none).toList

/-- The PDU sessions, S-NSSAIs or TAIs that a moment is about, each with what is known of it. -/
def Moment.things (m : Moment) (p : Part) : List (Octets × Facts) := match p with
  | .whole => []
  | .session =>
    let f := if m.cause.name == (registrationSucceeds .gpp).name then m.before.former else m.before.facts
    ((f.filterMap fun (a, b) => if b && a.verb == "is" && a.name == (sessionOn .gpp).name then some a.about else none).eraseDups).map fun i =>
      (i, f.filterMap fun (a, b) => if a.about == i then some ({ a with about := [] }, b) else none)
  | .slice =>
    if m.cause.verb == "receives" then (Message.rejected m.cause.about).map fun s =>
      (s.slice, [(rejectedWhy s.why, true), (backOffGiven, s.backOff.isSome), (backOffZero, s.backOff.any timerIsZero), (backOffDeactivated, s.backOff.any timerIsDeactivated)]
        ++ m.before.facts.filterMap fun (a, b) => if a.about == s.slice then some ({ a with about := [] }, b) else none)
    else if m.cause.about == [] then [] else [(m.cause.about, [])]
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
  let known := if p == .slice && m.cause.verb != "receives" then if { m.cause with about := [] } == c then [m.before.all] else [] else m.known c
  if known.isEmpty then [] else match p with
  | .whole => let deeds := m.whole; known.flatMap fun f => deeds.map fun (n, d, b) => (n, ⟨f, m.why, d, b⟩)
  | _ => (m.things p).flatMap fun (i, own) => known.flatMap fun f =>
      m.deeds.filterMap fun (n, b, d) => if d.about == i && d.verb != "sends" then some (n, ⟨own ++ f, m.why, { d with about := [] }, b⟩) else none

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

/-- An S-NSSAI rejected by a DEREGISTRATION REQUEST. `at_`: the number of the event; `gone`: it was taken out of the rejected NSSAI, or its T3526 expired.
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
    else if s == .cause && a.verb == "receives" && Message.type a.about == some 0x47 && !off then
      let new := (Message.rejected a.about).filterMap fun x => if x.why == 3 && x.backOff.any timerIsZero then none else some (⟨x.slice, x.why, a.access, n, false⟩ : RejectionKept)
      rejectedUsesFrom last (new ++ kept.filter fun k => !new.any fun x => x.slice == k.slice && x.why == k.why) off r
    else if (s == .deed && a.verb == (removesRejected "").verb) || (s == .cause && a.verb == "expires" && a.name == t3526) then rejectedUsesFrom last (kept.map fun k => if k.slice == a.about then { k with gone := true } else k) off r
    else if s == .deed && a.verb == (attemptsToUse .gpp).verb then
      (kept.filterMap fun k => if k.slice == a.about then some (n, ⟨k.why, a.access == k.access, (if k.gone then [removesRejected ""] else []) ++ endedAfter last k.at_⟩) else none) ++ rejectedUsesFrom last kept off r
    else if s == .deed && a.verb == "sends" && Message.type a.about == some 0x45 then rejectedUsesFrom last kept (Message.switchOff a.about) r
    else rejectedUsesFrom last kept off r
def rejectedUses (es : List Event) : List (Nat × RejectedSliceUse) := (nodesOf isUe es).flatMap (rejectedUsesFrom [] [] false)

/-- A de-registration message as it is written. `byUe`: a UE sends it, or else the network.
From: 24.501 8.2.12.1, 24.501 8.2.13.1, 24.501 8.2.14.1, 24.501 8.2.15.1 -/
structure WrittenMessage where
  byUe : Bool
  octets : Octets
deriving DecidableEq
def writtenMessages (es : List Event) : List (Nat × WrittenMessage) :=
  let of (side : Act) (b : Bool) := (nodesOf side es).flatMap fun l => l.filterMap fun (n, _, s, a) =>
    if s == .deed && a.verb == "sends" && [0x45, 0x46, 0x47, 0x48].contains ((Message.type a.about).getD 0) then some (n, (⟨b, a.about⟩ : WrittenMessage)) else none
  of isUe true ++ of isNetwork false

end FiveG.Nas
