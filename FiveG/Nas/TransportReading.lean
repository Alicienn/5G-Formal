import FiveG.Nas.CommonReading

/-! How the situations of the NAS transport procedures (24.501 5.4.5, 8.2.10, 8.2.11) are read from a course of events. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-! ## What a message has -/

def Message.transportKind (m : Message) : Nat := octetAt m 3 % 16
def Message.transportPayload (m : Message) : Message := (m.drop 6).take (octetAt m 4 * 256 + octetAt m 5)
/-- The PDU session ID IE and the Old PDU session ID IE, `[]` when absent. -/
def Message.sessionIe (m : Message) : Octets := (m.commonIes.lookup 0x12).getD []
def Message.oldSessionIe (m : Message) : Octets := (m.commonIes.lookup 0x59).getD []
/-- The 5GMM causes that the network-initiated NAS transport names; those of 5.4.5.3.3 g) and l). -/
def transportCauses : List Nat := [22, 28, 65, 67, 69, 78, 79, 90, 91, 92, 94]
def smCauses : List Nat := [22, 28, 65, 67, 69, 78, 90, 91, 92, 79]
def ciotCauses : List Nat := [22, 67, 69, 90]

/-- What an UL or DL NAS TRANSPORT has, as facts. -/
def transportContent (m : Message) : Facts :=
  let ies := m.commonIes; let p := m.transportPayload; let t := m.transportKind
  let has (i : Nat) : Bool := ies.any (·.1 == i)
  let first (i : Nat) : Nat := ((ies.lookup i).map (octetAt · 0)).getD 0
  let ul := m.type == some 0x67
  payloadTypes.map (fun (n, k) => (payloadIs k, n == t)) ++ (if ul then ulIes else dlIes).map (fun (i, e) => (hasIe e, has i))
  ++ if ul then requestTypes.map (fun (n, r) => (requestIs r, has 0x80 && first 0x80 % 8 == n)) ++ [(raiDdxIs 1, has 0xf0 && first 0xf0 % 4 == 1), (raiDdxIs 2, has 0xf0 && first 0xf0 % 4 == 2), (pruRelated, has 0x90 && first 0x90 % 2 == 1)]
      ++ [0xc1, 0xc9].map (fun x => (carriesSm (smName x), t == 1 && p.isSm && octetAt p 3 == x))
    else
      let c : Option Nat := (ies.lookup 0x58).map (octetAt · 0)
      transportCauses.map (fun n => (dlCauseIs n, c == some n)) ++ [(otherSmCause, c.any fun n => !smCauses.contains n), (otherCiotCause, c.any fun n => !ciotCauses.contains n)]
      ++ (if t == 4 then [(sorAckAsked, octetAt p 0 % 2 == 0 && octetAt p 0 / 8 % 2 == 1), (sorPlmnList, octetAt p 0 / 4 % 2 == 1), (sorListGiven, octetAt p 0 / 2 % 2 == 1)] else [])
      ++ (if t == 6 then [(upuAckAsked, octetAt p 0 / 2 % 2 == 1), (upuRegAsked, octetAt p 0 / 4 % 2 == 1)] else [])

/-- What an UL NAS TRANSPORT sent over `x` has, as deeds. -/
def ulContent (x : Option Access) (m : Message) : List (Act × Bool) :=
  let ies := m.commonIes; let p := m.transportPayload; let t := m.transportKind
  let has (i : Nat) : Bool := ies.any (·.1 == i)
  let first (i : Nat) : Nat := ((ies.lookup i).map (octetAt · 0)).getD 0
  (ulSent, true) :: (match x with | some y => [(ulSent.over y, true)] | none => [])
  ++ payloadTypes.map (fun (n, k) => (ulCarries k, n == t)) ++ ulIes.map (fun (i, e) => (ulIncludes e, has i)) ++ [(ulIncludes mappedSliceIe, has 0x22 && [2, 5, 8].contains ((ies.lookup 0x22).getD []).length)]
  ++ requestTypes.map (fun (n, r) => (ulRequests r, has 0x80 && first 0x80 % 8 == n))
  ++ [(ulHolds smInPayload, p.isSm), (ulHolds pruBit, has 0x90 && first 0x90 % 2 == 1), (ulHolds napsBit, has 0x4e && first 0x4e % 2 == 1)]
  ++ (if p.isSm then [(ulHolds itsSessionId, ies.lookup 0x12 == some [p.getD 1 0])] else [])
  ++ (if t == 4 then [(ulHolds sorAcknowledgement, octetAt p 0 % 2 == 1), (ulHolds mssiBit, octetAt p 0 / 2 % 2 == 1), (ulHolds mssnpnsiBit, octetAt p 0 / 4 % 2 == 1), (ulHolds mssnpnsilsBit, octetAt p 0 / 8 % 2 == 1)] else [])
  ++ (if t == 6 then [(ulHolds upuAcknowledgement, octetAt p 0 % 2 == 1), (ulHolds uhpBit, octetAt p 0 / 2 % 2 == 1)] else [])

/-- What a DL NAS TRANSPORT sent over `x` has, as deeds; `returned`: the UL NAS TRANSPORT whose payload it may bring back. -/
def dlContent (x : Option Access) (m : Message) (returned : Option Message) : List (Act × Bool) :=
  let ies := m.commonIes; let p := m.transportPayload; let t := m.transportKind
  let c : Option Nat := (ies.lookup 0x58).map (octetAt · 0)
  (dlSent, true) :: (match x with | some y => [(dlSent.over y, true)] | none => [])
  ++ payloadTypes.map (fun (n, k) => (dlCarries k, n == t)) ++ dlIes.map (fun (i, e) => (dlIncludes e, ies.any (·.1 == i))) ++ transportCauses.map (fun n => (dlCause n, c == some n)) ++ [(dlCauseAmong [22, 67, 69], c.any [22, 67, 69].contains)]
  ++ [(dlHolds smInPayload, p.isSm)] ++ (if p.isSm then [(dlHolds itsSessionId, ies.lookup 0x12 == some [p.getD 1 0])] else [])
  ++ match returned with | some u => [(dlHolds returnedPayload, u.transportPayload == p && u.transportKind == t)] | none => []

/-- The verbs of what a message sent has: when the node settles without sending one, each such deed asked for is not done. -/
def ulVerbs : List String := [ulSent.verb, (ulCarries "").verb, (ulIncludes "").verb, (ulRequests "").verb, (ulHolds "").verb]
def dlVerbs : List String := [dlSent.verb, (dlCarries "").verb, (dlIncludes "").verb, (dlCause 0).verb, (dlCauseAmong []).verb, (dlHolds "").verb]
/-- The reasons for sending back that the abnormal cases give together. -/
def backGroups : List (List String) := [[backE, backF], [backE, backF, backH4]]

/-! ## Pieces -/

/-- What a deed changes in what the AMF knows of the PDU session routing contexts. -/
def madeBy (a : Act) : Facts :=
  if a.verb == (stores "").verb && a.name == routingContextItem then [(routingContext.of a.about, true)]
  else if a.verb == (stores "").verb && a.name == emergencyItem then [(emergencyRouting.of a.about, true)]
  else if a.verb == (performs "").verb && a.name == localRelease then [(routingContext.of a.about, false), (emergencyRouting.of a.about, false)] else []

/-- A cause and the deeds of the node before the next one, the last deed first; what is known when the cause comes. `own`: what earlier deeds made true or false (`madeBy`); `pending`: the kind of the payload that the UE is still to send.
From: none, it says how a course of events is cut into pieces -/
structure TransportPiece where
  number : Nat
  cause : Act
  known : Knowledge
  own : Facts
  pending : Option String
  ahead : Ahead
  deeds : List (Nat × Bool × Act) := []

def transportPieces (k : Knowledge) (own : Facts) (pending : Option String) (now : Option TransportPiece) : List (Said × Ahead) → List TransportPiece
  | [] => now.toList
  | ((n, _, s, a), ahead) :: r =>
    let next := k.hear s a
    match s with
    | .cause =>
      let later := if a.verb == (isToTransport "").verb then some a.name else pending
      now.toList ++ transportPieces next own later (some ⟨n, a, k, own, pending, ahead, []⟩) r
    | .deed | .omission =>
      let done := s == .deed
      let own' := if done then (madeBy a).foldl (fun f (b, v) => f.put b v) own else own
      let later := if done && ((a.verb == "sends" && Message.type a.about == some 0x67) || a == aborts transportProcedure) then none else pending
      let p := now.getD ⟨n, unrecorded, k, own, pending, ahead, []⟩
      transportPieces next own' later (some { p with deeds := (n, done, a) :: p.deeds }) r
    | _ => transportPieces next own pending now r

/-- Facts about the PDU session `id` count as facts without one; whether the old PDU session ID has a routing context; whether another PDU session ID has one of an emergency PDU session. -/
def sessionFacts (f : Facts) (id old : Octets) : Facts :=
  (if id == [] then [] else f.filterMap fun (a, b) => if a.about == id then some ({ a with about := [] }, b) else none)
  ++ (if old == [] then [] else [(oldRouting, f.lookup (routingContext.of old) == some true)])
  ++ [(otherEmergencyRouting, f.any fun (a, b) => b && a.verb == emergencyRouting.verb && a.name == emergencyRouting.name && a.about != id && a.about != [])]

/-- The deeds said of the piece, about no PDU session or about `id`. -/
def TransportPiece.ownDeeds (p : TransportPiece) (id : Octets) : List (Nat × Act × Bool) :=
  p.deeds.filterMap fun (n, b, a) => if a.verb == "sends" then none else if a.about == [] || a.about == id then some (n, { a with about := [] }, b) else none

/-- The causes of the situations of these procedures: the UE sends an UL NAS TRANSPORT, or is to send one; the AMF receives one; the AMF sends a DL NAS TRANSPORT, or is to send one; the UE receives one; the access attempt is barred while an UL NAS TRANSPORT is still to be sent; something frees it; its transmission fails; the RRC connection is suspended while it is still to be sent. -/
def ulAtUe : Act := { verb := "sends or is to send an UL NAS TRANSPORT, at the UE" }
def ulAtAmf : Act := { verb := "receives an UL NAS TRANSPORT, at the AMF" }
def dlAtAmf : Act := { verb := "sends or is to send a DL NAS TRANSPORT, at the AMF" }
def dlAtUe : Act := { verb := "receives a DL NAS TRANSPORT, at the UE" }
def transportBarred : Act := { verb := "is barred while an UL NAS TRANSPORT is to be sent" }
def transportFreed : Act := { verb := "is freed to send the UL NAS TRANSPORT still to send" }
def transportFails : Act := { verb := "fails to transmit the UL NAS TRANSPORT" }
def transportSuspended : Act := { verb := "has its RRC connection suspended while an UL NAS TRANSPORT is to be sent" }

/-- The situations of a piece for the cause `c`: their facts, the PDU session concerned and the deeds that come from the messages sent. `about`: the deeds asked for. -/
def TransportPiece.happening (about : List Act) (c : Act) (p : TransportPiece) : List (Facts × Octets × List (Nat × Act × Bool)) :=
  let k := p.known; let a := p.cause; let network := k.is isNetwork
  let base (id old : Octets) : Facts := sessionFacts (p.own ++ k.facts) id old ++ p.own ++ k.all
  let inOrder := p.deeds.reverse
  let sent (t : Nat) := inOrder.filter fun (_, b, d) => b && d.verb == "sends" && Message.type d.about == some t
  let others : List (Nat × Act × Bool) := inOrder.flatMap fun (n, b, d) => if b && d.verb == "sends" then (comesAs d.access d.about).map (n, ·, true) else []
  let missing (verbs : List String) : List (Nat × Act × Bool) := if p.ahead.closed then about.filterMap fun d => if verbs.contains d.verb then some (p.number, d, false) else none else []
  let backs : List (Nat × Act × Bool) := backGroups.filterMap fun g =>
    if p.deeds.any (fun (_, b, d) => b && d.verb == (sendsBack "").verb && g.contains d.value) then some (p.number, sendsBackFor g, true)
    else if p.ahead.closed || g.all (fun r => p.deeds.any fun (_, b, d) => !b && d == sendsBack r) then some (p.number, sendsBackFor g, false) else none
  let ulOf (l : List (Nat × Bool × Act)) : List (Nat × Act × Bool) := match l with
    | (n, _, d) :: _ => (ulContent d.access d.about).map fun (e, b) => (n, e, b)
    | [] => missing ulVerbs
  if c == ulAtUe then
    if network then [] else
    let trigger := if a.verb == (isToTransport "").verb then oneOf toCarry (payloadTypes.map (·.2)) a.name else []
    match sent 0x67 with
    | (n, _, d) :: _ => let m : Message := d.about; [(trigger ++ transportContent m ++ base m.sessionIe [], m.sessionIe, (ulContent d.access m).map fun (e, b) => (n, e, b))]
    | [] => if trigger == [] then [] else [(trigger ++ base [] [], [], missing ulVerbs)]
  else if c == ulAtAmf then
    if !network || a.verb != "receives" || Message.type a.about != some 0x67 then [] else
    let m : Message := a.about
    let dl := match sent 0x68 with | (n, _, d) :: _ => (dlContent d.access d.about (some m)).map fun (e, b) => (n, e, b) | [] => missing dlVerbs
    [(transportContent m ++ base m.sessionIe m.oldSessionIe, m.sessionIe, dl ++ backs)]
  else if c == dlAtUe then
    if network || a.verb != "receives" || Message.type a.about != some 0x68 then [] else
    let m : Message := a.about
    [(transportContent m ++ (Access.all.map fun x => (over x, a.access == some x)) ++ base m.sessionIe [], m.sessionIe, ulOf (sent 0x67) ++ others)]
  else if c == dlAtAmf then
    if !network then [] else
    let start : Option String := if a.verb == (isGivenForUe "").verb then some a.name else none
    let returned : Option Message := if a.verb == "receives" && Message.type a.about == some 0x67 then some a.about else none
    let caseFacts (w : Option String) : Facts := match w with | some v => oneOf dlCaseIs (dlOrigins ++ returnReasons) v | none => []
    let walk := inOrder.foldl (fun (acc : Option String × List (Facts × Octets × List (Nat × Act × Bool))) (n, b, d) =>
      if b && d.verb == (sendsBack "").verb then (some d.value, acc.2)
      else if b && d.verb == "sends" && Message.type d.about == some 0x68 then
        let m : Message := d.about
        (acc.1, acc.2 ++ [(caseFacts acc.1 ++ transportContent m ++ base m.sessionIe [], m.sessionIe, (dlContent d.access m returned).map fun (e, v) => (n, e, v))])
      else acc) (start, [])
    if walk.2.isEmpty then (if start.isSome then [(caseFacts start ++ base [] [], [], missing dlVerbs)] else []) else walk.2
  else if c == transportBarred then
    if network then [] else match p.pending with
    | some kind =>
      let category (l : List Nat) : Bool := (k.facts.any fun (b, v) => v && b.name == (accessCategory 0).name) && !l.any fun n => k.is (accessCategory n)
      let barred := if a == accessBarred then some true else if a == allBarredBut02 then some (category [0, 2]) else if a == allBarredBut0 then some (category [0]) else none
      match barred with
      | some v => [((transportBarredHere, v) :: oneOf toCarry (payloadTypes.map (·.2)) kind ++ base [] [], [], ulOf (sent 0x67))]
      | none => []
    | none => []
  else if c == transportFreed then
    if network then [] else match p.pending with
    | some kind =>
      let by_ := if a == barringAlleviated then some freedByBarring else if a == expires t3346 then some freedByT3346
        else if a == expires t3447 || p.deeds.any (fun (_, b, d) => b && d == stops t3447) then some freedByT3447 else if a.name == (registrationSucceeds .gpp).name then some freedByUpdate else none
      match by_ with
      | some w => [(oneOf freedBy [freedByUpdate, freedByT3447, freedByT3346, freedByBarring] w ++ oneOf toCarry (payloadTypes.map (·.2)) kind ++ base [] [], [], ulOf (sent 0x67))]
      | none => []
    | none => []
  else if c == transportFails then if network || a != transportNotTransmitted then [] else [(base [] [], [], others)]
  else if c == transportSuspended then if network || a != rrcSuspended || p.pending.isNone then [] else [(base [] [], [], [])]
  else if c == endsT3346 then if network || a.verb != "receives" || Message.type a.about != some 0x68 then [] else [(base [] [], [], [])]
  else if a == c then [(base [] [], [], [])] else []

/-- The watches of the rules of these procedures: one situation for each deed that is one of `about`; `[]` stands for all deeds. -/
def transportAbout (about : List Act) (side : Act) (c : Act) (es : List Event) : List (Nat × Step c) :=
  let about := about.eraseDups; let wanted (d : Act) : Bool := about.isEmpty || about.contains d
  (nodesOf side es).flatMap fun l => (transportPieces {} [] none none (aheadOf l)).flatMap fun p => (p.happening about c).flatMap fun (f, id, more) =>
    (more ++ p.ownDeeds id).filterMap fun (n, d, b) => if wanted d then some (n, { facts := f, deed := d, done := b }) else none

end FiveG.Nas
