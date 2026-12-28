import FiveG.Pfcp.Message

/-! How PFCP messages, and what the nodes knew when they sent them, are found in events. Only the watches use this file. -/
namespace FiveG.Pfcp

/-- One PFCP message seen on its way; `after` is what follows it in the same UDP packet.
From: none, it is what a capture shows -/
structure Passed where
  number : Nat
  src : String
  dst : String
  message : Message
  after : List UInt8

/-- Octets cut into fields, for a header of `h` octets. A SEID is only there when the header has room for it. -/
def cut (h : Nat) (os : List UInt8) : Message :=
  let s := if 16 ≤ h then 8 else 0
  ⟨[(Part.flags, os.take 1), (.type, (os.drop 1).take 1), (.length, (os.drop 2).take 2), (.seid, (os.drop 4).take s),
    (.sequence, (os.drop (4 + s)).take 3), (.last, (os.drop (7 + s)).take (h - 7 - s)), (.elements, os.drop h)].filter fun p => !p.2.isEmpty⟩

/-- Cut as the S flag says. -/
def cutByFlag (os : List UInt8) : Message := cut (if (os.getD 0 0).toNat % 2 = 1 then 16 else 8) os

/-- The octets are information elements from the first to the last. Type 0 is reserved. `fuel` bounds the walk. -/
def elementsFit : Nat → List UInt8 → Bool
  | 0, os => os.isEmpty
  | fuel + 1, os => os.isEmpty || (4 ≤ os.length && number (os.take 2) != 0 && elementsFit fuel (os.drop (4 + number ((os.drop 2).take 2)))
      && 4 + number ((os.drop 2).take 2) ≤ os.length)

/-- Cut without looking at the S flag: the header ends where the rest is made of information elements. After 8 octets there was no SEID, after 16 there was one.
When both would do, as for a heartbeat, the octets do not tell: `none`. When neither does, the first other length that does is taken. -/
def cutByElements (os : List UInt8) : Option Message :=
  let ends (h : Nat) : Bool := h ≤ os.length && elementsFit os.length (os.drop h)
  match ends 8, ends 16 with
  | true, false => some (cut 8 os)
  | false, true => some (cut 16 os)
  | true, true => none
  | false, false => ((List.range 21).find? fun h => 5 ≤ h && ends h).map (cut · os)

/-- The PFCP messages of one UDP packet, each with what follows it. The next one starts where the Message Length says, when the FO flag announces it;
otherwise a message goes to the end of the packet. -/
def unbundle : Nat → List UInt8 → List (List UInt8 × List UInt8)
  | 0, _ => []
  | fuel + 1, os =>
    let n := number ((os.drop 2).take 2) + 4
    if os.isEmpty then [] else if (os.getD 0 0).toNat / 4 % 2 = 1 ∧ n < os.length then (os.take n, os.drop n) :: unbundle fuel (os.drop n) else [(os, [])]

def passed (es : List Event) : List Passed :=
  es.flatMap fun
    | .packet p => if p.proto == "pfcp" then (unbundle p.data.length p.data).map fun (os, rest) => ⟨p.number, p.src, p.dst, cutByFlag os, rest⟩ else []
    | .inside .. => []

def messages (es : List Event) : List (Nat × Message) := (passed es).map fun p => (p.number, p.message)

/-- The messages whose fields can be told without the S flag. -/
def messagesByElements (es : List Event) : List (Nat × Message) :=
  (passed es).filterMap fun p => (cutByElements p.message.octets).map (p.number, ·)

/-- Each message with those that passed before it, the latest first. -/
def withPast : List Passed → List Passed → List (List Passed × Passed)
  | _, [] => []
  | past, p :: rest => (past, p) :: withPast (p :: past) rest

def history (es : List Event) : List (List Passed × Passed) := withPast [] (passed es)

/-- What a node noted inside under the name `what`, with the next message it sent. -/
def noted (what : String) : List Event → List (List UInt8 × Passed)
  | [] => []
  | .inside _ _ node w data :: rest =>
    (if w == what then (((passed rest).find? (·.src == node)).map (data, ·)).toList else []) ++ noted what rest
  | .packet _ :: rest => noted what rest

/-- `r` goes back where `q` came from, with the same sequence number. -/
def goesBack (q r : Passed) : Bool := q.src == r.dst && q.dst == r.src && q.message.sequenceNumber == r.message.sequenceNumber

def answers (q r : Passed) : Bool := goesBack q r && q.message.responseKind.any (·.value == r.message.typeValue)

/-- The request that `r` answers, with what passed before that request. -/
def requestWithPast (r : Passed) : List Passed → Option (Passed × List Passed)
  | [] => none
  | q :: past => if answers q r then some (q, past) else requestWithPast r past

def requestOf (past : List Passed) (r : Passed) : Option Passed := (requestWithPast r past).map (·.1)

/-- The response accepts its request: cause values 1 to 63. -/
def Message.accepts (m : Message) : Bool := m.cause.any fun c => 1 ≤ c && c ≤ 63

/-- A PFCP session followed in traffic: its two ends, the sequence number of the request that opened it, and the SEID that each end gave.
From: none, it is what a capture shows -/
structure SessionSeen where
  cp : String
  up : String
  opening : Option Nat
  cpSeid : Nat
  upSeid : Option Nat

/-- The sessions once `past` has passed (the latest first): opened by an establishment, given a new CP F-SEID by a modification or a report response, closed by a deletion.
An establishment request that was not answered opened nothing: a later one with the same number or the same CP F-SEID takes its place. -/
def sessionsAfter : List Passed → List SessionSeen
  | [] => []
  | p :: past =>
    let ss := sessionsAfter past
    let m := p.message
    if m.typeValue = 50 then
      match m.fseid with
      | some s => ss.filter (fun x => !(x.cp == p.src && x.up == p.dst && x.upSeid.isNone && (x.cpSeid == s || x.opening == m.sequenceNumber))) ++ [⟨p.src, p.dst, m.sequenceNumber, s, none⟩]
      | none => ss
    else
      match requestOf past p with
      | none => ss
      | some q =>
        let opened (x : SessionSeen) := x.up == p.src && x.cp == p.dst && x.opening == m.sequenceNumber && x.upSeid.isNone
        let here (x : SessionSeen) := x.up == p.src && x.upSeid.isSome && x.upSeid == q.message.seid
        let there (x : SessionSeen) := x.cp == p.src && some x.cpSeid == q.message.seid
        if m.typeValue = 51 then
          if m.accepts then ss.map fun x => if opened x then { x with upSeid := m.fseid } else x else ss.filter fun x => !opened x
        else if m.typeValue = 53 && m.accepts then ss.map fun x => if here x then { x with cpSeid := q.message.fseid.getD x.cpSeid } else x
        else if m.typeValue = 55 && m.accepts then ss.filter fun x => !here x
        else if m.typeValue = 57 && m.accepts then ss.map fun x => if there x then { x with cpSeid := m.fseid.getD x.cpSeid } else x
        else ss

/-- The SEIDs that a node gave out, one for each of its sessions, with the SEID that the other end gave. -/
def sessionsOf (node : String) (ss : List SessionSeen) : List (Nat × Option Nat) :=
  ss.filterMap fun x => if x.cp == node then some (x.cpSeid, x.upSeid) else if x.up == node then x.upSeid.map (·, some x.cpSeid) else none

/-- The association of the two nodes was set up in what passed, so that their sessions are known from the first one. -/
def associated (past : List Passed) (a b : String) : Bool :=
  past.any fun p => p.message.typeValue == 6 && p.message.accepts && (p.src == a && p.dst == b || p.src == b && p.dst == a)

/-- The mandatory IEs, at the level of the message, of the requests that set up an association (Node ID, Recovery Time Stamp)
and a session (Node ID, CP F-SEID, Create PDR, Create FAR): when one is missing, the cause that clause 7.6.6 calls for. -/
def missingMandatory (m : Message) : Option Nat :=
  let needed := if m.typeValue = 5 then [60, 96] else if m.typeValue = 50 then [60, 57, 1, 3] else []
  if needed.all fun t => (m.element t).isSome then none else some 66

end FiveG.Pfcp
