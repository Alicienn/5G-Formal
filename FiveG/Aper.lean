import FiveG.Rule

/-! What the application protocols of the RAN (E1AP, X2AP) share on the wire: a PDU is a message type and a container of information elements,
each with an identifier, a criticality and octets. Written in aligned PER, as 36.423 9.4 and 37.483 9.5 say.
Nothing is checked here: what cannot be read is `none`, so that a rule can speak about it. -/
namespace FiveG.Aper

/-- What the receiver does with an element it does not understand.
From: 36.413 10.3.2, 37.483 9.4.6, 36.423 9.3.6
Also: Assigned Criticality -/
inductive Criticality where
  | reject
  | ignore
  | notify
deriving DecidableEq

/-- Which of the messages of a procedure it is.
From: 37.483 9.3.1.1, 36.423 9.2.13
Also: Type of Message, Triggering Message -/
inductive Outcome where
  | initiating
  | successful
  | unsuccessful
deriving DecidableEq

/-- An integer whose range ends with an extension mark, `INTEGER (1..4095, ...)`, as it is written: with the bit that says `in the range`,
or with the bit that says `a value added after the mark`. `inRange n` is only what the sender claims: the octets can hold more than the range.
From: none, a notation of ASN.1 -/
inductive Number where
  | inRange (n : Nat)
  | added (octets : Nat)
deriving DecidableEq

/-- The number is one the notation `INTEGER (lo..hi, ...)` allows. -/
def Number.allowed (lo hi : Nat) : Number → Bool
  | .inRange n => decide (lo ≤ n) && decide (n ≤ hi)
  | .added _ => true

/-- An information element in a message: its criticality, and its content, `none` when the octets are not a value of its type.
From: 37.483 9.4.8, 36.423 9.3.8 -/
structure Field (α : Type) where
  criticality : Criticality
  value : Option α
deriving DecidableEq

/-- The element, if it is there, has this criticality. -/
def hasCriticality {α : Type} (f : Option (Field α)) (c : Criticality) : Bool :=
  match f with
  | none => true
  | some f => f.criticality == c

/-- The element, if it is there, can be read and its content is as said. -/
def isOk {α : Type} (f : Option (Field α)) (good : α → Bool) : Bool :=
  match f with
  | none => true
  | some f => match f.value with
    | none => false
    | some v => good v

/-- The content of an element that is there and can be read. -/
def content {α : Type} (f : Option (Field α)) : Option α := f.bind (·.value)

/-- What is left to read, and how many bits were read since the last start of an octet that counts.
From: none, a reader of octets -/
structure Bits where
  left : List Bool
  read : Nat

/-- A reader of a value: it fails, or gives the value and what is left.
From: none, a reader of octets -/
abbrev Reader (α : Type) := StateT Bits Option α

def ofOctets (l : List UInt8) : List Bool := l.flatMap fun o => [128, 64, 32, 16, 8, 4, 2, 1].map fun w => o.toNat / w % 2 == 1
def toNat (l : List Bool) : Nat := l.foldl (fun n b => 2 * n + b.toNat) 0

def bits (n : Nat) : Reader (List Bool) := fun s =>
  let t := s.left.take n
  if t.length == n then some (t, ⟨s.left.drop n, s.read + n⟩) else none
def align : Reader Unit := fun s => let n := (8 - s.read % 8) % 8; some ((), ⟨s.left.drop n, s.read + n⟩)
def nat (n : Nat) : Reader Nat := toNat <$> bits n
def flag : Reader Bool := (· == 1) <$> nat 1
def octets (n : Nat) : Reader (List Bool) := do align; bits (8 * n)

/-- A length in octets. Contents of 16384 octets or more, sent in fragments, are not read. -/
def length : Reader Nat := do
  align
  if ← flag then
    if ← flag then failure else nat 14
  else nat 7

/-- An open type, or an octet string of any size: a length and that many octets. -/
def sized : Reader (List Bool) := do let n ← length; octets n

/-- `INTEGER (lo..hi)`, for the sizes of range that need one or two octets, on a boundary (`two` says which). -/
def oneOrTwoOctets (lo : Nat) (two : Bool) : Reader Nat := do return lo + toNat (← octets (if two then 2 else 1))
/-- `INTEGER (lo..hi)` for a range of more than 65536 values, which needs up to `most` octets, 3 or 4. -/
def upToFourOctets (lo : Nat) : Reader Nat := do let n ← nat 2; return lo + toNat (← octets (n + 1))
/-- The same integer with an extension mark. -/
def extensible (r : Reader Nat) : Reader Number := do
  if ← flag then return .added (toNat (← sized)) else return .inRange (← r)

/-- An enumeration with an extension mark and `n` values before it, written on `w` bits: the index, or `none` for a value after the mark. -/
def enumerated (n w : Nat) : Reader (Option Nat) := do
  if ← flag then
    let _ ← nat 7
    return none
  let i ← nat w
  if i < n then return some i else failure

def times {α : Type} (r : Reader α) : Nat → Reader (List α)
  | 0 => return []
  | n + 1 => do let a ← r; return a :: (← times r n)

/-- The extensions of a sequence, passed over: the container `iE-Extensions` when `container` says so, and what comes after the mark. -/
def skipContainer (container : Bool) : Reader Unit := do
  if container then
    let n ← octets 2
    let _ ← times (do let _ ← octets 2; let _ ← nat 2; sized) (toNat n)
def skipAdded (added : Bool) : Reader Unit := do
  if added then
    let n ← nat 7
    let there ← bits (n + 1)
    let _ ← times sized (there.count true)

def criticality : Reader Criticality := do
  match ← nat 2 with
  | 0 => return .reject
  | 1 => return .ignore
  | 2 => return .notify
  | _ => failure

/-- An element as it travels: identifier, criticality, and the bits of its octets.
From: 37.483 9.4.8, 36.423 9.3.8 -/
structure Element where
  id : Nat
  criticality : Criticality
  value : List Bool
deriving DecidableEq

def element : Reader Element := do
  let id ← octets 2
  let c ← criticality
  return ⟨toNat id, c, ← sized⟩

/-- A message of E1AP, X2AP or S1AP before its elements are read. `code` and `outcome` are the Message Type.
From: 37.483 9.4.3, 36.423 9.3.3
Also: E1AP-PDU, X2AP-PDU, Message Type -/
structure Pdu where
  outcome : Outcome
  code : Nat
  criticality : Criticality
  elements : List Element
deriving DecidableEq

def container : Reader (List Element) := do
  let _ ← flag
  let n ← octets 2
  times element (toNat n)

def run {α : Type} (r : Reader α) (b : List Bool) : Option α :=
  match r ⟨b, 0⟩ with
  | some (a, s) => if s.left.length < 8 then some a else none
  | none => none

def pdu : Reader Pdu := do
  let o ← (do match ← nat 3 with
    | 0 => return Outcome.initiating
    | 1 => return Outcome.successful
    | 2 => return Outcome.unsuccessful
    | _ => failure)
  let code ← octets 1
  let c ← criticality
  let body ← sized
  match run container body with
  | some l => return ⟨o, toNat code, c, l⟩
  | none => failure

/-- The message these octets hold. -/
def decode (l : List UInt8) : Option Pdu := run pdu (ofOctets l)

def Element.read {α : Type} (e : Element) (r : Reader α) : Field α := ⟨e.criticality, run r e.value⟩
/-- The element with this identifier, read as `r` says. -/
def Pdu.get {α : Type} (p : Pdu) (id : Nat) (r : Reader α) : Option (Field α) := (p.elements.find? (·.id == id)).map (·.read r)
/-- The message is this one of this procedure. -/
def Pdu.is (p : Pdu) (code : Nat) (o : Outcome) : Bool := p.code == code && p.outcome == o

/-- One thing that happened, read once for all: a message of the protocol, a packet of the user plane, or something inside a node.
From: none, a view of a capture -/
inductive What where
  | message (p : Pdu)
  | gtpu (octets : List UInt8)
  | inside (what : String) (data : List UInt8)

/-- One line of a capture. `to` is empty for what happens inside a node.
From: none, a view of a capture -/
structure Step where
  proto : String
  number : Nat
  time : Nat
  node : String
  to : String
  what : What

/-- The events of a capture that concern these protocols, with those of the user plane and those inside the nodes. -/
def steps (protos : List String) (es : List Event) : List Step := es.filterMap fun
  | .packet p =>
    if protos.contains p.proto then (decode (p.plain.getD p.data)).map fun m => ⟨p.proto, p.number, p.time, p.src, p.dst, .message m⟩
    else if p.proto == "gtpu" then some ⟨p.proto, p.number, p.time, p.src, p.dst, .gtpu p.data⟩
    else none
  | .inside n t node what data => some ⟨"inside", n, t, node, "", .inside what data⟩

/-- Every step with those before it, the nearest first, and those after it. -/
def around : List Step → List Step → List (List Step × Step × List Step)
  | _, [] => []
  | before, s :: after => (before, s, after) :: around (s :: before) after

/-- The message of a step that goes from one node to another. -/
def Step.message? (s : Step) (node to : String) : Option Pdu :=
  match s.what with
  | .message p => if s.node == node && s.to == to then some p else none
  | _ => none

/-- What the notes of a node say under this name. -/
def noted (l : List Step) (node what : String) : List (List UInt8) := l.filterMap fun s =>
  match s.what with
  | .inside w d => if s.node == node && w == what then some d else none
  | _ => none

/-- A message that a node wanted to send, by its name, and the PDU it sent for it, if it is one.
From: none, the choice of a message by its sender -/
structure Naming where
  name : String
  sent : Option Pdu
deriving DecidableEq

/-- Read from notes `sends <name>`, which hold the octets sent. -/
def namings (name note : String) (es : List Event) : List (Nat × Naming) := es.filterMap fun
  | .inside n _ _ what data => if what == note then some (n, ⟨name, decode data⟩) else none
  | _ => none

end FiveG.Aper
