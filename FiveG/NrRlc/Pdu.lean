import FiveG.NrRlc.Events

/-! The octets of an RLC PDU, read as the figures of 38.322 6.2.2 lay them out. Nothing is checked here: rules do it. -/
namespace FiveG.NrRlc

/-- The number written in some bits of a PDU. Bits are counted from 0, the first and most significant of the first octet. -/
def bitsAt (pdu : Octets) (start width : Nat) : Nat :=
  let read := (start + width + 7) / 8
  (pdu.take read).foldl (fun n o => n * 256 + o.toNat) 0 / 2 ^ (8 * read - start - width) % 2 ^ width

/-- The fields of the header of a UMD or AMD PDU. `sn`, `so`: `none` when the header has no such field. `reserved`: the R bits, as one number. `length`: how many octets it takes.
From: 38.322 6.2.2.3, 38.322 6.2.2.4
Also: UMD PDU header, AMD PDU header -/
structure DataHeader where
  si : Nat
  sn : Option Nat
  so : Option Nat
  reserved : Nat
  length : Nat
deriving DecidableEq

/-- The SI field tells whether there is an SO: only a last segment (2) and a middle one (3) have it. -/
def hasSo (si : Nat) : Bool := si == 2 || si == 3

def umdHeader (snBits : Nat) (pdu : Octets) : DataHeader :=
  let si := bitsAt pdu 0 2
  let before := if snBits = 6 then 1 else 2
  if si = 0 then ⟨0, none, none, bitsAt pdu 2 6, 1⟩ else
  ⟨si, some (if snBits = 6 then bitsAt pdu 2 6 else bitsAt pdu 4 12), if hasSo si then some (bitsAt pdu (8 * before) 16) else none,
    if snBits = 6 then 0 else bitsAt pdu 2 2, if hasSo si then before + 2 else before⟩

def amdHeader (snBits : Nat) (pdu : Octets) : DataHeader :=
  let si := bitsAt pdu 2 2
  let before := if snBits = 12 then 2 else 3
  ⟨si, some (if snBits = 12 then bitsAt pdu 4 12 else bitsAt pdu 6 18), if hasSo si then some (bitsAt pdu (8 * before) 16) else none,
    if snBits = 12 then 0 else bitsAt pdu 4 2, if hasSo si then before + 2 else before⟩

/-- D/C, the first bit of an AMD PDU and of an RLC control PDU: 1 for data. -/
def dcField (pdu : Octets) : Nat := bitsAt pdu 0 1
def pollField (pdu : Octets) : Nat := bitsAt pdu 1 1
def cptField (pdu : Octets) : Nat := bitsAt pdu 1 3

/-- What a STATUS PDU says. `reserved`: all its R bits, each set apart. `extra`: how many octets come after the last set that the E1 fields announce.
From: 38.322 6.2.2.5 -/
structure StatusReading where
  ack : Nat
  nacks : List NackSet
  reserved : List Nat
  extra : Nat
deriving DecidableEq

/-- The sets of a NACK_SN with its E1, E2 and E3, then its SOstart and SOend if E2 is 1, then its NACK range if E3 is 1; another set follows if E1 is 1.
`none` when an announced field is not there. `fuel` is any number not below the number of octets. -/
def readNacks (snBits : Nat) : Nat → Octets → Option (List NackSet × List Nat × Nat)
  | 0, _ => none
  | fuel + 1, o =>
    let own := if snBits = 12 then 2 else 3
    let e1 := bitsAt o snBits 1
    let e2 := bitsAt o (snBits + 1) 1
    let e3 := bitsAt o (snBits + 2) 1
    let size := own + 4 * e2 + e3
    if o.length < size then none else
    let set : NackSet := ⟨bitsAt o 0 snBits, if e3 = 1 then some (bitsAt (o.drop (own + 4 * e2)) 0 8) else none, if e2 = 1 then some (bitsAt (o.drop own) 0 16, bitsAt (o.drop own) 16 16) else none⟩
    let r := if snBits = 12 then bitsAt o 15 1 else bitsAt o 21 3
    if e1 = 1 then (readNacks snBits fuel (o.drop size)).map fun (l, rs, extra) => (set :: l, r :: rs, extra) else some ([set], [r], o.length - size)

/-- `none` when a field that it must have, or that its extension bits announce, is not there. -/
def readStatus (snBits : Nat) (pdu : Octets) : Option StatusReading :=
  if pdu.length < 3 then none else
  let ack := bitsAt pdu 4 snBits
  let r := if snBits = 12 then bitsAt pdu 17 7 else bitsAt pdu 23 1
  if bitsAt pdu (snBits + 4) 1 = 1 then (readNacks snBits pdu.length (pdu.drop 3)).map fun (l, rs, extra) => ⟨ack, l, r :: rs, extra⟩ else some ⟨ack, [], [r], pdu.length - 3⟩

/-! ## Numbers that wrap (38.322 7.1) -/

/-- How far `x` is after the modulus base, going up and starting again at 0 after `m - 1`. Comparisons of state variables and SNs compare this. -/
def after (m base x : Nat) : Nat := (x + m - base) % m

/-- `low <= x < low + size`, with `low` as modulus base. -/
def inside (m low size x : Nat) : Bool := decide (after m low x < size)

/-- The first number from `x`, going up, that does not satisfy `p`, tried at most `fuel` times. -/
def firstNot (m : Nat) (p : Nat → Bool) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if p x then firstNot m p fuel ((x + 1) % m) else x

/-- AM_Window_Size (38.322 7.2). -/
def amWindowSize (snBits : Nat) : Nat := if snBits = 12 then 2048 else 131072
/-- UM_Window_Size (38.322 7.2). -/
def umWindowSize (snBits : Nat) : Nat := if snBits = 6 then 32 else 2048

/-! ## What a STATUS PDU says of one SDU -/

/-- The SOend that means "to the last byte" (38.322 6.2.3.15). -/
def toLastByte : Nat := 0xffff

/-- The SNs that a set is about: its NACK_SN and, with a NACK range, the ones after it. -/
def NackSet.names (m : Nat) (n : NackSet) (sn : Nat) : Bool := decide (after m n.sn sn < n.range.getD 1)

/-- The bytes of the SDU `sn`, named by the set, that are reported lost: the first, and the last or `toLastByte`. SOstart is about the first SDU of the set, SOend about the last. -/
def NackSet.portion (m : Nat) (n : NackSet) (sn : Nat) : Nat × Nat :=
  match n.so with
  | none => (0, toLastByte)
  | some (a, b) => (if sn = n.sn then a else 0, if after m n.sn sn + 1 = n.range.getD 1 then b else toLastByte)

/-! ## PDUs with reserved or invalid values -/

/-- A value that the text excludes in an UMD or AMD PDU: a header or a Data field cut short, or an SO that says that a last or middle segment starts at the first byte. -/
def DataHeader.invalid (h : DataHeader) (pdu : Octets) : Bool := decide (pdu.length ≤ h.length) || h.so == some 0

/-- The same for a STATUS PDU: fields that are missing, a NACK range that counts no SDU, a portion that ends before it starts. -/
def invalidStatus (snBits : Nat) (pdu : Octets) : Bool :=
  match readStatus snBits pdu with
  | none => true
  | some s => s.nacks.any fun n => n.range == some 0 || (n.range.getD 1 == 1 && match n.so with | some (a, b) => decide (b < a) | none => false)

/-- A control PDU whose type is not STATUS. All these types are reserved. -/
def reservedType (kind : EntityKind) (pdu : Octets) : Bool := kind == .am && dcField pdu == 0 && cptField pdu != 0

def invalidValues (c : EntityConfig) (pdu : Octets) : Bool :=
  match c.kind with
  | .umReceiving => (umdHeader c.receiveBits pdu).invalid pdu
  | .am => if dcField pdu = 1 then (amdHeader c.receiveBits pdu).invalid pdu else cptField pdu == 0 && invalidStatus c.sendBits pdu
  | _ => false

example : umdHeader 12 (umdPdu 12 .middleSegment 0xabc 300 [7]) = ⟨3, some 0xabc, some 300, 0, 4⟩ := by decide
example : umdHeader 6 (umdPdu 6 .firstSegment 63 0 [7]) = ⟨1, some 63, none, 0, 1⟩ := by decide
example : amdHeader 18 (amdPdu 18 true .lastSegment 262143 5 [7]) = ⟨2, some 262143, some 5, 0, 5⟩ := by decide
example : amdHeader 12 (amdPdu 12 false .whole 4095 0 [7]) = ⟨0, some 4095, none, 0, 2⟩ := by decide
example : readStatus 12 (statusPdu 12 9 [{ sn := 3 }, { sn := 4, range := some 2, so := some (3, 65535) }, { sn := 7, so := some (1, 2) }]) =
  some ⟨9, [{ sn := 3 }, { sn := 4, range := some 2, so := some (3, 65535) }, { sn := 7, so := some (1, 2) }], [0, 0, 0, 0], 0⟩ := by decide +kernel
example : readStatus 18 (statusPdu 18 200000 [{ sn := 199990, range := some 2 }, { sn := 199995, so := some (1, 2) }]) =
  some ⟨200000, [{ sn := 199990, range := some 2 }, { sn := 199995, so := some (1, 2) }], [0, 0, 0], 0⟩ := by decide +kernel

end FiveG.NrRlc
