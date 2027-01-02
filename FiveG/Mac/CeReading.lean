import FiveG.Mac.SidelinkMultiplexing

/-! How the MAC CEs and the fixed payloads of clause 6 of 38.321 are read: the pieces of their figures, and a reader that follows a figure bit by bit, most significant bit first (6.1.1).
The figures themselves are in `CeFigures.lean`.

A node writes a MAC CE: `writesCe name octets`, its octets without the subheader, `name` as in the tables of identities of 6.2.1 and 6.2.4.
What the octets alone do not say is a fact about the node: how many Serving Cells have two BFD-RS sets, whether the target configuration has separate TCI states, and so on (`CeWords`). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A test on the fields read so far. A field that comes many times is known by its last value.
* `is f v`: the field `f` has the value `v`. `fact w`: the fact `w` is known of the writer. `more`: bits are left.
* `entry w f`: the fact `w` is known about the entry at hand, whose number is how many times the field `f` has been read.
* `bitOf map f`: in the bitmap `map`, the bit of the entry at hand is 1; the entry is the last one of the field `f`, the first being number 0.
From: 38.321 6.1.3
Differs: FiveG.Nas.SmTest, the tests on NAS elements, which know neither bitmaps nor entries -/
inductive CeTest where
  | yes
  | is (f : String) (v : Nat)
  | fact (w : String)
  | entry (w f : String)
  | bitOf (map f : String)
  | more
  | not (t : CeTest)
  | and (a b : CeTest)
  | or (a b : CeTest)
deriving DecidableEq

/-- A number that a figure counts with: a constant, the value of a field, the bits at 1 in all the fields of a name or in the last one, a number known of the writer, 1 if the field is 1 and the fact known.
From: 38.321 6.1.3 -/
inductive CeTerm where
  | num (n : Nat)
  | value (f : String)
  | ones (f : String)
  | lastOnes (f : String)
  | known (w : String)
  | both (f w : String)
deriving DecidableEq

/-- How many times a part of a figure comes.
* `toEnd`: until the octets end. `exactly l`: the sum of `l`. `upTo l`: at most that, until the octets end. `cells l`: the sum, or at most that if the UE may leave out Serving Cells of the other MAC entity.
* `octetsFor l`: one octet for 8. `halfUp f`: half the value of the field `f`, rounded up.
* `share k w`: one for `k` octets left, one octet being kept aside if the fact `w` is known. `perHalf f`: one for each octet left, or for each two if the field `f` is 1. `asMany f`: as many as the field `f` has come.
From: 38.321 6.1.3 -/
inductive CeCount where
  | toEnd
  | exactly (l : List CeTerm)
  | upTo (l : List CeTerm)
  | cells (l : List CeTerm)
  | octetsFor (l : List CeTerm)
  | halfUp (f : String)
  | share (k : Nat) (w : String)
  | perHalf (f : String)
  | asMany (f : String)
deriving DecidableEq

/-- A piece of a figure: a field of some bits, the field named "R" being reserved; another figure read in place, many times; and, while it is read, what is left of that (`times`, or `until`, to the end of the octets at the latest).
From: 38.321 6.1.3
Differs: FiveG.Nas.SmPiece, the pieces of NAS elements, which are made of octets -/
inductive CePiece where
  | bits (name : String) (n : Nat)
  | group (figure : String) (count : CeCount)
  | times (figure : String) (k : Nat)
  | until (figure : String) (k : Nat)
deriving DecidableEq

/-- A piece of a figure and when it is there.
From: 38.321 6.1.3 -/
structure CePart where
  piece : CePiece
  when : CeTest := .yes
deriving DecidableEq

/-- A figure: its name and its parts in order.
From: 38.321 6.1.3 -/
structure CeFigure where
  name : String
  parts : List CePart
deriving DecidableEq

/-- A field read: its name, its width in bits, its value.
From: none, it is what the reader gives
Differs: FiveG.Nas.SmGot, a field read in a NAS element, with its octets -/
structure CeGot where
  name : String
  width : Nat
  value : Nat
deriving DecidableEq

def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + popCount k (n / 2)
def ceValues (g : List CeGot) (f : String) : List Nat := (g.filter (·.name == f)).map (·.value)
/-- The last value read of a field. The list of fields read starts with the last one. -/
def ceLast (g : List CeGot) (f : String) : Nat := ((g.find? (·.name == f)).map (·.value)).getD 0
def ceOnes (g : List CeGot) (f : String) : Nat := ((g.filter (·.name == f)).map fun x => popCount x.width x.value).foldl (· + ·) 0
def omitsOther := "a UE without dynamic power sharing, which omits the octets of Serving Cells of the other MAC entity"
def CeTerm.eval (m : Memory) (g : List CeGot) : CeTerm → Nat
  | .num n => n | .value f => ceLast g f | .ones f => ceOnes g f | .lastOnes f => ((g.find? (·.name == f)).map fun x => popCount x.width x.value).getD 0
  | .known w => ((m.knows w).getD 0).toNat | .both f w => if ceLast g f == 1 && m.is (FiveG.Mac.fact w) then 1 else 0
def ceSum (m : Memory) (g : List CeGot) (l : List CeTerm) : Nat := (l.map (·.eval m g)).foldl (· + ·) 0
def CeTest.holds (m : Memory) (g : List CeGot) (left : Nat) : CeTest → Bool
  | .yes => true | .is f v => ceLast g f == v | .fact w => m.is (FiveG.Mac.fact w) | .entry w f => m.is (FiveG.Mac.fact w "" (toString (ceValues g f).length))
  | .bitOf map f => let i := (ceValues g f).length - 1; (((ceValues g map).reverse[i / 8]?).getD 0) / 2 ^ (i % 8) % 2 == 1
  | .more => left != 0 | .not t => !t.holds m g left | .and a b => a.holds m g left && b.holds m g left | .or a b => a.holds m g left || b.holds m g left
/-- What a group becomes once its count is known. `left`: the bits left. -/
def CeCount.start (m : Memory) (g : List CeGot) (left : Nat) (fig : String) : CeCount → CePiece
  | .toEnd => .until fig left | .exactly l => .times fig (ceSum m g l) | .upTo l => .until fig (ceSum m g l)
  | .cells l => if m.is (fact omitsOther) then .until fig (ceSum m g l) else .times fig (ceSum m g l)
  | .octetsFor l => .times fig ((ceSum m g l + 7) / 8) | .halfUp f => .times fig ((ceLast g f + 1) / 2)
  | .share k w => .times fig ((left / 8 - (if m.is (FiveG.Mac.fact w) then 1 else 0)) / k) | .perHalf f => .times fig (left / 8 / (1 + ceLast g f)) | .asMany f => .times fig (ceValues g f).length

/-- Reads the parts in order: `num` is the whole as one number, `left` the bits not read yet. Gives the fields read, last first, and the bits left at the end; nothing when a field lacks bits. -/
def ceGo (figures : String → List CePart) (m : Memory) (num : Nat) : Nat → List CePart → Nat → List CeGot → Option (Nat × List CeGot)
  | 0, _, _, _ => none
  | _ + 1, [], left, g => some (left, g)
  | n + 1, p :: rest, left, g =>
    if p.when.holds m g left then
      match p.piece with
      | .bits name w => if w ≤ left then ceGo figures m num n rest (left - w) (⟨name, w, num / 2 ^ (left - w) % 2 ^ w⟩ :: g) else none
      | .group fig c => ceGo figures m num n (⟨c.start m g left fig, .yes⟩ :: rest) left g
      | .times _ 0 => ceGo figures m num n rest left g
      | .times fig (k + 1) => ceGo figures m num n (figures fig ++ ⟨.times fig k, .yes⟩ :: rest) left g
      | .until _ 0 => ceGo figures m num n rest left g
      | .until fig (k + 1) => if left == 0 then ceGo figures m num n rest left g else ceGo figures m num n (figures fig ++ ⟨.until fig k, .yes⟩ :: rest) left g
    else ceGo figures m num n rest left g

/-- Octets as one number. -/
def octetsValue (l : List Int) : Nat := l.foldl (fun n o => n * 256 + o.toNat) 0

def writesCe (name : String) (octets : List Int) : Act := { verb := "writes the MAC CE or payload", name, numbers := octets }
def isCeWritten (s : Step) : Bool := s.isDeed "writes the MAC CE or payload"

end FiveG.Mac
