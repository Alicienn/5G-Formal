import FiveG.Nas.Messages.Vocabulary
import FiveG.Diameter

/-! How the information elements of 5GS session management (24.501 9.11.4) are read: the pieces of their figures, the tests on what they hold, a reader that follows the figures
down to the entries inside the entries, where 5GSM messages put the elements, and the acts by which a node says what it did with them. The figures themselves are in `Figures.lean`.

An element is read from its value part: without its IEI and its length. For an element of type 1, the value part is one octet whose low half is the value and whose high half is 0;
in the PDU SESSION ESTABLISHMENT ACCEPT, the selected PDU session type is the low half of its octet and the selected SSC mode the high half.

A node is seen writing an element when it sends a 5GSM message that holds it, in an UL or DL NAS TRANSPORT or not, or when it says so itself (`writesSmElement`), for an element that
goes inside another one, such as an ECS address in the extended protocol configuration options. What is known of the node then (`facts`) is what was said of it before. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-! ## Figures -/

/-- How the octets of one field of a figure are found, from where the fields before it stopped.
* `bits n parts`: `n` octets read as one number, cut into named parts from the highest bit down, each with its width in bits. A part named "spare" is spare.
* `octets n`: `n` octets, read as a binary number. `counted n`: a length on `n` octets, then as many octets. `takes f`: as many octets as the value of the field `f` read before.
* `rest`: all the octets that are left. `restBut k`: all but the last `k`. `zeros`: all that are left, spare.
* `sizedBy f sizes`: as many octets as `sizes` gives for the value of the field `f`; for another value, all that are left.
* `repeated f k`: as many runs of `k` octets as the value of the field `f`.
* `group count figure`: the fields of another figure, read in place, as many times as the value of the field `count`, or until the octets end when it is `none`.
* `entries count head len figure`: as many entries, or until the end; an entry is `head` octets, a length on `len` octets and as many octets, and the whole entry is read by the figure to its last octet.
* `within n figure`: a length on `n` octets, then, in as many octets, the fields of the figure read again and again to their end.
From: 24.501 9.11.4
Differs: FiveG.Pfcp.IePiece, the fields of PFCP elements, whose figures do not nest -/
inductive SmPiece where
  | bits (n : Nat) (parts : List (String × Nat))
  | octets (n : Nat)
  | counted (n : Nat)
  | takes (field : String)
  | rest
  | restBut (k : Nat)
  | zeros
  | sizedBy (field : String) (sizes : List (Nat × Nat))
  | repeated (field : String) (k : Nat)
  | group (count : Option String) (figure : String)
  | entries (count : Option String) (head len : Nat) (figure : String)
  | within (n : Nat) (figure : String)
deriving DecidableEq

/-- A test on what an element holds and on who sends it.
* `yes`: always. `more`: octets are left after the fields read so far.
* `set f`: the field `f` is there and not 0. `is f v`, `among f vs`, `atMost f v`, `atLeast f v`: its value, 0 when it is not there. `present f`: it is there.
* `setCount fs lo hi`: between `lo` and `hi` of the fields `fs` are set.
* `has f v`: one of the fields named `f`, which may be many, has the value `v`. `count f lo hi`: there are between `lo` and `hi` of them. `eachAmong f vs`, `eachAtLeast f v`: all of them have such a value.
* `distinct f`: no two of them have the same value. `collide f g k`: the value of one field `g` is that of one field `f` plus `k`.
* `length f lo hi`: the field `f` has between `lo` and `hi` octets. `data f os`: its octets are these.
* `eachAtMost f v`: all of them are at most `v`.
* `byUe`: a UE writes it, not the network. `known a`: the fact `a` is known to hold of the writer.
From: 24.501 9.11.4
Differs: FiveG.Pfcp.IeTest, the tests on PFCP elements -/
inductive SmTest where
  | yes
  | more
  | set (f : String)
  | is (f : String) (v : Nat)
  | among (f : String) (vs : List Nat)
  | atMost (f : String) (v : Nat)
  | atLeast (f : String) (v : Nat)
  | present (f : String)
  | setCount (fs : List String) (lo hi : Nat)
  | has (f : String) (v : Nat)
  | count (f : String) (lo hi : Nat)
  | eachAmong (f : String) (vs : List Nat)
  | eachAtLeast (f : String) (v : Nat)
  | eachAtMost (f : String) (v : Nat)
  | distinct (f : String)
  | collide (f g : String) (k : Nat)
  | length (f : String) (lo hi : Nat)
  | data (f : String) (os : List Nat)
  | byUe
  | known (a : Act)
  | not (t : SmTest)
  | and (a b : SmTest)
  | or (a b : SmTest)
deriving DecidableEq

/-- One field of a figure: its name, how it is read, and when it is there.
From: 24.501 9.11.4 -/
structure SmField where
  name : String
  piece : SmPiece
  when : SmTest := .yes
deriving DecidableEq

/-- A figure: the clause that gives it, its name, unique among all figures (the number of the clause for the element itself), and its fields in order.
From: 24.501 9.11.4 -/
structure SmFigure where
  clause : String
  name : String
  fields : List SmField
deriving DecidableEq

/-- A field read: its name, its value, its octets. The value of bits is their number; of octets read as a number, that number; of a length and what follows, the length;
of spare octets, how many of them are not 0.
From: none, it is what the reader gives
Differs: FiveG.Pfcp.IeGot, a field read in a PFCP element by the PFCP reader, which knows nothing of NAS figures -/
structure SmGot where
  name : String
  value : Nat
  data : Octets
deriving DecidableEq

/-- An element that a node writes. `byUe`: a UE, or else the network. `message`: the type of the 5GSM message that holds it, 0 when no message is known. `clause`: the clause that defines it.
`content`: its value part. `facts`: what is known of the node when it writes it.
From: 24.501 9.11.4, 24.501 8.3 -/
structure SmSeen where
  byUe : Bool
  message : Nat := 0
  clause : String
  content : Octets
  facts : Facts := []
deriving DecidableEq

/-- One figure read in an element: its name, the fields read in it and in the figures inside it, and the fields of the figures around it read before it.
From: none, it is what the reader gives -/
structure SmInstance where
  figure : String
  got : List SmGot
  inherited : List SmGot := []
deriving DecidableEq

def smValueIn (g : List SmGot) (f : String) : Nat := ((g.find? (·.name == f)).map (·.value)).getD 0
def smDataIn (g : List SmGot) (f : String) : Octets := ((g.find? (·.name == f)).map (·.data)).getD []
def smValuesOf (g : List SmGot) (f : String) : List Nat := (g.filter (·.name == f)).map (·.value)
/-- No value comes twice. -/
def noRepeat : List Nat → Bool
  | [] => true
  | v :: l => !l.contains v && noRepeat l

def SmTest.holds (x : SmSeen) (g : List SmGot) (more : Bool) : SmTest → Bool
  | .yes => true
  | .more => more
  | .set f => smValueIn g f != 0
  | .is f v => smValueIn g f == v
  | .among f vs => vs.contains (smValueIn g f)
  | .atMost f v => smValueIn g f ≤ v
  | .atLeast f v => v ≤ smValueIn g f
  | .present f => g.any (·.name == f)
  | .setCount fs lo hi => let n := (fs.filter fun f => smValueIn g f != 0).length; lo ≤ n && n ≤ hi
  | .has f v => g.any fun e => e.name == f && e.value == v
  | .count f lo hi => let n := (smValuesOf g f).length; lo ≤ n && n ≤ hi
  | .eachAmong f vs => (smValuesOf g f).all vs.contains
  | .eachAtLeast f v => (smValuesOf g f).all (v ≤ ·)
  | .eachAtMost f v => (smValuesOf g f).all (· ≤ v)
  | .distinct f => noRepeat (smValuesOf g f)
  | .collide f d k => (smValuesOf g f).any fun a => (smValuesOf g d).contains (a + k)
  | .length f lo hi => let n := (smDataIn g f).length; g.any (·.name == f) && lo ≤ n && n ≤ hi
  | .data f os => smDataIn g f == os.map (·.toUInt8)
  | .byUe => x.byUe
  | .known a => x.facts.lookup a == some true
  | .not t => !t.holds x g more
  | .and a b => a.holds x g more && b.holds x g more
  | .or a b => a.holds x g more || b.holds x g more

def SmTest.all : List SmTest → SmTest
  | [] => .yes
  | [t] => t
  | t :: l => .and t (SmTest.all l)
def SmTest.any : List SmTest → SmTest
  | [] => .not .yes
  | [t] => t
  | t :: l => .or t (SmTest.any l)
def SmTest.implies (a b : SmTest) : SmTest := .or (.not a) b
/-- The two flags are both set or both not set. -/
def SmTest.together (a b : String) : SmTest := .or (.and (.set a) (.set b)) (.and (.not (.set a)) (.not (.set b)))

/-! ## The reader -/

/-- The parts of a number of `width` bits, from the highest bit down. -/
def cutBits (v : Nat) : List (String × Nat) → Nat → List SmGot
  | [], _ => []
  | (n, w) :: l, width => ⟨n, v / 2 ^ (width - w) % 2 ^ w, []⟩ :: cutBits v l (width - w)
/-- Runs of `k` octets, `n` of them. -/
def runsOf (name : String) (k : Nat) : Nat → Octets → List SmGot
  | 0, _ => []
  | n + 1, os => ⟨name, FiveG.Diameter.number (os.take k), os.take k⟩ :: runsOf name k n (os.drop k)

/-- What the reader is asked to read: fields of a figure, or a figure again and again, `times` a number of times or `toEnd`, or entries of a figure (see `SmPiece.entries`).
From: none, it is how the reader goes down into the figures -/
inductive SmJob where
  | fields (l : List SmField)
  | times (n : Nat) (figure : String)
  | toEnd (figure : String)
  | items (count : Option Nat) (head len : Nat) (figure : String)

def smFieldsOf (figs : List SmFigure) (name : String) : List SmField := ((figs.find? (·.name == name)).map (·.fields)).getD []

/-- Read: the fields read (with those of the figures inside), each figure read inside, and the octets left; `none` when the octets do not follow the figures.
`got`: the fields of the current figure read so far; `inh`: those of the figures around it. `fuel` bounds the steps. -/
def smRun (x : SmSeen) (figs : List SmFigure) : Nat → SmJob → List SmGot → List SmGot → Octets → Option (List SmGot × List SmInstance × Octets)
  | 0, _, _, _, _ => none
  | _ + 1, .fields [], got, _, os => some (got, [], os)
  | fuel + 1, .fields (f :: l), got, inh, os =>
    let ctx := got ++ inh
    let next (g : List SmGot) (r : Octets) := smRun x figs fuel (.fields l) (got ++ g) inh r
    if !f.when.holds x ctx !os.isEmpty then smRun x figs fuel (.fields l) got inh os
    else match f.piece with
    | .bits n parts => if os.length < n then none else next (cutBits (FiveG.Diameter.number (os.take n)) parts (8 * n)) (os.drop n)
    | .octets n => if os.length < n then none else next [⟨f.name, FiveG.Diameter.number (os.take n), os.take n⟩] (os.drop n)
    | .counted n =>
      if os.length < n then none else
        let k := FiveG.Diameter.number (os.take n)
        let r := os.drop n
        if r.length < k then none else next [⟨f.name, k, r.take k⟩] (r.drop k)
    | .takes g => let k := smValueIn ctx g; if os.length < k then none else next [⟨f.name, k, os.take k⟩] (os.drop k)
    | .rest => next [⟨f.name, os.length, os⟩] []
    | .restBut k => if os.length < k then none else next [⟨f.name, os.length - k, os.take (os.length - k)⟩] (os.drop (os.length - k))
    | .zeros => next [⟨f.name, (os.filter (· != 0)).length, os⟩] []
    | .sizedBy g sizes => match sizes.lookup (smValueIn ctx g) with
      | some k => if os.length < k then none else next [⟨f.name, FiveG.Diameter.number (os.take k), os.take k⟩] (os.drop k)
      | none => next [⟨f.name, os.length, os⟩] []
    | .repeated g k => let n := smValueIn ctx g; if os.length < n * k then none else next (runsOf f.name k n os) (os.drop (n * k))
    | .group count fig =>
      let job : SmJob := match count with | some g => .times (smValueIn ctx g) fig | none => .toEnd fig
      match smRun x figs fuel job [] ctx os with
      | none => none
      | some (g, insts, r) => (next g r).map fun (a, b, c) => (a, insts ++ b, c)
    | .entries count head len fig =>
      match smRun x figs fuel (.items (count.map (smValueIn ctx ·)) head len fig) [] ctx os with
      | none => none
      | some (g, insts, r) => (next g r).map fun (a, b, c) => (a, insts ++ b, c)
    | .within n fig =>
      if os.length < n then none else
        let k := FiveG.Diameter.number (os.take n)
        let r := os.drop n
        if r.length < k then none else
          match smRun x figs fuel (.toEnd fig) [] ctx (r.take k) with
          | some (g, insts, []) => (next (⟨f.name, k, r.take k⟩ :: g) (r.drop k)).map fun (a, b, c) => (a, insts ++ b, c)
          | _ => none
  | _ + 1, .times 0 _, _, _, os => some ([], [], os)
  | fuel + 1, .times (n + 1) fig, _, inh, os =>
    match smRun x figs fuel (.fields (smFieldsOf figs fig)) [] inh os with
    | none => none
    | some (own, insts, r) => (smRun x figs fuel (.times n fig) [] inh r).map fun (g, more, r2) => (own ++ g, ⟨fig, own, inh⟩ :: insts ++ more, r2)
  | fuel + 1, .toEnd fig, _, inh, os =>
    if os.isEmpty then some ([], [], []) else
      match smRun x figs fuel (.fields (smFieldsOf figs fig)) [] inh os with
      | none => none
      | some (own, insts, r) => if r.length < os.length then (smRun x figs fuel (.toEnd fig) [] inh r).map fun (g, more, r2) => (own ++ g, ⟨fig, own, inh⟩ :: insts ++ more, r2) else none
  | fuel + 1, .items count head len fig, _, inh, os =>
    if count == some 0 || (count.isNone && os.isEmpty) then some ([], [], os) else
      if os.length < head + len then none else
        let k := FiveG.Diameter.number ((os.drop head).take len)
        if os.length < head + len + k then none else
          match smRun x figs fuel (.fields (smFieldsOf figs fig)) [] inh (os.take (head + len + k)) with
          | some (own, insts, []) => (smRun x figs fuel (.items (count.map (· - 1)) head len fig) [] inh (os.drop (head + len + k))).map fun (g, more, r2) => (own ++ g, ⟨fig, own, inh⟩ :: insts ++ more, r2)
          | _ => none

/-! ## Facts and acts -/

/-- The UE does not support N3 data transfer, or does not support standalone NR connected to 5GCN. -/
def lacksN3OrStandaloneNr := fact "without N3 data transfer or without standalone NR connected to 5GCN"
/-- The UE supports N3 data transfer and standalone NR connected to 5GCN. -/
def hasN3AndStandaloneNr := fact "with N3 data transfer and standalone NR connected to 5GCN"
/-- The UE-DS-TT residence time is too large for its field. -/
def residenceTooLarge := fact "with a UE-DS-TT residence time too large to be written"
/-- The UE asks for the subscribed value of this bit rate of a QoS flow, in the QoS flow descriptions that it sends. -/
def subscribedGfbrUplink := fact "indicating the subscribed GFBR for uplink"
def subscribedGfbrDownlink := fact "indicating the subscribed GFBR for downlink"
def subscribedMfbrUplink := fact "indicating the subscribed MFBR for uplink"
def subscribedMfbrDownlink := fact "indicating the subscribed MFBR for downlink"
/-- The PLMN of the NR cells that the network names uses an MNC of two digits. -/
def twoDigitMnc := fact "naming cells of a PLMN whose MNC has two digits"
/-- The country of the spatial validity condition has an MCC of two digits. -/
def twoDigitMcc := fact "naming a country whose MCC has two digits"

/-- The verb of `writesSmElement`. -/
def writesSmVerb : String := "writes the 5GSM information element"
/-- The node writes the element of this clause, with this value part, in a place that no message table shows, such as inside another element. -/
def writesSmElement (clause : String) (content : Octets) : Act := { verb := writesSmVerb, name := clause, about := content }
/-- The node says of the element of this clause in what it last wrote that the fact holds (done) or not (omitted). -/
def meansSmVerb : String := "means by the 5GSM information element"
def meansBySm (clause fact : String) : Act := { verb := meansSmVerb, name := clause, value := fact }
/-- The node takes the value `written` of this field of a received element as the value `taken`. -/
def takesSmVerb : String := "takes a value of a 5GSM information element as"
def takesSmValue (clause field : String) (written taken : Nat) : Act := { verb := takesSmVerb, name := clause, value := field, about := [written.toUInt8, taken.toUInt8] }
/-- What the node does with an element, in this circumstance: done, or omitted. -/
def treatsSmVerb : String := "treats a 5GSM information element"
def treatsSmElement (deed circumstance : String) : Act := { verb := treatsSmVerb, name := deed, value := circumstance }

/-! ## Where 5GSM messages put the elements -/

/-- The optional IEs of the 5GSM messages that are elements of 9.11.4 with rules: message type, IEI, clause. The IEI of a type 1 IE is its high half, followed by 0. -/
def smPlaces : List (Nat × Nat × String) := [
  (0xc1, 0x90, "9.11.4.11"), (0xc1, 0xa0, "9.11.4.16"), (0xc1, 0x28, "9.11.4.1"), (0xc1, 0x55, "9.11.4.9"), (0xc1, 0xb0, "9.11.4.4"), (0xc1, 0x66, "9.11.4.24"),
  (0xc1, 0x6f, "9.11.4.26"), (0xc1, 0x1f, "9.11.4.28"), (0xc1, 0x29, "9.11.4.10"), (0xc1, 0x70, "9.11.4.30"), (0xc1, 0x35, "9.11.4.33"), (0xc1, 0x36, "9.11.4.38"),
  (0xc2, 0x59, "9.11.4.2"), (0xc2, 0x29, "9.11.4.10"), (0xc2, 0x80, "9.11.4.3"), (0xc2, 0x75, "9.11.4.8"), (0xc2, 0x79, "9.11.4.12"), (0xc2, 0x17, "9.11.4.18"),
  (0xc2, 0xc0, "9.11.4.23"), (0xc2, 0x66, "9.11.4.24"), (0xc2, 0x1f, "9.11.4.28"), (0xc2, 0x71, "9.11.4.31"), (0xc2, 0x70, "9.11.4.36"), (0xc2, 0x73, "9.11.4.39"),
  (0xc3, 0xf0, "9.11.4.5"), (0xc3, 0x61, "9.11.4.21"), (0xc3, 0x1d, "9.11.4.17"),
  (0xc9, 0x28, "9.11.4.1"), (0xc9, 0x59, "9.11.4.2"), (0xc9, 0x55, "9.11.4.9"), (0xc9, 0xb0, "9.11.4.4"), (0xc9, 0x13, "9.11.4.7"), (0xc9, 0x7a, "9.11.4.13"),
  (0xc9, 0x79, "9.11.4.12"), (0xc9, 0x75, "9.11.4.8"), (0xc9, 0x66, "9.11.4.24"), (0xc9, 0x1f, "9.11.4.28"), (0xc9, 0x70, "9.11.4.30"), (0xc9, 0x73, "9.11.4.37"),
  (0xc9, 0x36, "9.11.4.38"), (0xc9, 0x7c, "9.11.4.41"),
  (0xca, 0x61, "9.11.4.21"), (0xca, 0x1d, "9.11.4.17"),
  (0xcb, 0x59, "9.11.4.2"), (0xcb, 0x2a, "9.11.4.14"), (0xcb, 0x80, "9.11.4.3"), (0xcb, 0x7a, "9.11.4.13"), (0xcb, 0x75, "9.11.4.8"), (0xcb, 0x79, "9.11.4.12"),
  (0xcb, 0x66, "9.11.4.24"), (0xcb, 0x1f, "9.11.4.28"), (0xcb, 0x71, "9.11.4.31"), (0xcb, 0x70, "9.11.4.36"), (0xcb, 0x73, "9.11.4.39"),
  (0xd1, 0x59, "9.11.4.2"), (0xd3, 0x61, "9.11.4.21"), (0xd4, 0x59, "9.11.4.2"), (0xda, 0x76, "9.11.4.29"), (0xda, 0x70, "9.11.4.29"),
  (0xc1, 0x39, "9.11.4.15"), (0xc1, 0x6e, "9.11.4.25"), (0xc1, 0x74, "9.11.4.27"), (0xc1, 0x34, "9.11.4.32"), (0xc2, 0x18, "9.11.4.20"), (0xc2, 0x77, "9.11.4.22"), (0xc2, 0x38, "9.11.4.40"),
  (0xc3, 0x77, "9.11.4.22"), (0xc9, 0x74, "9.11.4.27"), (0xcb, 0x77, "9.11.4.22"), (0xcb, 0x74, "9.11.4.27"), (0xcb, 0x1e, "9.11.4.20"), (0xcb, 0x38, "9.11.4.40"), (0xcc, 0x74, "9.11.4.27"),
  (0xc1, 0x7b, "9.11.4.6"), (0xc2, 0x7b, "9.11.4.6"), (0xc3, 0x7b, "9.11.4.6"), (0xc5, 0x7b, "9.11.4.6"), (0xc6, 0x7b, "9.11.4.6"), (0xc7, 0x7b, "9.11.4.6"), (0xc9, 0x7b, "9.11.4.6"),
  (0xca, 0x7b, "9.11.4.6"), (0xcb, 0x7b, "9.11.4.6"), (0xcc, 0x7b, "9.11.4.6"), (0xcd, 0x7b, "9.11.4.6"), (0xd1, 0x7b, "9.11.4.6"), (0xd2, 0x7b, "9.11.4.6"), (0xd3, 0x7b, "9.11.4.6"),
  (0xd4, 0x7b, "9.11.4.6")]

/-- The elements of 9.11.4 in the mandatory part of a 5GSM message whose mandatory part follows its table: the integrity protection maximum data rate of the PDU SESSION ESTABLISHMENT REQUEST;
the selected PDU session type, the selected SSC mode, the authorized QoS rules and the session AMBR of the PDU SESSION ESTABLISHMENT ACCEPT; the 5GSM cause of the messages that have one there. -/
def smMandatoryElements (m : Message) : List (String × Octets) :=
  if (afterMandatory m).isNone then [] else
    let t := octetAt m 3
    if t == 0xc1 then [("9.11.4.7", (m.drop 4).take 2)]
    else if t == 0xc2 then
      let k := octetAt m 5 * 256 + octetAt m 6
      let r := m.drop (7 + k)
      [("9.11.4.11", [(octetAt m 4 % 16).toUInt8]), ("9.11.4.16", [(octetAt m 4 / 16).toUInt8]), ("9.11.4.13", (m.drop 7).take k), ("9.11.4.14", (r.drop 1).take (octetAt r 0))]
    else if [0xc3, 0xca, 0xcd, 0xd2, 0xd3, 0xd6].contains t then [("9.11.4.2", [(octetAt m 4).toUInt8])]
    else []
/-- The elements of 9.11.4 of a plain 5GSM message, with their clause. -/
def smElementsOfMessage (m : Message) : List (String × Octets) :=
  let t := octetAt m 3
  smMandatoryElements m ++ ((tabledIes m).map fun (_, ies) => ies.filterMap fun (iei, c) => ((smPlaces.find? fun (u, i, _) => u == t && i == iei).map (·.2.2, c))).getD []

/-- What a node of one side is seen to do about 5GSM information elements. `wrote`: it writes one. `meant`: it says of the elements of a clause in what it wrote last
that a fact holds or not. `took`: it takes a value of a field of a received element as another. `treated`: it does a deed in a circumstance, or does not.
From: none, it is how this vocabulary reads the acts above -/
inductive SmEvent where
  | wrote (x : SmSeen)
  | meant (last : List SmSeen) (clause fact : String) (said : Bool)
  | took (byUe : Bool) (clause field : String) (written taken : Nat)
  | treated (byUe : Bool) (deed circumstance : String) (done : Bool)

/-- The elements of the 5GSM messages in a message that a node sends. -/
def smElementsSent (byUe : Bool) (f : Facts) (m : Message) : List SmSeen :=
  ((tabledIn m).filter Message.isSm).flatMap fun p => (smElementsOfMessage p).map fun (c, o) => ({ byUe, message := octetAt p 3, clause := c, content := o, facts := f } : SmSeen)

/-- What the nodes of one side do about elements, with the event. `f`: what is known of the node; `last`: the elements it wrote last. -/
def smEventsOf (byUe : Bool) : Facts → List SmSeen → List Said → List (Nat × SmEvent)
  | _, _, [] => []
  | f, last, (n, _, s, a) :: r =>
    if s == .fact then smEventsOf byUe (f.put a true) last r
    else if s == .noFact then smEventsOf byUe (f.put a false) last r
    else if s != .deed && s != .omission then smEventsOf byUe f last r
    else if a.verb == "sends" && s == .deed then
      let l := smElementsSent byUe f a.about
      l.map (fun x => (n, SmEvent.wrote x)) ++ smEventsOf byUe f l r
    else if a.verb == writesSmVerb && s == .deed then
      let x : SmSeen := { byUe, clause := a.name, content := a.about, facts := f }
      (n, .wrote x) :: smEventsOf byUe f [x] r
    else if a.verb == meansSmVerb then (n, .meant last a.name a.value (s == .deed)) :: smEventsOf byUe f last r
    else if a.verb == takesSmVerb then (n, .took byUe a.name a.value (octetAt a.about 0) (octetAt a.about 1)) :: smEventsOf byUe f last r
    else if a.verb == treatsSmVerb then (n, .treated byUe a.name a.value (s == .deed)) :: smEventsOf byUe f last r
    else smEventsOf byUe f last r
def smEvents (es : List Event) : List (Nat × SmEvent) :=
  (nodesOf isUe es).flatMap (smEventsOf true [] []) ++ (nodesOf isNetwork es).flatMap (smEventsOf false [] [])
def smSightings (es : List Event) : List (Nat × SmSeen) := (smEvents es).filterMap fun (n, e) => match e with | .wrote x => some (n, x) | _ => none

end FiveG.Nas
