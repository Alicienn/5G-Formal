import FiveG.NrPdcp.Subjects

/-! What an NR PDCP entity (38.323) keeps of each of the two cells of a DAPS bearer: the header compression of the target cell as it is configured, and after the release the functions of the cell that remains. Then the DEFLATE blocks of a UDC packet after the first ones. -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets)

/-! ## The header compression protocol of the target cell -/

/-- What a DAPS bearer does with the ROHC protocol established for the target cell, for one PDU to this cell or from it. `maxCid`, `profiles`: what upper layers configured for this protocol. `cid`: the one of the packet. `profile`: the one in use.
From: 38.323 5.1.5, 38.323 5.7.3
Differs: FiveG.NrPdcp.ProtocolUse, which is held against the configuration that the bearer had before DAPS, the one of the source cell -/
structure TargetRohcUse where
  maxCid : Nat
  profiles : List Nat
  cid : Option Nat := none
  profile : Option Nat := none
deriving DecidableEq

/-- What a moment says of ROHC: a CID, a profile. -/
def Moment.rohcSaid (b : Moment) : List (Option Nat × Option Nat) := b.notes.filterMap fun | .usesCid n => some (some n, none) | .usesProfile n => some (none, some n) | _ => none
def Moment.targetRohcUses (b : Moment) : List TargetRohcUse := let c := b.before.config
  let uses (l : Nat) (r : Option RohcChannel) : List TargetRohcUse := if c.daps && (c.links[l]?).any (·.target) then r.toList.flatMap fun r => b.rohcSaid.map fun (i, p) => ⟨r.maxCid, r.profiles, i, p⟩ else []
  match b.act with
  | .submits l _ => uses l c.targetRohcSend
  | .receives l _ => uses l c.targetRohcReceive
  | _ => []

/-- The header compression protocol that the UE establishes when DAPS is configured follows the configuration that upper layers gave for it: no CID above its MAX_CID, no profile that is not in its list, whatever the source cell has. -/
abbrev targetRohcAsConfigured : Rule TargetRohcUse where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cid ≠ none ∨ x.profile ≠ none
  demands x := (∀ n ∈ x.cid, n ≤ x.maxCid) ∧ ∀ p ∈ x.profile, p ∈ x.profiles
  respected := { maxCid := 3, profiles := [1, 2], cid := some 3 }
  broken := { maxCid := 3, profiles := [1, 2], profile := some 4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetRohcAsConfigured.watch : Watch targetRohcAsConfigured where read := observe (atOnce Moment.targetRohcUses)

/-! ## What is left after DAPS -/

/-- A function that the entity uses after the release of DAPS: ciphering, integrity protection or ROHC. `sourceReleased`: the RLC entity released is the one of the source cell, which daps-SourceRelease says; otherwise it is the one of the target cell.
`likeSource`, `likeTarget`: what it uses, algorithm and key, or CID and profile of ROHC, is what was configured before the release for the function of this cell.
From: 38.323 5.1.5 -/
structure FunctionLeft where
  step : PdcpStep
  sourceReleased : Bool
  likeSource : Bool
  likeTarget : Bool
deriving DecidableEq

/-- Up to the next configuration, or the re-establishment. -/
def functionsLeft (b : Moment) (r : List Moment) : List FunctionLeft := match b.act with
  | .reconfigured d => let c := b.before.config
    if !b.before.exists_ || !c.daps || d.daps then [] else
    let rohc (m : Moment) (send receive : Option RohcChannel) (i p : Option Nat) : Bool := let set := match m.act with | .submits .. => send | _ => receive
      set.any fun s => i.all (· ≤ s.maxCid) && p.all s.profiles.contains
    (r.takeWhile fun m => m.configGiven.isEmpty).flatMap fun m =>
      (m.notes.filterMap fun
        | .protects .ciphering (some u) => some ⟨.ciphering, d.dapsSourceRelease, c.security.ciphering == some u.algorithm, c.targetSecurity.ciphering == some u.algorithm⟩
        | .protects .integrity (some u) => some ⟨.integrity, d.dapsSourceRelease, c.security.integrity == some u.algorithm, c.targetSecurity.integrity == some u.algorithm⟩
        | _ => none)
      ++ match m.act with
        | .submits .. | .receives .. => m.rohcSaid.map fun (i, p) => ⟨.rohc, d.dapsSourceRelease, rohc m c.rohcSend c.rohcReceive i p, rohc m c.targetRohcSend c.targetRohcReceive i p⟩
        | _ => []
  | _ => []

/-- When DAPS is released, the ciphering function, the integrity protection function and the header compression protocol that go are those of the released RLC entity: what the UE then uses is what it had for the other cell. -/
abbrev dapsReleaseKeepsOtherCell : Rule FunctionLeft where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := if x.sourceReleased then x.likeTarget = true else x.likeSource = true
  respected := ⟨.ciphering, true, false, true⟩
  broken := ⟨.integrity, false, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsReleaseKeepsOtherCell.watch : Watch dapsReleaseKeepsOtherCell where read := observe functionsLeft

/-! ## The DEFLATE blocks of a UDC packet -/

/-- The DEFLATE blocks of a compressed UDC packet that are not among its blocks with static Huffman codes. `types`: the block type of each, as far as they can be read: 0 for a block without compression, such as the empty one of Z_SYNC_FLUSH, 2 for one with its own Huffman codes, 3 for no type at all.
From: 38.323 5.14.1 -/
structure OtherBlocks where
  types : List Nat
deriving DecidableEq

/-- The number that these bits write, the first one the least significant. -/
def lowFirst (bits : List Bool) : Nat := bits.foldr (fun b n => 2 * n + b.toNat) 0
/-- Goes over blocks with static codes and blocks without compression, up to another block, the final one, or what cannot be read. A block without compression starts at an octet boundary, with its length on two octets and the complement of it. At most `fuel` blocks without compression. -/
def otherBlocks (fuel : Nat) (bits : List Bool) : List Nat := match fuel with
  | 0 => []
  | n + 1 => match staticBlocksEnd (bits.length + 1) false false bits with
    | none => []
    | some e => if e.final || e.rest.length < 3 then [] else
      let type := lowFirst ((e.rest.drop 1).take 2); let body := (e.rest.drop 3).drop ((e.rest.length - 3) % 8)
      type :: if type ≠ 0 || e.rest.head? == some true || body.length < 32 then [] else otherBlocks n (body.drop (32 + 8 * lowFirst (body.take 16)))
def Moment.udcOtherBlocks (b : Moment) : List OtherBlocks := b.udcPackets.filterMap fun x => if x.packet.fu = 1 then some ⟨otherBlocks (x.packet.block.length + 1) (x.packet.block.flatMap fun o => (List.range 8).map fun i => o.toNat / 2 ^ i % 2 == 1)⟩ else none

/-- The static Huffman coding tree of DEFLATE is used for all that a compressed UDC packet codes: none of its blocks, the first or a later one, brings a Huffman code of its own. A block that codes nothing, as Z_SYNC_FLUSH adds at the end, is no exception to it. -/
abbrev udcNoOtherHuffman : Rule OtherBlocks where
  sources := [⟨"38.323", "5.14.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.types ≠ []
  demands x := ∀ t ∈ x.types, t = 0
  respected := ⟨[0, 0]⟩
  broken := ⟨[0, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcNoOtherHuffman.watch : Watch udcNoOtherHuffman where read := observe (atOnce Moment.udcOtherBlocks)

/-! ## Scenarios -/

/-- A DAPS bearer where each cell has its keys and its ROHC. -/
def twoCells : PdcpConfig := { aDrb with rohcSend := some {}, rohcReceive := some {}, security := bothFunctions, daps := true, links := [{ kind := .am }, { kind := .am, target := true }], targetSecurity := ⟨some ⟨1, 3⟩, some ⟨2, 4⟩⟩, targetRohcSend := some { maxCid := 3, profiles := [1, 2] }, targetRohcReceive := some { maxCid := 3, profiles := [1, 2] } }
/-- What the two security functions take for an uplink PDU of eight octets after the header, with these two keys. -/
def uplinkWith (cipher protect count : Nat) : List PdcpAct := [.protects .integrity (some ⟨⟨2, protect⟩, .upInt, count, 0, 0, 0, 6⟩), .protects .ciphering (some ⟨⟨1, cipher⟩, .upEnc, count, 0, 0, 2, 10⟩)]

/-- One UE goes to the target cell: the source cell is released, and the PDU that follows has the keys and the ROHC of the target cell. Another one comes back to the source cell. A third one compresses an SDU with UDC. -/
def dapsPartsScenario : List Event :=
  story 1 "UE DRB1" ([.configured twoCells, .receives 1 (drbPdu 0 [42] [9, 9, 9, 9]), .usesTargetRohc true, .usesCid 3, .usesProfile 2, .decompressesTo [5], .delivers [5], .switchAsked,
    .reconfigured { aDrb with rohcSend := some { maxCid := 3, profiles := [1, 2] }, rohcReceive := some { maxCid := 3, profiles := [1, 2] }, security := ⟨some ⟨1, 3⟩, some ⟨2, 4⟩⟩, dapsSourceRelease := true },
    .hasSets 1 1 1, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [31, 32, 33, 34] [9, 9, 9, 9]), .carries 1, .usesCid 2, .usesProfile 2] ++ uplinkWith 3 4 0)
  ++ story 101 "UE DRB2" ([.configured twoCells, .reconfigured { aDrb with rohcSend := some {}, rohcReceive := some {}, security := bothFunctions }, .hasSets 1 1 1,
    .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [31, 32, 33, 34] [9, 9, 9, 9]), .carries 1, .usesCid 9] ++ uplinkWith 1 2 0)
  ++ story 201 "UE DRB3" [.configured { aDrb with udc := some { bufferSize := 8, dictionary := some [1, 2, 3] } }, .bufferIs [0, 0, 0, 0, 0, 1, 2, 3], .sduFromAbove 1 [6, 7] {}, .submits 0 (drbPdu 0 [0x89, 0x62, 0x63, 0x07, 0x00]), .carries 1]

def dapsPartsSubject : Subject where
  title := "NR PDCP: the functions of each cell of a DAPS bearer, and the blocks of a UDC packet"
  members := [⟨targetRohcAsConfigured.watch⟩, ⟨dapsReleaseKeepsOtherCell.watch⟩, ⟨dapsReleaseRemoves.watch⟩, ⟨udcNoOtherHuffman.watch⟩, ⟨udcStaticHuffman.watch⟩]
  scenario := dapsPartsScenario
  together := Or.inr (by decide +kernel)

-- a CID that only the source cell has room for
example : targetRohcAsConfigured.watch.judge (story 1 "e" [.configured twoCells, .receives 1 (drbPdu 0 [42] [9, 9, 9, 9]), .usesCid 9, .receives 0 (drbPdu 1 [42] [9, 9, 9, 9]), .usesCid 9]) = [(2, false)] := by decide +kernel
-- the source cell is released, and its keys go on being used
example : dapsReleaseKeepsOtherCell.watch.judge (story 1 "e" ([.configured twoCells, .reconfigured { aDrb with security := bothFunctions, dapsSourceRelease := true }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [31, 32, 33, 34] [9, 9, 9, 9]), .carries 1]
  ++ uplinkWith 1 2 0)) = [(2, false), (2, false)] := by decide +kernel
/-- After the octets 6, 7 with static codes: the block of the flush, a block with its own codes, and an octet 8 without compression then a block with its own codes. -/
example : [[0x62, 0x63, 0x07, 0x00], [0x62, 0x63, 0x07, 0x10], [0x62, 0x63, 0x07, 0x00, 0x01, 0x00, 0xfe, 0xff, 0x08, 0x04]].map (fun k => otherBlocks 9 ((k : Octets).flatMap fun o => (List.range 8).map fun i => o.toNat / 2 ^ i % 2 == 1)) = [[0], [2], [0, 2]] := by decide +kernel

end FiveG.NrPdcp
