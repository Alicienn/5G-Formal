import FiveG.NrPdcp.Formats
import FiveG.NrPdcp.SipDictionary

/-! Header compression with ROHC and EHC, uplink data compression, and the feedback of these protocols (38.323 5.7, 5.12, 5.14, annexes A and B). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets bitsAt)

/-! ## What is done to a PDU, and in which order -/

/-- All that an entity does to a PDCP Data PDU that it submits or receives, in this order. `rohc`, `ehc`, `udc`: whether each is configured for this direction and, for a DAPS bearer, for the cell of the PDU. `sdapControl`: the SDU is an SDAP Control PDU. `carriesIp`: it carries IP. `type`: what the SDU is, `none` when it is not known. `sidelink`: for a SLRB. `srb`: for an SRB, of Uu or of the sidelink.
`same`: the PDU is one that was submitted before, for a data recovery or for another link. `udcDone`: the SDU is submitted as UDC compressed it before. `waits`: the PDU received is discarded, or its SDU is only stored, so that it is decompressed later or never.
From: 38.323 5.1.2, 38.323 5.5, 38.323 5.2.1, 38.323 5.2.2.1, 38.323 5.7, 38.323 5.12, 38.323 5.14 -/
structure ProcessedPdu where
  sending : Bool := true
  sidelink : Bool := false
  rohc : Bool := false
  ehc : Bool := false
  udc : Bool := false
  sdapControl : Bool := false
  carriesIp : Bool := true
  type : Option SduType := some .ip
  srb : Bool := false
  same : Bool := false
  udcDone : Bool := false
  waits : Bool := false
  steps : List PdcpStep
deriving DecidableEq

def Moment.processedPdus (b : Moment) : List ProcessedPdu :=
  let c := b.before.config
  let ofPdu (sending : Bool) (l : Nat) (p : Octets) (x : ProcessedPdu) : List ProcessedPdu := b.notes.filterMap fun
    | .processes s =>
      let h := readHeader c (if sending then c.sendBits else c.receiveBits) p; let target := c.daps && (c.links[l]?).any (·.target)
      some { x with sending := sending, sidelink := c.bearer.isSidelink, srb := c.bearer.isSrb, rohc := if sending then (c.rohcOf l).isSome else if target then c.targetRohcReceive.isSome else c.rohcReceive.isSome, ehc := if sending then c.ehcSend else c.ehcReceive,
                    udc := c.udc.isSome && sending == c.atUe, sdapControl := isSdapControl c sending (dataField h (c.macLength (c.securityOf l)) p), steps := s }
    | _ => none
  match b.act with
  | .submits l p => if b.as_.control then [] else ofPdu true l p { carriesIp := b.as_.sdu.all (·.facts.carriesIp), type := b.as_.sdu.map (·.facts.type), same := b.as_.origin = .copy || (b.as_.origin = .again && b.before.tx.why = .recovery), udcDone := (b.before.udcKept l b.as_).isSome, steps := [] }
  | .receives l p => if isControl c p || invalidPdu c l p then [] else ofPdu false l p { carriesIp := !b.notes.contains .carriesNoIp, type := (readHeader c c.receiveBits p).type.bind (SduType.all[·]?), waits := b.reception.all fun d => d.dropped b.notes || (!c.outOfOrder && d.count != d.before.deliv), steps := [] }
  | _ => []

/-- In what comes first of the two, `s` comes before `t`. -/
def before (s t : PdcpStep) (l : List PdcpStep) : Bool := !l.contains s || !l.contains t || l.idxOf s < l.idxOf t
/-- ROHC is for this SDU: it carries IP and, in the sidelink, its SDU type is IP. -/
def ProcessedPdu.isIp (x : ProcessedPdu) : Bool := x.carriesIp && (!x.sidelink || x.type != some .nonIp && x.type != some .ethernet && x.type != some .unstructured && x.type != some .arp)

/-- In what it sends, the entity compresses headers first, then compresses with UDC, then protects the integrity, and ciphers last. -/
abbrev sendingOrder : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"38.323", "6.3.3"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sending = true
  demands x := before .rohc .udc x.steps = true ∧ before .ehc .udc x.steps = true ∧ (∀ s ∈ [.rohc, .ehc, .udc], before s .integrity x.steps = true ∧ before s .ciphering x.steps = true) ∧ before .integrity .ciphering x.steps = true
  respected := { ehc := true, rohc := true, steps := [.rohc, .ehc, .integrity, .ciphering] }
  broken := { steps := [.ciphering, .integrity] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendingOrder.watch : Watch sendingOrder where read := observe (atOnce Moment.processedPdus)

/-- In what it receives, it deciphers and verifies the integrity first, deciphering before verification, and decompresses after that. -/
abbrev receivingOrder : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.7.5"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.sending = false
  demands x := before .ciphering .integrity x.steps = true ∧ ∀ s ∈ [.rohc, .ehc, .udc], before .ciphering s x.steps = true ∧ before .integrity s x.steps = true
  respected := { sending := false, ehc := true, steps := [.ciphering, .integrity, .ehc] }
  broken := { sending := false, ehc := true, steps := [.ehc, .ciphering, .integrity] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivingOrder.watch : Watch receivingOrder where read := observe (atOnce Moment.processedPdus)

/-- If ROHC is configured, header compression using ROHC is performed on each PDCP SDU received from upper layers that carries IP; in the sidelink, if the SDU Type is IP. -/
abbrev rohcCompresses : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.2.3"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "6.3.12"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sending = true ∧ x.srb = false ∧ x.same = false ∧ x.rohc = true ∧ x.sdapControl = false ∧ x.isIp = true
  demands x := .rohc ∈ x.steps
  respected := { rohc := true, steps := [.rohc, .ciphering] }
  broken := { rohc := true, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcCompresses.watch : Watch rohcCompresses where read := observe (atOnce Moment.processedPdus)

/-- If ROHC is configured, header decompression using ROHC is performed on each PDCP Data PDU received that carries IP; in the sidelink, if the SDU Type is IP. Not when the PDU is discarded, because it fails the integrity verification or was received before; nor, yet, when its SDU has to wait in the reception buffer. -/
abbrev rohcDecompresses : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.2.4"⟩, ⟨"38.323", "5.7.5"⟩, ⟨"38.323", "6.3.12"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.sending = false ∧ x.srb = false ∧ x.waits = false ∧ x.rohc = true ∧ x.sdapControl = false ∧ x.isIp = true
  demands x := .rohc ∈ x.steps
  respected := { sending := false, rohc := true, steps := [.ciphering, .rohc] }
  broken := { sending := false, rohc := true, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcDecompresses.watch : Watch rohcDecompresses where read := observe (atOnce Moment.processedPdus)

/-- ROHC is not used where it is not configured, nor for an SDU of an SRB, because only user plane data is compressed, nor for an SDAP Control PDU, nor for an SDU whose type is not IP. -/
abbrev rohcOnlyWhereItIs : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.7.5"⟩, ⟨"38.323", "5.2.3"⟩, ⟨"38.323", "5.2.4"⟩, ⟨"38.323", "6.3.12"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.rohc = false ∨ x.sdapControl = true ∨ x.srb = true ∨ x.isIp = false
  demands x := .rohc ∉ x.steps
  respected := { rohc := true, sidelink := true, type := some .arp, steps := [.ciphering] }
  broken := { rohc := true, sidelink := true, type := some .arp, steps := [.rohc, .ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcOnlyWhereItIs.watch : Watch rohcOnlyWhereItIs where read := observe (atOnce Moment.processedPdus)

/-- With ROHC and EHC configured, a non-IP Ethernet packet received from upper layers bypasses the ROHC compressor, and one received from lower layers bypasses the ROHC decompressor: it is compressed or decompressed with EHC only. -/
abbrev nonIpBypassesRohc : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.12.7"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.rohc = true ∧ x.ehc = true ∧ x.carriesIp = false ∧ x.sdapControl = false ∧ x.srb = false
  demands x := .rohc ∉ x.steps ∧ (x.same = false ∧ x.waits = false → .ehc ∈ x.steps)
  respected := { rohc := true, ehc := true, carriesIp := false, steps := [.ehc, .ciphering] }
  broken := { rohc := true, ehc := true, carriesIp := false, steps := [.rohc, .ehc, .ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonIpBypassesRohc.watch : Watch nonIpBypassesRohc where read := observe (atOnce Moment.processedPdus)

/-- If EHC is configured, header compression using EHC is performed on each PDCP SDU received from upper layers. -/
abbrev ehcCompresses : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sending = true ∧ x.srb = false ∧ x.same = false ∧ x.ehc = true ∧ x.sdapControl = false
  demands x := .ehc ∈ x.steps
  respected := { ehc := true, steps := [.ehc, .ciphering] }
  broken := { ehc := true, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcCompresses.watch : Watch ehcCompresses where read := observe (atOnce Moment.processedPdus)

/-- If EHC is configured, header decompression using EHC is performed on each PDCP Data PDU received that is not discarded, at the latest when its SDU is delivered. -/
abbrev ehcDecompresses : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.sending = false ∧ x.srb = false ∧ x.waits = false ∧ x.ehc = true ∧ x.sdapControl = false
  demands x := .ehc ∈ x.steps
  respected := { sending := false, ehc := true, steps := [.ciphering, .ehc] }
  broken := { sending := false, ehc := true, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcDecompresses.watch : Watch ehcDecompresses where read := observe (atOnce Moment.processedPdus)

/-- EHC is not used where it is not configured, nor for an SDU of an SRB, because only user plane data is compressed, nor for an SDAP Control PDU. -/
abbrev ehcOnlyWhereItIs : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.ehc = false ∨ x.sdapControl = true ∨ x.srb = true
  demands x := .ehc ∉ x.steps
  respected := { steps := [.ciphering] }
  broken := { steps := [.ehc, .ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcOnlyWhereItIs.watch : Watch ehcOnlyWhereItIs where read := observe (atOnce Moment.processedPdus)

/-- If UDC is configured, the UE applies the UDC function to each PDCP SDU received from upper layers; at a re-establishment, to each SDU of an AM DRB that is not submitted as it was compressed before. -/
abbrev udcCompresses : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.14.2"⟩, ⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.14.4"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.sending = true ∧ x.srb = false ∧ x.same = false ∧ x.udcDone = false ∧ x.udc = true ∧ x.sdapControl = false
  demands x := .udc ∈ x.steps
  respected := { udc := true, steps := [.udc, .ciphering] }
  broken := { udc := true, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcCompresses.watch : Watch udcCompresses where read := observe (atOnce Moment.processedPdus)

/-- UDC is not used where it is not configured, nor for an SDU of an SRB, because only user plane data is compressed, nor for an SDAP Control PDU, nor in the downlink. -/
abbrev udcOnlyWhereItIs : Rule ProcessedPdu where
  sources := [⟨"38.323", "5.14.2"⟩, ⟨"38.323", "5.14.4"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.udc = false ∨ x.sdapControl = true ∨ x.srb = true
  demands x := .udc ∉ x.steps
  respected := { steps := [.ciphering] }
  broken := { steps := [.udc, .ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcOnlyWhereItIs.watch : Watch udcOnlyWhereItIs where read := observe (atOnce Moment.processedPdus)

/-- The SDAP header, or as much of it as is seen: what comes first in the Data field of a PDCP Data PDU, and in the SDU that it is made from or that it becomes. For an entity that compresses.
From: 38.323 5.7.4, 38.323 5.7.5, 38.323 5.12.4, 38.323 5.12.5, 38.323 5.14.4 -/
structure SdapHeaderKept where
  inPdu : Octets
  inSdu : Octets
deriving DecidableEq
def Moment.sdapHeadersKept (b : Moment) : List SdapHeaderKept :=
  let c := b.before.config
  let make (sending : Bool) (l : Nat) (p sdu : Octets) : List SdapHeaderKept :=
    let data := dataField (readHeader c (if sending then c.sendBits else c.receiveBits) p) (c.macLength (c.securityOf l)) p; let n := sdapLength c sending data
    if n = 0 || isSdapControl c sending data then [] else [⟨data.take n, sdu.take n⟩]
  match b.act with
  | .submits l p => if b.as_.control || !b.before.exists_ || !c.transforms l then [] else match b.as_.sdu with | some g => make true l p g.sdu | none => []
  | .receives l p => if !b.before.canReceive || isControl c p || invalidPdu c l p || !(c.rohcReceive.isSome || c.targetRohcReceive.isSome || c.ehcReceive || (!c.atUe && c.udc.isSome)) then [] else
    match b.first fun | .decompressesTo o => some o | _ => none with | some o => make false l p o | none => []
  | _ => []

/-- ROHC, EHC and UDC are not applicable to the SDAP header: it stands as it is before what they give, and the decompressed SDU has the one of the PDU. -/
abbrev sdapHeaderNotCompressed : Rule SdapHeaderKept where
  sources := [⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.7.5"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "5.14.4"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies _ := True
  demands x := x.inPdu = x.inSdu
  respected := ⟨[0x89], [0x89]⟩
  broken := ⟨[0x89], [0x09]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdapHeaderNotCompressed.watch : Watch sdapHeaderNotCompressed where read := observe (atOnce Moment.sdapHeadersKept)

/-- Which ROHC protocol an entity of a DAPS bearer uses for a PDU: the one of the target cell, or of the source cell. `toTarget`: the PDU goes to the target cell, or comes from it. `switched`: for the UE, uplink data switching has been requested; `none`: for the network, or for a PDU received.
From: 38.323 5.7.4, 38.323 5.7.5, 38.323 5.7.2 -/
structure RohcOfCell where
  sending : Bool
  toTarget : Bool
  usesTarget : Bool
  switched : Option Bool := none
deriving DecidableEq
def Moment.rohcOfCell (b : Moment) : List RohcOfCell := let c := b.before.config; if !c.daps then [] else match b.act with
  | .submits l _ => if b.as_.control then [] else b.notes.filterMap fun | .usesTargetRohc x => some ⟨true, (c.links[l]?).any (·.target), x, if c.atUe then some b.before.switched else none⟩ | _ => none
  | .receives l p => if isControl c p then [] else b.notes.filterMap fun | .usesTargetRohc x => some ⟨false, (c.links[l]?).any (·.target), x, none⟩ | _ => none
  | _ => []

/-- For a DAPS bearer, the header compression of an SDU uses the ROHC protocol configured for the cell to which the SDU is transmitted, source or target. -/
abbrev compressesForCell : Rule RohcOfCell where
  sources := [⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.7.2"⟩, ⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.sending = true
  demands x := x.usesTarget = x.toTarget
  respected := ⟨true, true, true, none⟩
  broken := ⟨true, true, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressesForCell.watch : Watch compressesForCell where read := observe (atOnce Moment.rohcOfCell)

/-- For a DAPS bearer, the header decompression uses the ROHC protocol configured for the cell from which the SDU is received, source or target. -/
abbrev decompressesForCell : Rule RohcOfCell where
  sources := [⟨"38.323", "5.7.5"⟩, ⟨"38.323", "5.7.2"⟩, ⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.sending = false
  demands x := x.usesTarget = x.toTarget
  respected := ⟨false, true, true, none⟩
  broken := ⟨false, true, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decompressesForCell.watch : Watch decompressesForCell where read := observe (atOnce Moment.rohcOfCell)

/-- For a DAPS bearer, the UE uses the ROHC compressor instance for the source cell before uplink data switching, and the one for the target cell after it. -/
abbrev compressorFollowsSwitching : Rule RohcOfCell where
  sources := [⟨"38.323", "5.7.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.sending = true ∧ x.switched ≠ none
  demands x := x.switched = some x.usesTarget
  respected := ⟨true, true, true, some true⟩
  broken := ⟨true, true, true, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressorFollowsSwitching.watch : Watch compressorFollowsSwitching where read := observe (atOnce Moment.rohcOfCell)

/-! ## ROHC -/

/-- The profiles of table 5.7.1-1. -/
def supportedProfiles : List Nat := [0x0000, 0x0001, 0x0002, 0x0003, 0x0004, 0x0006, 0x0101, 0x0102, 0x0103, 0x0104]
/-- The table has no other: whatever is changed in the list above is refused here. -/
example : ∀ p ∈ List.range 0x200, p ∈ supportedProfiles ↔ p ≤ 4 ∨ p = 6 ∨ (0x101 ≤ p ∧ p ≤ 0x104) := by decide +kernel

/-- How ROHC is configured for the two directions of an entity. `uplinkOnly`: this is uplinkOnlyROHC. `sidelink`: for a SLRB, whose directions are configured apart. `atUe`: `send` is the uplink.
From: 38.323 5.7.3, 38.323 5.7.1 -/
structure RohcSetup where
  atUe : Bool := true
  sidelink : Bool := false
  uplinkOnly : Bool := false
  send : Option RohcChannel
  receive : Option RohcChannel
deriving DecidableEq
def Moment.rohcSetups (b : Moment) : List RohcSetup := b.configGiven.flatMap fun c =>
  ([(c.rohcSend, c.rohcReceive)] ++ if c.daps then [(c.targetRohcSend, c.targetRohcReceive)] else []).filterMap fun (s, r) => if s.isNone && r.isNone then none else some ⟨c.atUe, c.bearer.isSidelink, c.uplinkOnlyRohc, s, r⟩

/-- The profiles that can be configured are those of table 5.7.1-1. -/
abbrev profilesSupported : Rule RohcSetup where
  sources := [⟨"38.323", "5.7.1"⟩, ⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["upper layers"]
  applies _ := True
  demands x := ∀ c ∈ x.send.toList ++ x.receive.toList, ∀ p ∈ c.profiles, p ∈ supportedProfiles
  respected := { send := some { profiles := [0, 1, 2, 3, 4, 6, 0x101, 0x102, 0x103, 0x104] }, receive := some { profiles := [0, 1, 2, 3, 4, 6, 0x101, 0x102, 0x103, 0x104] } }
  broken := { send := some { profiles := [1, 2] }, receive := some { profiles := [1, 5, 2] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesSupported.watch : Watch profilesSupported where read := observe (atOnce Moment.rohcSetups)

/-- If rohc is configured, there is one ROHC channel for the downlink and one for the uplink, with the same values of the parameters. -/
abbrev sameChannelParameters : Rule RohcSetup where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.sidelink = false ∧ x.uplinkOnly = false
  demands x := x.send = x.receive
  respected := { send := some {}, receive := some {} }
  broken := { send := some {}, receive := some { maxCid := 3 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameChannelParameters.watch : Watch sameChannelParameters where read := observe (atOnce Moment.rohcSetups)

/-- If uplinkOnlyROHC is configured, there is only one channel, for the uplink. -/
abbrev onlyUplinkChannel : Rule RohcSetup where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.sidelink = false ∧ x.uplinkOnly = true
  demands x := if x.atUe = true then x.receive = none else x.send = none
  respected := { uplinkOnly := true, send := some {}, receive := none }
  broken := { uplinkOnly := true, send := some {}, receive := some {} }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyUplinkChannel.watch : Watch onlyUplinkChannel where read := observe (atOnce Moment.rohcSetups)

/-- What an entity uses of a compression protocol. `maxCid`: MAX_CID, or MAX_CID_EHC_UL. `profiles`: those configured. `large`: LARGE_CIDS. `profile`: a ROHC profile in use. `segments`: ROHC segmentation is used. `contexts`: how many CIDs are in use for compressed flows. `cid`: one that is used.
From: 38.323 5.7.3, 38.323 5.12.3 -/
structure ProtocolUse where
  ehc : Bool := false
  maxCid : Option Nat := some 15
  profiles : List Nat := []
  large : Option Bool := none
  profile : Option Nat := none
  segments : Option Bool := none
  contexts : Option Nat := none
  cid : Option Nat := none
deriving DecidableEq
def Moment.protocolUses (b : Moment) : List ProtocolUse := let c := b.after.config
  let rohc := (c.rohcSend <|> c.rohcReceive).toList
  (b.notes.flatMap fun
    | .largeCids x => rohc.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, large := some x }
    | .usesProfile n => rohc.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, profile := some n }
    | .segmentsRohc x => rohc.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, segments := some x }
    | .usesCid n => rohc.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, cid := some n }
    | .contexts .rohcSend n => c.rohcSend.toList.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, contexts := some n }
    | .contexts .rohcReceive n => c.rohcReceive.toList.map fun r => { maxCid := some r.maxCid, profiles := r.profiles, contexts := some n }
    | .contexts .ehcSend n => if c.ehcSend && c.atUe then [{ ehc := true, maxCid := c.ehcMaxCid, contexts := some n }] else []
    | _ => [])
  ++ match b.data? with
    | some (l, p) => if c.atUe && b.before.exists_ then (b.before.ehcSent l p).toList.map fun e => { ehc := true, maxCid := c.ehcMaxCid, cid := some e.cid } else []
    | none => []

/-- LARGE_CIDS is TRUE if MAX_CID > 15, else FALSE. -/
abbrev largeCidsFollowsMaxCid : Rule ProtocolUse where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.large ≠ none
  demands x := ∀ m ∈ x.maxCid, x.large = some (decide (m > 15))
  respected := { large := some false }
  broken := { large := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def largeCidsFollowsMaxCid.watch : Watch largeCidsFollowsMaxCid where read := observe (atOnce Moment.protocolUses)

/-- The UE uses only the profiles that upper layers configured in PROFILES. -/
abbrev usesAllowedProfiles : Rule ProtocolUse where
  sources := [⟨"38.323", "5.7.3"⟩, ⟨"38.323", "5.7.1"⟩]
  strength := .must
  actors := ["UE", "PDCP entity"]
  applies x := x.profile ≠ none
  demands x := ∀ n ∈ x.profile, n ∈ x.profiles
  respected := { profiles := [1, 2, 4], profile := some 4 }
  broken := { profiles := [1, 2, 4], profile := some 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesAllowedProfiles.watch : Watch usesAllowedProfiles where read := observe (atOnce Moment.protocolUses)

/-- ROHC segmentation is not used. -/
abbrev noRohcSegmentation : Rule ProtocolUse where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.segments ≠ none
  demands x := x.segments = some false
  respected := { segments := some false }
  broken := { segments := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRohcSegmentation.watch : Watch noRohcSegmentation where read := observe (atOnce Moment.protocolUses)

/-- MAX_CID is the greatest CID value that can be used, and one CID value is always reserved for uncompressed flows: at most MAX_CID are in use for compressed flows. -/
abbrev rohcReservesCid : Rule ProtocolUse where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.ehc = false ∧ x.contexts ≠ none
  demands x := ∀ m ∈ x.maxCid, ∀ n ∈ x.contexts, n ≤ m
  respected := { contexts := some 15 }
  broken := { contexts := some 16 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcReservesCid.watch : Watch rohcReservesCid where read := observe (atOnce Moment.protocolUses)

/-- For EHC in the uplink, one CID value is always reserved for uncompressed flows: at most MAX_CID_EHC_UL are in use for compressed flows. -/
abbrev ehcReservesCid : Rule ProtocolUse where
  sources := [⟨"38.323", "5.12.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.ehc = true ∧ x.contexts ≠ none
  demands x := ∀ m ∈ x.maxCid, ∀ n ∈ x.contexts, n ≤ m
  respected := { ehc := true, contexts := some 15 }
  broken := { ehc := true, contexts := some 16 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcReservesCid.watch : Watch ehcReservesCid where read := observe (atOnce Moment.protocolUses)

/-- For EHC in the uplink, no CID is greater than MAX_CID_EHC_UL. -/
abbrev ehcCidWithinMax : Rule ProtocolUse where
  sources := [⟨"38.323", "5.12.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.ehc = true ∧ x.cid ≠ none
  demands x := ∀ m ∈ x.maxCid, ∀ n ∈ x.cid, n ≤ m
  respected := { ehc := true, cid := some 15 }
  broken := { ehc := true, cid := some 16 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcCidWithinMax.watch : Watch ehcCidWithinMax where read := observe (atOnce Moment.protocolUses)

/-- MAX_CID is the maximum CID value that can be used on a ROHC channel: no CID is greater. -/
abbrev rohcCidWithinMax : Rule ProtocolUse where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.ehc = false ∧ x.cid ≠ none
  demands x := ∀ m ∈ x.maxCid, ∀ n ∈ x.cid, n ≤ m
  respected := { cid := some 15 }
  broken := { cid := some 16 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcCidWithinMax.watch : Watch rohcCidWithinMax where read := observe (atOnce Moment.protocolUses)

/-! ## Feedback -/

/-- A feedback generated by the ROHC or the EHC protocol of an entity, or due to an EHC full header packet received. `submitted`: a PDCP Control PDU with it was submitted; otherwise the entity had all the time that it needs.
From: 38.323 5.7.6.1, 38.323 5.12.6.1, 38.323 A.1 -/
structure FeedbackSent where
  kind : ControlKind
  fullHeader : Bool := false
  submitted : Bool
deriving DecidableEq
def Moment.feedbackSent (b : Moment) : List FeedbackSent := let e := b.before; if !e.exists_ || e.suspended then [] else match b.act with
  | .settled => (e.feedback.map fun f => ⟨f.1, false, false⟩) ++ e.established.map fun _ => ⟨.ehcFeedback, true, false⟩
  | .submits _ p => if !b.as_.control then [] else match controlKind p with
    | some k => (if e.feedback.any fun f => f.1 == k && f.2.2 == p.drop 1 then [⟨k, false, true⟩] else [])
      ++ if k = .ehcFeedback && (readEhc e.config.ehcCidBits (p.drop 1)).any fun x => e.established.contains x.cid then [⟨.ehcFeedback, true, true⟩] else []
    | none => []
  | _ => []

/-- When an interspersed ROHC feedback is generated by the ROHC protocol, the corresponding PDCP Control PDU is submitted to lower layers. -/
abbrev rohcFeedbackSubmitted : Rule FeedbackSent where
  sources := [⟨"38.323", "5.7.6.1"⟩, ⟨"38.323", "6.2.3.2"⟩, ⟨"38.323", "6.3.11"⟩, ⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = .rohcFeedback
  demands x := x.submitted = true
  respected := ⟨.rohcFeedback, false, true⟩
  broken := ⟨.rohcFeedback, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcFeedbackSubmitted.watch : Watch rohcFeedbackSubmitted where read := observe (atOnce Moment.feedbackSent)

/-- When an EHC feedback is generated by the EHC protocol, the corresponding PDCP Control PDU is submitted to lower layers. -/
abbrev ehcFeedbackSubmitted : Rule FeedbackSent where
  sources := [⟨"38.323", "5.12.6.1"⟩, ⟨"38.323", "6.2.3.3"⟩, ⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = .ehcFeedback ∧ x.fullHeader = false
  demands x := x.submitted = true
  respected := ⟨.ehcFeedback, false, true⟩
  broken := ⟨.ehcFeedback, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcFeedbackSubmitted.watch : Watch ehcFeedbackSubmitted where read := observe (atOnce Moment.feedbackSent)

/-- When the EHC decompressor receives a Full Header packet, it establishes the EHC context that the CID identifies and transmits the EHC feedback to the EHC compressor. -/
abbrev fullHeaderAnswered : Rule FeedbackSent where
  sources := [⟨"38.323", "A.1"⟩]
  strength := .must
  actors := ["EHC decompressor", "receiving PDCP entity"]
  applies x := x.fullHeader = true
  demands x := x.submitted = true
  respected := ⟨.ehcFeedback, true, true⟩
  broken := ⟨.ehcFeedback, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullHeaderAnswered.watch : Watch fullHeaderAnswered where read := observe (atOnce Moment.feedbackSent)

/-- A PDCP Control PDU with a feedback is submitted. `generated`: its protocol generated this feedback.
From: 38.323 5.7.6.1, 38.323 5.12.6.1 -/
structure FeedbackOrigin where
  kind : ControlKind
  generated : Bool
deriving DecidableEq
/-- Only when the course says it: otherwise the feedback submitted is itself what shows that it was generated. -/
def Moment.feedbackOrigins (b : Moment) : List FeedbackOrigin := match b.act with
  | .submits _ p => if !b.as_.control || !b.before.exists_ then [] else match controlKind p with
    | some k => b.notes.filterMap fun | .feedbackGenerated x => some ⟨k, x⟩ | _ => none
    | none => []
  | _ => []

/-- A PDCP Control PDU for interspersed ROHC feedback or for EHC feedback is submitted when the protocol has generated this feedback: it carries none that the protocol did not generate. -/
abbrev feedbackOnlyIfGenerated : Rule FeedbackOrigin where
  sources := [⟨"38.323", "5.7.6.1"⟩, ⟨"38.323", "5.12.6.1"⟩, ⟨"38.323", "6.3.11"⟩, ⟨"38.323", "6.2.3.2"⟩, ⟨"38.323", "6.2.3.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = .rohcFeedback ∨ x.kind = .ehcFeedback
  demands x := x.generated = true
  respected := ⟨.rohcFeedback, true⟩
  broken := ⟨.rohcFeedback, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackOnlyIfGenerated.watch : Watch feedbackOnlyIfGenerated where read := observe (atOnce Moment.feedbackOrigins)

/-- The PDU Type with which a feedback that a protocol generated is submitted.
From: 38.323 6.3.8 -/
structure FeedbackType where
  kind : ControlKind
  type : Nat
deriving DecidableEq
/-- The PDU has the octets of a feedback that waits: of one with its own type, if there is one. -/
def Moment.feedbackTypes (b : Moment) : List FeedbackType := match b.act with
  | .submits _ p => if !b.as_.control || !b.before.exists_ || p.length < 1 then [] else
    let has (f : ControlKind × Bool × Octets) : Bool := if f.1 = .udcFeedback then p.length = 1 else !f.2.2.isEmpty && f.2.2 == p.drop 1
    let waits := b.before.feedback.filter has
    ((waits.find? fun f => some f.1 == controlKind p) <|> waits.head?).toList.map fun f => ⟨f.1, bitsAt p 1 3⟩
  | _ => []

/-- In the PDU Type field, 001 is interspersed ROHC feedback, 010 is EHC feedback and 011 is UDC feedback. -/
abbrev feedbackHasItsType : Rule FeedbackType where
  sources := [⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := (x.kind = .rohcFeedback → x.type = 1) ∧ (x.kind = .ehcFeedback → x.type = 2) ∧ (x.kind = .udcFeedback → x.type = 3)
  respected := ⟨.ehcFeedback, 2⟩
  broken := ⟨.ehcFeedback, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackHasItsType.watch : Watch feedbackHasItsType where read := observe (atOnce Moment.feedbackTypes)

/-- The compressor or decompressor to which a ROHC feedback refers.
From: 38.323 5.7.3 -/
structure FeedbackChannel where
  sending : Bool
  part : CompressionPart
deriving DecidableEq
def Moment.feedbackChannels (b : Moment) : List FeedbackChannel :=
  let make (sending : Bool) (p : Octets) : List FeedbackChannel := if !isControl b.before.config p || controlKind p != some .rohcFeedback then [] else b.notes.filterMap fun | .feedbackFor x => some ⟨sending, x⟩ | _ => none
  match b.act with | .submits _ p => make true p | .receives l p => if invalidPdu b.before.config l p then [] else make false p | _ => []

/-- Feedback received on one ROHC channel refers to the ROHC channel in the opposite direction for this same PDCP entity: what is received is for its own compressor, and what is submitted is about what its decompressor receives. -/
abbrev feedbackForOppositeChannel : Rule FeedbackChannel where
  sources := [⟨"38.323", "5.7.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies _ := True
  demands x := x.part = if x.sending = true then .rohcReceive else .rohcSend
  respected := ⟨false, .rohcSend⟩
  broken := ⟨false, .rohcReceive⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackForOppositeChannel.watch : Watch feedbackForOppositeChannel where read := observe (atOnce Moment.feedbackChannels)

/-- An EHC feedback packet submitted. `reserved`: its first bit. `known`: the CIDs for which the entity received a Full Header packet.
From: 38.323 A.1, 38.323 A.2.1.2 -/
structure EhcFeedbackSent where
  reserved : Nat := 0
  cid : Nat
  known : List Nat
deriving DecidableEq
def Moment.ehcFeedbackSent (b : Moment) : List EhcFeedbackSent := match b.pdu? with
  | some (_, p) => if !b.as_.control || controlKind p != some .ehcFeedback || !b.before.exists_ then [] else (readEhc b.before.config.ehcCidBits (p.drop 1)).toList.map fun e => ⟨e.first, e.cid, b.before.rx.contexts.keys⟩
  | none => []

/-- An EHC feedback says that the EHC context associated with its CID is successfully established: it is for a CID, not all zeros, for which a Full Header packet was received. Its R bit is 0. -/
abbrev ehcFeedbackForContext : Rule EhcFeedbackSent where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "A.2.1.2"⟩, ⟨"38.323", "A.2.2.2"⟩]
  strength := .must
  actors := ["EHC decompressor", "receiving PDCP entity"]
  applies _ := True
  demands x := x.cid ≠ 0 ∧ x.cid ∈ x.known ∧ x.reserved = 0
  respected := ⟨0, 3, [3]⟩
  broken := ⟨0, 0, [3]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcFeedbackForContext.watch : Watch ehcFeedbackForContext where read := observe (atOnce Moment.ehcFeedbackSent)

/-- A PDCP Control PDU received with a feedback, and what is given to the protocol that it is for. `came`: the feedback in the PDU; `none`: no such PDU was received. `given`: the feedback given; `none`: none is.
From: 38.323 5.7.6.2, 38.323 5.12.6.2, 38.323 5.14.5 -/
structure FeedbackReceived where
  kind : ControlKind
  came : Option Octets
  given : Option Octets
deriving DecidableEq
def Moment.feedbackReceived (b : Moment) : List FeedbackReceived := b.notes.filterMap fun
  | .givesFeedback k o x =>
    let came := match b.act with
      | .receives l p => if b.before.canReceive && !invalidPdu b.before.config l p && isControl b.before.config p && controlKind p == some k then some (if k = .udcFeedback then p else p.drop 1) else none
      | _ => none
    some ⟨k, came, if x then some o else none⟩
  | _ => none

/-- At reception of a PDCP Control PDU for interspersed ROHC feedback, it delivers this feedback to the associated ROHC protocol, the one of the opposite direction of the same entity. -/
abbrev rohcFeedbackDelivered : Rule FeedbackReceived where
  sources := [⟨"38.323", "5.7.6.2"⟩, ⟨"38.323", "5.7.3"⟩, ⟨"38.323", "6.2.3.2"⟩, ⟨"38.323", "6.3.11"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.kind = .rohcFeedback ∧ x.came ≠ none
  demands x := x.given = x.came
  respected := ⟨.rohcFeedback, some [3], some [3]⟩
  broken := ⟨.rohcFeedback, some [3], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcFeedbackDelivered.watch : Watch rohcFeedbackDelivered where read := observe (atOnce Moment.feedbackReceived)

/-- At reception of a PDCP Control PDU for EHC feedback, it delivers this feedback to the EHC protocol. -/
abbrev ehcFeedbackDelivered : Rule FeedbackReceived where
  sources := [⟨"38.323", "5.12.6.2"⟩, ⟨"38.323", "6.2.3.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.kind = .ehcFeedback ∧ x.came ≠ none
  demands x := x.given = x.came
  respected := ⟨.ehcFeedback, some [3], some [3]⟩
  broken := ⟨.ehcFeedback, some [3], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcFeedbackDelivered.watch : Watch ehcFeedbackDelivered where read := observe (atOnce Moment.feedbackReceived)

/-- At reception of a PDCP Control PDU for UDC feedback, it delivers this feedback to the UDC protocol. -/
abbrev udcFeedbackDelivered : Rule FeedbackReceived where
  sources := [⟨"38.323", "5.14.5"⟩, ⟨"38.323", "6.2.3.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.kind = .udcFeedback ∧ x.came ≠ none
  demands x := x.given = x.came
  respected := ⟨.udcFeedback, some [3], some [3]⟩
  broken := ⟨.udcFeedback, some [3], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcFeedbackDelivered.watch : Watch udcFeedbackDelivered where read := observe (atOnce Moment.feedbackReceived)

/-- It delivers to these protocols no feedback that did not come. -/
abbrev feedbackOnlyIfReceived : Rule FeedbackReceived where
  sources := [⟨"38.323", "5.7.6.2"⟩, ⟨"38.323", "5.12.6.2"⟩, ⟨"38.323", "5.14.5"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.came = none
  demands x := x.given = none
  respected := ⟨.ehcFeedback, none, none⟩
  broken := ⟨.ehcFeedback, none, some [3]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackOnlyIfReceived.watch : Watch feedbackOnlyIfReceived where read := observe (atOnce Moment.feedbackReceived)

/-! ## EHC packets -/

/-- An EHC packet sent, and the Ethernet packet of the SDU that it is made from. `full`: the F/C field is 0. `rest`: what follows the CID. `packet`: the Ethernet packet, without SDAP header. `alone`: ROHC does not change what follows the Ethernet header. `rohc`: the ROHC header in the packet, when the course gives it.
`context`: the Ethernet header last sent in a Full Header packet with this CID, and whether an EHC feedback for it was received since.
From: 38.323 A.1, 38.323 A.2 -/
structure EhcSent where
  full : Bool
  cid : Nat
  rest : Octets
  packet : Octets
  alone : Bool := true
  context : Option (Octets × Bool) := none
  rohc : Option Octets := none
deriving DecidableEq
/-- The Ethernet header: the two addresses, all 802.1Q TAG fields, LENGTH/TYPE. -/
def EhcSent.header (x : EhcSent) : Octets := x.packet.take (ethernetHeaderLength x.packet)
def EhcSent.after_ (x : EhcSent) : Octets := x.packet.drop (ethernetHeaderLength x.packet)
def Moment.ehcPackets (b : Moment) : List EhcSent := match b.data?, b.as_.sdu with
  | some (l, p), some g => if b.as_.origin = .copy || !b.before.exists_ then [] else let c := b.before.config
    (b.before.ehcSent l p).toList.map fun e => ⟨e.first = 0, e.cid, e.rest, g.sdu.drop (if c.sdapSend then 1 else 0), (c.rohcOf l).isNone || !g.facts.carriesIp, b.before.tx.contexts[e.cid]?, b.first fun | .rohcHeader o => some o | _ => none⟩
  | _, _ => []

/-- An EHC Full Header packet has F/C 0, the CID, and the original Ethernet header with all its fields, then what follows it. The EHC header comes after the SDAP header, and a ROHC header after the Ethernet header. -/
abbrev fullHeaderPacket : Rule EhcSent where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "A.2.1.1"⟩, ⟨"38.323", "A.2.2.1"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.12.7"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["EHC compressor", "transmitting PDCP entity"]
  applies x := x.full = true ∧ ¬(x.cid ≠ 0 ∧ x.context = some (x.header, true))
  demands x := x.rest.take x.header.length = x.header ∧ (x.alone = true → x.rest = x.packet) ∧ ∀ o ∈ x.rohc, (x.rest.drop x.header.length).take o.length = o
  respected := { full := true, cid := 3, rest := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8] }
  broken := { full := true, cid := 3, rest := [7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullHeaderPacket.watch : Watch fullHeaderPacket where read := observe (atOnce Moment.ehcPackets)

/-- An EHC Compressed Header packet has F/C 1, the CID, and only what is not stored in the EHC context: DESTINATION ADDRESS, SOURCE ADDRESS, all 802.1Q TAG fields and LENGTH/TYPE are removed; the padding is not. A ROHC header comes after the EHC header. The context of its CID has these fields. -/
abbrev compressedHeaderPacket : Rule EhcSent where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "A.2.1.1"⟩, ⟨"38.323", "A.2.2.1"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "6.3.3"⟩, ⟨"38.323", "5.12.7"⟩]
  strength := .must
  actors := ["EHC compressor", "transmitting PDCP entity"]
  applies x := x.full = false ∧ x.cid ≠ 0 ∧ x.context.any (·.2) = true
  demands x := x.context.map (·.1) = some x.header ∧ (x.alone = true → x.rest = x.after_) ∧ ∀ o ∈ x.rohc, x.rest.take o.length = o
  respected := { full := false, cid := 3, rest := [7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], true) }
  broken := { full := false, cid := 3, rest := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], true) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressedHeaderPacket.watch : Watch compressedHeaderPacket where read := observe (atOnce Moment.ehcPackets)

/-- The EHC compressor keeps transmitting Full Header packets until the EHC feedback is received from the EHC decompressor. -/
abbrev fullHeaderUntilFeedback : Rule EhcSent where
  sources := [⟨"38.323", "A.1"⟩]
  strength := .must
  actors := ["EHC compressor", "transmitting PDCP entity"]
  applies x := x.cid ≠ 0 ∧ x.context.any (·.2) = false
  demands x := x.full = true
  respected := { full := true, cid := 3, rest := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], false) }
  broken := { full := false, cid := 3, rest := [7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], false) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullHeaderUntilFeedback.watch : Watch fullHeaderUntilFeedback where read := observe (atOnce Moment.ehcPackets)

/-- After receiving the EHC feedback, it transmits Compressed Header packets for this CID, as long as the Ethernet header is the one of the context. -/
abbrev compressedAfterFeedback : Rule EhcSent where
  sources := [⟨"38.323", "A.1"⟩]
  strength := .must
  actors := ["EHC compressor", "transmitting PDCP entity"]
  applies x := x.cid ≠ 0 ∧ x.context = some (x.header, true)
  demands x := x.full = false
  respected := { full := false, cid := 3, rest := [7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], true) }
  broken := { full := true, cid := 3, rest := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], context := some ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9], true) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressedAfterFeedback.watch : Watch compressedAfterFeedback where read := observe (atOnce Moment.ehcPackets)

/-- A CID of all zeros says that the Ethernet header is uncompressed. -/
abbrev zeroCidIsUncompressed : Rule EhcSent where
  sources := [⟨"38.323", "A.2.2.2"⟩, ⟨"38.323", "5.12.3"⟩]
  strength := .must
  actors := ["EHC compressor", "transmitting PDCP entity"]
  applies x := x.cid = 0
  demands x := x.full = true ∧ x.rest.take x.header.length = x.header
  respected := { full := true, cid := 0, rest := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8] }
  broken := { full := false, cid := 0, rest := [7, 8], packet := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 9, 9, 7, 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroCidIsUncompressed.watch : Watch zeroCidIsUncompressed where read := observe (atOnce Moment.ehcPackets)

/-- An EHC packet received, and what the entity decompresses it to, without SDAP header. `context`: the Ethernet header stored for its CID. Only without ROHC, or for a non-IP packet, which bypasses it.
From: 38.323 A.1, 38.323 5.12.7 -/
structure EhcRestored where
  full : Bool
  cid : Nat
  rest : Octets
  context : Option Octets := none
  restored : Octets
deriving DecidableEq
def Moment.ehcRestored (b : Moment) : List EhcRestored := match b.act with
  | .receives l p => let c := b.before.config; if ((if (c.links[l]?).any (·.target) then c.targetRohcReceive else c.rohcReceive).isSome && !b.notes.contains .carriesNoIp) || invalidPdu c l p || !b.before.canReceive then [] else
    match b.before.ehcReceived l p, b.first (fun | .decompressesTo o => some o | _ => none) <|> (b.reception.bind fun d => if d.count = d.before.deliv then b.delivered.head? else none) with
    | some e, some o => [⟨e.first = 0, e.cid, e.rest, b.before.rx.contexts[e.cid]?, o.drop (if c.sdapReceive then 1 else 0)⟩]
    | _, _ => []
  | _ => []

/-- When the EHC decompressor receives a Compressed Header packet, it restores the original header fields from the stored EHC context identified by the CID. -/
abbrev restoresFromContext : Rule EhcRestored where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "5.12.7"⟩]
  strength := .must
  actors := ["EHC decompressor", "receiving PDCP entity"]
  applies x := x.full = false ∧ x.cid ≠ 0 ∧ x.context ≠ none
  demands x := ∀ h ∈ x.context, x.restored = h ++ x.rest
  respected := ⟨false, 3, [7], some [1, 2], [1, 2, 7]⟩
  broken := ⟨false, 3, [7], some [1, 2], [7]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresFromContext.watch : Watch restoresFromContext where read := observe (atOnce Moment.ehcRestored)

/-- A Full Header packet, or one whose CID is all zeros, has the original header: the EHC decompressor takes away the EHC header only. -/
abbrev takesFullHeader : Rule EhcRestored where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "A.2.1.1"⟩, ⟨"38.323", "A.2.2.2"⟩, ⟨"38.323", "5.12.5"⟩, ⟨"38.323", "5.12.7"⟩]
  strength := .must
  actors := ["EHC decompressor", "receiving PDCP entity"]
  applies x := x.full = true
  demands x := x.restored = x.rest
  respected := ⟨true, 3, [1, 2, 7], none, [1, 2, 7]⟩
  broken := ⟨true, 3, [1, 2, 7], none, [7]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesFullHeader.watch : Watch takesFullHeader where read := observe (atOnce Moment.ehcRestored)

/-- How many EHC contexts the decompressor has after a Data PDU, when the course says it. `expected`: those of the CIDs, not all zeros, for which a Full Header packet was received.
From: 38.323 A.1, 38.323 A.2.2.2 -/
structure EhcContextCount where
  expected : Nat
  count : Nat
deriving DecidableEq
def Moment.ehcContextCount (b : Moment) : List EhcContextCount := match b.act with
  | .receives .. => if !b.before.config.ehcReceive then [] else b.notes.filterMap fun | .contexts .ehcReceive n => some ⟨b.after.rx.contexts.size, n⟩ | _ => none
  | _ => []

/-- When the EHC decompressor receives a Full Header packet, it establishes the EHC context identified by the CID. It establishes none for the CID of all zeros. -/
abbrev contextForEachFullHeader : Rule EhcContextCount where
  sources := [⟨"38.323", "A.1"⟩, ⟨"38.323", "A.2.2.2"⟩]
  strength := .must
  actors := ["EHC decompressor", "receiving PDCP entity"]
  applies _ := True
  demands x := x.count = x.expected
  respected := ⟨1, 1⟩
  broken := ⟨1, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextForEachFullHeader.watch : Watch contextForEachFullHeader where read := observe (atOnce Moment.ehcContextCount)

/-! ## UDC -/

/-- A UDC packet sent. `sdu`: the PDCP SDU that it is made from, without SDAP header. `reset`: the UDC buffer reset procedure was done and no compressed packet was sent since; `none`: a re-establishment reset the buffer, and the text can be read in two ways: B.1 speaks of the reset procedure, B.2.2.2 of a buffer reset. `ends`: the first four and the last four octets of the compression buffer before the packet is put into it; empty when they are not known.
From: 38.323 B.1, 38.323 B.2 -/
structure UdcSent where
  packet : UdcPacket
  sdu : Octets
  reset : Option Bool := some false
  ends : Octets := []
deriving DecidableEq
def Moment.udcPackets (b : Moment) : List UdcSent := match b.data?, b.as_.sdu with
  | some (l, p), some g => if b.as_.origin = .copy || !b.before.exists_ || (b.before.udcKept l b.as_).isSome then [] else let c := b.before.config
    let u := b.notes.foldl (fun (e : PdcpEntity) n => match n with | .bufferIs _ => e.heed n | _ => e) b.before
    (b.before.udcSent l p).toList.map fun k => ⟨k, g.sdu.drop (if c.sdapSend then 1 else 0), if b.before.tx.udcReset then some true else if b.before.tx.udcRenewed then none else some false, (u.tx.udc.map (·.ends)).getD []⟩
  | _, _ => []

/-- The checksum of 38.323 B.2.2.3: the ones' complement of the last four bits of the sum of all halves of these octets. -/
def udcChecksum (ends : Octets) : Nat := 15 - (ends.foldl (fun s o => s + o.toNat / 16 + o.toNat % 16) 0) % 16

/-- The example of 38.323 B.2.3. -/
example : udcChecksum [0xc5, 0x3f, 0x19, 0x51, 0x7d, 0x8a, 0x9f, 0x9c] = 9 := by decide

/-- If the FU field is 0, the packet is not compressed: the UDC data block is the original PDCP SDU, after the SDAP header and the UDC header. -/
abbrev udcUncompressedPacket : Rule UdcSent where
  sources := [⟨"38.323", "B.1"⟩, ⟨"38.323", "B.2.1"⟩, ⟨"38.323", "B.2.2.1"⟩, ⟨"38.323", "5.14.3"⟩, ⟨"38.323", "5.14.4"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 0
  demands x := x.packet.block = x.sdu
  respected := ⟨⟨0, 0, 0, 0, [5, 6]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨0, 0, 0, 0, [5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcUncompressedPacket.watch : Watch udcUncompressedPacket where read := observe (atOnce Moment.udcPackets)

/-- The UDC header is FU, FR, two R bits and the checksum: the R bits are 0. -/
abbrev udcReservedBitsZero : Rule UdcSent where
  sources := [⟨"38.323", "B.2.1"⟩, ⟨"38.323", "6.3.6"⟩, ⟨"38.323", "5.14.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies _ := True
  demands x := x.packet.reserved = 0
  respected := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 1, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcReservedBitsZero.watch : Watch udcReservedBitsZero where read := observe (atOnce Moment.udcPackets)

/-- After the UDC buffer reset procedure (38.323 5.14.7), the FR field of the first compressed PDU is 1. -/
abbrev udcSaysReset : Rule UdcSent where
  sources := [⟨"38.323", "B.1"⟩, ⟨"38.323", "B.2.2.2"⟩, ⟨"38.323", "5.14.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1 ∧ x.reset = some true
  demands x := x.packet.fr = 1
  respected := ⟨⟨1, 1, 0, 15, [3, 5]⟩, [5, 6], true, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], true, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcSaysReset.watch : Watch udcSaysReset where read := observe (atOnce Moment.udcPackets)

/-- The FR field of any other compressed PDU is 0. The first one after a re-establishment that reset the buffer has its own rule, `udcSaysResetOfReestablishment`. -/
abbrev udcSaysNoReset : Rule UdcSent where
  sources := [⟨"38.323", "B.2.2.2"⟩, ⟨"38.323", "5.14.3"⟩, ⟨"38.323", "B.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1 ∧ x.reset = some false
  demands x := x.packet.fr = 0
  respected := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 1, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcSaysNoReset.watch : Watch udcSaysNoReset where read := observe (atOnce Moment.udcPackets)

/-- The Checksum field of a compressed packet is calculated from the first 4 bytes and the last 4 bytes of the compression buffer before the packet is put into it: the one's complement of the 4 last bits of the sum of their 16 halves. The buffer is a FIFO that holds the uncompressed SDUs of the compressed packets only. -/
abbrev udcChecksumIsRight : Rule UdcSent where
  sources := [⟨"38.323", "B.2.2.3"⟩, ⟨"38.323", "B.1"⟩, ⟨"38.323", "5.14.3"⟩, ⟨"38.323", "5.14.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1 ∧ x.ends.length = 8
  demands x := x.packet.checksum = udcChecksum x.ends
  respected := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 0, 14, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcChecksumIsRight.watch : Watch udcChecksumIsRight where read := observe (atOnce Moment.udcPackets)

/-- The four last bytes of Z_SYNC_FLUSH, 0x00 0x00 0xFF 0xFF, are removed before transmission. -/
abbrev udcRemovesFlushBytes : Rule UdcSent where
  sources := [⟨"38.323", "5.14.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1
  demands x := x.packet.block.drop (x.packet.block.length - 4) ≠ [0, 0, 0xff, 0xff]
  respected := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 0, 15, [3, 5, 0, 0, 0xff, 0xff]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcRemovesFlushBytes.watch : Watch udcRemovesFlushBytes where read := observe (atOnce Moment.udcPackets)

/-- The DEFLATE compression strategy is the static Huffman coding tree of RFC 1951: the first block of a compressed packet has block type 01. -/
abbrev udcStaticHuffman : Rule UdcSent where
  sources := [⟨"38.323", "5.14.1"⟩, ⟨"38.323", "B.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1
  demands x := ∃ o ∈ x.packet.block.head?, o.toNat / 2 % 4 = 1
  respected := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 0, 15, [5, 5]⟩, [5, 6], false, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcStaticHuffman.watch : Watch udcStaticHuffman where read := observe (atOnce Moment.udcPackets)

/-- The UDC data block of a packet sent, once decompressed, as the course gives it, and the SDU without its SDAP header.
From: 38.323 B.1, 38.323 B.2.2.1 -/
structure BlockContent where
  fu : Nat
  sdu : Octets
  content : Octets
deriving DecidableEq
def Moment.blockContents (b : Moment) : List BlockContent := b.udcPackets.flatMap fun x => b.notes.filterMap fun | .blockGives o => some ⟨x.packet.fu, x.sdu, o⟩ | _ => none

/-- With FU 1, the UDC data block is the DEFLATE compression of the PDCP SDU: decompressed, it gives the SDU. -/
abbrev udcBlockIsCompressedSdu : Rule BlockContent where
  sources := [⟨"38.323", "B.1"⟩, ⟨"38.323", "B.2.2.1"⟩, ⟨"38.323", "5.14.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.fu = 1
  demands x := x.content = x.sdu
  respected := ⟨1, [5, 6], [5, 6]⟩
  broken := ⟨1, [5, 6], [5]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcBlockIsCompressedSdu.watch : Watch udcBlockIsCompressedSdu where read := observe (atOnce Moment.blockContents)

/-- What the network does with the FR field of a UDC packet received. `resets`: it takes its buffer as reset.
From: 38.323 B.1, 38.323 B.2.2.2 -/
structure UdcHeaderUsed where
  fu : Nat
  fr : Nat
  resets : Bool
deriving DecidableEq
def Moment.udcHeadersUsed (b : Moment) : List UdcHeaderUsed := match b.act with
  | .receives l p =>
    let c := b.before.config; if c.atUe || c.udc.isNone || !b.before.canReceive || invalidPdu c l p || isControl c p then [] else
    let data := dataField (readHeader c c.receiveBits p) (c.macLength (c.securityOf l)) p
    if isSdapControl c false data then [] else match readUdc (data.drop (sdapLength c false data)) with
      | some u => b.notes.filterMap fun | .resets .udcBuffer x => some ⟨u.fu, u.fr, x⟩ | _ => none
      | none => []
  | _ => []

/-- The FR field is used only if the FU field is 1: in an uncompressed packet it says nothing, and the buffer is not taken as reset. -/
abbrev frOnlyWhenCompressed : Rule UdcHeaderUsed where
  sources := [⟨"38.323", "B.1"⟩, ⟨"38.323", "B.2.2.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fu = 0
  demands x := x.resets = false
  respected := ⟨0, 1, false⟩
  broken := ⟨0, 1, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frOnlyWhenCompressed.watch : Watch frOnlyWhenCompressed where read := observe (atOnce Moment.udcHeadersUsed)

/-- A UDC packet submitted again after a re-establishment with drb-ContinueUDC, or a data recovery, and the one that the SDU got before.
From: 38.323 5.1.2 -/
structure UdcKept where
  old : UdcPacket
  new : UdcPacket
deriving DecidableEq
def Moment.udcKept (b : Moment) : List UdcKept := match b.data? with
  | some (l, p) => match b.before.udcKept l b.as_, b.before.udcSent l p with | some x, some y => [⟨x, y⟩] | _, _ => []
  | none => []

/-- At a re-establishment, if drb-ContinueUDC is configured and the SDU has been compressed before, the SDU previously compressed is what is submitted again. -/
abbrev udcNotCompressedTwice : Rule UdcKept where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.new = x.old
  respected := ⟨⟨1, 0, 0, 15, [3]⟩, ⟨1, 0, 0, 15, [3]⟩⟩
  broken := ⟨⟨1, 0, 0, 15, [3]⟩, ⟨1, 0, 0, 2, [3]⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcNotCompressedTwice.watch : Watch udcNotCompressedTwice where read := observe (atOnce Moment.udcKept)

/-- The content of the UDC compression buffer. `why`: UDC was just configured, or reset by a re-establishment (`filled`); it was reset because of an error (`emptied`); or it is the one before a packet is put into it.
`expected`: the content that 38.323 gives it: zeros, with the end of the dictionary in its tail if there is one, zeros, or the octets of the SDUs compressed since.
From: 38.323 5.14.2, 38.323 5.14.6, 38.323 5.14.7 -/
inductive BufferMoment where
  | filled
  | emptied
  | inUse
deriving DecidableEq
/-- The buffer that the course gives, against the one expected. `dictionary`: a pre-defined dictionary is configured, the operator one or the standard one for SIP and SDP.
From: 38.323 5.14.2, 38.323 5.14.6, 38.323 5.14.7 -/
structure BufferContent where
  why : BufferMoment
  dictionary : Bool := false
  expected : Octets
  content : Octets
deriving DecidableEq
def Moment.bufferContents (b : Moment) : List BufferContent := match b.first fun | .bufferIs o => some o | _ => none with
  | none => []
  | some o => let c := b.after.config; match c.udc with
    | none => []
    | some u =>
      let expected (t : TransmissionMemory) : Octets := (t.udc.map fun x => x.read x.size (x.total - x.size)).getD []
      -- the SIP and SDP dictionary is a dictionary too; when the course does not give its octets, what fills the buffer is not known
      let dict := u.sipSdp || u.dictionary.isSome
      let fill : List BufferContent := if u.sipSdp && u.dictionary.isNone then [] else [⟨.filled, dict, u.filled, o⟩]
      if !c.compressesUdc then [] else match b.act with
      | .configured _ => fill
      | .reconfigured _ => if b.before.config.udc = c.udc then [⟨.inUse, dict, expected b.prescribed.tx, o⟩] else fill
      | .reestablishmentAsked _ => if !c.am then [] else if c.continueUdc then [⟨.inUse, dict, expected b.prescribed.tx, o⟩] else fill
      | .receives _ p => if isControl c p && controlKind p == some .udcFeedback && bitsAt p 4 1 = 1 then [⟨.emptied, dict, List.replicate u.bufferSize 0, o⟩] else [⟨.inUse, dict, expected b.prescribed.tx, o⟩]
      | .submits .. => [⟨.inUse, dict, expected b.before.tx, o⟩]
      | _ => []

/-- Upon configuration of UDC without a pre-defined dictionary, neither the operator one nor the standard one for SIP and SDP, the compression buffer is all zeros, of the size bufferSize. -/
abbrev bufferFilledWithZeros : Rule BufferContent where
  sources := [⟨"38.323", "5.14.2"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.why = .filled ∧ x.dictionary = false
  demands x := x.content = x.expected
  respected := ⟨.filled, false, [0, 0], [0, 0]⟩
  broken := ⟨.filled, false, [0, 0], [0, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferFilledWithZeros.watch : Watch bufferFilledWithZeros where read := observe (atOnce Moment.bufferContents)

/-- If a pre-defined dictionary is configured, the UE sets the compression buffer to all zeros and then puts the dictionary into its tail; if the dictionary is larger than the buffer, only the tail of the dictionary. So does a re-establishment for an AM DRB if drb-ContinueUDC is not configured. -/
abbrev bufferPrefilled : Rule BufferContent where
  sources := [⟨"38.323", "5.14.2"⟩, ⟨"38.323", "5.14.6"⟩, ⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.why = .filled ∧ x.dictionary = true
  demands x := x.content = x.expected
  respected := ⟨.filled, true, [0, 7], [0, 7]⟩
  broken := ⟨.filled, true, [0, 7], [7, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferPrefilled.watch : Watch bufferPrefilled where read := observe (atOnce Moment.bufferContents)

/-- For a UDC buffer reset, the UE resets the compression buffer to all zeros. -/
abbrev bufferResetToZeros : Rule BufferContent where
  sources := [⟨"38.323", "5.14.7"⟩, ⟨"38.323", "5.14.8"⟩, ⟨"38.323", "6.3.14"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.why = .emptied
  demands x := x.content = x.expected
  respected := ⟨.emptied, true, [0, 0], [0, 0]⟩
  broken := ⟨.emptied, true, [0, 0], [0, 7]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferResetToZeros.watch : Watch bufferResetToZeros where read := observe (atOnce Moment.bufferContents)

/-- The compression buffer acts as a FIFO, in which only the compressed packets are stored: it holds the last octets of what was put into it. -/
abbrev bufferIsFifo : Rule BufferContent where
  sources := [⟨"38.323", "5.14.6"⟩, ⟨"38.323", "5.14.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.why = .inUse
  demands x := x.content = x.expected
  respected := ⟨.inUse, false, [0, 7], [0, 7]⟩
  broken := ⟨.inUse, false, [0, 7], [7, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferIsFifo.watch : Watch bufferIsFifo where read := observe (atOnce Moment.bufferContents)

/-- Whether the UE resets the UDC compression buffer at reception of a UDC feedback. `error`: its FE field is 1.
From: 38.323 5.14.8, 38.323 6.3.14 -/
structure UdcFeedbackEffect where
  error : Bool
  reset : Bool
deriving DecidableEq
def Moment.udcFeedbackEffects (b : Moment) : List UdcFeedbackEffect := match b.act with
  | .receives l p => let c := b.before.config; if !b.before.canReceive || invalidPdu c l p || !isControl c p || controlKind p != some .udcFeedback || !c.compressesUdc then [] else
    b.notes.filterMap fun | .resets .udcBuffer x => some ⟨bitsAt p 4 1 = 1, x⟩ | _ => none
  | _ => []

/-- The standard dictionary for SIP and SDP that is configured, by its length.
From: 38.323 5.14.6 -/
structure SipDictionary where
  length : Nat
deriving DecidableEq
def Moment.sipDictionaries (b : Moment) : List SipDictionary := b.configGiven.filterMap fun c => c.udc.bind fun u => if u.sipSdp then u.dictionary.map fun d => ⟨d.length⟩ else none

/-- When the UE receives a UDC feedback with FE 1, a checksum error notification, it resets the UDC compression buffer. -/
abbrev errorResetsBuffer : Rule UdcFeedbackEffect where
  sources := [⟨"38.323", "5.14.8"⟩, ⟨"38.323", "6.3.14"⟩, ⟨"38.323", "5.14.7"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.error = true
  demands x := x.reset = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorResetsBuffer.watch : Watch errorResetsBuffer where read := observe (atOnce Moment.udcFeedbackEffects)

/-- With FE 0, no error, it does not reset it. -/
abbrev noErrorNoReset : Rule UdcFeedbackEffect where
  sources := [⟨"38.323", "5.14.8"⟩, ⟨"38.323", "6.3.14"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.error = false
  demands x := x.reset = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noErrorNoReset.watch : Watch noErrorNoReset where read := observe (atOnce Moment.udcFeedbackEffects)

/-- The standard dictionary for SIP and SDP is the first 3468 bytes of the dictionary for SigComp of RFC 3485. -/
abbrev sipDictionaryLength : Rule SipDictionary where
  sources := [⟨"38.323", "5.14.6"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.length = 3468
  respected := ⟨3468⟩
  broken := ⟨4836⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sipDictionaryLength.watch : Watch sipDictionaryLength where read := observe (atOnce Moment.sipDictionaries)

/-! ## UDC in the network, the end of a UDC data block, and the content of the SIP and SDP dictionary -/

/-- The UDC packet in a Data PDU that the network receives. -/
def Moment.udcReceived (b : Moment) : Option UdcPacket := match b.act with
  | .receives l p =>
    let c := b.before.config; if c.atUe || c.udc.isNone || !b.before.canReceive || invalidPdu c l p || isControl c p then none else
    let data := dataField (readHeader c c.receiveBits p) (c.macLength (c.securityOf l)) p
    if isSdapControl c false data then none else readUdc (data.drop (sdapLength c false data))
  | _ => none

/-- What the network does to a Data PDU of a DRB with UDC that it receives. `fu`: the FU field. `waits`, `steps`: as in `ProcessedPdu`.
From: 38.323 4.4, 38.323 B.2.2.1 -/
structure UdcProcessed where
  fu : Nat
  waits : Bool := false
  steps : List PdcpStep
deriving DecidableEq
def Moment.udcProcessed (b : Moment) : List UdcProcessed := b.udcReceived.toList.flatMap fun u => b.notes.filterMap fun
  | .processes s => some ⟨u.fu, b.reception.all fun d => d.dropped b.notes || (!b.before.config.outOfOrder && d.count != d.before.deliv), s⟩
  | _ => none

/-- The receiving PDCP entity of a DRB with UDC, in the network, decompresses with UDC each packet that is compressed (FU 1). Not when the PDU is discarded; nor, yet, when its SDU has to wait in the reception buffer. -/
abbrev udcDecompresses : Rule UdcProcessed where
  sources := [⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fu = 1 ∧ x.waits = false
  demands x := .udc ∈ x.steps
  respected := { fu := 1, steps := [.ciphering, .udc] }
  broken := { fu := 1, steps := [.ciphering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcDecompresses.watch : Watch udcDecompresses where read := observe (atOnce Moment.udcProcessed)

/-- Whether the network answers a UDC packet with a checksum error notification: a UDC feedback with FE 1, before anything else happens to the entity.
From: 38.323 B.1, 38.323 5.14.8 -/
structure UdcPacketAnswered where
  fu : Nat
  checksumError : Bool
deriving DecidableEq
def Moment.udcPacketAnswered (b : Moment) (later : List Moment) : List UdcPacketAnswered := b.udcReceived.toList.map fun u =>
  ⟨u.fu, (sameCause later).any fun m => m.pdu?.any fun (_, p) => isControl b.before.config p && controlKind p == some .udcFeedback && bitsAt p 4 1 = 1⟩

/-- The Checksum field is used only if the FU field is 1: the network finds no checksum error in an uncompressed packet, whatever its Checksum field says. -/
abbrev checksumOnlyWhenCompressed : Rule UdcPacketAnswered where
  sources := [⟨"38.323", "B.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.fu = 0
  demands x := x.checksumError = false
  respected := ⟨0, false⟩
  broken := ⟨0, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksumOnlyWhenCompressed.watch : Watch checksumOnlyWhenCompressed where read := observe Moment.udcPacketAnswered

/-- The number that these bits write, the first one the most significant, as in a Huffman code. -/
def codeValue (bits : List Bool) : Nat := bits.foldl (fun n b => 2 * n + b.toNat) 0

/-- The first symbol of these bits in the static Huffman code of RFC 1951 3.2.6 for literals and lengths, and the bits after it. -/
def staticSymbol (bits : List Bool) : Option (Nat × List Bool) :=
  let v (n : Nat) : Nat := codeValue (bits.take n)
  if (bits.take 7).length < 7 then none else if v 7 < 24 then some (v 7 + 256, bits.drop 7) else
  if (bits.take 8).length < 8 then none else if v 8 < 192 then some (v 8 - 48, bits.drop 8) else if v 8 < 200 then some (v 8 + 88, bits.drop 8) else
  if (bits.take 9).length < 9 then none else some (v 9 - 256, bits.drop 9)

/-- How the DEFLATE blocks with static Huffman codes at the start of a UDC data block end. `final`: the last of them is said to be the final one (BFINAL 1). `rest`: the bits after it, the least significant bit of each octet first.
From: 38.323 5.14.1 -/
structure StaticBlocksEnd where
  final : Bool
  rest : List Bool
deriving DecidableEq

/-- Goes over the blocks with static Huffman codes; at most `fuel` symbols and block headers. `inside`: the bits start inside a block, and `final` is its BFINAL. `none`: these bits are no such blocks. -/
def staticBlocksEnd (fuel : Nat) (inside final : Bool) (bits : List Bool) : Option StaticBlocksEnd := match fuel with
  | 0 => none
  | n + 1 =>
    if !inside then if bits[1]? == some true && bits[2]? == some false then staticBlocksEnd n true (bits[0]? == some true) (bits.drop 3) else some ⟨false, bits⟩ else
    match staticSymbol bits with
    | none => none
    | some (s, r) =>
      if s < 256 then staticBlocksEnd n true final r else if s = 256 then if final then some ⟨true, r⟩ else staticBlocksEnd n false false r else
      -- a length and a distance, each with its extra bits
      let r := r.drop (if s < 265 || s = 285 then 0 else (s - 261) / 4); let d := codeValue (r.take 5)
      if 285 < s || (r.take 5).length < 5 || 29 < d then none else staticBlocksEnd n true final (r.drop (5 + if d < 4 then 0 else d / 2 - 1))

def endOfStaticBlocks (block : Octets) : Option StaticBlocksEnd :=
  let bits := block.flatMap fun o => (List.range 8).map fun i => o.toNat / 2 ^ i % 2 == 1; staticBlocksEnd (bits.length + 1) false false bits

/-- What zlib gives with Z_SYNC_FLUSH and static codes for the octets 6, 7, and with Z_FINISH for 5, 6, each without its four last octets if they are those of the flush. -/
example : endOfStaticBlocks [0x62, 0x63, 0x07, 0x00] = some ⟨false, List.replicate 6 false⟩ ∧ (endOfStaticBlocks [0x63, 0x65, 0x03, 0x00]).map (·.final) = some true := by decide +kernel

def Moment.udcBlockEnds (b : Moment) : List StaticBlocksEnd := b.udcPackets.filterMap fun x => if x.packet.fu = 1 then endOfStaticBlocks x.packet.block else none

/-- The UDC data block is byte-aligned with Z_SYNC_FLUSH. After the last compressed block, which is not the final one, comes the header of an empty stored block, three bits 0, and bits 0 up to the end of the octet; the four octets that follow in this block have been removed. Not judged when more than that comes after the blocks with static codes, that is another block. -/
abbrev udcBlockIsAligned : Rule StaticBlocksEnd where
  sources := [⟨"38.323", "5.14.1"⟩]
  strength := .should
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.rest.length ≤ 10
  demands x := x.final = false ∧ 3 ≤ x.rest.length ∧ ∀ bit ∈ x.rest, bit = false
  respected := ⟨false, [false, false, false, false]⟩
  broken := ⟨true, [false, false, false, false]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcBlockIsAligned.watch : Watch udcBlockIsAligned where read := observe (atOnce Moment.udcBlockEnds)

/-- The octets of the standard dictionary for SIP and SDP that is configured.
From: 38.323 5.14.6 -/
structure SipDictionaryGiven where
  octets : Octets
deriving DecidableEq
def Moment.sipDictionariesGiven (b : Moment) : List SipDictionaryGiven := b.configGiven.filterMap fun c => c.udc.bind fun u => if u.sipSdp then u.dictionary.map (⟨·⟩) else none

/-- The standard dictionary for SIP and SDP has the octets of the start of the one of RFC 3485 (`sipDictionary`). -/
abbrev sipDictionaryContent : Rule SipDictionaryGiven where
  sources := [⟨"38.323", "5.14.6"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.octets = sipDictionary
  respected := ⟨sipDictionary⟩
  broken := ⟨List.replicate 3468 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sipDictionaryContent.watch : Watch sipDictionaryContent where read := observe (atOnce Moment.sipDictionariesGiven)

end FiveG.NrPdcp
