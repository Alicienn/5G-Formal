import FiveG.NrPdcp.Pairs

/-! Three things of 38.323 that an NR PDCP entity must not get wrong: a second set of functions without DAPS, the place of the UDC header behind an SDAP header, and the FR field after a re-establishment that reset the compression buffer. -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets)

/-! ## The sets of functions without DAPS -/

/-- Sidelink bearers are left out: they know no DAPS, and around a re-establishment they have a new key beside the old one. -/
def Moment.uuFunctionSets (b : Moment) : List FunctionSets := if b.after.config.bearer.isSidelink then [] else b.functionSets

/-- A second ciphering function, integrity protection function or header compression protocol comes with the configuration of DAPS: an entity for which DAPS is not configured has at most one of each. -/
abbrev oneSetWithoutDaps : Rule FunctionSets where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.daps = false
  demands x := x.ciphering ≤ 1 ∧ x.integrity ≤ 1 ∧ x.protocols ≤ 1
  respected := ⟨false, false, false, true, 1, 1, 1⟩
  broken := ⟨false, false, false, true, 2, 1, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSetWithoutDaps.watch : Watch oneSetWithoutDaps where read := observe (atOnce Moment.uuFunctionSets)

theorem dapsConfigurationAdds_or_oneSetWithoutDaps : Apart dapsConfigurationAdds oneSetWithoutDaps := ⟨fun x h k => by simp_all⟩
theorem dapsHasTwoSets_or_oneSetWithoutDaps : Apart dapsHasTwoSets oneSetWithoutDaps := ⟨fun x h k => by simp_all⟩

/-! ## The UDC header behind the SDAP header -/

/-- The start of the Data field of a PDCP Data PDU that a UE makes with UDC for a DRB with SDAP headers. `sdapHeader`: the octet of the SDAP header, as the SDU has it. `first`: the octet that comes first in the Data field. `follows`: a whole octet for the UDC header comes after it.
From: 38.323 5.14.3 -/
structure UdcHeaderPlace where
  sdapHeader : UInt8
  first : Option UInt8
  follows : Bool
deriving DecidableEq
/-- An SDAP Control PDU gets no UDC header. That it is one is read in the SDU, since a header at the wrong place would hide it. -/
def Moment.udcHeaderPlaces (b : Moment) : List UdcHeaderPlace := match b.data?, b.as_.sdu with
  | some (l, p), some g => let c := b.before.config
    if !b.before.exists_ || !c.compressesUdc || !c.bearer.isDrb || !c.sdapSend || isSdapControl c true g.sdu then [] else
    let data := dataField (readHeader c c.sendBits p) (c.macLength (c.securityOf l)) p
    g.sdu.head?.toList.map fun o => ⟨o, data.head?, 2 ≤ data.length⟩
  | _, _ => []

/-- For a DRB with both SDAP and UDC, the UDC header is located after the SDAP header: the Data field starts with the SDAP header. -/
abbrev udcHeaderAfterSdapHeader : Rule UdcHeaderPlace where
  sources := [⟨"38.323", "5.14.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies _ := True
  demands x := x.first = some x.sdapHeader ∧ x.follows = true
  respected := ⟨0x89, some 0x89, true⟩
  broken := ⟨0x89, some 0x00, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcHeaderAfterSdapHeader.watch : Watch udcHeaderAfterSdapHeader where read := observe (atOnce Moment.udcHeaderPlaces)

/-! ## The FR field after a re-establishment -/

/-- A re-establishment that resets the compression buffer is a reset of it like another: the FR field of the first compressed packet sent after it is 1. -/
abbrev udcSaysResetOfReestablishment : Rule UdcSent where
  sources := [⟨"38.323", "B.2.2.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.packet.fu = 1 ∧ x.reset = none
  demands x := x.packet.fr = 1
  respected := ⟨⟨1, 1, 0, 15, [3, 5]⟩, [5, 6], none, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  broken := ⟨⟨1, 0, 0, 15, [3, 5]⟩, [5, 6], none, [0, 0, 0, 0, 0, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcSaysResetOfReestablishment.watch : Watch udcSaysResetOfReestablishment where read := observe (atOnce Moment.udcPackets)

theorem udcSaysNoReset_or_udcSaysResetOfReestablishment : Apart udcSaysNoReset udcSaysResetOfReestablishment := ⟨fun x h k => by simp_all⟩
theorem udcSaysReset_or_udcSaysResetOfReestablishment : Apart udcSaysReset udcSaysResetOfReestablishment := ⟨fun x h k => by simp_all⟩
theorem udcSaysResetOfReestablishment_or_udcUncompressedPacket : Apart udcSaysResetOfReestablishment udcUncompressedPacket := ⟨fun x h k => by simp_all⟩

/-! ## Together -/

/-- A DRB with SDAP headers and UDC: an SDU compressed and one that is not. Another one without SDAP header, re-established: its first compressed packet has FR 1, the next one FR 0. -/
def setsAndHeadersScenario : List Event :=
  let c : PdcpConfig := { aDrb with udc := some { bufferSize := 8, dictionary := some [1, 2, 3] } }; let k : Octets := [0x62, 0x63, 0x07, 0x00]
  story 1 "UE DRB1" [.configured { c with sdapSend := true, sdapReceive := true }, .hasSets 1 1 0, .sduFromAbove 1 [0x85, 6, 7] {}, .submits 0 (drbPdu 0 (0x85 :: 0x89 :: k)), .carries 1, .sduFromAbove 2 [0x85, 8] {}, .submits 0 (drbPdu 1 [0x85, 0, 8]), .carries 2]
  ++ story 101 "UE DRB2" [.configured c, .sduFromAbove 1 [6, 7] {}, .submits 0 (drbPdu 0 (0x89 :: k)), .carries 1, .settled, .reestablishmentAsked c, .hasSets 1 1 0, .submits 0 (drbPdu 0 (0xc9 :: k)), .carries 1, .sduFromAbove 2 [6, 7] {}, .submits 0 (drbPdu 1 (0x8c :: k)), .carries 2]

def setsAndHeadersSubject : Subject where
  title := "NR PDCP: one set of functions without DAPS, the place of the UDC header, FR after a re-establishment"
  members := [⟨oneSetWithoutDaps.watch⟩, ⟨udcHeaderAfterSdapHeader.watch⟩, ⟨udcSaysResetOfReestablishment.watch⟩, ⟨udcSaysNoReset.watch⟩]
  scenario := setsAndHeadersScenario
  together := Or.inr (by decide +kernel)

-- two sets without DAPS; the UDC header before the SDAP header; the first packet after the re-establishment that hides the reset
example : oneSetWithoutDaps.watch.judge (story 1 "e" [.configured aDrb, .hasSets 2 2 1]) = [(1, false)] := by decide +kernel
example : udcHeaderAfterSdapHeader.watch.judge (story 1 "e" [.configured { aDrb with udc := some { bufferSize := 8 }, sdapSend := true }, .sduFromAbove 1 [0x85, 8] {}, .submits 0 (drbPdu 0 [0, 0x85, 8]), .carries 1]) = [(3, false)] := by decide +kernel
example : udcSaysResetOfReestablishment.watch.judge (story 1 "e" [.configured { aDrb with udc := some { bufferSize := 8 } }, .sduFromAbove 1 [6, 7] {}, .submits 0 (drbPdu 0 [0x89, 0x62, 0x63, 0x07, 0x00]), .carries 1, .settled,
  .reestablishmentAsked { aDrb with udc := some { bufferSize := 8 } }, .submits 0 (drbPdu 0 [0x89, 0x62, 0x63, 0x07, 0x00]), .carries 1]) = [(7, false)] := by decide +kernel

end FiveG.NrPdcp
