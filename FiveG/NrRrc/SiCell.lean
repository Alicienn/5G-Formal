import FiveG.NrRrc.SiRequest
import FiveG.NrRrc.Paging

/-! What a UE does with the MIB and SIB1 of a cell: whether the cell is barred, what it forwards, what it applies (38.331 5.2.2.4.1, 5.2.2.4.2). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)
open FiveG.NrIdle (inRrc ntnAccess atgAccess supportsNesCellDtx redCapUe eRedCapUe twoRxXrUe oneRxBranch twoRxBranches halfDuplexOnly fixedVsatUe mobileVsatUe aerialUe inSib1)

/-! ## 5.2.2.4.1: the MIB -/

def siNtnCapable := supporting "NTN access"
def siAtgCapable := supporting "ATG access"
/-- The MIB itself bars the cell: cellBarred is barred, for a UE outside RRC_CONNECTED or with T311 running, that is not using NTN or ATG with the capability, does not support nes-CellDTX-DRX, and is neither an IAB-MT nor an NCR-MT. -/
def siMibBars (x : RrcDeed []) : Bool :=
  siWithoutServing x && !(x.is ntnAccess && x.is siNtnCapable) && x.isNot supportsNesCellDtx && !(x.is atgAccess && x.is siAtgCapable) && x.isNot iabMt && x.isNot ncrMt && x.message.get "cellBarred" == some "barred"
def siUsesMib := applying "systemFrameNumber, pdcch-ConfigSIB1, subCarrierSpacingCommon, ssb-SubcarrierOffset and dmrs-TypeA-Position received"
def siMibCases : List (Act × SiCase) := [(siCellBarred, siMibBars), (siReselectsSameFrequency, siMibBars), (siUsesMib, fun x => !siMibBars x)]

/-- In RRC_IDLE, RRC_INACTIVE, or RRC_CONNECTED while T311 runs, a UE that receives a MIB with cellBarred set to barred considers the cell barred and re-selects another cell on the same frequency. This does not hold for a UE capable of NTN that uses NTN access, one capable of ATG that uses ATG access, one that supports nes-CellDTX-DRX, an IAB-MT or an NCR-MT: these, and every UE when cellBarred is not barred, apply the SFN, pdcch-ConfigSIB1, subCarrierSpacingCommon, ssb-SubcarrierOffset and dmrs-TypeA-Position received instead. -/
abbrev siMibBarring : Rule (RrcDeed (siMibCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got mib ∧ siWithoutServing x ∧ siInCases x siMibCases
  demands x := x.done = siDue x siMibCases
  respected := siOn (siAcquired mib [("cellBarred", "barred")]) siCellBarred [inRrc idleState]
  broken := siOn (siAcquired mib [("cellBarred", "barred")]) siCellBarred [inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMibBarring.watch : Watch siMibBarring where read := rrcDeeds (siMibCases.map (·.1))

/-- The UE stores the MIB that it acquires. When the MIB bars the cell, an (e)RedCap UE or a 2Rx XR UE still acquires SIB1 if ssb-SubcarrierOffset says that it is transmitted. -/
abbrev siMibSteps : Rule (RrcDeed [storing "the acquired MIB", siTakesSib1]) where
  sources := [⟨"38.331", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got mib ∧ (x.deed = storing "the acquired MIB" ∨ (siMibBars (x.retag []) ∧ (siEitherRedCap x ∨ x.is twoRxXrUe) ∧ x.is siSib1Scheduled ∧ x.deed = siTakesSib1))
  demands x := x.done = true
  respected := siOn (siAcquired mib [("cellBarred", "barred")]) siTakesSib1 [inRrc idleState, redCapUe, siSib1Scheduled]
  broken := siOn (siAcquired mib [("cellBarred", "barred")]) siTakesSib1 [inRrc idleState, redCapUe, siSib1Scheduled] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMibSteps.watch : Watch siMibSteps where read := rrcDeeds [storing "the acquired MIB", siTakesSib1]

/-! ## 5.2.2.4.2: does SIB1 bar the cell? -/

/-- The field of SIB1 is barred or absent: it is not notBarred. -/
def siShuts (x : RrcDeed []) (f : String) : Bool := x.message.get f != some "notBarred"
def siMibSaysBarred := fact "with cellBarred set to barred in the acquired MIB"
/-- SIB1 bars the cell for the kind of access: for NTN, by cellBarredNTN or, for a fixed or mobile VSAT UE, its own field, each barred or absent; for ATG, by cellBarredATG, barred or absent. -/
def siAccessBars (x : RrcDeed []) : Bool :=
  (x.is ntnAccess && (siShuts x "cellBarredNTN" || (x.is fixedVsatUe && siShuts x "cellBarredFixedVSAT") || (x.is mobileVsatUe && siShuts x "cellBarredMobileVSAT"))) || (x.is atgAccess && siShuts x "cellBarredATG")
def siNoHalfDuplex (x : RrcDeed []) : Bool := !x.message.has "halfDuplexRedCapAllowed" && x.is halfDuplexOnly
def siRedCapBars (x : RrcDeed []) : Bool := x.is redCapUe && (!x.message.has "intraFreqReselectionRedCap" || siNoHalfDuplex x)
def siERedCapBars (x : RrcDeed []) : Bool := x.is eRedCapUe && (!x.message.has "intraFreqReselection-eRedCap" || siNoHalfDuplex x)
def siNesBars (x : RrcDeed []) : Bool := x.is supportsNesCellDtx && x.is siMibSaysBarred && !x.message.has "cellBarredNES"
/-- One of the early checks of SIB1 bars the cell, and the procedure ends. -/
def siEarlyBar (x : RrcDeed []) : Bool := siWithoutServing x && (siAccessBars x || siRedCapBars x || siNesBars x || siERedCapBars x)
/-- The UE has to evaluate the barring criteria of 38.304: a field for its number of Rx branches is barred, or cellBarred2RxXR is there for a 2Rx XR UE. -/
def siRxBars (x : RrcDeed []) (one two : String) : Bool := (x.message.get one == some "barred" && x.is oneRxBranch) || (x.message.get two == some "barred" && x.is twoRxBranches)
def siEvaluationDue (x : RrcDeed []) : Bool :=
  siWithoutServing x && !siAccessBars x && ((x.is redCapUe && !siRedCapBars x && siRxBars x "cellBarredRedCap1Rx" "cellBarredRedCap2Rx") || (x.is twoRxXrUe && x.message.has "cellBarred2RxXR") ||
    (x.is eRedCapUe && !siNesBars x && !siERedCapBars x && siRxBars x "cellBarred-eRedCap1Rx" "cellBarred-eRedCap2Rx"))
def siEvaluatesBarring := carriesOut "evaluation of the cell barring criteria of 38.304"

/-- Facts of the general checks: what the UE supports of the bands and bandwidths of SIB1. For an (e)RedCap UE the bandwidths are those of its own initial BWPs where they are configured. -/
def siBandFits := supporting "a band of frequencyBandList or frequencyBandListAerial, for downlink in TDD and for uplink in FDD, not downlink only"
def siEmissionFits := supporting "an additionalSpectrumEmission of nr-NS-PmaxList or nr-NS-PmaxListAerial for a supported band"
def siWideAreaNcr := fact "a wide area NCR-MT"
def siUlWidthFits := supporting "an uplink bandwidth at most the carrierBandwidth and at least that of the initial uplink BWP"
def siDlWidthFits := supporting "a downlink bandwidth at most the carrierBandwidth and at least that of the initial downlink BWP"
def siShiftSupported := supporting "the 7.5 kHz frequency shift on this band"
def siTddCell := fact "in a TDD cell"
def siFullDuplex := supporting "full-duplex FDD operation on this band"
def siDuplexFits (x : RrcDeed []) : Bool := !siEitherRedCap x || x.is siTddCell || x.message.has "halfDuplexRedCapAllowed" || x.is siFullDuplex
def siCellFits (x : RrcDeed []) : Bool :=
  x.is siBandFits && (x.is iabMt || x.is siWideAreaNcr || x.is siEmissionFits) && x.is siUlWidthFits && x.is siDlWidthFits && (!x.message.has "frequencyShift7p5khz" || x.is siShiftSupported) && siDuplexFits x
def siNoTrackingArea := fact "without trackingAreaCode and trackingAreaList in SIB1 for the selected, the registered and the equivalent PLMNs"
def siMobileIab := fact "a mobile IAB-MT"
def siIabOffered := sibHas inSib1 "iab-Support for a selected, registered or equivalent PLMN or SNPN"
def siMobileIabOffered := sibHas inSib1 "mobileIAB-Support for a selected, registered or equivalent PLMN or SNPN"
/-- The cell fits, but lacks a tracking area or the support for this kind of node. -/
def siLateBar (x : RrcDeed []) : Bool :=
  x.is siNoTrackingArea || (x.is iabMt && x.isNot siMobileIab && x.isNot siIabOffered) || (x.is ncrMt && !x.message.has "ncr-Support") || (x.is siMobileIab && x.isNot siMobileIabOffered)
/-- A band of frequencyBandListAerial suits the UE, with nr-NS-PmaxListAerial, or without it but with the nr-NS-PmaxList of the same band. -/
def siAerialBand := supporting "a band of frequencyBandListAerial with an additionalSpectrumEmission of its nr-NS-PmaxListAerial"
def siAerialBandPlain := supporting "a band of frequencyBandListAerial without nr-NS-PmaxListAerial, with an additionalSpectrumEmission of nr-NS-PmaxList for the same band in frequencyBandList"
def siAerialBar (x : RrcDeed []) : Bool := x.is aerialUe && x.isNot siAerialBand && x.isNot siAerialBandPlain && x.message.has "frequencyBandListAerial"
/-- SIB1 bars the cell and the UE re-selects by the rules for the barred cell; or as if the re-selection on that frequency were not allowed. -/
def siPlainBar : SiCase := fun x => siEarlyBar x || (siWithoutServing x && siCellFits x && siLateBar x)
def siStrictBar : SiCase := fun x => siWithoutServing x && !siEarlyBar x && (!siCellFits x || (!siLateBar x && siAerialBar x))
def siSib1Bars : SiCase := fun x => siPlainBar x || siStrictBar x
/-- Nothing bars the cell: the UE goes on with SIB1. -/
def siSib1Serves (x : RrcDeed []) : Bool := siWithoutServing x && !siSib1Bars x && !(siEvaluationDue x && x.didEarlier siCellBarred)
def siOtherBar := fact "with another reason in 38.304 to take the cell as barred"
/-- An L2 U2N Remote UE or L2 Intermediate U2N Relay UE out of coverage that takes SIB1 from its relay: it decides itself whether the radio parameters of SIB1 count. -/
def siSib1FromRelay := fact "out of coverage, receiving SIB1 from its connected parent L2 U2N Relay UE"
def siSib1BarCases : List (Act × SiCase) := [(siCellBarred, siSib1Bars), (siReselectsSameFrequency, siPlainBar), (siReselectsNotAllowed, siStrictBar)]

/-- In RRC_IDLE, RRC_INACTIVE, or RRC_CONNECTED while T311 runs, SIB1 makes the UE consider the cell barred and re-select on the same frequency when: for NTN access, cellBarredNTN, or the field for a fixed or a mobile VSAT UE, is barred or absent; for ATG access, cellBarredATG is; for a RedCap or eRedCap UE, its intraFreqReselection field is absent, or halfDuplexRedCapAllowed is absent and the UE only has half-duplex FDD; for a UE that supports nes-CellDTX-DRX, the MIB says barred and cellBarredNES is absent; or the cell fits the UE but gives no tracking area for its networks, no iab-Support to an IAB-MT, no mobileIAB-Support to a mobile one, or no ncr-Support to an NCR-MT.
    It re-selects as if the same frequency were not allowed when the cell does not fit what it supports in band, spectrum emission, bandwidths, frequency shift or duplex mode, or when an aerial UE finds frequencyBandListAerial with no band for it. Without such a reason, or another one of 38.304, the cell is not barred. -/
abbrev siSib1Barring : Rule (RrcDeed (siSib1BarCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.isNot siOtherBar ∧ x.isNot siSib1FromRelay ∧ ¬ siEvaluationDue (x.retag []) ∧ siInCases x siSib1BarCases
  demands x := x.done = siDue x siSib1BarCases
  respected := siOn (siAcquired inSib1) siCellBarred [inRrc idleState, atgAccess]
  broken := siOn (siAcquired inSib1) siCellBarred [inRrc idleState, atgAccess] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSib1Barring.watch : Watch siSib1Barring where read := rrcDeeds (siSib1BarCases.map (·.1))

/-- When SIB1 sets to barred the field for the number of Rx branches of a RedCap or eRedCap UE, or has cellBarred2RxXR for a 2Rx XR UE, and nothing before it barred the cell, the UE evaluates the barring criteria of 38.304; if it then considers the cell barred, it re-selects another cell on the same frequency. -/
abbrev siEvaluatesSib1Bar : Rule (RrcDeed [siEvaluatesBarring, siReselectsSameFrequency]) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siEvaluationDue (x.retag []) ∧ (x.deed = siEvaluatesBarring ∨ (x.didEarlier siEvaluatesBarring ∧ x.didEarlier siCellBarred ∧ x.deed = siReselectsSameFrequency))
  demands x := x.done = true
  respected := siOn (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) siEvaluatesBarring [inRrc idleState, twoRxXrUe]
  broken := siOn (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) siEvaluatesBarring [inRrc idleState, twoRxXrUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siEvaluatesSib1Bar.watch : Watch siEvaluatesSib1Bar where read := rrcDeeds [siEvaluatesBarring, siReselectsSameFrequency]

/-! ## 5.2.2.4.2: what the UE does in a cell that serves -/

/-- For the examples: a UE in RRC_IDLE whose capabilities fit the cell. -/
def siFitting : List Act := [inRrc idleState, siBandFits, siEmissionFits, siUlWidthFits, siDlWidthFits]

/-- Values for the radio of the cell. -/
def siSelectsBand (what : String) : Act := carriesOut ("selection of the first supported band of " ++ what)
def siAerialEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxListAerial for the selected band"
def siPmaxThere := fact "finding additionalPmax in the entry of the additionalSpectrumEmission selected"
def siSulPmaxThere := fact "finding additionalPmax in the entry of the additionalSpectrumEmission selected for the supplementaryUplink"
def siSulBand := supporting "a band of frequencyBandList of supplementaryUplink"
def siSulEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxList for a supported supplementary uplink band"
def siSulWidth := supporting "an uplink bandwidth at most the carrierBandwidth of supplementaryUplink and at least that of the initial uplink BWP of the SUL"
def siSulFullDuplex := supporting "full-duplex FDD operation on the bands of supplementaryUplink"
def siSulServes : SiCase := fun x => x.message.has "supplementaryUplink" && siAll [siSulBand, siSulEmission, siSulWidth] x &&
  (!siEitherRedCap x || x.is siTddCell || x.message.has "halfDuplexRedCapAllowed" || x.is siSulFullDuplex)
def siAerialEmissionUsed : SiCase := siAll [aerialUe, siAerialEmission]
def siRadioCases : List (Act × SiCase) :=
  [(applying "supported uplink channel bandwidth within the carrierBandwidth and at least that of the initial uplink BWP", siAlways), (applying "supported downlink channel bandwidth within the carrierBandwidth and at least that of the initial downlink BWP", siAlways),
   (siSelectsBand "frequencyBandListAerial with nr-NS-PmaxListAerial and a supported additionalSpectrumEmission there", siAll [aerialUe, siAerialBand]),
   (siSelectsBand "frequencyBandListAerial without nr-NS-PmaxListAerial, with a supported additionalSpectrumEmission for the same band in frequencyBandList", fun x => x.is aerialUe && x.isNot siAerialBand && x.is siAerialBandPlain),
   (siSelectsBand "frequencyBandList with a supported additionalSpectrumEmission if given, and full-duplex FDD for an (e)RedCap UE where halfDuplexRedCapAllowed is absent", fun x => !(x.is aerialUe && (x.is siAerialBand || x.is siAerialBandPlain))),
   (applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxListAerial", siAerialEmissionUsed), (applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxList", fun x => !siAerialEmissionUsed x),
   (applying "additionalPmax for UL", siAll [siPmaxThere]), (applying "p-Max of uplinkConfigCommon for UL", siNone [siPmaxThere]),
   (considering "supplementary uplink" "configured in the serving cell", siSulServes), (siSelectsBand "frequencyBandList of supplementaryUplink, under the same conditions", siSulServes),
   (applying "supported supplementary uplink channel bandwidth within its carrierBandwidth and at least that of its initial BWP", siSulServes), (applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxList for supplementaryUplink", siSulServes),
   (applying "additionalPmax of supplementaryUplink for SUL", fun x => siSulServes x && x.is siSulPmaxThere), (applying "p-Max of supplementaryUplink for SUL", fun x => siSulServes x && x.isNot siSulPmaxThere),
   (applying "configuration of servingCellConfigCommon", siAlways), (applying "specified PCCH configuration of 9.1.1.3", siAlways)]

/-- In a cell that SIB1 does not bar, outside RRC_CONNECTED or while T311 runs, the UE applies an uplink and a downlink channel bandwidth within the carrier and at least as wide as the initial BWPs, servingCellConfigCommon and the specified PCCH configuration. It selects the first band that it supports: an aerial UE in frequencyBandListAerial, first with nr-NS-PmaxListAerial, then without it; otherwise in frequencyBandList. It applies the first additionalSpectrumEmission that it supports, of nr-NS-PmaxListAerial for an aerial UE that supports one there, of nr-NS-PmaxList otherwise, with its additionalPmax for UL, or p-Max where there is none. When supplementaryUplink is there and it supports a band, an emission and a bandwidth of it in the duplex mode, it takes SUL as configured and chooses its band, bandwidth, emission and power the same way; otherwise it does none of this for SUL. -/
abbrev siAppliesRadio : Rule (RrcDeed (siRadioCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siSib1Serves (x.retag []) ∧ x.isNot siSib1FromRelay ∧ siInCases x siRadioCases
  demands x := x.done = siDue x siRadioCases
  respected := siOn (siAcquired inSib1) (applying "p-Max of uplinkConfigCommon for UL") siFitting
  broken := siOn (siAcquired inSib1) (applying "additionalPmax for UL") siFitting
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siAppliesRadio.watch : Watch siAppliesRadio where read := rrcDeeds (siRadioCases.map (·.1))

/-- What SIB1 makes the UE forward to upper layers, where it applies. -/
def siForwardCases : List (Act × SiCase) :=
  [(forwardsUpper "cellIdentity", siAlways), (forwardsUpper "trackingAreaCode", siField "trackingAreaCode"), (forwardsUpper "trackingAreaList", siField "trackingAreaList"), (forwardsUpper "posSIB-MappingInfo", siField "posSIB-MappingInfo")]
def siSelectionAssistance := "UAC-AccessCategory1-SelectionAssistanceInfo or UAC-AC1-SelectAssistInfo for the selected PLMN or SNPN"
def siCampForwardCases : List (Act × SiCase) := siForwardCases ++
  [(forwardsUpper "PLMN identity, SNPN identity or PNI-NPN identity", siAlways), (forwardsUpper "ims-EmergencySupport", siField "ims-EmergencySupport"), (forwardsUpper "eCallOverIMS-Support", siField "eCallOverIMS-Support"),
   (forwardsUpper siSelectionAssistance, fun x => ["a", "b", "c"].any (x.message.says siSelectionAssistance)),
   (forwardsUpper "indicators of SNPN-AccessInfo with their SNPN identities", fun x => x.is establishmentSnpnMode && x.message.has "SNPN-AccessInfo")]

/-- In such a cell the UE forwards to upper layers the cellIdentity and the network identity; the trackingAreaCode, trackingAreaList, posSIB-MappingInfo, ims-EmergencySupport and eCallOverIMS-Support that SIB1 has; the selection assistance information for Access Category 1 of the selected network when its value is a, b or c; and, in SNPN access mode, the indicators of SNPN-AccessInfo with their SNPN identities. -/
abbrev siForwardsFromSib1 : Rule (RrcDeed (siCampForwardCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siSib1Serves (x.retag []) ∧ siInCases x siCampForwardCases
  demands x := x.done = siDue x siCampForwardCases
  respected := siOn (siAcquired inSib1) (forwardsUpper "cellIdentity") siFitting
  broken := siOn (siAcquired inSib1 [("ims-EmergencySupport", "true")]) (forwardsUpper "ims-EmergencySupport") siFitting (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siForwardsFromSib1.watch : Watch siForwardsFromSib1 where read := rrcDeeds (siCampForwardCases.map (·.1))

def siUpperWillSend := fact "with upper layers triggering a message transmission because of the information forwarded"
def siOutsideRna := fact "in a serving cell outside the configured ran-NotificationAreaInfo"
def siMulticastInactive := configuredWith "reception of MBS multicast in RRC_INACTIVE"
/-- The cell is new for the multicast configuration: another than the one where the UE was configured in RRC_CONNECTED, after a cell selection, or the one after a cell re-selection. -/
def siNewMulticastCell := fact "after a cell re-selection, or a cell selection of another cell than the one where multicast reception was configured in RRC_CONNECTED"
def siPtmMissing := fact "without PTM configuration on the multicast MCCH for a joined session for which it was indicated to stop monitoring G-RNTI"
def siCampUpdateCases : List (Act × SiCase) :=
  [(actsAs "5.3.13.8", siAll [siOutsideRna]), (actsAs "5.3.13.1d", fun x => x.is siMulticastInactive && x.is siNewMulticastCell && (x.isNot (siScheduled "SIB24") || x.is siPtmMissing))]
/-- In RRC_INACTIVE, when what the UE forwards does not make upper layers send a message, SIB1 makes it initiate an RNA update as 5.3.13.8 says if the serving cell is outside its RNA; and, if it is configured to receive multicast in RRC_INACTIVE, resume for multicast as 5.3.13.1d says when, in the new cell, SIB24 is not scheduled, or the multicast MCCH lacks the PTM configuration of a joined session for which it was told to stop monitoring G-RNTI. It starts neither for another reason at this point. -/
abbrev siResumesFromSib1 : Rule (RrcDeed (siCampUpdateCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siSib1Serves (x.retag []) ∧ x.inState inactiveState ∧ x.isNot siUpperWillSend ∧ siInCases x siCampUpdateCases
  demands x := x.done = siDue x siCampUpdateCases
  respected := siOn (siAcquired inSib1) (actsAs "5.3.13.8") (siFitting.tail ++ [inRrc inactiveState, siOutsideRna])
  broken := siOn (siAcquired inSib1) (actsAs "5.3.13.8") (siFitting.tail ++ [inRrc inactiveState])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siResumesFromSib1.watch : Watch siResumesFromSib1 where read := rrcDeeds (siCampUpdateCases.map (·.1))

def siSibStored := fact "with a stored valid version of a SIB required in the cell"
def siPosStored := fact "with a stored valid version of a required posSIB"
def siUsesRequiredSib := applying "stored version of the required SIB"
def siUsesRequiredPos := applying "stored version of the required posSIB"
def siFetchCases : List (Act × SiCase) :=
  [(siUsesRequiredSib, siAll [siSibStored]), (siUsesRequiredPos, siAll [siPosStored]), (siAcquires "SI messages broadcast with a required SIB", siAll [siNeedsSibOnAir]), (actsAs "5.2.2.3.3", siAll [siNeedsSibOffAir]),
   (siAcquires "SI messages broadcast with a requested posSIB", siAll [siNeedsPosOnAir]), (actsAs "5.2.2.3.3a", siAll [siNeedsPosOffAir])]
/-- In such a cell the UE uses the stored valid versions of the SIBs and posSIBs that it needs. For those that it lacks, it acquires the SI messages whose status is broadcasting, and triggers a request for those whose status is notBroadcasting: 5.2.2.3.3 for SIBs, 5.2.2.3.3a for posSIBs. It asks for none that is broadcast. -/
abbrev siFetchesAfterSib1 : Rule (RrcDeed (siFetchCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siSib1Serves (x.retag []) ∧ siInCases x siFetchCases
  demands x := x.done = siDue x siFetchCases
  respected := siOn (siAcquired inSib1) (actsAs "5.2.2.3.3") (siNeedsSibOffAir :: siFitting)
  broken := siOn (siAcquired inSib1) (actsAs "5.2.2.3.3") (siNeedsSibOnAir :: siFitting)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siFetchesAfterSib1.watch : Watch siFetchesAfterSib1 where read := rrcDeeds (siFetchCases.map (·.1))

def siServingDeeds : List Act := (siRadioCases ++ siCampForwardCases ++ siCampUpdateCases ++ siFetchCases).map (·.1)
/-- When SIB1 bars the cell, the procedure ends: the UE applies nothing of the cell, forwards nothing, starts no update and no request. -/
abbrev siStopsWhenBarred : Rule (RrcDeed siServingDeeds) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.isNot siSib1FromRelay ∧ siWithoutServing x ∧ ¬ siSib1Serves (x.retag []) ∧ x.deed ∈ siServingDeeds
  demands x := x.done = false
  respected := siOn (siAcquired inSib1) (forwardsUpper "cellIdentity") [inRrc idleState, atgAccess] (done := false)
  broken := siOn (siAcquired inSib1) (forwardsUpper "cellIdentity") [inRrc idleState, atgAccess]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siStopsWhenBarred.watch : Watch siStopsWhenBarred where read := rrcDeeds siServingDeeds

/-! ## 5.2.2.4.2: all states, and RRC_CONNECTED -/

def siNpnSelected := fact "having selected an SNPN that cellAccessRelatedInfo lists, or a PLMN that it lists and that the UE is allowed or instructed to access via a cell broadcasting a CAG ID"
def siPlmnSelected := fact "having selected a PLMN that cellAccessRelatedInfo lists with its PLMN-Identity"
def siIdentityCases : List (Act × SiCase) :=
  [(applying "npn-IdentityList, trackingAreaCode and cellIdentity of the entry of npn-IdentityInfoList with the selected network", siAll [siNpnSelected]),
   (applying "plmn-IdentityList, trackingAreaCode, trackingAreaList and cellIdentity of the PLMN-IdentityInfo with the selected PLMN", fun x => x.isNot siNpnSelected && x.is siPlmnSelected)]
/-- After SIB1, the UE uses the identities of the cell in the entry of npn-IdentityInfoList of its selected network, when this is an SNPN listed, or a PLMN listed that it may or must access via a cell broadcasting a CAG ID; otherwise, those of the PLMN-IdentityInfo that has the selected PLMN. It never uses both. A cell that SIB1 bars, directly or by an evaluation of the barring criteria, is left out: the procedure ends there. -/
abbrev siIdentitiesOfCell : Rule (RrcDeed (siIdentityCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ ¬ siSib1Bars (x.retag []) ∧ ¬ (siEvaluationDue (x.retag []) ∧ x.didEarlier siCellBarred) ∧ siInCases x siIdentityCases
  demands x := x.done = siDue x siIdentityCases
  respected := siOn (siAcquired inSib1) (applying "npn-IdentityList, trackingAreaCode and cellIdentity of the entry of npn-IdentityInfoList with the selected network") [inConnected, siNpnSelected]
  broken := siOn (siAcquired inSib1) (applying "npn-IdentityList, trackingAreaCode and cellIdentity of the entry of npn-IdentityInfoList with the selected network") [inConnected, siNpnSelected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siIdentitiesOfCell.watch : Watch siIdentitiesOfCell where read := rrcDeeds (siIdentityCases.map (·.1))

def siUnsupportedFeature := fact "configured for a feature that it does not support in the serving cell"
def siUsesUnsupported := applying "configuration of a feature not supported in the serving cell"
/-- In RRC_INACTIVE, a UE configured for a feature that it does not support in the current serving cell does not use that configuration there. -/
abbrev siNotUsingUnsupported : Rule (RrcDeed [siUsesUnsupported]) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is siUnsupportedFeature ∧ x.deed = siUsesUnsupported
  demands x := x.done = false
  respected := siOn (siAcquired inSib1) siUsesUnsupported [inRrc inactiveState, siUnsupportedFeature] (done := false)
  broken := siOn (siAcquired inSib1) siUsesUnsupported [inRrc inactiveState, siUnsupportedFeature]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siNotUsingUnsupported.watch : Watch siNotUsingUnsupported where read := rrcDeeds [siUsesUnsupported]

def siConnectedSib1Cases : List (Act × SiCase) := siForwardCases ++
  [(FiveG.Nas.ignores "frequencyBandList", siField "frequencyBandList"), (applying "configuration of servingCellConfigCommon", siAlways), (siUsesRequiredSib, siAll [siSibStored]), (siUsesRequiredPos, siAll [siPosStored]),
   (actsAs "5.2.2.3.5", siAny [siNeedsSibOnAir, siNeedsSibOffAir, siNeedsPosOnAir, siNeedsPosOffAir])]
/-- In RRC_CONNECTED while T311 does not run, the UE disregards the frequencyBandList of SIB1; forwards cellIdentity and, where SIB1 has them, trackingAreaCode, trackingAreaList and posSIB-MappingInfo to upper layers; applies servingCellConfigCommon; uses each stored valid version of a SIB or posSIB that it needs; and acquires those that it lacks as 5.2.2.3.5 says. -/
abbrev siSib1InConnected : Rule (RrcDeed (siConnectedSib1Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.inState connectedState ∧ ¬ x.runs t311 ∧ siInCases x siConnectedSib1Cases
  demands x := x.done = siDue x siConnectedSib1Cases
  respected := siOn (siAcquired inSib1 [("frequencyBandList", "n78")]) (FiveG.Nas.ignores "frequencyBandList") [inConnected]
  broken := siOn (siAcquired inSib1 [("frequencyBandList", "n78")]) (FiveG.Nas.ignores "frequencyBandList") [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSib1InConnected.watch : Watch siSib1InConnected where read := rrcDeeds (siConnectedSib1Cases.map (·.1))

end FiveG.NrRrc
