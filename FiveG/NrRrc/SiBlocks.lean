import FiveG.NrRrc.SiCell

/-! What a UE does on acquiring each of the other system information blocks (38.331 5.2.2.4.3 to 5.2.2.4.28). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts ignores)
open FiveG.NrIdle (inRrc redCapUe eRedCapUe twoRxXrUe aerialUe)

/-! ## 5.2.2.4.3 and 5.2.2.4.5: SIB2 and SIB4, the power and emission values of a frequency -/

/-- Facts about the band that the UE selected for the frequency: in 5.2.2.4.2 for SIB2, in SIB4 for a frequency that is not serving. -/
def siListEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxList for the band selected in frequencyBandList"
def siAerialListEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxListAerial for the band selected in frequencyBandListAerial"
def siSulSelected := fact "having selected a band for the supplementary uplink"
def siSulListEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxList for the band selected in frequencyBandListSUL"
def siSulListPmax := fact "finding additionalPmax in the entry of the additionalSpectrumEmission selected in frequencyBandListSUL"
def siEmissionThere : SiCase := siAny [siListEmission, siAerialListEmission]
def siAerialListUsed : SiCase := siAll [aerialUe, siAerialListEmission]
/-- The values to apply for the frequency, and for its supplementary uplink where there is one. -/
def siPowerCases : List (Act × SiCase) :=
  [(applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxListAerial", fun x => siEmissionThere x && siAerialListUsed x), (applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxList", fun x => siEmissionThere x && !siAerialListUsed x),
   (applying "additionalPmax", fun x => siEmissionThere x && x.is siPmaxThere), (applying "p-Max", fun x => !(siEmissionThere x && x.is siPmaxThere)),
   (applying "first listed supported additionalSpectrumEmission of nr-NS-PmaxList in frequencyBandListSUL", fun x => siEmissionThere x && siAll [siSulSelected, siSulListEmission] x),
   (applying "additionalPmax for the supplementary uplink", fun x => siEmissionThere x && siAll [siSulSelected, siSulListEmission, siSulListPmax] x),
   (applying "p-Max for the supplementary uplink", fun x => siEmissionThere x && x.is siSulSelected && !siAll [siSulListEmission, siSulListPmax] x)]

/-- On SIB2, outside RRC_CONNECTED or while T311 runs, the UE looks at the entry of the band that it selected with SIB1. If it supports an additionalSpectrumEmission there, it applies the first that it supports, of nr-NS-PmaxListAerial for an aerial UE that supports one in it and of nr-NS-PmaxList otherwise, with additionalPmax when its entry has one, and p-Max when not; for a supplementary uplink band that it selected, it does the same with frequencyBandListSUL, and applies p-Max when it supports no emission there. If it supports none for the band, it applies p-Max and nothing else. -/
abbrev siPowerFromSib2 : Rule (RrcDeed (siPowerCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB2" ∧ siWithoutServing x ∧ siInCases x siPowerCases
  demands x := x.done = siDue x siPowerCases
  respected := siOn (siAcquired "SIB2") (applying "p-Max") [inRrc idleState, siListEmission]
  broken := siOn (siAcquired "SIB2") (applying "p-Max") [inRrc idleState, siListEmission] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siPowerFromSib2.watch : Watch siPowerFromSib2 where read := rrcDeeds (siPowerCases.map (·.1))

/-- The UE may use this entry of SIB4: it is of no reduced kind, or the list for its kind is absent, or that list says that its kind has access. -/
def siKindAdmitted (x : RrcDeed []) : Bool :=
  (x.isNot redCapUe && x.isNot eRedCapUe && x.isNot twoRxXrUe) ||
  (x.is redCapUe && (!x.message.has "interFreqCarrierFreqList-v1700" || x.message.has "redCapAccessAllowed")) ||
  (x.is eRedCapUe && (!x.message.has "interFreqCarrierFreqList-v1800" || x.message.has "eRedCapAccessAllowed")) ||
  (x.is twoRxXrUe && (!x.message.has "interFreqCarrierFreqList-v1800" || x.message.has "accessAllowed2RxXR"))
def siSelectsEntryBand := siSelectsBand "frequencyBandList, or of frequencyBandListAerial for an aerial UE, and of frequencyBandListSUL if present, with a supported additionalSpectrumEmission if given"
def siDownlinkOnly := fact "having selected a downlink only band for the frequency"
def siCarrierCases : List (Act × SiCase) := (siSelectsEntryBand, siKindAdmitted) :: siPowerCases.map fun c => (c.1, fun x => siKindAdmitted x && x.isNot siDownlinkOnly && c.2 x)

/-- On SIB4, outside RRC_CONNECTED or while T311 runs, for each entry of interFreqCarrierFreqList that is open to its kind, the UE selects the first band that it supports with a supported additionalSpectrumEmission, and, unless this is a downlink only band, applies the emission and power values of that band as for SIB2. An entry is open to a RedCap UE, an eRedCap UE or a 2Rx XR UE when the list with the field for its kind is absent or has that field, and to every other UE. For an entry that is not open, it does none of this. Each entry is written as a SIB4 of its own. -/
abbrev siPowerFromSib4 : Rule (RrcDeed (siCarrierCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB4" ∧ siWithoutServing x ∧ siInCases x siCarrierCases
  demands x := x.done = siDue x siCarrierCases
  respected := siOn (siAcquired "SIB4") siSelectsEntryBand [inRrc idleState, redCapUe]
  broken := siOn (siAcquired "SIB4") siSelectsEntryBand [inRrc idleState, redCapUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siPowerFromSib4.watch : Watch siPowerFromSib4 where read := rrcDeeds (siCarrierCases.map (·.1))

/-- On SIB4 or SIB11 the UE performs the actions of 5.7.8.1a when it is in RRC_IDLE or RRC_INACTIVE and T331 runs, and only then. -/
abbrev siIdleMeasurementsUpdate : Rule (RrcDeed [actsAs "5.7.8.1a"]) where
  sources := [⟨"38.331", "5.2.2.4.5"⟩, ⟨"38.331", "5.2.2.4.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne ["SIB4", "SIB11"] ∧ x.deed = actsAs "5.7.8.1a"
  demands x := x.done = (siIdleOrInactive x && x.runs t331)
  respected := siOn (siAcquired "SIB11") (actsAs "5.7.8.1a") [inRrc idleState, timerRuns t331]
  broken := siOn (siAcquired "SIB11") (actsAs "5.7.8.1a") [inRrc idleState, timerRuns t331] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siIdleMeasurementsUpdate.watch : Watch siIdleMeasurementsUpdate where read := rrcDeeds [actsAs "5.7.8.1a"]

/-! ## Blocks whose content goes elsewhere -/

/-- What a UE does with the whole content of a block: forward it, or act as another specification says. -/
def siPassCases : List (Act × SiCase) :=
  [(forwardsUpper "warningType, messageIdentifier and serialNumber of SIB6", fun x => x.got "SIB6"), (forwardsUpper "warningAreaCoordinates of SIB6", fun x => x.got "SIB6" && x.message.has "warningAreaCoordinates"),
   (forwardsUpper "HRNN-list entries with their PNI-NPN and SNPN identities", fun x => x.got "SIB10"), (actsAs "36.331 5.2.2.28", fun x => x.got "SIB13"), (actsAs "36.331 5.2.2.33", fun x => x.got "SIB14"),
   (forwardsUpper "applicable disaster roaming information for each PLMN sharing the cell", fun x => x.got "SIB15"), (actsAs "38.304" "cell reselection priorities for slicing", fun x => x.got "SIB16" && x.message.has "cell reselection priorities for slicing"),
   (forwardsUpper "GINs with their SNPN identities", fun x => x.got "SIB18")]
/-- The UE forwards to upper layers the warningType, messageIdentifier, serialNumber and, if any, warningAreaCoordinates of SIB6; the HRNN entries of SIB10 with their PNI-NPN and SNPN identities; the disaster roaming information of SIB15 that applies to each PLMN sharing the cell; the GINs of SIB18 with their SNPN identities. On SIB13 and SIB14 it acts as 36.331 says for SystemInformationBlockType21 and 26, and on SIB16 with re-selection priorities for slicing as 38.304 says. -/
abbrev siPassesOn : Rule (RrcDeed (siPassCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.7"⟩, ⟨"38.331", "5.2.2.4.11"⟩, ⟨"38.331", "5.2.2.4.14"⟩, ⟨"38.331", "5.2.2.4.15"⟩, ⟨"38.331", "5.2.2.4.17"⟩, ⟨"38.331", "5.2.2.4.18"⟩, ⟨"38.331", "5.2.2.4.20"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne ["SIB6", "SIB10", "SIB13", "SIB14", "SIB15", "SIB16", "SIB18"] ∧ siInCases x siPassCases
  demands x := x.done = siDue x siPassCases
  respected := siOn (siAcquired "SIB6") (forwardsUpper "warningType, messageIdentifier and serialNumber of SIB6")
  broken := siOn (siAcquired "SIB6") (forwardsUpper "warningType, messageIdentifier and serialNumber of SIB6") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siPassesOn.watch : Watch siPassesOn where read := rrcDeeds (siPassCases.map (·.1))

/-! ## 5.2.2.4.8 and 5.2.2.4.9: warning messages in segments -/

def siWarningWhole := fact "with this segment, in possession of all segments of the warning message and of the area coordinates, if any"
def siCoordinates := "warningAreaCoordinatesSegment"
def siMessageId := "messageIdentifier"
def siSerial := "serialNumber"
def siCurrent (f : String) : String := f ++ " for SIB7"
/-- The SIB7 received is of another warning than the current one, or there is none: a current value that was discarded is written as an empty value. -/
def siNewWarning (x : RrcDeed []) : Bool := [siMessageId, siSerial].any fun f => x.message.get f != x.value (siCurrent f) || (x.value (siCurrent f)).getD "" == ""
def siWarning (sib : String) : Act := forwardsUpper ("warning message, messageIdentifier, serialNumber, dataCodingScheme and area coordinates, if any, of " ++ sib)
def siStoresSegment := storing "received warningMessageSegment"
def siStoresCoordinates := storing "received warningAreaCoordinatesSegment"
def siAssemblesWarning := carriesOut "assembly of the warning message from its segments"
def siAssemblesArea := carriesOut "assembly of the area coordinates from their segments"
/-- Fact: the warning whose segments are now all there has area coordinates. -/
def siWarningHasArea := fact "with area coordinates in the warning message whose segments are received"
def siSib7Cases : List (Act × SiCase) :=
  [(storing "received messageIdentifier and serialNumber as the current values for SIB7", siNewWarning), (discarding "warningMessageSegment buffered before", siNewWarning), (discarding "warningAreaCoordinatesSegment buffered before", siNewWarning),
   (siAssemblesWarning, siAll [siWarningWhole]), (siAssemblesArea, siAll [siWarningWhole, siWarningHasArea]), (siWarning "SIB7", siAll [siWarningWhole]), (carriesOut "end of the reception of SIB7", siAll [siWarningWhole]),
   (discarding "current values of messageIdentifier and serialNumber for SIB7", siAll [siWarningWhole]),
   (siStoresSegment, siNone [siWarningWhole]), (siStoresCoordinates, fun x => x.isNot siWarningWhole && x.message.has siCoordinates), (carriesOut "further reception of SIB7", siNone [siWarningWhole])]

/-- On a SIB7 whose messageIdentifier or serialNumber differs from the current value, or without a current value, the UE takes the received values as current and discards what it buffered before; it does not when both are the same. When it then has all the segments of the warning message and of the area coordinates, if any, it assembles them, forwards them with their identifiers and dataCodingScheme to upper layers, stops receiving SIB7 and discards the current values. Until then it stores the segments received, and goes on receiving SIB7. -/
abbrev siSib7Warning : Rule (RrcDeed (siSib7Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB7" ∧ siInCases x siSib7Cases
  demands x := x.done = siDue x siSib7Cases
  respected := siOn (siAcquired "SIB7" [(siMessageId, "4352"), (siSerial, "1")]) siStoresSegment
  broken := siOn (siAcquired "SIB7" [(siMessageId, "4352"), (siSerial, "1")]) siStoresSegment (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSib7Warning.watch : Watch siSib7Warning where read := rrcDeeds (siSib7Cases.map (·.1))

def siWarningComplete := fact "with a complete warning message, and complete area coordinates if any, in the SIB8 received"
def siPairInAssembly := fact "assembling the warning message of the messageIdentifier and serialNumber received"
def siSib8Starts := carriesOut "start of the assembly of a warning message for this messageIdentifier and serialNumber"
def siSib8Cases : List (Act × SiCase) :=
  [(siWarning "SIB8", siAny [siWarningComplete, siWarningWhole]), (siSib8Starts, siNone [siWarningComplete, siPairInAssembly]),
   (carriesOut "start of the assembly of the area coordinates for this messageIdentifier and serialNumber", fun x => siNone [siWarningComplete, siPairInAssembly] x && x.message.has siCoordinates),
   (siStoresSegment, siNone [siWarningComplete]), (siStoresCoordinates, fun x => x.isNot siWarningComplete && x.message.has siCoordinates),
   (siAssemblesWarning, fun x => siAll [siPairInAssembly, siWarningWhole] x && x.isNot siWarningComplete), (siAssemblesArea, fun x => siAll [siPairInAssembly, siWarningWhole, siWarningHasArea] x && x.isNot siWarningComplete),
   (carriesOut "end of the assembly for this messageIdentifier and serialNumber", fun x => siAll [siPairInAssembly, siWarningWhole] x && x.isNot siWarningComplete),
   (discarding "all information stored for this messageIdentifier and serialNumber", fun x => siAll [siPairInAssembly, siWarningWhole] x && x.isNot siWarningComplete), (carriesOut "further reception of SIB8", siAlways)]

/-- On a SIB8 with a complete warning message, and complete area coordinates if any, the UE forwards them with their identifiers and dataCodingScheme to upper layers. On another one, it starts an assembly when it has none for the messageIdentifier and serialNumber received, and stores the segments; when an assembly for that pair now has all its segments, it assembles the message and the coordinates, forwards them, ends that assembly and deletes what it stored for it. In every case it goes on receiving SIB8. -/
abbrev siSib8Warning : Rule (RrcDeed (siSib8Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB8" ∧ (x.is siPairInAssembly ∨ x.isNot siWarningWhole) ∧ siInCases x siSib8Cases
  demands x := x.done = siDue x siSib8Cases
  respected := siOn (siAcquired "SIB8") siSib8Starts
  broken := siOn (siAcquired "SIB8") siSib8Starts (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSib8Warning.watch : Watch siSib8Warning where read := rrcDeeds (siSib8Cases.map (·.1))

/-! ## 5.2.2.4.10: SIB9 -/

/-- On a SIB9 with referenceTimeInfo the UE may perform the related actions of 5.7.1.3. -/
abbrev siMayUseReferenceTime : Rule (RrcDeed [actsAs "5.7.1.3"]) where
  sources := [⟨"38.331", "5.2.2.4.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.got "SIB9" ∧ x.message.has "referenceTimeInfo" ∧ x.deed = actsAs "5.7.1.3"
  demands x := x.done = true
  respected := siOn (siAcquired "SIB9" [("referenceTimeInfo", present)]) (actsAs "5.7.1.3")
  broken := siOn (siAcquired "SIB9" [("referenceTimeInfo", present)]) (actsAs "5.7.1.3") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMayUseReferenceTime.watch : Watch siMayUseReferenceTime where read := rrcDeeds [actsAs "5.7.1.3"]

/-- Among these actions, a referenceTimeInfo of SIB9 does not make the UE ignore those that come later in SIB9. -/
abbrev siKeepsHearingTime : Rule (RrcDeed [ignores "all further referenceTimeInfo in SIB9"]) where
  sources := [⟨"38.331", "5.2.2.4.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB9" ∧ x.message.has "referenceTimeInfo" ∧ x.deed = ignores "all further referenceTimeInfo in SIB9"
  demands x := x.done = false
  respected := siOn (siAcquired "SIB9" [("referenceTimeInfo", present)]) (ignores "all further referenceTimeInfo in SIB9") (done := false)
  broken := siOn (siAcquired "SIB9" [("referenceTimeInfo", present)]) (ignores "all further referenceTimeInfo in SIB9")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siKeepsHearingTime.watch : Watch siKeepsHearingTime where read := rrcDeeds [ignores "all further referenceTimeInfo in SIB9"]

def siEventAsked := givenByUpper "request of the actions on eventID-TSS"
def siEvent := "eventID-TSS"
def siStoredEvent := "storedEventID of VarTSS-Info"
def siGnbChanged := fact "with storedGlobalGnbID of VarTSS-Info differing from the global gNB identity derived from SIB1"
/-- The clock quality may have changed: no event stored, another one, or another gNB. -/
def siClockNews (x : RrcDeed []) : Bool := x.message.get siEvent != x.value siStoredEvent || x.is siGnbChanged
def siSib9Cases : List (Act × SiCase) :=
  [(derives "gNB identity and plmn-Identity from the first NPN-IdentityInfo entry of NPN-IdentityInfoList in SIB1", fun x => siNpnCase x), (derives "gNB identity and plmn-Identity from the first PLMN-IdentityInfo entry of PLMN-IdentityInfoList in SIB1", fun x => !siNpnCase x),
   (informsUpper "possible change of clockQualityDetailsLevel", siClockNews), (storing "received eventID-TSS as storedEventID of VarTSS-Info", siClockNews), (storing "derived global gNB identity as storedGlobalGnbID of VarTSS-Info", siClockNews)]
/-- On a SIB9 with eventID-TSS, when upper layers ask for it, the UE derives the gNB identity and the PLMN identity from the first entry of NPN-IdentityInfoList in SIB1 if it is NPN capable in an NPN-only cell, and from the first entry of PLMN-IdentityInfoList otherwise. When VarTSS-Info has no stored event, another event, or another gNB, it tells upper layers that clockQualityDetailsLevel may have changed, and stores the received event and the derived gNB there; when nothing differs, it does neither. -/
abbrev siClockQuality : Rule (RrcDeed (siSib9Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB9" ∧ x.message.has siEvent ∧ x.is siEventAsked ∧ siInCases x siSib9Cases
  demands x := x.done = siDue x siSib9Cases
  respected := siOn (siAcquired "SIB9" [(siEvent, "5")]) (informsUpper "possible change of clockQualityDetailsLevel") [siEventAsked]
  broken := siOn (siAcquired "SIB9" [(siEvent, "5")]) (informsUpper "possible change of clockQualityDetailsLevel") [siEventAsked] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siClockQuality.watch : Watch siClockQuality where read := rrcDeeds (siSib9Cases.map (·.1))

/-! ## Blocks in segments: SIB12, SIB17, SIB17bis, SIB23 -/

def siSegmented : List String := ["SIB12", "SIB17", "SIB17bis", "SIB23"]
def siOldSegments := fact "with a stored segment of the block, whose value tag has changed since"
def siBlockWhole := fact "with this segment, in possession of all segments of the block"
def siDropsSegments := discarding "all stored segments of the block"
def siSegmentCases : List (Act × SiCase) := [(siDropsSegments, siAll [siOldSegments]), (storing "the segment received", siAlways), (carriesOut "assembly of the block from its segments", siAll [siBlockWhole])]
/-- On a segment of SIB12, SIB17, SIB17bis or SIB23 the UE first discards the segments that it stored if the value tag of the block has changed since, and not otherwise; it stores the segment; and it assembles the block once it has all its segments. -/
abbrev siSegments : Rule (RrcDeed (siSegmentCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.13"⟩, ⟨"38.331", "5.2.2.4.19"⟩, ⟨"38.331", "5.2.2.4.19a"⟩, ⟨"38.331", "5.2.2.4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne siSegmented ∧ siInCases x siSegmentCases
  demands x := x.done = siDue x siSegmentCases
  respected := siOn (siAcquired "SIB17") (carriesOut "assembly of the block from its segments") [siBlockWhole]
  broken := siOn (siAcquired "SIB17") (carriesOut "assembly of the block from its segments") [siBlockWhole] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSegments.watch : Watch siSegments where read := rrcDeeds (siSegmentCases.map (·.1))

/-- On a cell selection or re-selection the UE discards the stored segments of SIB12, SIB17, SIB17bis and SIB23. -/
abbrev siDropsSegmentsInNewCell : Rule (RrcDeed (siSegmented.map fun b => discarding ("stored segments of " ++ b))) where
  sources := [⟨"38.331", "5.2.2.4.13"⟩, ⟨"38.331", "5.2.2.4.19"⟩, ⟨"38.331", "5.2.2.4.19a"⟩, ⟨"38.331", "5.2.2.4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after establishmentSelection ∨ x.after establishmentReselection) ∧ x.deed ∈ siSegmented.map fun b => discarding ("stored segments of " ++ b)
  demands x := x.done = true
  respected := upon establishmentSelection (discarding "stored segments of SIB12")
  broken := upon establishmentSelection (discarding "stored segments of SIB12") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDropsSegmentsInNewCell.watch : Watch siDropsSegmentsInNewCell where read := rrcDeeds (siSegmented.map fun b => discarding ("stored segments of " ++ b))

/-- Cause: 3 hours have passed without the whole of this block, or of this warning message. -/
def siIncompleteFor3Hours (block : String) : Act := meetsInRrc "3 hours without the complete message or block in segments" block
def siStaleSegments := discarding "stored segments, with the messageIdentifier and serialNumber of a warning message, of what is incomplete for 3 hours"
/-- When the warning message of SIB7 or SIB8, or the whole of SIB12, SIB17, SIB17bis or SIB23, is not assembled within 3 hours, the UE should discard the segments that it stored for it, with the messageIdentifier and serialNumber of a warning message. -/
abbrev siDropsStaleSegments : Rule (RrcDeed [siStaleSegments]) where
  sources := [⟨"38.331", "5.2.2.4.8"⟩, ⟨"38.331", "5.2.2.4.9"⟩, ⟨"38.331", "5.2.2.4.13"⟩, ⟨"38.331", "5.2.2.4.19"⟩, ⟨"38.331", "5.2.2.4.19a"⟩, ⟨"38.331", "5.2.2.4.25"⟩]
  strength := .should
  actors := ["UE"]
  applies x := (["SIB7", "SIB8"] ++ siSegmented).any (fun b => x.after (siIncompleteFor3Hours b)) ∧ x.deed = siStaleSegments
  demands x := x.done = true
  respected := upon (siIncompleteFor3Hours "SIB8") siStaleSegments
  broken := upon (siIncompleteFor3Hours "SIB8") siStaleSegments (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDropsStaleSegments.watch : Watch siDropsStaleSegments where read := rrcDeeds [siStaleSegments]

/-! ## 5.2.2.4.13: SIB12 -/

def siListens12 := configuredWith "reception of NR sidelink communication"
def siTalks := configuredWith "transmission of NR sidelink communication"
def siMeasuresPrs := configuredWith "SL-PRS measurement"
def siSendsPrs := configuredWith "transmission of SL-PRS"
def siHearsDiscovery := configuredWith "reception of NR sidelink discovery"
def siSendsDiscovery := configuredWith "transmission of NR sidelink discovery"
/-- SIB12 has frequencies for NR sidelink. -/
def siHasSlFrequencies : SiCase := fun x => x.message.has "sl-FreqInfoList" || x.message.has "sl-FreqInfoListSizeExt"
/-- A kind of discovery message that upper layers have the UE transmit, with its field in the SIB12 received. -/
def siDiscoveryOpen : SiCase := fun x => setupDiscoveryKinds.any fun (k, f) => x.is (givenByUpper ("configuration to transmit " ++ k)) && x.message.has f
def siIf12 (c : SiCase) : SiCase := fun x => x.is siBlockWhole && siHasSlFrequencies x && c x
def siRx12 := "resource pools of sl-RxPool"
def siTx12 := "resource pools of sl-TxPoolSelectedNormal or sl-TxPoolExceptional"
def siTxDisc := "resource pools of sl-DiscTxPoolSelected, sl-TxPoolExceptional or sl-TxPoolSelectedNormal"
/-- Deeds: the UE uses these pools for this; measures CBR on them; uses the synchronization parameters for this. -/
def siPools (pools use clause : String) : Act := applying (pools ++ " for " ++ use ++ " as in " ++ clause)
def siCbr (pools use : String) : Act := carriesOut ("CBR measurement of 5.5.3.1 on the " ++ pools ++ " for " ++ use)
def siSync (use : String) : Act := applying ("synchronization configuration parameters for " ++ use ++ " on the frequencies listed, as in 5.8.5")
def siBearersGiven : SiCase := fun x => x.is siBlockWhole && (x.message.has "sl-RadioBearerConfigList" || x.message.has "sl-RLC-BearerConfigList")
def siSib12Cases : List (Act × SiCase) :=
  [(siPools siRx12 "NR sidelink communication reception" "5.8.7", siIf12 (siAll [siListens12])),
   (siPools siTx12 "NR sidelink communication transmission" "5.8.8", siIf12 (siAll [siTalks])), (siCbr siTx12 "NR sidelink communication transmission", siIf12 (siAll [siTalks])), (siSync "NR sidelink communication", siIf12 (siAll [siTalks])),
   (siPools siRx12 "SL-PRS measurement" "5.8.18.2", siIf12 (siAll [siMeasuresPrs])),
   (siPools siTx12 "SL-PRS transmission" "5.8.18.3", siIf12 (siAll [siSendsPrs])), (siCbr siTx12 "SL-PRS", siIf12 (siAll [siSendsPrs])), (siSync "NR sidelink positioning", siIf12 (siAll [siSendsPrs])),
   (siPools "resource pools of sl-DiscRxPool or sl-RxPool" "NR sidelink discovery reception" "5.8.13.2", siIf12 (siAll [siHearsDiscovery])),
   (siPools siTxDisc "NR sidelink discovery transmission" "5.8.13.3", siIf12 fun x => x.is siSendsDiscovery && siDiscoveryOpen x), (siCbr siTxDisc "NR sidelink discovery transmission", siIf12 fun x => x.is siSendsDiscovery && siDiscoveryOpen x),
   (siSync "NR sidelink discovery", siIf12 fun x => x.is siSendsDiscovery && siDiscoveryOpen x),
   (actsAs "5.8.9.1a.1 and 5.8.9.1a.2" "sidelink DRBs of SIB12", siBearersGiven), (actsAs "5.8.9.1a.5 and 5.8.9.1a.6" "additional sidelink RLC bearers of SIB12", fun x => siBearersGiven x && x.message.has "sl-RLC-BearerConfigListSizeExt"),
   (storing "NR sidelink measurement configuration", fun x => x.is siBlockWhole && x.message.has "sl-MeasConfigCommon"),
   (storing "NR sidelink DRX configuration", fun x => x.is siBlockWhole && x.message.has "sl-DRX-ConfigCommonGC-BC"), (asksLower "perform sidelink DRX operation for groupcast and broadcast as in 38.321", fun x => x.is siBlockWhole && x.message.has "sl-DRX-ConfigCommonGC-BC")]

/-- Once SIB12 is whole and has sl-FreqInfoList or sl-FreqInfoListSizeExt, the UE uses, for each sidelink use that it is configured for, the pools that SIB12 gives for it: receiving or transmitting communication, measuring or transmitting SL-PRS, receiving discovery, and transmitting discovery when the field for the kind of message that upper layers configured is in SIB12. For each transmission it also measures CBR on those pools and uses the synchronization parameters. It sets up, changes or releases sidelink DRBs when sl-RadioBearerConfigList or sl-RLC-BearerConfigList is there, and additional RLC bearers when sl-RLC-BearerConfigListSizeExt is too; stores the sidelink measurement configuration of sl-MeasConfigCommon; stores the DRX configuration of sl-DRX-ConfigCommonGC-BC and has lower layers apply it. Without the field or the configuration named, or before the block is whole, it does not. -/
abbrev siUsesSib12 : Rule (RrcDeed (siSib12Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB12" ∧ siInCases x siSib12Cases
  demands x := x.done = siDue x siSib12Cases
  respected := siOn (siAcquired "SIB12" [("sl-FreqInfoList", present)]) (siPools siRx12 "NR sidelink communication reception" "5.8.7") [siBlockWhole, siListens12]
  broken := siOn (siAcquired "SIB12" [("sl-FreqInfoList", present)]) (siPools siRx12 "NR sidelink communication reception" "5.8.7") [siBlockWhole, siListens12] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siUsesSib12.watch : Watch siUsesSib12 where read := rrcDeeds (siSib12Cases.map (·.1))

def siRelayTimers := "sl-TimersAndConstantsRemoteUE"
def siTimerCases : List (Act × SiCase) :=
  [(applying "values of T300, T301 and T319 in sl-TimersAndConstantsRemoteUE of SIB12", siField siRelayTimers), (applying "values of T300, T301 and T319 in ue-TimersAndConstants of SIB1", fun x => !x.message.has siRelayTimers)]
/-- On SIB12, an L2 U2N Remote UE takes the values of T300, T301 and T319 from sl-TimersAndConstantsRemoteUE when SIB12 has it, and from ue-TimersAndConstants of SIB1 when it does not. -/
abbrev siRemoteTimers : Rule (RrcDeed (siTimerCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB12" ∧ x.is remoteUe ∧ siInCases x siTimerCases
  demands x := x.done = siDue x siTimerCases
  respected := siOn (siAcquired "SIB12" [(siRelayTimers, present)]) (applying "values of T300, T301 and T319 in sl-TimersAndConstantsRemoteUE of SIB12") [remoteUe]
  broken := siOn (siAcquired "SIB12" [(siRelayTimers, present)]) (applying "values of T300, T301 and T319 in sl-TimersAndConstantsRemoteUE of SIB12") [remoteUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRemoteTimers.watch : Watch siRemoteTimers where read := rrcDeeds (siTimerCases.map (·.1))

/-! ## 5.2.2.4.25: SIB23 -/

def siIf23 (a : Act) : SiCase := fun x => x.is siBlockWhole && x.message.has "sl-PosFreqInfoList" && x.is a
def siTx23 := "resource pools of sl-PRS-TxPoolSelectedNormal or sl-PRS-TxPoolExceptional"
def siSib23Cases : List (Act × SiCase) :=
  [(siPools "resource pools of sl-PRS-RxPool" "SL-PRS measurement" "5.8.18.2", siIf23 siMeasuresPrs), (siPools siTx23 "SL-PRS transmission" "5.8.18.3", siIf23 siSendsPrs),
   (siCbr siTx23 "SL-PRS transmission", siIf23 siSendsPrs), (siSync "NR sidelink positioning", siIf23 siSendsPrs)]
/-- Once SIB23 is whole and has sl-PosFreqInfoList, a UE configured to measure SL-PRS uses the pools of sl-PRS-RxPool for it, and one configured to transmit SL-PRS uses the transmission pools of SIB23, measures CBR on them, and uses the synchronization parameters for the listed frequencies. Otherwise it does not. -/
abbrev siUsesSib23 : Rule (RrcDeed (siSib23Cases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB23" ∧ siInCases x siSib23Cases
  demands x := x.done = siDue x siSib23Cases
  respected := siOn (siAcquired "SIB23" [("sl-PosFreqInfoList", present)]) (siPools siTx23 "SL-PRS transmission" "5.8.18.3") [siBlockWhole, siSendsPrs]
  broken := siOn (siAcquired "SIB23" [("sl-PosFreqInfoList", present)]) (siPools siTx23 "SL-PRS transmission" "5.8.18.3") [siBlockWhole, siSendsPrs] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siUsesSib23.watch : Watch siUsesSib23 where read := rrcDeeds (siSib23Cases.map (·.1))

/-! ## 5.2.2.4.21 and 5.2.2.4.28: SIB19 and SIB26 -/

def siT430Value := setsValue t430 "ntn-UlSyncValidityDuration of the serving cell, from the subframe of its epochTime"
/-- On SIB19 in an NTN cell, a UE in RRC_CONNECTED starts, or restarts, T430 for the serving cell with ntn-UlSyncValidityDuration, counted from the subframe that epochTime indicates. -/
abbrev siStartsT430 : Rule (RrcDeed [starts t430, siT430Value]) where
  sources := [⟨"38.331", "5.2.2.4.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB19" ∧ x.inState connectedState ∧ x.is FiveG.NrIdle.onNtnCell ∧ x.deed ∈ [starts t430, siT430Value]
  demands x := x.done = true
  respected := siOn (siAcquired "SIB19") (starts t430) [inConnected, FiveG.NrIdle.onNtnCell]
  broken := siOn (siAcquired "SIB19") (starts t430) [inConnected, FiveG.NrIdle.onNtnCell] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siStartsT430.watch : Watch siStartsT430 where read := rrcDeeds [starts t430, siT430Value]

def siSib26Deeds : List Act :=
  [storing "SIB26", considering "the stored SIB26" "valid for acquiring OD-SIB1 of this cell",
   considering "the stored SIB26" "valid for acquiring OD-SIB1 during selection or re-selection to a cell of validSIB26-Cells, and after it when it is a valid version for that cell by 5.2.2.2.1"]
/-- The UE stores SIB26 and considers it valid for acquiring OD-SIB1 of this cell, and for doing so in a cell of validSIB26-Cells, during the selection or re-selection to it and, when the stored SIB26 is a valid version for that cell by 5.2.2.2.1, after it. -/
abbrev siKeepsSib26 : Rule (RrcDeed siSib26Deeds) where
  sources := [⟨"38.331", "5.2.2.4.28"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB26" ∧ x.deed ∈ siSib26Deeds
  demands x := x.done = true
  respected := siOn (siAcquired "SIB26") (storing "SIB26")
  broken := siOn (siAcquired "SIB26") (storing "SIB26") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siKeepsSib26.watch : Watch siKeepsSib26 where read := rrcDeeds siSib26Deeds

end FiveG.NrRrc
