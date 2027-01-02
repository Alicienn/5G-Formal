import FiveG.NrRrc.FailWords

/-! The transfer of the UE capabilities (38.331 5.6).

A UE builds one container for each RAT that the network asks for. The deeds that fill in a container carry the rat-Type that it is for: "nr", "eutra-nr" or "eutra". A band combination is a fact `capCombination`, with its type, its bands, and what the filters have against it. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

def ueCapabilityEnquiry := "UECapabilityEnquiry"

/-! ## The network -/

def capNeeds := meetsInRrc "need for UE radio access capability information"
/-- The network asks a UE for its capabilities only in RRC_CONNECTED. -/
abbrev capAskedInConnected : Rule (RrcDeed [submission ueCapabilityEnquiry]) where
  sources := [⟨"38.331", "5.6.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := x.inState connectedState = true
  respected := siOn capNeeds (submitsRrc { name := ueCapabilityEnquiry }) [inRrc connectedState]
  broken := siOn capNeeds (submitsRrc { name := ueCapabilityEnquiry }) [inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capAskedInConnected.watch : Watch capAskedInConnected where read := rrcDeeds [submission ueCapabilityEnquiry]

/-- The network should ask for them only once AS security is activated. -/
abbrev capAskedSecurely : Rule (RrcDeed [submission ueCapabilityEnquiry]) where
  sources := [⟨"38.331", "5.6.1.2"⟩]
  strength := .should
  actors := ["network"]
  applies x := x.done = true
  demands x := x.is asSecurityOn = true
  respected := siOn capNeeds (submitsRrc { name := ueCapabilityEnquiry }) [inRrc connectedState, asSecurityOn]
  broken := siOn capNeeds (submitsRrc { name := ueCapabilityEnquiry }) [inRrc connectedState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capAskedSecurely.watch : Watch capAskedSecurely where read := rrcDeeds [submission ueCapabilityEnquiry]

def capAskedInConnected_with_capAskedSecurely : Agree capAskedInConnected capAskedSecurely := ⟨capAskedSecurely.respected, by decide +kernel⟩
/-- Fact, for the network: it retrieved these capabilities before AS security was activated. -/
def capFromBefore := networkSees "capabilities retrieved before AS security was activated"
def capForwards := carriesOut "forwarding of the UE capabilities to the core network"
/-- The network does not forward to the core network capabilities that it retrieved before AS security was activated. -/
abbrev capNotForwarded : Rule (RrcDeed [capForwards]) where
  sources := [⟨"38.331", "5.6.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.is capFromBefore
  demands x := x.done = false
  respected := siOn (receivesRrc { name := ueCapabilityInformation }) capForwards [capFromBefore] false
  broken := siOn (receivesRrc { name := ueCapabilityInformation }) capForwards [capFromBefore]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capNotForwarded.watch : Watch capNotForwarded where read := rrcDeeds [capForwards]

/-! ## The containers -/

/-- Deed: the UE sets the contents of UECapabilityInformation to this. It is followed by the submission of the message, or by its segmentation. -/
def capCompiles (m : RrcMessage) : Act := { verb := "sets the contents of the message", name := m.name, about := pack m }
def capEnquired {l : List Act} (x : RrcDeed l) : Bool := x.got ueCapabilityEnquiry
def capRat := "rat-Type"
def capAsked {l : List Act} (x : RrcDeed l) (rat : String) : Bool := x.message.says capRat rat
def capMrdc := supporting "(NG)EN-DC or NE-DC"
def capEutra := supporting "E-UTRA"
def capUtra := supporting "UTRA-FDD"
/-- Each rat-Type with its type of container, and what the UE must support to answer. -/
def capContainers : List (String × String × List Act) :=
  [("nr", "UE-NR-Capability", []), ("eutra-nr", "UE-MRDC-Capability", [capMrdc]), ("eutra", "UE-EUTRA-Capability", [capEutra]), ("utra-fdd", "UTRA-FDD radio access capabilities", [capUtra])]
def capAnswers {l : List Act} (x : RrcDeed l) (rat : String) : Bool := capAsked x rat && capContainers.any fun (r, _, needs) => r == rat && needs.all x.is
/-- The fields that the containers for nr and eutra-nr have, besides their type. -/
def capInside : List (String × List String) := [("nr", ["supportedBandCombinationList", "featureSets", "featureSetCombinations"]), ("eutra-nr", ["supportedBandCombinationList", "featureSetCombinations"])]
def capContentsRight {l : List Act} (x : RrcDeed l) (m : RrcMessage) : Bool :=
  (m.all capRat).all (fun r => capContainers.any (·.1 == r)) && (capContainers.all fun (rat, type, _) => if capAnswers x rat then (m.all capRat).count rat == 1 && m.says ("container for " ++ rat) type else !m.says capRat rat && !m.has ("container for " ++ rat)) &&
  capInside.all fun (rat, fields) => !capAnswers x rat || fields.all fun f => m.has (resumeEntryOf f rat)
/-- UECapabilityInformation has in ue-CapabilityRAT-ContainerList one container for each rat-Type that the request list of the UECapabilityEnquiry has, and no other: for nr, a UE-NR-Capability with supportedBandCombinationList, featureSets and featureSetCombinations; for eutra-nr, if the UE supports (NG)EN-DC or NE-DC, a UE-MRDC-Capability with supportedBandCombinationList and featureSetCombinations; for eutra, if it supports E-UTRA, a UE-EUTRA-Capability, as 36.331 5.6.3.3 says; for utra-fdd, if it supports UTRA-FDD, its capabilities for UTRA-FDD. A field of a container is written here with its rat-Type, as in "featureSets of nr". -/
abbrev capContents : Rule (RrcDeed [FiveG.NrIdle.kind (capCompiles { name := ueCapabilityInformation }), submission ueCapabilityInformation]) where
  sources := [⟨"38.331", "5.6.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.done = true
  demands x := capContentsRight x (unpack x.deed.about) = true
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capRat, "eutra")] } (submitsRrc { name := ueCapabilityInformation, fields := [(capRat, "nr"), ("container for nr", "UE-NR-Capability"), ("supportedBandCombinationList of nr", present), ("featureSets of nr", present), ("featureSetCombinations of nr", present)] })
  broken := gets { name := ueCapabilityEnquiry, fields := [(capRat, "eutra-nr")] } (submitsRrc { name := ueCapabilityInformation, fields := [(capRat, "eutra-nr"), ("container for eutra-nr", "UE-MRDC-Capability"), ("supportedBandCombinationList of eutra-nr", present), ("featureSetCombinations of eutra-nr", present)] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capContents.watch : Watch capContents where read := rrcDeeds [FiveG.NrIdle.kind (capCompiles { name := ueCapabilityInformation }), submission ueCapabilityInformation]

/-- The container for eutra is the one of the UE for terrestrial networks, and follows the capabilityRequestFilter that the UE received, if any. -/
abbrev capEutraContainer : Rule (RrcDeed [FiveG.NrIdle.kind (capCompiles { name := ueCapabilityInformation }), submission ueCapabilityInformation]) where
  sources := [⟨"38.331", "5.6.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.done = true ∧ capAnswers x "eutra" = true
  demands x := (unpack x.deed.about : RrcMessage).says "network of eutra" "terrestrial" = true ∧ (x.message.has "capabilityRequestFilter of eutra" = true → (unpack x.deed.about : RrcMessage).get "filter applied to eutra" = x.message.get "capabilityRequestFilter of eutra")
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "eutra"), ("capabilityRequestFilter of eutra", "f")] } (submitsRrc { name := ueCapabilityInformation, fields := [(capRat, "eutra"), ("container for eutra", "UE-EUTRA-Capability"), ("network of eutra", "terrestrial"), ("filter applied to eutra", "f")] }) [capEutra]
  broken := gets { name := ueCapabilityEnquiry, fields := [(capRat, "eutra")] } (submitsRrc { name := ueCapabilityInformation, fields := [(capRat, "eutra"), ("container for eutra", "UE-EUTRA-Capability"), ("network of eutra", "non-terrestrial")] }) [capEutra]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capEutraContainer.watch : Watch capEutraContainer where read := rrcDeeds [FiveG.NrIdle.kind (capCompiles { name := ueCapabilityInformation }), submission ueCapabilityInformation]

def capContents_with_capEutraContainer : Agree capContents capEutraContainer := ⟨capEutraContainer.respected, by decide +kernel⟩

/-! ## The message, whole or in segments -/

/-- Fact: the encoded UECapabilityInformation is larger than the largest PDCP SDU of 38.323. -/
def capTooLarge := fact "with an encoded UECapabilityInformation larger than the maximum size of a PDCP SDU"
def capSegAllowed := "rrc-SegAllowed"
def capMaxSeg := "rrc-MaxCapaSegAllowed"
def capSegments (most : String) : Act := considering "maximum number of UL segments for UECapabilityInformation" most
def infoSegmentation (message : String) : Act := initiates "5.7.7" message
def capSendCases : List (Act × SiCase) :=
  [(capSegments "16", fun x => x.is capTooLarge && x.message.has capSegAllowed), (capSegments "value of rrc-MaxCapaSegAllowed", fun x => x.is capTooLarge && !x.message.has capSegAllowed && x.message.has capMaxSeg),
   (infoSegmentation ueCapabilityInformation, fun x => x.is capTooLarge && (x.message.has capSegAllowed || x.message.has capMaxSeg)), (submission ueCapabilityInformation, fun x => !(x.is capTooLarge && (x.message.has capSegAllowed || x.message.has capMaxSeg)))]
/-- The UE answers a UECapabilityEnquiry by submitting UECapabilityInformation to lower layers, except when the encoded message is larger than the largest PDCP SDU and the enquiry enabled its segmentation: it then does not submit it whole, and starts the transfer in segments of 5.7.7, with at most 16 segments if rrc-SegAllowed is there, otherwise with at most the number in rrc-MaxCapaSegAllowed. -/
abbrev capSends : Rule (RrcDeed (capSendCases.map (·.1))) where
  sources := [⟨"38.331", "5.6.1.3"⟩, ⟨"38.331", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ siInCases x capSendCases
  demands x := x.done = siDue x capSendCases
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capSegAllowed, "enabled")] } (infoSegmentation ueCapabilityInformation) [capTooLarge]
  broken := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capSegAllowed, "enabled")] } (submitsNamed ueCapabilityInformation) [capTooLarge]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capSends.watch : Watch capSends where read := rrcDeeds (capSendCases.map (·.1))

/-! ## The band combinations (5.6.1.4) -/

def capSetting (rat : String) : Act := actsAs "5.6.1.4" rat
/-- The procedure of 5.6.1.4 is carried out once for each of nr, eutra-nr and eutra that the network asks for, the last two if the UE supports them, and for no other. -/
abbrev capSetsOnce : Rule (RrcDeed (["nr", "eutra-nr", "eutra", "utra-fdd"].map capSetting)) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true
  demands x := x.done = (capAnswers x x.deed.value && x.deed.value != "utra-fdd" && !x.didEarlier x.deed)
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capSetting "nr")
  broken := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capSetting "nr")) [capSetting "nr"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capSetsOnce.watch : Watch capSetsOnce where read := rrcDeeds (["nr", "eutra-nr", "eutra", "utra-fdd"].map capSetting)

def capBandFilter := "frequencyBandListFilter"
/-- Fact: the UE supports this band. -/
def capBand (band : String) : Act := { verb := "supports the band", name := band }
def capIgnores := supporting "eRedCapIgnoreCapabilityFiltering"
def capIgnoring {l : List Act} (x : RrcDeed l) : Bool := x.is FiveG.NrIdle.eRedCapUe && x.is capIgnores
/-- The bands that count, in the order of the filter: those of frequencyBandListFilter, or all those that the UE supports for an eRedCap UE that ignores this filter. -/
def capBands {l : List Act} (x : RrcDeed l) : List String := if capIgnoring x then (x.known.filter (·.verb == (capBand "").verb)).map (·.name) else x.message.all capBandFilter
def capCombinationKind := "band combination"
/-- Fact: the UE supports this band combination. `type`: "NR-only", "E-UTRA-NR" or "E-UTRA". `bands`: its bands. `more`: ("exceeds", field) when a band has a parameter above this limit, for example maxBandwidthRequestedDL; ("refused by", "capabilityRequestFilterCommon") when it does not meet the criteria of this filter; ("fallback of", id) when it is a fallback with the same capabilities of this other combination, obtained by releasing an SCell or an uplink configuration of an SCell or of SUL; ("supports", "UL TX switching"). -/
def capCombination (id type : String) (bands : List String) (more : List (String × String) := []) : Act := measHolds capCombinationKind id (("type", type) :: bands.map (fun b => ("band", b)) ++ more) []
def capCombinations {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (measHolds "" "" [] []).verb && a.name == capCombinationKind).map fun a => unpack a.about
def capNoNrOnly := "eutra-nr-only"
def capLimits := ["maxBandwidthRequestedDL", "maxBandwidthRequestedUL", "maxCarriersRequestedDL", "maxCarriersRequestedUL", "ca-BandwidthClassDL-EUTRA", "ca-BandwidthClassUL-EUTRA"]
/-- The combination passes the filters and the two flags on combinations of NR alone. -/
def capPasses {l : List Act} (x : RrcDeed l) (rat : String) (c : RrcMessage) : Bool :=
  (c.all "band").all (capBands x).contains && !(c.all "exceeds").any (fun f => capLimits.contains f && x.message.has f) && !(x.message.has "capabilityRequestFilterCommon" && c.says "refused by" "capabilityRequestFilterCommon") &&
  !(c.says "type" "NR-only" && (x.message.has capNoNrOnly || rat == "eutra"))
/-- The candidates: those that pass, without the fallbacks of another one that passes. -/
def capCandidatesDue {l : List Act} (x : RrcDeed l) (rat : String) : List RrcMessage :=
  let passing := (capCombinations x).filter (capPasses x rat)
  passing.filter fun c => !(c.all "fallback of").any fun p => passing.any (·.name == p)
/-- The place in the filter of the first of its bands that the filter has. -/
def capRank {l : List Act} (x : RrcDeed l) (id : String) : Nat :=
  let own := ((capCombinations x).filter (·.name == id)).flatMap (·.all "band")
  ((capBands x).findIdx? own.contains).getD 0
/-- Deed: the UE makes, for this RAT, this list of band combinations, in this order. -/
def capLists (list rat : String) (ids : List String) : Act := { failLists list ids with value := rat }
def capCandidateList := "candidate band combinations"
def capItems (a : Act) : List String := (unpack a.about : RrcMessage).all "item"
def capInOrder {l : List Act} (x : RrcDeed l) (ids : List String) : Bool := (ids.zip (ids.drop 1)).all fun (a, b) => capRank x a ≤ capRank x b
/-- For each rat-Type, the UE compiles the list of candidate band combinations. It has all the combinations that it supports whose bands are all in frequencyBandListFilter, that meet the criteria of capabilityRequestFilterCommon, if included, and whose parameters exceed for no band the maximum bandwidths, carriers and E-UTRA bandwidth classes received; and no other. Those with the first band of the filter come first, then those with the second, and so on.
    An eRedCap UE that supports eRedCapIgnoreCapabilityFiltering ignores the filter that it received and takes all its supported bands instead. The UE then removes the combinations of NR alone if the network included eutra-nr-only or if the rat-Type is eutra, and each fallback with the same capabilities as another candidate, when it is obtained by releasing an SCell or an uplink configuration of an SCell or SUL. -/
abbrev capCandidates : Rule (RrcDeed (["nr", "eutra-nr", "eutra"].map fun r => FiveG.NrIdle.kind (capLists capCandidateList r []))) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.done = true
  demands x := (capItems x.deed).length = (capCandidatesDue x x.deed.value).length ∧ (capCandidatesDue x x.deed.value).all (fun c => (capItems x.deed).contains c.name) = true ∧ capInOrder x (capItems x.deed) = true
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capBandFilter, "n78"), (capBandFilter, "n1")] } (capLists capCandidateList "nr" ["A", "B"]) [capCombination "B" "NR-only" ["n1"], capCombination "A" "NR-only" ["n1", "n78"], capCombination "C" "NR-only" ["n78"] [("fallback of", "A")], capCombination "D" "NR-only" ["n3"]]
  broken := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capBandFilter, "n78"), (capBandFilter, "n1"), (capNoNrOnly, "true")] } (capLists capCandidateList "nr" ["A"]) [capCombination "A" "NR-only" ["n1", "n78"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capCandidates.watch : Watch capCandidates where read := rrcDeeds (["nr", "eutra-nr", "eutra"].map fun r => FiveG.NrIdle.kind (capLists capCandidateList r []))

/-- The lists of band combinations of a container: for which RAT, the type of the combinations, whether they must support UL TX switching. For eutra-nr, the first list stands for supportedBandCombinationList and supportedBandCombinationListNEDC-Only together, among which the UE shares the combinations. -/
def capReported : List (String × String × String × Bool) :=
  [("supportedBandCombinationList", "nr", "NR-only", false), ("supportedBandCombinationList-UplinkTxSwitch", "nr", "NR-only", true), ("supportedBandCombinationList or supportedBandCombinationListNEDC-Only", "eutra-nr", "E-UTRA-NR", false), ("supportedBandCombinationList-UplinkTxSwitch", "eutra-nr", "E-UTRA-NR", true)]
/-- Fact: no further combination fits in this list of this container. -/
def capFull (list rat : String) : Act := { verb := "has no room left in the list", name := list, value := rat }
def capTxRequest := "uplinkTxSwitchRequest"
def capReportRight {l : List Act} (x : RrcDeed l) (k : String × String × String × Bool) : Bool :=
  let (list, rat, type, tx) := k
  let compiled := (x.earlier.filter fun a => a.name == capCandidateList && a.value == rat).flatMap capItems
  let due := compiled.filter fun id => (capCombinations x).any fun c => c.name == id && c.says "type" type && (!tx || c.says "supports" "UL TX switching")
  x.deed.name != list || x.deed.value != rat || ((!tx || x.message.has capTxRequest) && (capItems x.deed) == due.take (capItems x.deed).length && ((capItems x.deed).length == due.length || x.is (capFull list rat)))
/-- From the candidates, in their order and starting with the first, the UE puts as many band combinations as possible in supportedBandCombinationList: those of NR alone for nr; for eutra-nr those of E-UTRA and NR, there and in supportedBandCombinationListNEDC-Only. If uplinkTxSwitchRequest was received, and only then, it puts in supportedBandCombinationList-UplinkTxSwitch those of the same types that support UL TX switching, in the same way. It leaves out a candidate only when no more fits. -/
abbrev capReports : Rule (RrcDeed (capReported.map fun k => FiveG.NrIdle.kind (capLists k.1 k.2.1 []))) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.done = true ∧ x.earlier.any (fun a => a.name == capCandidateList && a.value == x.deed.value) = true
  demands x := capReported.all (capReportRight x) = true
  respected := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capLists "supportedBandCombinationList" "nr" ["A"]) [capCombination "B" "E-UTRA-NR" ["1", "n1"], capCombination "A" "NR-only" ["n78"]]) [capLists capCandidateList "nr" ["A", "B"]]
  broken := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capLists "supportedBandCombinationList" "nr" ["A", "B"]) [capCombination "B" "E-UTRA-NR" ["1", "n1"], capCombination "A" "NR-only" ["n78"]]) [capLists capCandidateList "nr" ["A", "B"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capReports.watch : Watch capReports where read := rrcDeeds (capReported.map fun k => FiveG.NrIdle.kind (capLists k.1 k.2.1 []))

/-! ## The other fields of a container -/

/-- Deed: the UE puts this in the container for this RAT. -/
def capPuts (what rat : String) : Act := { verb := "puts in the capability container", name := what, value := rat }
def capSrsRequest := "srs-SwitchingTimeRequest"
def capSrs := supporting "SRS carrier switching"
def capPartialSensing := fact "supporting partial sensing for a band of a sidelink band combination that it reports"
def capFor (rat : String) (due : SiCase) : SiCase := fun x => x.didEarlier (capSetting rat) && due x
def capTx : SiCase := siField capTxRequest
def capTxList := "supportedBandCombinationList-UplinkTxSwitch"
/-- The list of candidate feature set combinations is made for this RAT. -/
def capCompilesSets (rat : String) : Act := capPuts "list of candidate feature set combinations that the candidate band combinations reference, without the rows of same or lower capabilities, used for the feature sets" rat
/-- The received filter is reported, except for nr with eutra-nr-only. -/
def capTellsFilter (rat : String) : SiCase := fun x => !(rat == "nr" && x.message.has capNoNrOnly)
def capFieldCases : List (Act × SiCase) :=
  [("nr", "srs-SwitchingTimesListNR and srs-SwitchingAffectedBandsListNR"), ("eutra-nr", "srs-SwitchingTimesListNR, srs-SwitchingTimesListEUTRA and srs-SwitchingAffectedBandsListNR")].flatMap (fun (rat, lists) =>
    [(capPuts (lists ++ " for each band combination of supportedBandCombinationList") rat, capFor rat fun x => x.message.has capSrsRequest && x.is capSrs), (capPuts (lists ++ " for each band combination of " ++ capTxList) rat, capFor rat fun x => capTx x && x.message.has capSrsRequest && x.is capSrs),
     (capPuts "srs-SwitchingTimeRequested set to true" rat, capFor rat (siField capSrsRequest)), (capPuts "featureSetCombinations that the combinations of supportedBandCombinationList reference" rat, capFor rat siAlways),
     (capPuts ("featureSetCombinations that the combinations of " ++ capTxList ++ " reference") rat, capFor rat capTx)]) ++
  [(capPuts "sl-TransmissionMode2-PartialSensing of each band that supports partial sensing" "nr", capFor "nr" fun x => x.message.has "sidelinkRequest" && x.is capPartialSensing), (capPuts "sidelinkRequested set to true" "nr", capFor "nr" (siField "sidelinkRequest"))] ++
  [("nr", "featureSets"), ("eutra", "featureSetsEUTRA")].flatMap (fun (rat, f) =>
    [(capCompilesSets rat, capFor rat siAlways), (capPuts (f ++ " that the candidate feature set combinations reference") rat, capFor rat siAlways)]) ++
  ["nr", "eutra-nr", "eutra"].flatMap fun rat =>
    [(capPuts "appliedFreqBandListFilter with all the supported bands" rat, capFor rat fun x => capIgnoring x && capTellsFilter rat x), (capPuts "appliedFreqBandListFilter with the received frequencyBandListFilter" rat, capFor rat fun x => !capIgnoring x && capTellsFilter rat x),
     (capPuts "receivedFilters with the received ue-CapabilityEnquiryExt" rat, capFor rat (siField "ue-CapabilityEnquiryExt"))]
/-- In each container that it builds, the UE puts each of these in its case, and not otherwise.
    For nr and eutra-nr: if srs-SwitchingTimeRequest was received, srs-SwitchingTimeRequested set to true and, if it supports SRS carrier switching, for each combination reported, srs-SwitchingTimesListNR and srs-SwitchingAffectedBandsListNR, with srs-SwitchingTimesListEUTRA for eutra-nr; the same for supportedBandCombinationList-UplinkTxSwitch if uplinkTxSwitchRequest was received; in featureSetCombinations, those that the reported combinations of either list reference.
    For nr, if sidelinkRequest was received, sidelinkRequested set to true and the partial sensing capabilities of each band of a sidelink band combination that supports it.
    For nr and eutra: the feature set combinations that the candidate band combinations reference, without the rows of same or lower capabilities, give the feature sets of featureSets for nr and of featureSetsEUTRA for eutra.
    For all three, appliedFreqBandListFilter with the received frequencyBandListFilter, or with all its supported bands for an eRedCap UE that ignores the filter, except for nr when the network included eutra-nr-only; and receivedFilters with ue-CapabilityEnquiryExt if the network included it. -/
abbrev capFields : Rule (RrcDeed (capFieldCases.map (·.1))) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ siInCases x capFieldCases
  demands x := x.done = siDue x capFieldCases
  respected := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capSrsRequest, "true")] } (capPuts "srs-SwitchingTimeRequested set to true" "nr")) [capSetting "nr"]
  broken := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capNoNrOnly, "true")] } (capPuts "appliedFreqBandListFilter with the received frequencyBandListFilter" "nr")) [capSetting "nr"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capFields.watch : Watch capFields where read := rrcDeeds (capFieldCases.map (·.1))

/-- Deed: the UE leaves out of the feature sets of this container those with a parameter above this limit. -/
def capLeavesOut (limit rat : String) : Act := { verb := "leaves out the feature sets that exceed", name := limit, value := rat }
def capExclusions : List (String × String) :=
  ["maxBandwidthRequestedDL", "maxBandwidthRequestedUL", "maxCarriersRequestedDL", "maxCarriersRequestedUL"].map (·, "nr") ++ ["ca-BandwidthClassDL-EUTRA", "ca-BandwidthClassUL-EUTRA"].map (·, "eutra")
def capExclusionDeeds : List Act := capExclusions.map fun (f, r) => capLeavesOut f r
/-- The UE may leave out of featureSets the feature sets whose parameters exceed the maximum bandwidths or numbers of carriers received, and out of featureSetsEUTRA those that exceed the E-UTRA bandwidth classes received. -/
abbrev capMayLeaveOut : Rule (RrcDeed capExclusionDeeds) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.didEarlier (capSetting x.deed.value) = true ∧ x.message.has x.deed.name = true
  demands x := x.done = true
  respected := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), ("maxCarriersRequestedDL", "2")] } (capLeavesOut "maxCarriersRequestedDL" "nr")) [capSetting "nr"]
  broken := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), ("maxCarriersRequestedDL", "2")] } (capLeavesOut "maxCarriersRequestedDL" "nr") [] false) [capSetting "nr"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capMayLeaveOut.watch : Watch capMayLeaveOut where read := rrcDeeds capExclusionDeeds

/-- It leaves out none because of a limit that it did not receive. -/
abbrev capKeepsOthers : Rule (RrcDeed capExclusionDeeds) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.message.has x.deed.name = false
  demands x := x.done = false
  respected := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capLeavesOut "maxCarriersRequestedDL" "nr") [] false) [capSetting "nr"]
  broken := siAfterDeeds (gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capLeavesOut "maxCarriersRequestedDL" "nr")) [capSetting "nr"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capKeepsOthers.watch : Watch capKeepsOthers where read := rrcDeeds capExclusionDeeds

theorem capMayLeaveOut_apart_capKeepsOthers : Apart capMayLeaveOut capKeepsOthers := ⟨fun x h k => by have a := h.2.2; rw [k.2] at a; exact absurd a (by decide)⟩

/-- Deed: the UE gives in the container of this RAT these feature sets, each with its identity and its content, and refers to these identities in its feature set combinations. Fact: it has given this container for an enquiry with the same filters. -/
def capGives (rat : String) (sets : List (String × String)) (referenced : List String) : Act := { verb := "gives the feature sets", name := rat, about := pack ({ name := rat, fields := sets ++ referenced.map fun r => ("referenced", r) } : RrcMessage) }
def capGave (rat : String) (sets : List (String × String)) (referenced : List String) : Act := { capGives rat sets referenced with verb := "has given the feature sets, for the same filters" }
def capAgree {l : List Act} (x : RrcDeed l) : Bool :=
  let own : RrcMessage := unpack x.deed.about
  let given : List RrcMessage := own :: (x.known.filter fun a => a.verb == (capGave "" [] []).verb).map fun a => unpack a.about
  let sets := (given.flatMap (·.fields)).filter (·.1 != "referenced")
  sets.all (fun (i, v) => sets.all fun (j, w) => i != j || v == w) && (!["nr", "eutra-nr", "eutra"].all (fun r => given.any (·.name == r)) || (given.flatMap (·.all "referenced")).all fun r => sets.any (·.1 == r))
/-- The containers that the UE gives for the same filters are consistent, over nr, eutra-nr and eutra: an identity names the same feature set in all of them, and each identity that a feature set combination refers to is a feature set of one of them, once the three are given. An enquiry with rrc-MaxCapaSegAllowed that does not ask for the three at once is left open, as the text says that the identities may then differ. -/
abbrev capConsistent : Rule (RrcDeed (["nr", "eutra-nr", "eutra"].map fun r => FiveG.NrIdle.kind (capGives r [] []))) where
  sources := [⟨"38.331", "5.6.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := capEnquired x = true ∧ x.done = true ∧ (x.message.has capMaxSeg = true → ["nr", "eutra-nr", "eutra"].all (capAsked x) = true)
  demands x := capAgree x = true
  respected := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capGives "nr" [("1", "100 MHz")] []) [capGave "eutra-nr" [] ["1"], capGave "eutra" [] []]
  broken := gets { name := ueCapabilityEnquiry, fields := [(capRat, "nr")] } (capGives "nr" [("2", "100 MHz")] []) [capGave "eutra-nr" [] ["1"], capGave "eutra" [] []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capConsistent.watch : Watch capConsistent where read := rrcDeeds (["nr", "eutra-nr", "eutra"].map fun r => FiveG.NrIdle.kind (capGives r [] []))

/-! ## The subjects -/

def capNetworkSubject : Subject where
  title := "UE capability transfer: the network"
  members := [⟨capAskedInConnected.watch⟩, ⟨capAskedSecurely.watch⟩, ⟨capNotForwarded.watch⟩]
  scenario := FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [inRrc connectedState, asSecurityOn] ++ uponCause capNeeds [submitsRrc { name := ueCapabilityEnquiry }] ++ knowing [capFromBefore] ++ uponCause (receivesRrc { name := ueCapabilityInformation }) [] [capForwards])
  together := Or.inr (by decide +kernel)
/-- A UE answers for E-UTRA; another has to cut its answer in segments. -/
def capUeScenario : List Event := siCourse
  [siPlain (receivesRrc { name := ueCapabilityEnquiry, fields := [(capRat, "eutra")] }) [capEutra] [submitsRrc { name := ueCapabilityInformation, fields := [(capRat, "eutra"), ("container for eutra", "UE-EUTRA-Capability"), ("network of eutra", "terrestrial")] }],
   siPlain (receivesRrc { name := ueCapabilityEnquiry, fields := [(capRat, "eutra"), (capMaxSeg, "4")] }) [capTooLarge] [capCompiles { name := ueCapabilityInformation }, capSegments "value of rrc-MaxCapaSegAllowed", infoSegmentation ueCapabilityInformation]]
def capUeSubject : Subject where
  title := "UE capability transfer: the UE"
  members := [⟨capContents.watch⟩, ⟨capEutraContainer.watch⟩, ⟨capSends.watch⟩]
  scenario := capUeScenario
  together := Or.inr (by decide +kernel)

/-- A UE that supports two band combinations builds its container for nr. -/
def capSetsScenario : List Event := siCourse
  [siPlain (receivesRrc { name := ueCapabilityEnquiry, fields := [(capRat, "nr"), (capBandFilter, "n78"), ("maxCarriersRequestedDL", "2")] }) [capCombination "A" "NR-only" ["n78"], capCombination "B" "NR-only" ["n1"], capGave "eutra-nr" [] [], capGave "eutra" [] []]
   [capSetting "nr", capLists capCandidateList "nr" ["A"], capLists "supportedBandCombinationList" "nr" ["A"], capPuts "appliedFreqBandListFilter with the received frequencyBandListFilter" "nr", capLeavesOut "maxCarriersRequestedDL" "nr", capGives "nr" [("1", "100 MHz")] ["1"]] [capSetting "eutra", capLeavesOut "maxBandwidthRequestedDL" "nr"]]
def capSetsSubject : Subject where
  title := "Band combinations and feature sets of a capability container"
  members := [⟨capSetsOnce.watch⟩, ⟨capCandidates.watch⟩, ⟨capReports.watch⟩, ⟨capFields.watch⟩, ⟨capMayLeaveOut.watch⟩, ⟨capKeepsOthers.watch⟩, ⟨capConsistent.watch⟩]
  scenario := capSetsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
