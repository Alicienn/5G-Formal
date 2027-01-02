import FiveG.NrRrc.FailDetection

/-! What a UE writes in VarRLF-Report when the radio link of the MCG, a reconfiguration with sync or a mobility from NR has failed (38.331 5.3.10.5).

The content is determined after the deed `actsAs "5.3.10.5"`, whose value says which of the three failures it is for; the fields that the UE fills in follow it in the same turn. What a field is set to is said in words: the same words when the UE writes what the text asks for. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

/-! ## The occasions -/

def failHofInformation := actsAs failReports "handover failure information"
def failMobInformation := actsAs failReports "mobility from NR failure information"
def failOnRlf : SiCase := fun x => x.didEarlier failRlfInformation
def failOnHof : SiCase := fun x => x.didEarlier failHofInformation
def failOnMob : SiCase := fun x => x.didEarlier failMobInformation
def failStores : SiCase := fun x => failOnRlf x || failOnHof x || failOnMob x
/-- This field of VarRLF-Report gets this value, in words. -/
def failPut (field value : String) : Act := setsValue (field ++ " of VarRLF-Report") value
/-- The cell that the report is about: the source PCell after a failed handover, the PCell after a radio link failure. -/
def failLastCell (act : String → Act) (due : SiCase) : List (Act × SiCase) :=
  [(act "source PCell", fun x => due x && (failOnHof x || failOnMob x)), (act "PCell", fun x => due x && failOnRlf x)]
/-- The PSCell that the report is about: the source PSCell during a PSCell change, otherwise the PSCell. -/
def failLastPsCell (act : String → Act) (due : SiCase) : List (Act × SiCase) :=
  [(act "source PSCell", fun x => due x && x.is reestPscellChanging), (act "PSCell", fun x => due x && x.isNot reestPscellChanging)]
/-- The fact holds for the cell, or for the entry, that the deed is about. -/
def failOf (a : Act) : SiCase := fun x => x.is { a with about := x.deed.about }

/-! ## The facts -/

def failChoReport := supporting "RLF-Report for conditional handover"
def failChoNtnReport := supporting "RLF-Report for conditional handover with time-based or location-based trigger condition"
def failLtmReport := supporting "RLF-Report for MCG LTM cell switch"
def failDapsReport := supporting "RLF-Report for DAPS handover"
def failInterRatReport := supporting "Radio Link Failure Report for Inter-RAT MRO EUTRA"
def failVoiceReport := supporting "RLF report for inter-system handover for voice fallback"
/-- The UE was configured with condExecutionCond and condExecutionCondPSCell, and reports on it; it was configured with ltm-Config for the MCG in the cell that the report is about, and reports on it. -/
def failForScgCho : SiCase := siAll [failScgChoReport, failScgChoConfigured]
def failLtmHere := fact "configured with ltm-Config for the MCG while connected to the last PCell"
def failForLtm : SiCase := siAll [failLtmReport, failLtmHere]
def failEquivalentSnpns := hasInfoIn "the list of equivalent SNPNs" "with the registered SNPN"
/-- Facts: measRSSI-ReportConfig is configured for the measurement object of servingCellMO of the last PCell; for the object of a neighbouring frequency. -/
def failRssiServing := configuredWith "measRSSI-ReportConfig" "servingCellMO of the last PCell"
def failRssiNear := configuredWith "measRSSI-ReportConfig" "neighbouring frequency"
def failRlmBitmaps := fact "having available the radio link monitoring configuration of the last serving cell"
def failDetailedLocation := fact "with detailed location information available"
/-- Facts: the PSCell has results; for a frequency with a conditional handover whose trigger is time or location, no quantity was measured. -/
def failPsCellMeasured := fact "with SSB or CSI-RS measurements of the last PSCell available"
def failUnmeasured := fact "without measurement quantities for a frequency of the configured measurement objects"

/-! ## What every report holds -/

def failBaseCases : List (Act × SiCase) :=
  [(releaseClearsRlfReport, failStores), (failPut "plmn-IdentityList" "EPLMNs stored by the UE, with the RPLMN", fun x => failStores x && x.isNot establishmentSnpnMode),
   (failPut "snpn-IdentityList" "equivalent SNPNs stored by the UE, with the registered SNPN", fun x => failStores x && x.is establishmentSnpnMode && x.is failEquivalentSnpns)] ++
  failLastCell (fun c => failPut "measResultLastServCell" ("cell level RSRP, RSRQ and available SINR of the " ++ c)) failStores ++
  failLastPsCell (fun c => failPut "measResultLastServPSCell" ("cell level RSRP, RSRQ and available SINR of the " ++ c)) (fun x => failStores x && failForScgCho x && x.is failPsCellMeasured) ++
  failLastCell (fun c => failPut "measResultLastServCellRSSI" ("linear average of the RSSI samples on the frequency of the " ++ c)) (fun x => failStores x && x.is failRssiServing) ++
  [(failPut "measResultNeighFreqRSSI in measResultNeighFreqListRSSI" "linear average of the RSSI samples on each other frequency", fun x => failStores x && x.is failRssiNear),
   (failPut "physCellId in measResultListNR" "physical cell identities of the candidate cells of the MCG VarConditionalReconfig with reconfigurationWithSync in masterCellGroup", fun x => failStores x && x.is failUnmeasured && x.is failChoNtnReport),
   (carriesOut "inclusion in VarRLF-Report of the available optional fields of each neighbour cell and frequency included", failStores)] ++
  failLastCell (fun c => failPut "c-RNTI" ("C-RNTI used in the " ++ c)) failStores ++
  [(failPut "locationInfo" "detailed location, as in 5.3.3.7", fun x => failStores x && x.is failDetailedLocation)]
/-- When the UE stores the information on a failure, VarRLF-Report gets these fields, each only in its case. The last PCell is the source PCell after a failed handover, and the PCell after a radio link failure; what is measured is what was collected until the failure.
    The UE clears what the variable held. Outside SNPN access mode it sets plmn-IdentityList to the EPLMNs that it stores, RPLMN included; in this mode, snpn-IdentityList to the equivalent SNPNs that it stores, the registered one included, if available.
    measResultLastServCell has RSRP, RSRQ and the available SINR of the last PCell, and measResultLastServPSCell those of the source PSCell of a PSCell change, or of the PSCell, if available, for a UE that reports on CHO with candidate SCGs and had condExecutionCond and condExecutionCondPSCell. measResultLastServCellRSSI has the average RSSI on the frequency of the last PCell if measRSSI-ReportConfig is configured for its measurement object, and measResultNeighFreqRSSI that of each other frequency configured so.
    For a frequency without measured quantities, a UE that reports on conditional handovers with a time or location trigger names the candidate cells by their physical cell identity. For each neighbour cell and frequency included, the available optional fields are there too. c-RNTI is the C-RNTI of the last PCell. locationInfo is there if detailed location information is available. -/
abbrev failReportBase : Rule (RrcDeed (failBaseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failStores (x.retag []) = true ∨ x.isDeed releaseClearsRlfReport = false) ∧ siInCases x failBaseCases
  demands x := x.done = siDue x failBaseCases
  respected := siAfterDeeds (siOn (expires t310) (failPut "c-RNTI" "C-RNTI used in the PCell")) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t304) (failPut "c-RNTI" "C-RNTI used in the PCell")) [failHofInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportBase.watch : Watch failReportBase where read := rrcDeeds (failBaseCases.map (·.1))

def failNamed (field cell : String) (due : SiCase) : List (Act × SiCase) := failNames (field ++ " of VarRLF-Report") cell due failGlobalTac
/-- The UE names a PSCell in pSCellId for what it reports on CHO with candidate SCGs, since the report on fast MCG recovery does not. -/
def failPsCellForCho : SiCase := fun x => failStores x && failForScgCho x && !(x.is releaseFastRecoveryReport && x.is reestT316)
def failReportPsCellCases : List (Act × SiCase) :=
  failNamed "pSCellId" "source PSCell" (fun x => failPsCellForCho x && x.is reestPscellChanging) ++ failNamed "pSCellId" "PSCell" (fun x => failPsCellForCho x && x.isNot reestPscellChanging)
/-- A UE that reports on CHO with candidate SCGs, had condExecutionCond and condExecutionCondPSCell, and either does not support the RLF-Report for fast MCG recovery or has no T316 configured, sets pSCellId, when it stores the failure, to the global cell identity and tracking area code of the source PSCell of a PSCell change, or of the PSCell without such a change, or else to the physical cell identity and carrier frequency of this cell. After a failed handover it sets pSCellId in no other case; what it does in the others after a radio link failure is in `failPsCell`. -/
abbrev failReportPsCell : Rule (RrcDeed (failReportPsCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failPsCellForCho (x.retag []) = true ∨ failOnHof (x.retag []) = true ∨ failOnMob (x.retag []) = true) ∧ siInCases x failReportPsCellCases
  demands x := x.done = siDue x failReportPsCellCases
  respected := siAfterDeeds (siOn (expires t304) (failPut "pSCellId" (failGlobalTac "source PSCell")) [failScgChoReport, failScgChoConfigured, reestPscellChanging, failGlobalKnown "source PSCell"]) [failHofInformation]
  broken := siAfterDeeds (siOn (expires t304) (failPut "pSCellId" (failGlobalTac "source PSCell")) [failScgChoReport, reestPscellChanging, failGlobalKnown "source PSCell"]) [failHofInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportPsCell.watch : Watch failReportPsCell where read := rrcDeeds (failReportPsCellCases.map (·.1))

/-- The UE clears VarRLF-Report before it writes the fields of the new report. -/
abbrev failClearsFirst : Rule (RrcDeed [releaseClearsRlfReport]) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failStores (x.retag []) = true ∧ x.done = true
  demands x := x.earlier.all (fun a => !(a.verb == (setsValue "" "").verb && a.name.endsWith " of VarRLF-Report")) = true
  respected := siAfterDeeds (siOn (expires t310) releaseClearsRlfReport) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t310) releaseClearsRlfReport) [failRlfInformation, failPut "c-RNTI" "C-RNTI used in the PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failClearsFirst.watch : Watch failClearsFirst where read := rrcDeeds [releaseClearsRlfReport]

/-! ## The lists of beams and cells -/

def failBeams (rs cell : String) : String := "results" ++ rs ++ "-Indexes in rsIndexResults of " ++ cell
def failL1Beams := "resultsSSB-Indexes of measResultL1-LastServCell"
def failNearNr := "measResultListNR of measResultNeighCells"
def failNearEutra := "measResultListEUTRA of measResultNeighCells"
def failNearL1 := "measResultL1-NeighCells"
/-- The lists of the report: the quantities that order them, when the UE fills them in, and the cells that they leave out. -/
def failReportLists : List (String × List (List String) × SiCase × (RrcDeed [] → List String)) :=
  [(failBeams "SSB" "measResultLastServCell", [failSsb], siAlways, fun _ => []), (failBeams "CSI-RS" "measResultLastServCell", [failCsi], siAlways, fun _ => []),
   (failBeams "SSB" "measResultLastServPSCell", [failSsb], failForScgCho, fun _ => []), (failBeams "CSI-RS" "measResultLastServPSCell", [failCsi], failForScgCho, fun _ => []),
   (failL1Beams, [["L1-RSRP"]], failForLtm, fun _ => []), (failNearNr, [failSsb, failCsi], siAlways, fun x => "last PCell" :: if failForScgCho x then ["last PSCell"] else []),
   (failNearEutra, [["RSRP", "RSRQ"]], siAlways, fun _ => []), (failNearL1, [["L1-RSRP"]], failForLtm, fun _ => ["last PCell"])]
/-- The list of the deed, for this frequency: the items that may be in it, and those that the UE puts there. -/
def failFrequency {l : List Act} (x : RrcDeed l) : String := ((unpack x.deed.about : RrcMessage).get "frequency").getD ""
def failListsOn (list frequency : String) (items : List String) : Act := { failLists list items with about := pack ({ name := list, fields := ("frequency", frequency) :: items.map fun i => ("item", i) } : RrcMessage) }
def failListRight {l : List Act} (x : RrcDeed l) (k : String × List (List String) × SiCase × (RrcDeed [] → List String)) : Bool :=
  let (list, order, due, out) := k
  let items := (failItems x list).filter fun m => (m.get "frequency").getD "" == failFrequency x && !(out (x.retag [])).any (m.says "is") && order.any fun g => g.any fun q => (m.number q).isSome
  let said := (unpack x.deed.about : RrcMessage).all "item"
  x.deed.name != list || (if due (x.retag []) && !items.isEmpty then x.done && !said.isEmpty && failOrdered order items said else !x.done)
def failListDeeds : List Act := failReportLists.map fun k => failLists k.1 [] |> FiveG.NrIdle.kind
/-- The UE fills in these lists of VarRLF-Report from what was measured until the failure, when there are results, and only then; no better item is left out.
    The beams of the last PCell, in rsIndexResults of measResultLastServCell: on SS/PBCH blocks and on CSI-RS, each in decreasing order of RSRP if there are RSRP results, otherwise of RSRQ, otherwise of SINR. The same for the last PSCell, for a UE that reports on CHO with candidate SCGs and had condExecutionCond and condExecutionCondPSCell. The L1-RSRP of the SS/PBCH blocks of the last PCell, the highest first, for a UE that reports on MCG LTM and had ltm-Config of the MCG in this cell.
    The neighbour cells, for each configured frequency, without the last PCell, nor the last PSCell in the same case as above: those of NR in measResultListNR, first those with SS/PBCH block results, then those that only have CSI-RS results, each part in the order of its RSRP, otherwise RSRQ, otherwise SINR; those of E-UTRA in the order of RSRP, otherwise RSRQ; for LTM as above, the candidate cells in measResultL1-NeighCells, the highest L1-RSRP first. -/
abbrev failReportInOrder : Rule (RrcDeed failListDeeds) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failStores (x.retag []) = true
  demands x := failReportLists.all (failListRight x) = true
  respected := siAfterDeeds (siOn (expires t310) (failListsOn failNearNr "300" ["7", "5", "9"]) [failItem failNearNr "5" [("SS/PBCH block RSRP", 40)] [("frequency", "300")], failItem failNearNr "7" [("SS/PBCH block RSRP", 60)] [("frequency", "300")], failItem failNearNr "9" [("CSI-RS RSRP", 90)] [("frequency", "300")], failItem failNearNr "1" [("SS/PBCH block RSRP", 80)] [("frequency", "300"), ("is", "last PCell")]]) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t310) (failListsOn failNearNr "300" ["5", "7"]) [failItem failNearNr "5" [("SS/PBCH block RSRP", 40)] [("frequency", "300")], failItem failNearNr "7" [("SS/PBCH block RSRP", 60)] [("frequency", "300")]]) [failRlfInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportInOrder.watch : Watch failReportInOrder where read := rrcDeeds failListDeeds

/-! ## The candidate cells of a conditional handover -/

/-- Facts, each about a neighbour cell of measResultListNR: it is a candidate cell with reconfigurationWithSync in the masterCellGroup of the MCG VarConditionalReconfig when the failure happens; the conditions for it only rest on measurements; its first, or its second, execution condition of choConfig is fulfilled at the failure; the first was fulfilled before the second; one of them is condEventD2. -/
def failCandidate := fact "with the neighbour cell as candidate cell of the MCG VarConditionalReconfig"
def failMeasuredOnly := fact "with only measurement-based trigger conditions in the MCG VarConditionalReconfig for the neighbour cell"
def failFirstMet := fact "with the first execution condition of the neighbour cell fulfilled"
def failSecondMet := fact "with the second execution condition of the neighbour cell fulfilled"
def failFirstSooner := fact "with the first execution condition of the neighbour cell fulfilled before the second"
def failByLocation := fact "with condEventD2 in an execution condition of the neighbour cell"
def failTellsCho : SiCase := fun x => failStores x && failOf failCandidate x && ((x.is failChoReport && failOf failMeasuredOnly x) || x.is failChoNtnReport || x.is failScgChoReport)
def failFirstWins : SiCase := fun x => failOf failFirstMet x && (!failOf failSecondMet x || failOf failFirstSooner x)
def failCandidateCases : List (Act × SiCase) :=
  [(failPut "choConfig in MeasResult2NR" "execution condition of each measId in condTriggerConfig for the neighbour cell", failTellsCho), (failPut "firstTriggeredEvent" "condFirstEvent", fun x => failTellsCho x && failFirstWins x),
   (failPut "firstTriggeredEvent" "condSecondEvent", fun x => failTellsCho x && failOf failSecondMet x && !failFirstWins x), (failPut "timeBetweenEvents" "time between the fulfilment of the two execution conditions", fun x => failTellsCho x && failOf failFirstMet x && failOf failSecondMet x),
   (failPut "distanceFromReference2" "distance between the UE and the moving reference location of the neighbour cell", fun x => failTellsCho x && x.is failChoNtnReport && failOf failByLocation x),
   (failPut "distanceFromReference1" "distance between the UE and the moving reference location of the serving cell", fun x => failStores x && x.is failChoNtnReport && x.is failByLocation)]
/-- For each neighbour cell of measResultListNR that is a candidate cell of the MCG VarConditionalReconfig at the failure, the report has these fields, each only in its case; the UE supports the RLF-Report for conditional handover and the conditions for the cell only rest on measurements, or it supports the one for time or location triggers, or the one for CHO with candidate SCGs.
    choConfig has the execution condition of each measId. If one is fulfilled at the failure, firstTriggeredEvent is condFirstEvent or condSecondEvent, the one of the two that was fulfilled first; if both are, timeBetweenEvents is the time between them. With condEventD2 among them, and support for time or location triggers, distanceFromReference2 is the distance from the UE to the moving reference location of the cell, and distanceFromReference1, once for the report, that to the one of the serving cell. -/
abbrev failReportCandidates : Rule (RrcDeed (failCandidateCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x failCandidateCases
  demands x := x.done = siDue x failCandidateCases
  respected := siAfterDeeds (siOn (expires t310) ((failPut "firstTriggeredEvent" "condSecondEvent").of [5]) [failChoReport, failCandidate.of [5], failMeasuredOnly.of [5], failSecondMet.of [5]]) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t310) ((failPut "firstTriggeredEvent" "condSecondEvent").of [5]) [failChoReport, failCandidate.of [5], failMeasuredOnly.of [5], failSecondMet.of [5], failFirstMet.of [5], failFirstSooner.of [5]]) [failRlfInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportCandidates.watch : Watch failReportCandidates where read := rrcDeeds (failCandidateCases.map (·.1))

/-! ## The conditional handovers with candidate SCGs -/

/-- Facts, each about an entry of condReconfigList in the MCG VarConditionalReconfig: it has both condExecutionCond and condExecutionCondPSCell; all the events of the first, or of the second, are fulfilled at the failure; the first was fulfilled first. After this configuration the UE got a conditional handover for the same PCell without condExecutionCondPSCell, and then the first, or the second, was fulfilled. -/
def failBothConditions := fact "with condExecutionCond and condExecutionCondPSCell in the entry of condReconfigList"
def failChoMet := fact "with all events of condExecutionCond of the entry fulfilled"
def failCpacMet := fact "with all events of condExecutionCondPSCell of the entry fulfilled"
def failChoSooner := fact "with condExecutionCond of the entry fulfilled before condExecutionCondPSCell"
def failChoOnlyAfter := fact "having received for the PCell of the entry a later conditional handover without condExecutionCondPSCell"
def failChoMetThen := fact "with condExecutionCond of the entry fulfilled when the last conditional handover configuration came"
def failCpacMetThen := fact "with condExecutionCondPSCell of the entry fulfilled when the last conditional handover configuration came"
def failCandidateScg : SiCase := fun x => failStores x && x.is failScgChoReport && failOf failBothConditions x
/-- The two ways of naming a cell of the entry. -/
def failEntryCell (field cell : String) : List (Act × SiCase) :=
  [(failPut field (failGlobalTac cell), fun x => failCandidateScg x && failOf (failGlobalKnown cell) x), (failPut field (failPhysical cell), fun x => failCandidateScg x && !failOf (failGlobalKnown cell) x)]
def failInScgList (field : String) : String := field ++ " in cho-WithCandidateSCGInfoList"
def failScgChoCases : List (Act × SiCase) :=
  [(carriesOut "addition of an entry to cho-WithCandidateSCGInfoList of VarRLF-Report", failCandidateScg),
   (failPut (failInScgList "firstFulfilledConfig") "cho", fun x => failCandidateScg x && failOf failChoMet x && (!failOf failCpacMet x || failOf failChoSooner x)),
   (failPut (failInScgList "firstFulfilledConfig") "cpac", fun x => failCandidateScg x && failOf failCpacMet x && !(failOf failChoMet x && failOf failChoSooner x)),
   (failPut (failInScgList "timeBetweenFulfillment") "time between the last events of the two execution conditions", fun x => failCandidateScg x && failOf failChoMet x && failOf failCpacMet x),
   (failPut (failInScgList "timeBetweenLastFulfillmentAndFailure") "time between the last event of the fulfilled execution condition and the failure", fun x => failCandidateScg x && failOf failChoMet x != failOf failCpacMet x),
   (failPut (failInScgList "fulfilledConfigWhenChoOnly") "cho", fun x => failCandidateScg x && failOf failChoOnlyAfter x && failOf failChoMetThen x),
   (failPut (failInScgList "fulfilledConfigWhenChoOnly") "cpac", fun x => failCandidateScg x && failOf failChoOnlyAfter x && !failOf failChoMetThen x && failOf failCpacMetThen x),
   (failPut (failInScgList "fulfilledConfigWhenChoOnly") "neither", fun x => failCandidateScg x && failOf failChoOnlyAfter x && !failOf failChoMetThen x && !failOf failCpacMetThen x)] ++
  failEntryCell (failInScgList "pCellId") "target candidate PCell of the entry" ++ failEntryCell (failInScgList "psCellId") "target candidate PSCell of the entry"
/-- A UE that supports the RLF-Report for CHO with candidate SCGs adds to cho-WithCandidateSCGInfoList an entry for each entry of condReconfigList in the MCG VarConditionalReconfig that has both condExecutionCond and condExecutionCondPSCell at the failure, and sets in it, each only in its case:
    firstFulfilledConfig to cho or cpac, the condition whose events were all fulfilled, and the first of the two if both were; if both were, timeBetweenFulfillment; if only one was, timeBetweenLastFulfillmentAndFailure;
    pCellId and psCellId to the global cell identity with the tracking area code of the candidate PCell and PSCell, or else to their physical cell identity and carrier frequency;
    if a conditional handover for the same PCell without condExecutionCondPSCell came after this configuration, fulfilledConfigWhenChoOnly to the condition that was fulfilled when it came, cho or cpac, or to neither. -/
abbrev failReportScgCho : Rule (RrcDeed (failScgChoCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x failScgChoCases
  demands x := x.done = siDue x failScgChoCases
  respected := siAfterDeeds (siOn (expires t310) ((failPut (failInScgList "firstFulfilledConfig") "cpac").of [1]) [failScgChoReport, failBothConditions.of [1], failCpacMet.of [1]]) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t310) ((failPut (failInScgList "timeBetweenFulfillment") "time between the last events of the two execution conditions").of [1]) [failScgChoReport, failBothConditions.of [1], failCpacMet.of [1]]) [failRlfInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportScgCho.watch : Watch failReportScgCho where read := rrcDeeds (failScgChoCases.map (·.1))

/-! ## What depends on the failure -/

/-- Fact: the last RRCReconfiguration with reconfigurationWithSync that the UE executed was this: "a DAPS handover", "a conditional handover", "an MCG LTM cell switch", "CHO with candidate SCGs", "a handover from E-UTRA". -/
def failLastSync (kind : String) : Act := { verb := "executed its last reconfiguration with sync for", name := kind }
def failByDaps := failLastSync "a DAPS handover"
def failByCho := failLastSync "a conditional handover"
def failByLtm := failLastSync "an MCG LTM cell switch"
def failByScgCho := failLastSync "CHO with candidate SCGs"
def failFromEutra := failLastSync "a handover from E-UTRA"
/-- The MCG VarConditionalReconfig has the configuration of a conditional handover when the failure happens. -/
def failChoHeld := hasInfoIn "the MCG VarConditionalReconfig" "conditional handover"
/-- Fact: the failed handover executed the condRRCReconfig of its target PCell. -/
def failExecutedCho := fact "having executed a conditional handover according to the condRRCReconfig of the target PCell"
def failSourceTrigger := "rlf-Cause of the radio link failure in the source PCell"
def failHoType := "lastHO-Type"
/-- lastHO-Type after the DAPS case: the first of the three that applies. -/
def failHoTypes (due : SiCase) : List (Act × SiCase) :=
  let cho : SiCase := siAll [failChoReport, failByCho]
  let ltm : SiCase := siAll [failLtmReport, failByLtm]
  [(failPut failHoType "cho", fun x => due x && cho x), (failPut failHoType "ltm", fun x => due x && !cho x && ltm x), (failPut failHoType "choWithCandidateSCG", fun x => due x && !cho x && !ltm x && siAll [failScgChoReport, failByScgCho] x)]
def failCandidateList := "global cell identity, or else physical cell identity and carrier frequency, of each candidate target cell of condRRCReconfig that is not in measResultNeighCells"
def failHofDaps : SiCase := fun x => failOnHof x && x.is failDapsReport && x.is reconfDapsBearer
def failHofCho : SiCase := fun x => failOnHof x && (x.is failChoReport || x.is failScgChoReport) && x.is failChoHeld
def failHofCases : List (Act × SiCase) :=
  [(failPut "connectionFailureType" "hof", failOnHof), (failPut failHoType "daps", failHofDaps), (failPut "timeConnSourceDAPS-Failure" "time between the start of the DAPS handover execution and the radio link failure in the source PCell", fun x => failHofDaps x && x.is reconfSourceFailed)] ++
  (failRlfCause failSource).map (fun (v, _) => (failPut "rlf-Cause" v, fun x => failHofDaps x && x.is reconfSourceFailed && (x.value failSourceTrigger).any (· == v))) ++
  [(failPut "timeSinceCHO-Reconfig" "time from the reception of the last applied conditionalReconfiguration with the condRRCReconfig of the target PCell to the execution of the last reconfiguration with sync", fun x => failHofCho x && x.is failExecutedCho),
   (failPut "timeSinceCHO-Reconfig" "time from the reception of the last conditionalReconfiguration with condRRCReconfig to the execution of the last reconfiguration with sync", fun x => failHofCho x && x.isNot failExecutedCho), (failPut "choCandidateCellList" failCandidateList, failHofCho)] ++
  failHoTypes (fun x => failOnHof x && !failHofDaps x) ++ failNamed "nrFailedPCellId in failedPCellId" "target PCell of the failed handover or LTM cell switch" failOnHof ++
  [(failPut "nrPreviousCell in previousPCellId" (failGlobalTac "PCell where the last reconfiguration with sync was applied"), failOnHof), (failPut "timeConnFailure" "time since the execution of the last reconfiguration with sync", failOnHof)]
/-- After a reconfiguration with sync failure (5.3.5.8.3), the UE sets these fields of VarRLF-Report, each only in its case. connectionFailureType is hof.
    With support of the RLF-Report for DAPS and a DAPS bearer configured while T304 ran, lastHO-Type is daps; if the radio link of the source PCell had failed, timeConnSourceDAPS-Failure is the time from the start of the handover to this failure, and rlf-Cause its trigger, as in 5.3.10.4.
    With support of the one for conditional handover or for CHO with candidate SCGs, and a conditional handover in the MCG VarConditionalReconfig, timeSinceCHO-Reconfig is the time until the execution of the last reconfiguration with sync, from the reception of the last applied conditionalReconfiguration for the target PCell if the UE executed a conditional handover, otherwise from that of the last one with condRRCReconfig; choCandidateCellList names each candidate cell that measResultNeighCells does not have.
    lastHO-Type is cho, ltm or choWithCandidateSCG after such an execution, in this order, each with the support of its report. nrFailedPCellId names the target PCell, by the global cell identity and tracking area code or else by the physical cell identity and carrier frequency. nrPreviousCell has the first two of the PCell where the last reconfiguration with sync was applied; timeConnFailure is the time since its execution. -/
abbrev failReportHof : Rule (RrcDeed (failHofCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩, ⟨"38.331", "5.3.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failOnHof (x.retag []) = true ∨ failStores (x.retag []) = false) ∧ siInCases x failHofCases
  demands x := x.done = siDue x failHofCases
  respected := siAfterDeeds (siOn (expires t304) (failPut failHoType "ltm") [failLtmReport, failByLtm]) [failHofInformation]
  broken := siAfterDeeds (siOn (expires t304) (failPut failHoType "ltm") [failByLtm]) [failHofInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportHof.watch : Watch failReportHof where read := rrcDeeds (failHofCases.map (·.1))

/-- Facts on the last MobilityFromNRCommand: it asked for a handover to E-UTRA, which failed. -/
def failToEutra := fact "having failed the handover from NR to E-UTRA of the last MobilityFromNRCommand"
def failMobCases : List (Act × SiCase) :=
  [(failPut "connectionFailureType" "hof", failOnMob)] ++ failNamed "eutraFailedPCellId in failedPCellId" "target PCell of the failed handover" (fun x => failOnMob x && x.is failToEutra && x.is failInterRatReport) ++
  [(failPut "nrPreviousCell in previousPCellId" (failGlobalTac "PCell where the last MobilityFromNRCommand was received"), failOnMob), (failPut "timeConnFailure" "time since the start of the handover of the last MobilityFromNRCommand", failOnMob),
   (failPut "voiceFallbackHO" "true", fun x => failOnMob x && x.is failVoiceReport && x.is reestVoiceFallback)]
/-- After a mobility from NR failure (5.4.3.5), the UE sets these fields of VarRLF-Report, each only in its case: connectionFailureType to hof; eutraFailedPCellId, after a failed handover to E-UTRA and with support of the report for inter-RAT MRO, to the global cell identity and tracking area code of the target PCell, or else to its physical cell identity and carrier frequency; nrPreviousCell to the global cell identity and tracking area code of the PCell that sent the last MobilityFromNRCommand; timeConnFailure to the time since this handover started; voiceFallbackHO if the message had voiceFallbackIndication and the UE supports the report for the inter-system handover for voice fallback. -/
abbrev failReportMob : Rule (RrcDeed (failMobCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failOnMob (x.retag []) = true ∨ failStores (x.retag []) = false) ∧ siInCases x failMobCases
  demands x := x.done = siDue x failMobCases
  respected := siAfterDeeds (siOn (meetsInRrc reestMobilityFailure) (failPut "voiceFallbackHO" "true") [failVoiceReport, reestVoiceFallback]) [failMobInformation]
  broken := siAfterDeeds (siOn (meetsInRrc reestMobilityFailure) (failPut "voiceFallbackHO" "true") [failVoiceReport]) [failMobInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportMob.watch : Watch failReportMob where read := rrcDeeds (failMobCases.map (·.1))

/-- Facts, for a radio link failure: the UE had applied a reconfiguration with sync before; the last one that it executed with success was an intra-NR handover or an MCG LTM cell switch to the PCell where the link failed; T316, or T311, ran before it entered this PCell. -/
def failHadSync := fact "having applied a reconfiguration with sync before the failure"
def failEnteredBySync := fact "having entered the PCell of the failure by its last intra-NR handover or MCG LTM cell switch"
def failT316Before := fact "having had T316 running before it entered the PCell of the failure"
def failT311Before := fact "having had T311 running before it entered the PCell of the failure"
def failAfterSync : SiCase := fun x => failOnRlf x && x.is failHadSync && x.is failEnteredBySync && x.isNot failT316Before && x.isNot failT311Before
def failAfterEutra : SiCase := fun x => failOnRlf x && x.is failHadSync && !failAfterSync x && x.is failFromEutra && x.is failInterRatReport
def failWasDaps : SiCase := siAll [failDapsReport, failByDaps]
def failRlfCases : List (Act × SiCase) :=
  [(failPut "connectionFailureType" "rlf", failOnRlf)] ++ failNamed "nrFailedPCellId in failedPCellId" "PCell where the radio link failure is detected" failOnRlf ++
  [(failPut "nrPreviousCell in previousPCellId" (failGlobalTac "source PCell of the last intra-NR handover or MCG LTM cell switch"), failAfterSync), (failPut failHoType "daps", fun x => failAfterSync x && failWasDaps x)] ++ failHoTypes (fun x => failAfterSync x && !failWasDaps x) ++
  [(failPut "timeConnFailure" "time since the execution of the last reconfiguration with sync", failAfterSync),
   (failPut "eutraPreviousCell in previousPCellId" (failGlobalTac "E-UTRA PCell that sent the last reconfiguration with sync in MobilityFromEUTRACommand"), failAfterEutra), (failPut "timeConnFailure" "time since the reception of the last reconfiguration with sync in MobilityFromEUTRACommand", failAfterEutra),
   (failPut "timeSinceCHO-Reconfig" "time from the reception of the last conditionalReconfiguration with condRRCReconfig to the radio link failure", fun x => failOnRlf x && x.is failChoHeld), (failPut "choCandidateCellList" failCandidateList, fun x => failOnRlf x && x.is failChoHeld)]
/-- After a radio link failure (5.3.10.3), the UE sets these fields of VarRLF-Report, each only in its case. connectionFailureType is rlf; rlf-Cause has its own rule. nrFailedPCellId names the PCell of the failure, by the global cell identity and tracking area code or else by the physical cell identity and carrier frequency.
    If the UE entered this PCell by its last intra-NR handover or MCG LTM cell switch, and neither T316 nor T311 ran before, nrPreviousCell has the global cell identity and tracking area code of the source PCell, lastHO-Type is daps, cho, ltm or choWithCandidateSCG after such an execution, in this order, each with the support of its report, and timeConnFailure is the time since the execution.
    Otherwise, if the last reconfiguration with sync was a handover from E-UTRA and the UE supports the report for inter-RAT MRO, eutraPreviousCell has the same of the E-UTRA PCell, and timeConnFailure is the time since the reception of MobilityFromEUTRACommand.
    With a conditional handover in the MCG VarConditionalReconfig, timeSinceCHO-Reconfig is the time from the reception of the last conditionalReconfiguration with condRRCReconfig to the failure, and choCandidateCellList names each candidate cell that measResultNeighCells does not have. -/
abbrev failReportRlf : Rule (RrcDeed (failRlfCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failOnRlf (x.retag []) = true ∨ failStores (x.retag []) = false) ∧ siInCases x failRlfCases
  demands x := x.done = siDue x failRlfCases
  respected := siAfterDeeds (siOn (expires t310) (failPut failHoType "cho") [failHadSync, failEnteredBySync, failChoReport, failByCho]) [failRlfInformation]
  broken := siAfterDeeds (siOn (expires t310) (failPut failHoType "cho") [failHadSync, failEnteredBySync, failChoReport, failByCho, failT311Before]) [failRlfInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportRlf.watch : Watch failReportRlf where read := rrcDeeds (failRlfCases.map (·.1))

/-- Facts: the consistent uplink LBT failure was detected during a random access; the failed handover was a reconfiguration with sync within NR, for which a random access was triggered. -/
def failInAccess := fact "in a random access procedure"
def failSyncAccess := fact "having triggered a random access for the failed intra-RAT reconfiguration with sync"
def failByLbt : SiCase := fun x => failOnRlf x && x.cause == failLbt "MCG"
def failAccessCases : List (Act × SiCase) :=
  [(failPut "ra-InformationCommon" "random access information of 5.7.10.5", fun x => (failOnRlf x && x.cause == failRandomAccess "MCG") || (failByLbt x && x.is failInAccess) || (failOnHof x && x.is failSyncAccess)),
   (failPut "bwp-Info" "locationAndBandwidth and subcarrierSpacing of the UL BWP of the consistent uplink LBT failure", fun x => failByLbt x && x.isNot failInAccess),
   (failPut "ssbRLMConfigBitmap and csi-rsRLMConfigBitmap in measResultLastServCell" "radio link monitoring configuration of the last serving cell", fun x => failOnRlf x && (failExpires t310 "MCG" x || failExpires t312 "MCG" x) && x.is failRlmBitmaps)]
/-- VarRLF-Report has ra-InformationCommon, with what 5.7.10.5 says, after a radio link failure caused by a random access problem or by a consistent uplink LBT failure during a random access, and after the failure of a reconfiguration with sync within NR for which a random access was triggered; bwp-Info, with the uplink BWP of the failure, after a consistent uplink LBT failure outside a random access; the bitmaps of the radio link monitoring configuration of the last serving cell, if available, when T310 or T312 expired. Each only in its case.
    The rule leaves open the bitmaps of a failed DAPS handover whose source failed on T310 or T312. -/
abbrev failReportAccess : Rule (RrcDeed (failAccessCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (failHofDaps (x.retag []) && x.is reconfSourceFailed) = false ∧ siInCases x failAccessCases
  demands x := x.done = siDue x failAccessCases
  respected := siAfterDeeds (siOn (failLbt "MCG") (failPut "ra-InformationCommon" "random access information of 5.7.10.5") [failInAccess]) [failRlfInformation]
  broken := siAfterDeeds (siOn (failMaxRetx "MCG") (failPut "ra-InformationCommon" "random access information of 5.7.10.5") [failInAccess]) [failRlfInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportAccess.watch : Watch failReportAccess where read := rrcDeeds (failAccessCases.map (·.1))

/-! ## How long the report stays -/

/-- Cause: 48 hours have passed since the failure that VarRLF-Report is about was detected. -/
def failReportOld := meetsInRrc "48 hours since the failure reported in VarRLF-Report"
/-- The UE may discard the information on a radio link failure or a handover failure, and release VarRLF-Report, 48 hours after it detected the failure. -/
abbrev failReportExpires : Rule (RrcDeed [releasing "VarRLF-Report"]) where
  sources := [⟨"38.331", "5.3.10.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = failReportOld
  demands x := x.done = true
  respected := siOn failReportOld (releasing "VarRLF-Report")
  broken := siOn failReportOld (releasing "VarRLF-Report") [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failReportExpires.watch : Watch failReportExpires where read := rrcDeeds [releasing "VarRLF-Report"]

/-! ## The subjects -/

/-- A UE loses its MCG on T310 with a conditional handover configured and neighbour cells measured. -/
def failReportScenario : List Event := siCourse
  [siPlay (expires t304) [failScgChoReport, failScgChoConfigured] failReportPsCellCases [] [failHofInformation], siPlay (expires t310) [inRrc connectedState, asSecurityOn, failDetailedLocation] failBaseCases [] [failRlfInformation],
   siPlain (expires t304) [inRrc connectedState, asSecurityOn, failItem failNearEutra "5" [("RSRP", 40)]] [failHofInformation, failListsOn failNearEutra "" ["5"]]]
def failReportSubject : Subject where
  title := "What VarRLF-Report holds after any failure"
  members := [⟨failReportBase.watch⟩, ⟨failReportPsCell.watch⟩, ⟨failClearsFirst.watch⟩, ⟨failReportInOrder.watch⟩]
  scenario := failReportScenario
  together := Or.inr (by decide +kernel)

/-- One UE had a candidate cell for a conditional handover, another a candidate PCell with a candidate PSCell. -/
def failReportChoScenario : List Event := siCourse
  [siPlain (expires t310) [asSecurityOn, failChoReport, failCandidate.of [5], failMeasuredOnly.of [5], failFirstMet.of [5]] [failRlfInformation, (failPut "choConfig in MeasResult2NR" "execution condition of each measId in condTriggerConfig for the neighbour cell").of [5], (failPut "firstTriggeredEvent" "condFirstEvent").of [5]],
   siPlain (expires t310) [asSecurityOn, failScgChoReport, failBothConditions.of [1]] [failRlfInformation, (carriesOut "addition of an entry to cho-WithCandidateSCGInfoList of VarRLF-Report").of [1]]]
def failReportChoSubject : Subject where
  title := "What VarRLF-Report holds on conditional handovers"
  members := [⟨failReportCandidates.watch⟩, ⟨failReportScgCho.watch⟩]
  scenario := failReportChoScenario
  together := Or.inr (by decide +kernel)

/-- A DAPS handover, an inter-RAT handover and a radio link fail, each in a UE; 48 hours later the last one discards its report. -/
def failReportKindScenario : List Event := siCourse
  [siPlay (expires t304) [asSecurityOn, failDapsReport, reconfDapsBearer] failHofCases [] [failHofInformation], siPlay (meetsInRrc reestMobilityFailure) [asSecurityOn, failToEutra, failInterRatReport] failMobCases [] [failMobInformation],
   siPlay (expires t310) [asSecurityOn, failHadSync, failFromEutra, failInterRatReport] (failRlfCases ++ failAccessCases) [] [failRlfInformation] ++ siPlay failReportOld [] [(releasing "VarRLF-Report", siAlways)]]
def failReportKindSubject : Subject where
  title := "What VarRLF-Report holds on each kind of failure"
  members := [⟨failReportHof.watch⟩, ⟨failReportMob.watch⟩, ⟨failReportRlf.watch⟩, ⟨failReportAccess.watch⟩, ⟨failReportExpires.watch⟩]
  scenario := failReportKindScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
