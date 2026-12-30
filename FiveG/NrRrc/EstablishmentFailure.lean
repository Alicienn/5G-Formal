import FiveG.NrRrc.EstablishmentSetup

/-! How the establishment fails: RRCReject, a change of cell or relay while T390, T300 or T302 runs, the expiry of T300 with the report of the failure, and the abort by upper layers (38.331 5.3.3.5 to 5.3.3.8). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-! ## 5.3.3.5: RRCReject -/

/-- On an RRCReject that answers RRCSetupRequest, the UE performs the actions of 5.3.15. -/
abbrev establishmentRejected : Rule (RrcDeed [actsAs "5.3.15"]) where
  sources := [⟨"38.331", "5.3.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReject ∧ x.answers [rrcSetupRequest] ∧ x.deed = actsAs "5.3.15"
  demands x := x.done = true
  respected := setupAnswering (gets { name := rrcReject } (actsAs "5.3.15")) rrcSetupRequest
  broken := setupAnswering (gets { name := rrcReject } (actsAs "5.3.15") [] (done := false)) rrcSetupRequest
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentRejected.watch : Watch establishmentRejected where read := rrcDeeds [actsAs "5.3.15"]

/-! ## 5.3.3.6: a new cell or relay while T390, T300 or T302 runs -/

def establishmentReselection := meetsInRrc "cell re-selection"
def establishmentSelection := meetsInRrc "cell selection"
def establishmentRelayChoice := meetsInRrc "relay selection or re-selection"
def establishmentCellChanged := fact "with a change of serving cell"

/-- The cases in which the UE gives up the establishment: a cell re-selection while T300 or T302 runs; or, for an L2 U2N Remote UE or L2 Intermediate U2N Relay UE, a relay (re)selection or cell selection while T300 runs, or one that changes the cell while T302 runs. -/
def establishmentGivesUp {l : List Act} (x : RrcDeed l) : Bool :=
  (x.after establishmentReselection && (x.runs t300 || x.runs t302)) ||
  (setupViaRelay x && (x.after establishmentRelayChoice || x.after establishmentSelection) && (x.runs t300 || (x.runs t302 && x.is establishmentCellChanged)))
/-- Otherwise, the cases that end barring: a cell selection or re-selection, or a change of cell by relay (re)selection, while T390 runs. -/
def establishmentEndsBarring {l : List Act} (x : RrcDeed l) : Bool :=
  !establishmentGivesUp x && x.runs t390 && (x.after establishmentSelection || x.after establishmentReselection || (x.after establishmentRelayChoice && x.is establishmentCellChanged))

/-- In RRC_IDLE, in the first cases the UE performs the actions on going to RRC_IDLE of 5.3.11 with the release cause RRC connection failure. -/
abbrev establishmentDropsOnNewCell : Rule (RrcDeed [goesToIdle causeFailure]) where
  sources := [⟨"38.331", "5.3.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState idleState ∧ establishmentGivesUp x ∧ x.deed = goesToIdle causeFailure
  demands x := x.done = true
  respected := upon establishmentReselection (goesToIdle causeFailure) [inRrc idleState, timerRuns t300]
  broken := upon establishmentReselection (goesToIdle causeFailure) [inRrc idleState, timerRuns t302] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentDropsOnNewCell.watch : Watch establishmentDropsOnNewCell where read := rrcDeeds [goesToIdle causeFailure]

/-- In the other cases, the UE stops T390 for all Access Categories and performs the barring alleviation of 5.3.14.4. -/
abbrev establishmentAlleviatesOnNewCell : Rule (RrcDeed [stops t390, alleviationActions]) where
  sources := [⟨"38.331", "5.3.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState idleState ∧ establishmentEndsBarring x ∧ x.deed ∈ [stops t390, alleviationActions]
  demands x := x.done = true
  respected := upon establishmentSelection (stops t390) [inRrc idleState, timerRuns t390]
  broken := upon establishmentSelection alleviationActions [inRrc idleState, timerRuns t390] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentAlleviatesOnNewCell.watch : Watch establishmentAlleviatesOnNewCell where read := rrcDeeds [stops t390, alleviationActions]

/-! ## 5.3.3.7: expiry of T300 -/

def establishmentT300Expired {l : List Act} (x : RrcDeed l) : Bool := x.after (expires t300)
/-- The cause is that upper layers abort the establishment before the UE enters RRC_CONNECTED. -/
def establishmentAborted {l : List Act} (x : RrcDeed l) : Bool :=
  x.cause.verb == (askedByUpper "").verb && x.cause.name == establishmentAbort && x.isNot (inRrc connectedState)

/-- On the expiry of T300, and on an abort by upper layers before RRC_CONNECTED, the UE resets MAC, releases the MAC configuration and re-establishes RLC for the established RBs but broadcast MRBs, and an L2 U2N Relay UE acts as 5.8.9.10 says towards its Remote UEs or child UEs. -/
abbrev establishmentLowerLayersReset : Rule (RrcDeed [macResetAndRlcReestablishment, actsAs "5.8.9.10"]) where
  sources := [⟨"38.331", "5.3.3.7"⟩, ⟨"38.331", "5.3.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (establishmentT300Expired x ∨ establishmentAborted x) ∧ (x.deed = macResetAndRlcReestablishment ∨ (x.is relayUe ∧ x.deed = actsAs "5.8.9.10"))
  demands x := x.done = true
  respected := upon (expires t300) macResetAndRlcReestablishment
  broken := upon (askedByUpper establishmentAbort) (actsAs "5.8.9.10") [relayUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentLowerLayersReset.watch : Watch establishmentLowerLayersReset where read := rrcDeeds [macResetAndRlcReestablishment, actsAs "5.8.9.10"]

def establishmentOffsetCase := fact "supporting the temporary offset after failure, with T300 expired connEstFailCount times in a row on a cell whose SIB1 has connEstFailureControl"
def establishmentUsesOffset := applying "connEstFailOffset as Qoffsettemp of that cell in cell selection and re-selection, for connEstFailOffsetValidity"

/-- A UE that supports the temporary offset, after T300 expired connEstFailCount times in a row on a cell whose SIB1 has connEstFailureControl, uses connEstFailOffset as Qoffsettemp for that cell in cell selection and re-selection, for the time connEstFailOffsetValidity says. -/
abbrev establishmentTemporaryOffset : Rule (RrcDeed [establishmentUsesOffset]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ x.is establishmentOffsetCase ∧ x.deed = establishmentUsesOffset
  demands x := x.done = true
  respected := upon (expires t300) establishmentUsesOffset [establishmentOffsetCase]
  broken := upon (expires t300) establishmentUsesOffset [establishmentOffsetCase] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentTemporaryOffset.watch : Watch establishmentTemporaryOffset where read := rrcDeeds [establishmentUsesOffset]

/-- Facts of the stored failure report, as the expiry of T300 finds them. The network of the report matches when it is the RPLMN outside SNPN access mode, the registered SNPN in it. -/
def establishmentMultipleCef := supporting "multiple CEF report"
def establishmentReportHeld := hasInfoIn "VarConnEstFailReport" "connection establishment or resume failure information"
def establishmentReportOurs := fact "with the network of VarConnEstFailReport equal to the registered one"
def establishmentSameCell := fact "on the cell stored in measResultFailedCell of VarConnEstFailReport"
def establishmentRoomInList := fact "with fewer entries in VarConnEstFailReportList than maxCEFReport-r17"
def establishmentListHeld := hasInfoIn "VarConnEstFailReportList" "connection establishment or resume failure information"
def establishmentListForeign := fact "with the registered network differing from the network of the entries of VarConnEstFailReportList"
def establishmentAppends := storing "VarConnEstFailReport as a new entry of VarConnEstFailReportList"

/-- A UE that supports multiple CEF reports, holding a failure report of the registered network made on another cell than the current one, appends it to VarConnEstFailReportList while maxCEFReport-r17 is not reached. -/
abbrev establishmentAppendsReport : Rule (RrcDeed [establishmentAppends]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ x.is establishmentMultipleCef ∧ x.is establishmentReportHeld ∧ x.is establishmentReportOurs ∧ x.isNot establishmentSameCell ∧ x.is establishmentRoomInList ∧ x.deed = establishmentAppends
  demands x := x.done = true
  respected := upon (expires t300) establishmentAppends [establishmentMultipleCef, establishmentReportHeld, establishmentReportOurs, establishmentRoomInList]
  broken := upon (expires t300) establishmentAppends [establishmentMultipleCef, establishmentReportHeld, establishmentReportOurs, establishmentRoomInList] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentAppendsReport.watch : Watch establishmentAppendsReport where read := rrcDeeds [establishmentAppends]

def establishmentCountReset := setsValue "numberOfConnFail" "0"

/-- When the stored report is of another network, or the current cell is not the one stored in measResultFailedCell, the UE sets numberOfConnFail back to 0. -/
abbrev establishmentResetsCount : Rule (RrcDeed [establishmentCountReset]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ ((x.is establishmentReportHeld ∧ x.isNot establishmentReportOurs) ∨ x.isNot establishmentSameCell) ∧ x.deed = establishmentCountReset
  demands x := x.done = true
  respected := upon (expires t300) establishmentCountReset
  broken := upon (expires t300) establishmentCountReset [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentResetsCount.watch : Watch establishmentResetsCount where read := rrcDeeds [establishmentCountReset]

def establishmentClearsList := discarding "content of VarConnEstFailReportList"

/-- A UE that supports multiple CEF reports and whose VarConnEstFailReportList holds reports of another network than the registered one clears that list. -/
abbrev establishmentClearsForeignList : Rule (RrcDeed [establishmentClearsList]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ x.is establishmentMultipleCef ∧ x.is establishmentListHeld ∧ x.is establishmentListForeign ∧ x.deed = establishmentClearsList
  demands x := x.done = true
  respected := upon (expires t300) establishmentClearsList [establishmentMultipleCef, establishmentListHeld, establishmentListForeign]
  broken := upon (expires t300) establishmentClearsList [establishmentMultipleCef, establishmentListHeld, establishmentListForeign] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentClearsForeignList.watch : Watch establishmentClearsForeignList where read := rrcDeeds [establishmentClearsList]

/-- What the UE always writes in VarConnEstFailReport on the expiry of T300, and how it ends. -/
def establishmentReportSteps : List Act :=
  [discarding "content of VarConnEstFailReport but numberOfConnFail",
   setsValue "measResultFailedCell of VarConnEstFailReport" "global cell identity, tracking area code, cell and SS/PBCH block RSRP and RSRQ and SS/PBCH block indexes of the failed cell",
   actsAs "5.7.10.5" "perRAInfoList of VarConnEstFailReport",
   informsUpper "failure to establish the RRC connection"]

/-- On the expiry of T300 the UE clears VarConnEstFailReport but numberOfConnFail, stores in it the failed cell with its identity, tracking area and SSB measurements up to the failure, and the random access information of 5.7.10.5, then tells upper layers of the failure, which ends the procedure. -/
abbrev establishmentStoresFailure : Rule (RrcDeed establishmentReportSteps) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ x.deed ∈ establishmentReportSteps
  demands x := x.done = true
  respected := upon (expires t300) (informsUpper "failure to establish the RRC connection")
  broken := upon (expires t300) (actsAs "5.7.10.5" "perRAInfoList of VarConnEstFailReport") [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentStoresFailure.watch : Watch establishmentStoresFailure where read := rrcDeeds establishmentReportSteps

def establishmentNetworkId := "networkIdentity of VarConnEstFailReport"
def establishmentPlmnId := "plmn-Identity: the PLMN that upper layers selected from plmn-IdentityInfoList of SIB1"
def establishmentSnpnId := "snpn-Identity: the SNPN that upper layers selected from npn-IdentityInfoList of SIB1"
def establishmentSnpnMode := fact "in SNPN access mode"

/-- It sets networkIdentity: outside SNPN access mode, to plmn-Identity with the PLMN that upper layers selected among those of SIB1; in that mode, to snpn-Identity with the SNPN they selected among those of SIB1. -/
abbrev establishmentStoresNetwork : Rule (RrcDeed [setsValue establishmentNetworkId establishmentPlmnId, setsValue establishmentNetworkId establishmentSnpnId]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ x.deed.name = establishmentNetworkId
  demands x := x.done = true ∧ x.deed.value = if x.is establishmentSnpnMode then establishmentSnpnId else establishmentPlmnId
  respected := upon (expires t300) (setsValue establishmentNetworkId establishmentPlmnId)
  broken := upon (expires t300) (setsValue establishmentNetworkId establishmentPlmnId) [establishmentSnpnMode]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentStoresNetwork.watch : Watch establishmentStoresNetwork where read := rrcDeeds [setsValue establishmentNetworkId establishmentPlmnId, setsValue establishmentNetworkId establishmentSnpnId]

/-- What the UE writes in VarConnEstFailReport when it has it, each with the fact that it has it. Neighbour cells go in the order of the ranking of re-selection, at most 6 on the same frequency, 3 per other frequency and 3 per frequency of another RAT, each with the optional fields it has. -/
def establishmentIfAvailable : List (Act × List Act) :=
  [(setsValue "measResultNeighCells of VarConnEstFailReport" "neighbour measurements by decreasing ranking, at most 6 intra-frequency, 3 per inter-frequency and 3 inter-RAT", [fact "with neighbour cell measurements available"]),
   (setsValue "commonLocationInfo of VarConnEstFailReport" "detailed location", [fact "with detailed location information available"]),
   (setsValue "bt-LocationInfo of VarConnEstFailReport" "Bluetooth results by decreasing RSSI", [fact "with Bluetooth measurement results available"]),
   (setsValue "wlan-LocationInfo of VarConnEstFailReport" "WLAN results by decreasing RSSI", [fact "with WLAN measurement results available"]),
   (setsValue "sensor-MeasurementInformation of VarConnEstFailReport" "sensor measurements", [fact "with sensor measurement information available"]),
   (setsValue "sensor-MotionInformation of VarConnEstFailReport" "sensor motion", [fact "with sensor motion information available"]),
   (carriesOut "increment of numberOfConnFail by one", [fact "with numberOfConnFail below 8"])]

/-- It also stores the neighbour cell measurements and the location information that it has, and increments numberOfConnFail while that is below 8. -/
abbrev establishmentStoresAvailable : Rule (RrcDeed (establishmentIfAvailable.map (·.1))) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentT300Expired x ∧ setupDue x establishmentIfAvailable
  demands x := x.done = true
  respected := upon (expires t300) (carriesOut "increment of numberOfConnFail by one") [fact "with numberOfConnFail below 8"]
  broken := upon (expires t300) (carriesOut "increment of numberOfConnFail by one") [fact "with numberOfConnFail below 8"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentStoresAvailable.watch : Watch establishmentStoresAvailable where read := rrcDeeds (establishmentIfAvailable.map (·.1))

def establishmentDiscardsReports := discarding "VarConnEstFailReport and VarConnEstFailReportList"
def establishmentTwoDaysOn := fact "48 hours or more after the last detected failure of establishment"

/-- From 48 hours after the last detected failure, the UE may release VarConnEstFailReport and VarConnEstFailReportList. -/
abbrev establishmentMayDiscardOld : Rule (RrcDeed [establishmentDiscardsReports]) where
  sources := [⟨"38.331", "5.3.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is establishmentTwoDaysOn ∧ x.deed = establishmentDiscardsReports
  demands x := x.done = true
  respected := upon (meetsInRrc "time passing") establishmentDiscardsReports [establishmentTwoDaysOn]
  broken := upon (meetsInRrc "time passing") establishmentDiscardsReports [establishmentTwoDaysOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentMayDiscardOld.watch : Watch establishmentMayDiscardOld where read := rrcDeeds [establishmentDiscardsReports]

/-! ## 5.3.3.8: abort -/

/-- When upper layers abort the establishment before RRC_CONNECTED, the UE stops T300 if it runs, and an L2 U2N Remote UE or L2 Intermediate U2N Relay UE tells upper layers to trigger the release of the PC5 unicast link with its parent relay. -/
abbrev establishmentAbortSteps : Rule (RrcDeed [stops t300, pc5Release]) where
  sources := [⟨"38.331", "5.3.3.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := establishmentAborted x ∧ ((x.runs t300 ∧ x.deed = stops t300) ∨ (setupViaRelay x ∧ x.deed = pc5Release))
  demands x := x.done = true
  respected := upon (askedByUpper establishmentAbort) (stops t300) [timerRuns t300]
  broken := upon (askedByUpper establishmentAbort) pc5Release [remoteUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentAbortSteps.watch : Watch establishmentAbortSteps where read := rrcDeeds [stops t300, pc5Release]

end FiveG.NrRrc
