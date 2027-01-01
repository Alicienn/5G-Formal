import FiveG.NrRrc.ResumeRequest
import FiveG.NrRrc.EstablishmentSetup
import FiveG.NrRrc.ReestSelection
import FiveG.NrRrc.ReleaseSuspend

/-! What the UE does when the network answers its request to resume, and when it changes cell before or needs an RNA update (38.331 5.3.13.4, 5.3.13.6 to 5.3.13.12). The content of RRCResumeComplete is in `ResumeComplete.lean`.

The fields of RRCResume are written with the names of the text; `mrdc-SecondaryCellGroup` has as value the kind of group it is set to, and a field that is set to setup or release has that value. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc inSib1)

/-! ## 5.3.13.4: the steps on RRCResume -/

def resumeUnable := fact "unable to comply with the configuration of RRCResume, or with a part of it"
/-- The case that the text sets apart: what the UE cannot apply comes from its temporary MUSIM restriction, which SIB1 lets it indicate. -/
def resumeMusimUnable := fact "unable to apply a part of RRCResume only because of its temporary capability restriction for MUSIM"
/-- The UE received RRCResume and carries out its steps. -/
def resumeHeeds {l : List Act} (x : RrcDeed l) : Bool := x.got rrcResume && x.isNot resumeUnable
def resumeSetTo (f v : String) : SiCase := fun x => x.message.says f v
def resumeSetOtherwise (f v : String) : SiCase := fun x => x.message.has f && !x.message.says f v
def resumeDelta : SiCase := fun x => !x.message.has "fullConfig"

def resumePreAreaCell := fact "in a cell listed in srs-PosConfigValidityArea"
def resumeStartsPtagTat := tellsMac "start the timeAlignmentTimer of the PTAG of tag-Id if it does not run"
def resumeStopsSrsTat := tellsMac "stop inactivePosSRS-TimeAlignmentTimer if it runs"
def resumeStopsAreaTat := tellsMac "stop inactivePosSRS-ValidityAreaTAT if it runs"
def resumeDropsContext := discarding "UE Inactive AS context"
def resumeKeepsUsedNcc := storing "the nextHopChainingCount used, associated with the current KgNB"
def resumeDeactivatesSCells := asksLower "consider the restored SCells of the MCG and the SCG deactivated"
/-- First the timers, the stored context and what belonged to RRC_INACTIVE. -/
def resumeContextCases : List (Act × SiCase) :=
  [(stops t319, fun x => x.runs t319), (stops t319a, fun x => x.runs t319a), (sdtOver, fun x => x.runs t319a), (stops t380, fun x => x.runs t380), (stops t331, fun x => x.runs t331), (actsAs "5.7.8.3", fun x => x.runs t331),
   (actsAs "5.3.5.11", siField "fullConfig"), (resumeDrops resumeMcgSCells, fun x => resumeDelta x && !x.message.has "restoreMCG-SCells" && x.is (configuredWith resumeMcgSCells)),
   (resumeDrops resumeMrDc, fun x => resumeDelta x && !x.message.has "restoreSCG" && x.is (configuredWith resumeMrDc)), (resumeRestores "masterCellGroup, mrdc-SecondaryCellGroup if stored, and pdcp-Config", resumeDelta), (resumeDeactivatesSCells, resumeDelta),
   (resumeDropsContext, siAlways), (resumeKeepsUsedNcc, siAlways), (macReset, siAll [siMulticastInactive]), (resumeStopsCgTimer, siAll [resumeCgConfig]), (resumeStartsPtagTat, siAll [resumeCgConfig]),
   (resumeStopsSrsTat, siAny [configuredWith "srs-PosRRC-Inactive", configuredWith "srs-PosTx-Hopping"]), (resumeStopsAreaTat, fun x => x.is resumeNonPre || (x.is resumePreList && x.isNot resumePreAreaCell)),
   (releasing "suspendConfig but ran-NotificationAreaInfo", siAlways), (releasing "ran-NotificationAreaInfo", fun _ => false)]

/-- On RRCResume the UE stops T319, T380 and T319a if they run, in the last case taking SDT as not ongoing, and T331 with the actions of 5.7.8.3. With fullConfig it performs the full configuration. Without it, it releases from the stored context the MCG SCells if restoreMCG-SCells is absent and the MR-DC configurations if restoreSCG is absent, then restores masterCellGroup, mrdc-SecondaryCellGroup and pdcp-Config, with the restored SCells deactivated. It discards the UE Inactive AS context and stores the nextHopChainingCount it used. It resets MAC if configured for multicast in RRC_INACTIVE.
    With sdt-MAC-PHY-CG-Config, MAC stops cg-SDT-TimeAlignmentTimer and starts timeAlignmentTimer of the PTAG; with srs-PosRRC-Inactive or srs-PosTx-Hopping it stops inactivePosSRS-TimeAlignmentTimer; with srs-PosRRC-InactiveValidityAreaNonPreConfig, or with srs-PosRRC-InactiveValidityAreaPreConfigList in a cell outside its validity areas, inactivePosSRS-ValidityAreaTAT. The UE releases suspendConfig, but keeps ran-NotificationAreaInfo. Each step is left out where its condition fails. -/
abbrev resumeLeavesInactive : Rule (RrcDeed (resumeContextCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeHeeds x ∧ siInCases x resumeContextCases
  demands x := x.done = siDue x resumeContextCases
  respected := gets { name := rrcResume } (stops t319) [timerRuns t319]
  broken := gets { name := rrcResume, fields := [("fullConfig", "true")] } resumeDeactivatesSCells
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeLeavesInactive.watch : Watch resumeLeavesInactive where read := rrcDeeds (resumeContextCases.map (·.1))

def resumeGapsNr := "measurement gap requirement information of NR target bands, to provide"
def resumeNcsgNr := "measurement gap and NCSG requirement information of NR target bands, to provide"
def resumeNcsgEutra := "measurement gap and NCSG requirement information of E-UTRA target bands, to provide"
def resumeLocations := "closest reference location information for assisted SMTC and measurement gap configuration, to provide"
/-- The four fields that make the UE provide something, each with what it then considers itself configured with. -/
def resumeProvisions : List (String × String) := [("needForGapsConfigNR", resumeGapsNr), ("needForGapNCSG-ConfigNR", resumeNcsgNr), ("needForGapNCSG-ConfigEUTRA", resumeNcsgEutra), ("assisted-SSB-MTC-MG-Config", resumeLocations)]
def resumeToProvide (what : String) : Act := considering ("itself configured with the " ++ what) "yes"
def resumeNotToProvide (what : String) : Act := considering ("itself configured with the " ++ what) "no"
def resumeAppIdleAllowed : SiCase := fun x => x.message.has "appLayerMeasConfig" && x.message.has "idleInactiveReportAllowed"
def resumeAppLayerEnds : SiCase := fun x => x.is appLayerWithIdle && (x.is setupRplmnOutOfAppList || (x.message.has "appLayerMeasConfig" && !x.message.has "idleInactiveReportAllowed"))
/-- Then the fields of the message, each with the clause that applies it. -/
def resumeFieldCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.5" "masterCellGroup", siField "masterCellGroup"), (actsAs "5.3.5.3" "nr-SCG", resumeSetTo "mrdc-SecondaryCellGroup" "nr-SCG"), (actsAs "36.331 5.3.5.3" "eutra-SCG", resumeSetTo "mrdc-SecondaryCellGroup" "eutra-SCG"),
   (actsAs "5.3.5.6" "radioBearerConfig", siField "radioBearerConfig"), (actsAs "5.3.5.7", siField "sk-Counter"), (actsAs "5.3.5.6" "radioBearerConfig2", siField "radioBearerConfig2")] ++
  resumeProvisions.map (fun (f, w) => (resumeToProvide w, resumeSetTo f setupValue)) ++ resumeProvisions.map (fun (f, w) => (resumeNotToProvide w, resumeSetOtherwise f setupValue)) ++
  setupAppLayerSteps.map (fun d => (d, resumeAppLayerEnds)) ++
  [(actsAs "5.3.5.13d", siField "appLayerMeasConfig"), (actsAs "5.3.5.16" "sl-L2RemoteUE-Config", siField "sl-L2RemoteUE-Config"), (actsAs "5.3.5.14" "sl-ConfigDedicatedNR", siField "sl-ConfigDedicatedNR"), (actsAs "5.5.2" "measConfig", siField "measConfig")]

/-- For each of these fields that RRCResume has, and only then, the UE acts as the clause of the field says: masterCellGroup, mrdc-SecondaryCellGroup by its kind, both radio bearer configurations, sk-Counter, appLayerMeasConfig, the two sidelink configurations and measConfig. By the fields on gaps, on gaps and NCSG for NR or for E-UTRA, and on assisted SMTC, it takes itself as configured to provide that information when the field is set to setup, as not configured when it is set otherwise, and changes nothing without the field.
    For its application layer measurement configurations with appLayerIdleInactiveConfig, it tells upper layers of their release, releases them with their fields in the variables, discards their reports not fully submitted and takes itself as not configured to report them, when the RPLMN is outside plmn-IdentityList of VarAppLayerPLMN-ListConfig, or when the message has appLayerMeasConfig without idleInactiveReportAllowed; not otherwise. -/
abbrev resumeAppliesFields : Rule (RrcDeed (resumeFieldCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeHeeds x ∧ siInCases x resumeFieldCases
  demands x := x.done = siDue x resumeFieldCases
  respected := gets { name := rrcResume, fields := [("sk-Counter", "1")] } (actsAs "5.3.5.7")
  broken := gets { name := rrcResume, fields := [("needForGapsConfigNR", releaseValue)] } (resumeToProvide resumeGapsNr)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeAppliesFields.watch : Watch resumeAppliesFields where read := rrcDeeds (resumeFieldCases.map (·.1))

def resumeSuspended (what : String) : Act := fact ("with suspended " ++ what)
def resumePriorities := fact "storing cell reselection priority information from cellReselectionPriorities or inherited from another RAT"
def resumeTellsResumed := informsUpper "resumption of the suspended RRC connection"
/-- Last the bearers, the measurements, the barring and the state. -/
def resumeConnectCases : List (Act × SiCase) :=
  ["SRB2", "all suspended DRBs", "all suspended multicast MRBs", "measurements"].map (fun b => (resuming b, siAll [resumeSuspended b])) ++ ["SRB3", "SRB4", "SRB5", "SRB6"].map (fun b => (resuming b, siAll [configuredWith b])) ++
  [(setupDiscardsPriorities, siAll [resumePriorities]), (stops t320, fun x => x.runs t320), (stops t390, fun x => x.runs t390), (stops t302, fun x => x.runs t302), (alleviationActions, fun x => x.runs t390 || x.runs t302),
   (entersRrc connectedState, siAlways), (resumeTellsResumed, siAlways), (setupStopsCellReselection, siAlways), (setupStopsRelayReselection, siAll [remoteUe, reestRelaySelecting]), (currentCellIsPCell, siAlways), (submission rrcResumeComplete, siAlways)]

/-- On RRCResume the UE resumes SRB2, the DRBs, the multicast MRBs and the measurements that are suspended, and SRB3 to SRB6 where they are configured. It discards stored re-selection priorities, and stops T320, T390 for all access categories and T302 if they run, with the alleviation of 5.3.14.4 for the last two. It enters RRC_CONNECTED, tells upper layers that the connection is resumed, stops the cell re-selection, and as L2 U2N Remote UE a relay re-selection under way, takes the current cell as its PCell and submits RRCResumeComplete. -/
abbrev resumeEntersConnected : Rule (RrcDeed (resumeConnectCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeHeeds x ∧ siInCases x resumeConnectCases
  demands x := x.done = siDue x resumeConnectCases
  respected := gets { name := rrcResume } (entersRrc connectedState)
  broken := gets { name := rrcResume } (submitsNamed rrcResumeComplete) [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeEntersConnected.watch : Watch resumeEntersConnected where read := rrcDeeds (resumeConnectCases.map (·.1))

def resumeReportsIdleLogs := initiates "5.7.16.2"
/-- When RRCResume has appLayerMeasConfig and idleInactiveReportAllowed and the UE has an application layer measurement configuration with appLayerIdleInactiveConfig, which the RPLMN has not made it release, it initiates the procedure of 5.7.16.2, and only once RRCResumeComplete is transmitted. Without these conditions RRCResume makes it initiate no such procedure. -/
abbrev resumeReportsAppLayer : Rule (RrcDeed [resumeReportsIdleLogs]) where
  sources := [⟨"38.331", "5.3.13.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeHeeds x
  demands x := if x.is appLayerWithIdle && x.isNot setupRplmnOutOfAppList && resumeAppIdleAllowed (x.retag []) then x.done = true ∧ (x.earlier.any fun a => FiveG.NrIdle.kind a == submission rrcResumeComplete) = true else x.done = false
  respected := siAfterDeeds (gets { name := rrcResume, fields := [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] } resumeReportsIdleLogs [appLayerWithIdle]) [submitsNamed rrcResumeComplete]
  broken := gets { name := rrcResume, fields := [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] } resumeReportsIdleLogs [appLayerWithIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeReportsAppLayer.watch : Watch resumeReportsAppLayer where read := rrcDeeds [resumeReportsIdleLogs]

/-! ## 5.3.13.6: a new cell or relay in RRC_INACTIVE -/

/-- The cases that end the resumption, as those of 5.3.3.6 with T319 or SDT: a cell re-selection while T319 or T302 runs or during SDT; through a relay, a relay (re)selection or cell selection while T319 runs, or one that changes the cell while T302 runs. -/
def resumeLosesCell : SiCase := fun x =>
  (x.after establishmentReselection && (x.runs t319 || x.runs t302 || x.is sdtOngoing)) || (resumeThroughRelay x && (x.after establishmentRelayChoice || x.after establishmentSelection) && (x.runs t319 || (x.runs t302 && x.is establishmentCellChanged)))
def resumeEndsBarring : SiCase := fun x =>
  !resumeLosesCell x && x.runs t390 && (x.after establishmentSelection || x.after establishmentReselection || (x.after establishmentRelayChoice && x.is establishmentCellChanged))
def resumeSrsCell : SiCase := fun x => x.after establishmentReselection && !resumeLosesCell x && !resumeEndsBarring x
def resumeSrsInactive := configuredWith "srs-PosRRC-Inactive"
def resumeSrsGoing := fact "transmitting SRS for positioning in RRC_INACTIVE"
/-- The next branch: a validity area is configured, srs-PosRRC-Inactive is not, and SRS is being transmitted. -/
def resumeAreaCase : SiCase := fun x => resumeSrsCell x && x.isNot resumeSrsInactive && (x.is resumePreList || x.is resumeNonPre) && x.is resumeSrsGoing
def resumeSameArea := fact "in a cell of the same srs-PosConfigValidityArea as the previously camped cell"
def resumeAutoTa := configuredWith "autonomousTA-AdjustmentEnabled"
def resumeTaValid133 := fact "meeting the Timing Advance validation requirements of 38.133 5.6.6.3"
def resumeTaValid321 := fact "meeting the Timing Advance validation condition of 38.321"
def resumeStaysInArea : SiCase := fun x => resumeAreaCase x && x.is resumePreAreaCell && x.is resumeSameArea
def resumeLeavesArea : SiCase := fun x => resumeAreaCase x && !(x.is resumePreAreaCell && x.is resumeSameArea)
def resumeEnhanced : List String := ["srs-PosTx-Hopping", "srs-PosRRC-InactiveAggBW-ConfigList", "srs-PosRRC-InactiveAggBW-AdditionalCarriers"]
def resumeEnhancedCase : SiCase := fun x => x.after establishmentReselection && x.is (configuredWith "srs-PosRRC-InactiveEnhanced") && resumeEnhanced.any fun c => x.is (configuredWith c)
def resumeNewCellCases : List (Act × SiCase) :=
  [(resumeToIdle, resumeLosesCell), (stops t390, resumeEndsBarring), (alleviationActions, resumeEndsBarring),
   (resumeStopsSrsTat, fun x => (resumeSrsCell x && x.is resumeSrsInactive) || resumeEnhancedCase x), (releasing "srs-PosRRC-Inactive", fun x => resumeSrsCell x && x.is resumeSrsInactive),
   (resumeStopsAreaTat, resumeLeavesArea), (resumeStart, resumeLeavesArea), (tellsLower "update of Timing Advance and of the stored RSRP", fun x => resumeStaysInArea x && x.is resumeAutoTa && x.is resumeTaValid133),
   (asksLower "continue transmitting SRS for positioning", fun x => resumeStaysInArea x && x.is resumeTaValid321)] ++
  resumeEnhanced.map fun c => (releasing c, fun x => resumeEnhancedCase x && x.is (configuredWith c))

/-- In RRC_INACTIVE, the first case that fits applies. The UE goes to RRC_IDLE with the release cause RRC Resume failure on a cell re-selection while T319 or T302 runs or during SDT, and, as L2 U2N Remote UE or L2 Intermediate U2N Relay UE, on a relay (re)selection or cell selection while T319 runs, or that changes the cell while T302 runs. It stops T390 and performs the alleviation of 5.3.14.4 on a cell selection or re-selection, or a change of cell by relay, while T390 runs. On a re-selection with srs-PosRRC-Inactive it has inactivePosSRS-TimeAlignmentTimer stopped and releases that configuration.
    On a re-selection with a validity area configured while SRS is transmitted: in a cell of the same area as before, lower layers update the Timing Advance and the stored RSRP if autonomousTA-AdjustmentEnabled is configured and the requirements of 38.133 are met, and go on transmitting if the condition of 38.321 is; in another area, or in none, the UE has inactivePosSRS-ValidityAreaTAT stopped and initiates a resumption, once it has valid essential system information.
    Besides, on a re-selection with srs-PosRRC-InactiveEnhanced and hopping or aggregated bandwidth configured, it has inactivePosSRS-TimeAlignmentTimer stopped and releases these configurations. A step of a case that does not fit is not done. -/
abbrev resumeOnNewCell : Rule (RrcDeed (resumeNewCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ (x.deed ≠ resumeStart ∨ x.is setupEssentialSi) ∧ (x.after establishmentReselection ∨ x.after establishmentSelection ∨ x.after establishmentRelayChoice) ∧ siInCases x resumeNewCellCases
  demands x := x.done = siDue x resumeNewCellCases
  respected := upon establishmentReselection resumeToIdle [inRrc inactiveState, timerRuns t319]
  broken := upon establishmentReselection resumeStart [inRrc inactiveState, setupEssentialSi, resumePreList, resumeSrsGoing, resumePreAreaCell, resumeSameArea]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeOnNewCell.watch : Watch resumeOnNewCell where read := rrcDeeds (resumeNewCellCases.map (·.1))

/-! ## 5.3.13.7 to 5.3.13.12 -/

/-- The other answers of the network, each with the clause that the UE follows. -/
def resumeAnswerCases : List (Act × SiCase) := [(actsAs "5.3.3.4", fun x => x.got rrcSetup), (actsAs "5.3.8", fun x => x.got rrcRelease), (actsAs "5.3.15", fun x => x.got rrcReject)]
/-- When its request to resume is answered by RRCSetup the UE performs the connection setup of 5.3.3.4, by RRCRelease the actions of 5.3.8, by RRCReject those of 5.3.15, and not those of another answer. -/
abbrev resumeOtherAnswers : Rule (RrcDeed (resumeAnswerCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.7"⟩, ⟨"38.331", "5.3.13.9"⟩, ⟨"38.331", "5.3.13.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.gotOne [rrcSetup, rrcRelease, rrcReject] ∧ x.answers [rrcResumeRequest, rrcResumeRequest1] ∧ siInCases x resumeAnswerCases
  demands x := x.done = siDue x resumeAnswerCases
  respected := setupAnswering (gets { name := rrcSetup } (actsAs "5.3.3.4")) rrcResumeRequest
  broken := setupAnswering (gets { name := rrcReject } (actsAs "5.3.15") [] (done := false)) rrcResumeRequest1
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeOtherAnswers.watch : Watch resumeOtherAnswers where read := rrcDeeds (resumeAnswerCases.map (·.1))

def resumeRnaStart := initiates resumeProcedure resumeRnaCause
/-- Barring is alleviated for Access Category 8 or 2, which 5.3.14.4 follows with the actions of 5.3.13.8, whatever ended the barring: the expiry of a timer or a new cell. -/
def resumeRnaAfterBarring : SiCase := fun x => !x.got inSib1 && !x.after (expires t380) && x.didEarlier (actsAs "5.3.13.8")
def resumeUpperAsk := fact "with upper layers requesting the resumption of an RRC connection"
/-- In RRC_INACTIVE, with valid essential system information, the UE initiates a resumption with the cause rna-Update when T380 expires, or SIB1 triggers an RNA update as 5.2.2.4.2 says, if T319 does not run and SDT is not ongoing; and when barring is alleviated for Access Category 8 or 2, if upper layers do not ask for the resumption and pendingRNA-Update is true. On these occasions, without these conditions, it does not. -/
abbrev resumeForRna : Rule (RrcDeed [resumeRnaStart]) where
  sources := [⟨"38.331", "5.3.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is setupEssentialSi ∧ (x.after (expires t380) ∨ (x.got inSib1 ∧ x.didEarlier (actsAs "5.3.13.8")) ∨ resumeRnaAfterBarring (x.retag [])) ∧ x.deed = resumeRnaStart
  demands x := x.done = if resumeRnaAfterBarring (x.retag []) then x.isNot resumeUpperAsk && x.value "pendingRNA-Update" == some "true" else !x.runs t319 && x.isNot sdtOngoing
  respected := upon (expires t380) resumeRnaStart [inRrc inactiveState, setupEssentialSi]
  broken := upon (expires t380) resumeRnaStart [inRrc inactiveState, setupEssentialSi, sdtOngoing]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeForRna.watch : Watch resumeForRna where read := rrcDeeds [resumeRnaStart]

def resumeCampsLimited := meetsInRrc "camping on an acceptable cell for limited service, no suitable cell being found"
def resumeInterRat := meetsInRrc "re-selection of an inter-RAT cell"
/-- In RRC_INACTIVE the UE goes to RRC_IDLE with the release cause other when it finds no suitable cell and camps on an acceptable one for limited service, and when it re-selects an inter-RAT cell. -/
abbrev resumeLeavesForOther : Rule (RrcDeed [goesToIdle causeOther]) where
  sources := [⟨"38.331", "5.3.13.8"⟩, ⟨"38.331", "5.3.13.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ (x.after resumeCampsLimited ∨ x.after resumeInterRat) ∧ x.deed = goesToIdle causeOther
  demands x := x.done = true
  respected := upon resumeInterRat (goesToIdle causeOther) [inRrc inactiveState]
  broken := upon resumeInterRat (goesToIdle causeOther) [inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeLeavesForOther.watch : Watch resumeLeavesForOther where read := rrcDeeds [goesToIdle causeOther]

/-- A UE that cannot comply with the configuration of RRCResume, or with a part of it, goes to RRC_IDLE with the release cause RRC Resume failure. The case of a temporary MUSIM restriction, which a note sets apart, is left open here. -/
abbrev resumeCannotComply : Rule (RrcDeed [resumeToIdle]) where
  sources := [⟨"38.331", "5.3.13.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcResume ∧ x.is resumeUnable ∧ x.isNot resumeMusimUnable ∧ x.deed = resumeToIdle
  demands x := x.done = true
  respected := gets { name := rrcResume } resumeToIdle [resumeUnable]
  broken := gets { name := rrcResume } resumeToIdle [resumeUnable] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCannotComply.watch : Watch resumeCannotComply where read := rrcDeeds [resumeToIdle]

end FiveG.NrRrc
