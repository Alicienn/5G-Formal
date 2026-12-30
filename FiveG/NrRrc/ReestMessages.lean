import FiveG.NrRrc.ReestSelection
import FiveG.NrRrc.EstablishmentFailure

/-! The messages of the re-establishment (38.331 5.3.7.4 to 5.3.7.8): RRCReestablishmentRequest, the reception of RRCReestablishment and RRCReestablishmentComplete, the reception of RRCSetup instead, and the ways the procedure ends in RRC_IDLE.

How to write it: the request is submitted in the turn where the UE did `actsAs "5.3.7.4"`. Whether the integrity check of RRCReestablishment passes is the fact `checkPasses`, said before the message arrives. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact expires starts stops)
open FiveG.NrIdle (inRrc)

/-! ## RRCReestablishmentRequest -/

/-- The request is being prepared in this turn. -/
def reestRequesting {l : List Act} (x : RrcDeed l) : Bool := x.didEarlier (actsAs "5.3.7.4")
/-- The procedure follows a failure of reconfiguration with sync, of the MCG, for an LTM cell switch or not. -/
def reestAfterSync {l : List Act} (x : RrcDeed l) : Bool := reestDue x reestSync || reestDue x reestLtmSync

def reestCellIdInReport := setsValue "reestablishmentCellId of VarRLF-Report" "global cell identity of the selected cell"
def reestVoiceFallback := fact "having received voiceFallbackIndication in MobilityFromNRCommand"

/-- When the procedure follows a radio link failure or a reconfiguration with sync failure, or a mobility from NR failure whose MobilityFromNRCommand had voiceFallbackIndication, the UE sets reestablishmentCellId in VarRLF-Report to the global cell identity of the selected cell. -/
abbrev reestRequestCellId : Rule (RrcDeed [reestCellIdInReport]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestRequesting x = true ∧ (reestDue x reestRlf || reestAfterSync x || (reestDue x reestMobilityFailure && x.is reestVoiceFallback)) = true ∧ x.deed = reestCellIdInReport
  demands x := x.done = true
  respected := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) reestCellIdInReport [reestDueTo reestRlf])
  broken := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) reestCellIdInReport [reestDueTo reestMobilityFailure, reestVoiceFallback] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRequestCellId.watch : Watch reestRequestCellId where read := rrcDeeds [reestCellIdInReport]

/-- What the UE does for the request, with when it is due: the re-establishment of PDCP for SRB1; for a Remote UE, the establishment or re-establishment of the SL RLC entity for SRB1 and the default configurations of SL-RLC1 (9.2.4), PDCP (9.2.1) and SRAP (9.2.5) for SRB1;
for another UE, the re-establishment of RLC for SRB1 and the default configuration of 9.2.1 for it; the suspension of integrity protection and ciphering for SRB1 in lower layers; the resumption of SRB1; the indication of TA report initiation to lower layers, when ta-Report or ta-ReportATG is enabled and the UE supports TA reporting. -/
def reestRequestTable : List (Act × Option Bool × Bool) :=
  [(reestablishing "PDCP for SRB1", none, false), (carriesOut "establishment or re-establishment of the SL RLC entity for SRB1", some true, false),
   (applying "default configuration of SL-RLC1 of 9.2.4 for SRB1", some true, false), (applying "default configuration of PDCP of 9.2.1 for SRB1", some true, false),
   (applying "default configuration of SRAP of 9.2.5 for SRB1", some true, false), (reestablishing "RLC for SRB1", some false, false),
   (applying "default configuration of 9.2.1 for SRB1", some false, false), (tellsLower "suspend integrity protection and ciphering for SRB1", none, false),
   (resuming "SRB1", none, false), (tellsLower "TA report initiation", none, true)]
def reestRequestDeeds : List Act := reestRequestTable.map (·.1)

def reestTaReport {l : List Act} (x : RrcDeed l) : Bool :=
  (x.is (configuredWith "ta-Report" "enabled") || x.is (configuredWith "ta-ReportATG" "enabled")) && x.is (supporting "TA reporting")

/-- While preparing the request, the UE does each deed of `reestRequestTable` that is due: some only as Remote UE, some only otherwise. -/
abbrev reestRequestSteps : Rule (RrcDeed reestRequestDeeds) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestRequesting x = true ∧ (reestRequestTable.any fun (d, remote, ta) => x.deed == d && remote.all (· == x.is remoteUe) && (!ta || reestTaReport x)) = true
  demands x := x.done = true
  respected := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) (reestablishing "RLC for SRB1"))
  broken := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableRelay) (applying "default configuration of SRAP of 9.2.5 for SRB1") [remoteUe] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRequestSteps.watch : Watch reestRequestSteps where read := rrcDeeds reestRequestDeeds

/-- Having prepared it, the UE submits RRCReestablishmentRequest to lower layers. -/
abbrev reestSubmitsRequest : Rule (RrcDeed [submission rrcReestablishmentRequest]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestRequesting x = true ∧ x.submits rrcReestablishmentRequest = true
  demands x := x.done = true
  respected := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", present), ("physCellId", present), ("shortMAC-I", present), (reestablishmentCause, "otherFailure")] }))
  broken := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) (submitsNamed rrcReestablishmentRequest) (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestSubmitsRequest.watch : Watch reestSubmitsRequest where read := rrcDeeds [submission rrcReestablishmentRequest]

/-- The value of reestablishmentCause: reconfigurationFailure after a reconfiguration failure, handoverFailure after a reconfiguration with sync failure or a mobility from NR failure, otherFailure else. -/
def reestCauseValue {l : List Act} (x : RrcDeed l) : String :=
  if reestDue x reestReconfig then "reconfigurationFailure" else if reestAfterSync x || reestDue x reestMobilityFailure then "handoverFailure" else "otherFailure"

/-- The RRCReestablishmentRequest that the UE submits has the three parts of ue-Identity, c-RNTI, physCellId and shortMAC-I, and the reestablishmentCause that the trigger gives (`reestCauseValue`). -/
abbrev reestRequestContent : Rule (RrcDeed [submission rrcReestablishmentRequest]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits rrcReestablishmentRequest = true ∧ x.done = true
  demands x := x.sent.has "c-RNTI" = true ∧ x.sent.has "physCellId" = true ∧ x.sent.has "shortMAC-I" = true ∧ x.sent.get reestablishmentCause = some (reestCauseValue x)
  respected := upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", present), ("physCellId", present), ("shortMAC-I", present), (reestablishmentCause, "handoverFailure")] }) [reestDueTo reestMobilityFailure]
  broken := upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", present), ("physCellId", present), ("shortMAC-I", present), (reestablishmentCause, "otherFailure")] }) [reestDueTo reestReconfig]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRequestContent.watch : Watch reestRequestContent where read := rrcDeeds [submission rrcReestablishmentRequest]

/-! ## RRCReestablishment -/

/-- To write a situation shortly: the same, after the UE submitted RRCReestablishmentRequest. -/
def reestToRequest {l : List Act} (x : RrcDeed l) : RrcDeed l := { x with answered := { name := rrcReestablishmentRequest } }
/-- The UE has received RRCReestablishment in answer to its request. -/
def reestAnswered {l : List Act} (x : RrcDeed l) : Bool := x.got rrcReestablishment && x.answers [rrcReestablishmentRequest]

/-- What the UE does first on RRCReestablishment: the stop of T301; the current cell taken as the PCell; KgNB updated from the current KgNB or the NH with the nextHopChainingCount received; that value stored; KRRCenc, KUPenc, KRRCint and KUPint derived for the algorithms configured before; the request to lower layers to verify the integrity of the message. -/
def reestFirstOnMessage : List Act :=
  [stops t301, currentCellIsPCell, derives kgnb, storing nextHopChainingCount, derives kRrcEnc, derives kUpEnc, derives kRrcInt, derives kUpInt,
   asksLower "verify the integrity protection of RRCReestablishment with the algorithm configured before and KRRCint"]

/-- On RRCReestablishment, the UE does each deed of `reestFirstOnMessage`. -/
abbrev reestMessageFirstSteps : Rule (RrcDeed reestFirstOnMessage) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestAnswered x = true ∧ x.deed ∈ reestFirstOnMessage
  demands x := x.done = true
  respected := reestToRequest (gets { name := rrcReestablishment } (derives kgnb))
  broken := reestToRequest (gets { name := rrcReestablishment } (stops t301) (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestMessageFirstSteps.watch : Watch reestMessageFirstSteps where read := rrcDeeds reestFirstOnMessage

/-- What the UE does when the check passes, with the fact or field that each needs: integrity protection and ciphering for SRB1 resumed in lower layers at once, with the algorithms configured before, KRRCint and KRRCenc, so that they apply to every later message, the completion included;
the release of measGapConfig, musim-GapConfig and ul-GapFR2-Config; the configuration of the Remote UE of 5.3.5.16 with the sl-L2RemoteUE-Config received. -/
def reestPassedTable : List (Act × Option Act × Bool) :=
  [(tellsLower "resume integrity protection for SRB1 at once", none, false), (tellsLower "resume ciphering for SRB1 at once", none, false),
   (releasing "measGapConfig", some (configuredWith "measGapConfig"), false), (releasing "musim-GapConfig", some (configuredWith "musim-GapConfig"), false),
   (releasing "ul-GapFR2-Config", some (configuredWith "ul-GapFR2-Config"), false), (actsAs "5.3.5.16", none, true)]
def reestPassedDeeds : List Act := reestPassedTable.map (·.1)

/-- When the check of RRCReestablishment passes, the UE does each deed of `reestPassedTable` whose fact holds, the actions of 5.3.5.16 when the message has sl-L2RemoteUE-Config. -/
abbrev reestCheckPassedSteps : Rule (RrcDeed reestPassedDeeds) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestAnswered x = true ∧ x.is checkPasses = true ∧ (reestPassedTable.any fun (d, f, m) => x.deed == d && f.all x.is && (!m || x.message.has "sl-L2RemoteUE-Config")) = true
  demands x := x.done = true
  respected := reestToRequest (gets { name := rrcReestablishment } (releasing "measGapConfig") [checkPasses, configuredWith "measGapConfig"])
  broken := reestToRequest (gets { name := rrcReestablishment } (tellsLower "resume ciphering for SRB1 at once") [checkPasses] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestCheckPassedSteps.watch : Watch reestCheckPassedSteps where read := rrcDeeds reestPassedDeeds

/-- When the check passes, the UE submits RRCReestablishmentComplete to lower layers. -/
abbrev reestSubmitsComplete : Rule (RrcDeed [submission rrcReestablishmentComplete]) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestAnswered x = true ∧ x.is checkPasses = true ∧ x.submits rrcReestablishmentComplete = true
  demands x := x.done = true
  respected := reestToRequest (gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete }) [checkPasses])
  broken := reestToRequest (gets { name := rrcReestablishment } (submitsNamed rrcReestablishmentComplete) [checkPasses] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestSubmitsComplete.watch : Watch reestSubmitsComplete where read := rrcDeeds [submission rrcReestablishmentComplete]

/-- When the check fails, the procedure ends: the UE does not submit RRCReestablishmentComplete. -/
abbrev reestNoCompleteOnFailedCheck : Rule (RrcDeed [submission rrcReestablishmentComplete]) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReestablishment = true ∧ x.isNot checkPasses = true ∧ x.submits rrcReestablishmentComplete = true
  demands x := x.done = false
  respected := gets { name := rrcReestablishment } (submitsNamed rrcReestablishmentComplete) (done := false)
  broken := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestNoCompleteOnFailedCheck.watch : Watch reestNoCompleteOnFailedCheck where read := rrcDeeds [submission rrcReestablishmentComplete]

/-- Facts for the two fields of RRCReestablishmentComplete that differ from those of RRCSetupComplete. -/
def reestAppLayerUnsent := fact "storing an application layer measurement configuration with appLayerIdleInactiveConfig not successfully transmitted since entering RRC_CONNECTED"

/-- The RRCReestablishmentComplete that the UE submits has connEstFailInfoAvailable when the UE has failure information of establishment or resume for the RPLMN, or supports multiple CEF report and has it for the registered SNPN;
and measConfigReportAppLayerAvailable when it stores an application layer measurement configuration with appLayerIdleInactiveConfig that it has not transmitted since entering RRC_CONNECTED. -/
abbrev reestCompleteFields : Rule (RrcDeed [submission rrcReestablishmentComplete]) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReestablishment = true ∧ x.is checkPasses = true ∧ x.submits rrcReestablishmentComplete = true ∧ x.done = true
  demands x := (!(x.is setupCefInfo && (x.is (fact "with the RPLMN equal to plmn-Identity of VarConnEstFailReport or of an entry of VarConnEstFailReportList") ||
      (x.is (supporting "multiple CEF report") && x.is (fact "with the registered SNPN equal to snpn-Identity of VarConnEstFailReport or of an entry of VarConnEstFailReportList"))))
      || x.sent.has "connEstFailInfoAvailable") = true ∧
    (x.isNot reestAppLayerUnsent || x.sent.has "measConfigReportAppLayerAvailable") = true
  respected := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete, fields := [("measConfigReportAppLayerAvailable", present)] }) [checkPasses, reestAppLayerUnsent]
  broken := gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete }) [checkPasses, setupCefInfo, supporting "multiple CEF report",
    fact "with the registered SNPN equal to snpn-Identity of VarConnEstFailReport or of an entry of VarConnEstFailReportList"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestCompleteFields.watch : Watch reestCompleteFields where read := rrcDeeds [submission rrcReestablishmentComplete]

def reestMbsLately := fact "having initiated an MBSInterestIndication in the last second before detecting the radio link failure"

/-- After the completion, when the PCell provides SIB21, or nonServingCellMII in SIB1, a UE that initiated an MBSInterestIndication in the second before it detected the radio link failure initiates one again as 5.9.4 says. -/
abbrev reestMbsInterestAgain : Rule (RrcDeed [actsAs "5.9.4"]) where
  sources := [⟨"38.331", "5.3.7.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestAnswered x = true ∧ x.is checkPasses = true ∧ (x.is (fact "with SIB21 provided by the PCell") || x.is (sibHas "SIB1" "nonServingCellMII")) = true ∧ x.is reestMbsLately = true ∧ x.deed = actsAs "5.9.4"
  demands x := x.done = true
  respected := reestToRequest (gets { name := rrcReestablishment } (actsAs "5.9.4") [checkPasses, sibHas "SIB1" "nonServingCellMII", reestMbsLately])
  broken := reestToRequest (gets { name := rrcReestablishment } (actsAs "5.9.4") [checkPasses, sibHas "SIB1" "nonServingCellMII", reestMbsLately] (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestMbsInterestAgain.watch : Watch reestMbsInterestAgain where read := rrcDeeds [actsAs "5.9.4"]

/-! ## The end in RRC_IDLE, the fallback to RRCSetup -/

/-- What makes the procedure end in RRC_IDLE with the release cause 'RRC connection failure': the selection of an inter-RAT cell while T311 runs; an RRCReestablishment whose check fails; the expiry of T311 or of T301; while T301 runs, the selected cell no longer suitable, the relay unsuitable, a NotificationMessageSidelink with relayUE-HO or relayUE-CellReselection, or, at a Remote UE, a PC5 unicast link release from upper layers. -/
def reestGivesUp {l : List Act} (x : RrcDeed l) : Bool :=
  (x.after (meetsInRrc reestInterRatCell) && x.runs t311) || (reestAnswered x && x.isNot checkPasses) || x.after (expires t311) || x.after (expires t301) ||
  (x.runs t301 && (x.after (meetsInRrc reestCellUnsuitable) || x.after (meetsInRrc reestRelayUnsuitable) ||
    (x.got notificationMessageSidelink && (x.message.says "indicationType" "relayUE-HO" || x.message.says "indicationType" "relayUE-CellReselection")) ||
    (x.after (meetsInRrc reestPc5Released) && x.is remoteUe)))

/-- On each of these, the UE, which is not in RRC_IDLE, performs the actions of 5.3.11 upon going to RRC_IDLE, with the release cause 'RRC connection failure'. -/
abbrev reestEndsInIdle : Rule (RrcDeed [goesToIdle causeFailure]) where
  sources := [⟨"38.331", "5.3.7.3"⟩, ⟨"38.331", "5.3.7.5"⟩, ⟨"38.331", "5.3.7.6"⟩, ⟨"38.331", "5.3.7.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (inRrc idleState) = true ∧ reestGivesUp x = true ∧ x.deed = goesToIdle causeFailure
  demands x := x.done = true
  respected := upon (expires t311) (goesToIdle causeFailure)
  broken := upon (meetsInRrc reestCellUnsuitable) (goesToIdle causeFailure) [timerRuns t301] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestEndsInIdle.watch : Watch reestEndsInIdle where read := rrcDeeds [goesToIdle causeFailure]

def reestNoSuitableCell := setsValue "noSuitableCellFound of VarRLF-Report" "true"

/-- When T311 expires in a procedure initiated by a radio link failure, a handover failure (reconfiguration with sync, or mobility from NR) or a failure of an MCG LTM cell switch, the UE first sets noSuitableCellFound in VarRLF-Report to true. -/
abbrev reestT311NoCell : Rule (RrcDeed [reestNoSuitableCell]) where
  sources := [⟨"38.331", "5.3.7.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t311) = true ∧ (reestDue x reestRlf || reestAfterSync x || reestDue x reestMobilityFailure) = true ∧ x.deed = reestNoSuitableCell
  demands x := x.done = true
  respected := upon (expires t311) reestNoSuitableCell [reestDueTo reestLtmSync]
  broken := upon (expires t311) reestNoSuitableCell [reestDueTo reestRlf] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestT311NoCell.watch : Watch reestT311NoCell where read := rrcDeeds [reestNoSuitableCell]

/-- On RRCSetup in answer to RRCReestablishmentRequest, the UE performs the RRC connection establishment as 5.3.3.4 says. -/
abbrev reestFallbackToSetup : Rule (RrcDeed [actsAs "5.3.3.4"]) where
  sources := [⟨"38.331", "5.3.7.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup = true ∧ x.answers [rrcReestablishmentRequest] = true ∧ x.deed = actsAs "5.3.3.4"
  demands x := x.done = true
  respected := reestToRequest (gets { name := rrcSetup } (actsAs "5.3.3.4"))
  broken := reestToRequest (gets { name := rrcSetup } (actsAs "5.3.3.4") (done := false))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestFallbackToSetup.watch : Watch reestFallbackToSetup where read := rrcDeeds [actsAs "5.3.3.4"]

/-! ## Pairs -/

/-- A request submitted with its fields after the steps of 5.3.7.4. -/
def reestSubmitsRequest_with_reestRequestContent : Agree reestSubmitsRequest reestRequestContent :=
  ⟨reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", present), ("physCellId", present), ("shortMAC-I", present), (reestablishmentCause, "otherFailure")] })),
   by decide +kernel⟩
theorem reestSubmitsComplete_apart_reestNoCompleteOnFailedCheck : Apart reestSubmitsComplete reestNoCompleteOnFailedCheck := ⟨fun x h k => x.notBoth checkPasses h.2.1 k.2.1⟩
/-- A completion submitted with no field due. -/
def reestSubmitsComplete_with_reestCompleteFields : Agree reestSubmitsComplete reestCompleteFields :=
  ⟨reestToRequest (gets { name := rrcReestablishment } (submitsRrc { name := rrcReestablishmentComplete }) [checkPasses]), by decide +kernel⟩
theorem reestNoCompleteOnFailedCheck_apart_reestCompleteFields : Apart reestNoCompleteOnFailedCheck reestCompleteFields := ⟨fun x h k => x.notBoth checkPasses k.2.1 h.2.1⟩

/-- The establishment gives up in RRC_IDLE, the re-establishment outside it. -/
theorem reestEndsInIdle_apart_establishmentDropsOnNewCell : Apart reestEndsInIdle establishmentDropsOnNewCell := ⟨fun x h k => x.notBoth (inRrc idleState) k.1 h.1⟩

end FiveG.NrRrc
