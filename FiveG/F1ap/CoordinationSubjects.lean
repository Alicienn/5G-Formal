import FiveG.F1ap.Coordination

/-! F1AP, coordination, status, removal and TA information: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- The request and its answers, one after the other. -/
def gnbDuResourceCoordinationRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "this is the EN-DC case" },
    knows 2 2 "gNB-CU1" 1 "GNB-DU RESOURCE COORDINATION REQUEST" { what := "this is an NG-RAN case" },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 gnbDuResourceCoordinationRequestExample.message,
    knows 4 4 "gNB-DU1" 1 "GNB-DU RESOURCE COORDINATION RESPONSE" { what := "this is the EN-DC case" },
    knows 5 5 "gNB-DU1" 1 "GNB-DU RESOURCE COORDINATION RESPONSE" { what := "this is an NG-RAN case" },
    sends 6 6 "gNB-DU1" "gNB-CU1" 1 gnbDuResourceCoordinationResponseExample.message]
def gnbDuResourceCoordinationRequestSubject : Subject where
  title := "F1AP: GNB-DU RESOURCE COORDINATION REQUEST, GNB-DU RESOURCE COORDINATION RESPONSE"
  members := [⟨gnbDuResourceCoordinationRequestPassage.watch⟩, ⟨gnbDuResourceCoordinationRequestComposition.watch⟩, ⟨gnbDuResourceCoordinationRequestContentAsSaid.watch⟩, ⟨gnbDuResourceCoordinationResponsePassage.watch⟩, ⟨gnbDuResourceCoordinationResponseComposition.watch⟩, ⟨gnbDuResourceCoordinationResponseContentAsSaid.watch⟩, ⟨gnbDuResourceCoordinationResponseAnswers.watch⟩]
  scenario := gnbDuResourceCoordinationRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def gnbDuStatusIndicationCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "GNB-DU STATUS INDICATION" { what := "this is the overload status of the gNB-DU" },
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 gnbDuStatusIndicationExample.message]
def gnbDuStatusIndicationSubject : Subject where
  title := "F1AP: GNB-DU STATUS INDICATION"
  members := [⟨gnbDuStatusIndicationPassage.watch⟩, ⟨gnbDuStatusIndicationComposition.watch⟩, ⟨gnbDuStatusIndicationSaysWhatIsSo.watch⟩]
  scenario := gnbDuStatusIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def f1RemovalRequestCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 f1RemovalRequestExample.message,
    knows 2 2 "gNB-CU1" 1 "F1 REMOVAL RESPONSE" { what := "the sender acknowledges that the removal of the interface instance begins" },
    sends 3 3 "gNB-CU1" "gNB-DU1" 1 f1RemovalResponseExample.message,
    sends 4 4 "gNB-DU1" "gNB-CU1" 1 f1RemovalRequestExample.message,
    knows 5 5 "gNB-CU1" 1 "F1 REMOVAL FAILURE" { what := "the sender cannot accept the removal of the interface instance" },
    sends 6 6 "gNB-CU1" "gNB-DU1" 1 f1RemovalFailureExample.message]
def f1RemovalRequestSubject : Subject where
  title := "F1AP: F1 REMOVAL REQUEST, F1 REMOVAL RESPONSE, F1 REMOVAL FAILURE"
  members := [⟨f1RemovalRequestPassage.watch⟩, ⟨f1RemovalRequestComposition.watch⟩, ⟨f1RemovalResponsePassage.watch⟩, ⟨f1RemovalResponseComposition.watch⟩, ⟨f1RemovalResponseSaysWhatIsSo.watch⟩, ⟨f1RemovalResponseAnswers.watch⟩, ⟨f1RemovalFailurePassage.watch⟩, ⟨f1RemovalFailureComposition.watch⟩, ⟨f1RemovalFailureSaysWhatIsSo.watch⟩, ⟨f1RemovalFailureAnswers.watch⟩]
  scenario := f1RemovalRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def networkAccessRateReductionCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "NETWORK ACCESS RATE REDUCTION" { what := "UEs have to access the network at a lower rate" },
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 networkAccessRateReductionExample.message]
def networkAccessRateReductionSubject : Subject where
  title := "F1AP: NETWORK ACCESS RATE REDUCTION"
  members := [⟨networkAccessRateReductionPassage.watch⟩, ⟨networkAccessRateReductionComposition.watch⟩, ⟨networkAccessRateReductionSaysWhatIsSo.watch⟩]
  scenario := networkAccessRateReductionCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def resourceStatusRequestCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "RESOURCE STATUS REQUEST" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    knows 2 2 "gNB-CU1" 1 "RESOURCE STATUS REQUEST" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    knows 3 3 "gNB-CU1" 1 "RESOURCE STATUS REQUEST" { what := "this is the kind of request for which the resource status is needed", ie := ["Registration Request"] },
    knows 4 4 "gNB-CU1" 1 "RESOURCE STATUS REQUEST" { what := "the request applies to these cells", ie := ["Cell To Report List"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 resourceStatusRequestExample.message,
    does 6 6 "gNB-DU1" 1 "RESOURCE STATUS REQUEST" { what := "takes account of a bit after the seventh one", yes := false, ie := ["Report Characteristics"] },
    does 7 7 "gNB-DU1" 1 "RESOURCE STATUS REQUEST" { what := "averages a measurement object, for which it supports this, over another length than this period", yes := false, ie := ["Reporting Periodicity"] },
    knows 8 8 "gNB-DU1" 1 "RESOURCE STATUS RESPONSE" { what := "the measurement asked for has begun successfully" },
    knows 9 9 "gNB-DU1" 1 "RESOURCE STATUS RESPONSE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    knows 10 10 "gNB-DU1" 1 "RESOURCE STATUS RESPONSE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    sends 11 11 "gNB-DU1" "gNB-CU1" 1 resourceStatusResponseExample.message,
    sends 12 12 "gNB-CU1" "gNB-DU1" 1 resourceStatusRequestExample.message,
    knows 13 13 "gNB-DU1" 1 "RESOURCE STATUS FAILURE" { what := "there is a measurement object asked for whose measurement cannot be started" },
    knows 14 14 "gNB-DU1" 1 "RESOURCE STATUS FAILURE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    knows 15 15 "gNB-DU1" 1 "RESOURCE STATUS FAILURE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    sends 16 16 "gNB-DU1" "gNB-CU1" 1 resourceStatusFailureExample.message]
def resourceStatusRequestSubject : Subject where
  title := "F1AP: RESOURCE STATUS REQUEST, RESOURCE STATUS RESPONSE, RESOURCE STATUS FAILURE"
  members := [⟨resourceStatusRequestPassage.watch⟩, ⟨resourceStatusRequestComposition.watch⟩, ⟨resourceStatusRequestIesInTheirCase.watch⟩, ⟨resourceStatusRequestSaysWhatIsSo.watch⟩, ⟨resourceStatusRequestUse.watch⟩, ⟨resourceStatusResponsePassage.watch⟩, ⟨resourceStatusResponseComposition.watch⟩, ⟨resourceStatusResponseSaysWhatIsSo.watch⟩, ⟨resourceStatusResponseAnswers.watch⟩, ⟨resourceStatusFailurePassage.watch⟩, ⟨resourceStatusFailureComposition.watch⟩, ⟨resourceStatusFailureSaysWhatIsSo.watch⟩, ⟨resourceStatusFailureAnswers.watch⟩]
  scenario := resourceStatusRequestCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def resourceStatusUpdateCourse : List Event := [
    knows 1 1 "gNB-DU1" 1 "RESOURCE STATUS UPDATE" { what := "these are results of the measurements asked for" },
    knows 2 2 "gNB-DU1" 1 "RESOURCE STATUS UPDATE" { what := "the gNB-CU allocated this ID", ie := ["gNB-CU Measurement ID"] },
    knows 3 3 "gNB-DU1" 1 "RESOURCE STATUS UPDATE" { what := "the gNB-DU allocated this ID", ie := ["gNB-DU Measurement ID"] },
    knows 4 4 "gNB-DU1" 1 "RESOURCE STATUS UPDATE" { what := "in this part of the NR-U Channel Bandwidth, the access procedure for shared spectrum was performed during the last reporting period", ie := ["Cell Measurement Result", "NR-U Channel List", "NR-U Channel ID"], place := [1, 1] },
    sends 5 5 "gNB-DU1" "gNB-CU1" 1 resourceStatusUpdateExample.message,
    knows 6 6 "gNB-DU1" 1 "DU-CU TA INFORMATION TRANSFER" { what := "this is the TA value that TS 38.213 defines", ie := ["DU to CU TA Information List", "TA Value"], place := [1] },
    knows 7 7 "gNB-DU1" 1 "DU-CU TA INFORMATION TRANSFER" { what := "this is the RA-RNTI of TS 38.321", ie := ["DU to CU TA Information List", "RA-RNTI"], place := [1] },
    sends 8 8 "gNB-DU1" "gNB-CU1" 1 duCuTaInformationTransferExample.message,
    knows 9 9 "gNB-CU1" 1 "CU-DU TA INFORMATION TRANSFER" { what := "this is the TA value that TS 38.213 defines", ie := ["CU to DU TA Information List", "TA Value"], place := [1] },
    knows 10 10 "gNB-CU1" 1 "CU-DU TA INFORMATION TRANSFER" { what := "this is the RA-RNTI of TS 38.321", ie := ["CU to DU TA Information List", "RA-RNTI"], place := [1] },
    sends 11 11 "gNB-CU1" "gNB-DU1" 1 cuDuTaInformationTransferExample.message,
    knows 12 12 "gNB-DU1" 1 "RACH INDICATION" { what := "the gNB-DU has performed these random access procedures" },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 rachIndicationExample.message]
def resourceStatusUpdateSubject : Subject where
  title := "F1AP: RESOURCE STATUS UPDATE, DU-CU TA INFORMATION TRANSFER, CU-DU TA INFORMATION TRANSFER, RACH INDICATION"
  members := [⟨resourceStatusUpdatePassage.watch⟩, ⟨resourceStatusUpdateComposition.watch⟩, ⟨resourceStatusUpdateSaysWhatIsSo.watch⟩, ⟨duCuTaInformationTransferPassage.watch⟩, ⟨duCuTaInformationTransferComposition.watch⟩, ⟨duCuTaInformationTransferContentAsSaid.watch⟩, ⟨duCuTaInformationTransferSaysWhatIsSo.watch⟩, ⟨cuDuTaInformationTransferPassage.watch⟩, ⟨cuDuTaInformationTransferComposition.watch⟩, ⟨cuDuTaInformationTransferContentAsSaid.watch⟩, ⟨cuDuTaInformationTransferSaysWhatIsSo.watch⟩, ⟨rachIndicationPassage.watch⟩, ⟨rachIndicationComposition.watch⟩, ⟨rachIndicationSaysWhatIsSo.watch⟩]
  scenario := resourceStatusUpdateCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
