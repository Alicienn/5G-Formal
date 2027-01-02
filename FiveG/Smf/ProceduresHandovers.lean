import FiveG.Smf.ProceduresServices

/-! How an SM context follows the PDU session in an N2 based handover, in a handover between accesses, in a change of the AMF, in a move of QoS flows and in the handovers between EPS and 5GS over N26 (29.502 5.2.2.3.4 to 5.2.2.3.9). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The requests of these procedures -/

/-- The procedures, each with its operation. -/
def handoverUpdatesGoToTheirContextPurposes : List (String × SmfOp) := [
  ("the AMF asks to prepare the N2 based handover of the PDU session", .updateContext),
  ("the AMF tells what the target access network answered in the preparation of an N2 based handover", .updateContext),
  ("the AMF tells what the target access network answered in the preparation of a handover from EPS", .updateContext),
  ("the AMF asks to complete the N2 based handover of the PDU session", .updateContext),
  ("the AMF asks to complete the handover of the PDU session from EPS", .updateContext),
  ("the AMF asks to cancel the N2 based handover of the PDU session", .updateContext),
  ("the AMF asks to cancel the handover of the PDU session from EPS", .updateContext),
  ("the AMF tells that the handover from EPS failed", .updateContext),
  ("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", .updateContext),
  ("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", .updateContext),
  ("the new AMF tells that it has taken over the role of serving the UE", .updateContext),
  ("the AMF passes on what the NG-RAN indicates on the modification of the PDU session", .updateContext),
  ("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", .updateContext),
  ("the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up", .updateContext),
  ("no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS", .updateContext)]
/-- The requests of these procedures update an SM context that exists: each is a POST on the custom operation `modify` of this context. -/
abbrev handoverUpdatesGoToTheirContext : Rule (AmfSent "handover updates go to their context") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.4.4"⟩, ⟨"29.502", "5.2.2.3.5.2"⟩, ⟨"29.502", "5.2.2.3.6"⟩, ⟨"29.502", "5.2.2.3.7"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩,
    ⟨"29.502", "5.2.2.3.8.3"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩, ⟨"29.502", "5.2.2.3.9.2"⟩, ⟨"29.502", "5.2.2.3.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantOps x handoverUpdatesGoToTheirContextPurposes).isEmpty
  demands x := (meantOps x handoverUpdatesGoToTheirContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .updateContext "{\"pei\":\"imei-123456789012345\",\"hoState\":\"PREPARING\",\"targetId\":{\"ranNodeId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"}},\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"HANDOVER_REQUIRED\"}", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  broken := { sent := { sessionAsk .updateContext with request := { (sessionAsk .updateContext).request with method := "PUT" } }, told := [("no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverUpdatesGoToTheirContext.watch : Watch handoverUpdatesGoToTheirContext where read := amfMessages "handover updates go to their context"

/-- The code of the success in each case. -/
def handoverUpdatesHaveTheirCodeCodes : List StepAnswer := [
  { ops := [.updateContext], cases := [["the AMF asks to prepare the N2 based handover of the PDU session"], ["the AMF tells what the target access network answered in the preparation of an N2 based handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS"], ["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"], ["the AMF asks to cancel the N2 based handover of the PDU session"], ["the AMF asks to cancel the handover of the PDU session from EPS"], ["the AMF tells that the handover from EPS failed"], ["the AMF passes on what the NG-RAN indicates on the modification of the PDU session"], ["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS"]], codes := [200] },
  { ops := [.updateContext], cases := [["the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access"], ["the new AMF tells that it has taken over the role of serving the UE"]], codes := [200, 204] }]
/-- A request to prepare, to complete or to cancel a handover, one that passes on the indication of the NG-RAN, and one for the forwarding of data to EPS are answered with 200 when they succeed; one for a handover between accesses or for a new AMF with 200 or 204. -/
abbrev handoverUpdatesHaveTheirCode : Rule (AmfSent "handover updates have their code") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.4.4"⟩, ⟨"29.502", "5.2.2.3.5.2"⟩, ⟨"29.502", "5.2.2.3.6"⟩, ⟨"29.502", "5.2.2.3.7"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩,
    ⟨"29.502", "5.2.2.3.8.3"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩, ⟨"29.502", "5.2.2.3.9.2"⟩, ⟨"29.502", "5.2.2.3.9.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x handoverUpdatesHaveTheirCodeCodes).isEmpty
  demands x := (codesFor x handoverUpdatesHaveTheirCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATED\",\"hoState\":\"PREPARING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 202, told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverUpdatesHaveTheirCode.watch : Watch handoverUpdatesHaveTheirCode where read := amfMessages "handover updates have their code"

/-- When an update for a handover, for a change of the access or of the AMF, for a move of QoS flows or for the forwarding of data fails or is redirected, it is answered with a status code that table 6.1.3.3.4.2.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev handoverUpdateFailureHasAListedCode : Rule (AmfSent "handover update failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.5.2"⟩, ⟨"29.502", "5.2.2.3.6"⟩, ⟨"29.502", "5.2.2.3.7"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩, ⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverUpdateFailureHasAListedCode.watch : Watch handoverUpdateFailureHasAListedCode where read := amfMessages "handover update failure has a listed code"

/-- An error 4xx or 5xx to such an update is explained in a SmContextUpdateError, with an application error of this table as its cause. -/
abbrev handoverUpdateFailureIsExplained : Rule (AmfSent "handover update failure is explained") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.5.2"⟩, ⟨"29.502", "5.2.2.3.6"⟩, ⟨"29.502", "5.2.2.3.7"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩, ⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverUpdateFailureIsExplained.watch : Watch handoverUpdateFailureIsExplained where read := amfMessages "handover update failure is explained"

/-! ## The state of the handover -/

/-- Each state with what it says. -/
def handoverStateTellsWhereItIsDuties : List StepDuty := [
  { deed := "gives the handover state NONE", cases := [["no handover of the PDU session is in progress"]] },
  { deed := "gives the handover state PREPARING", cases := [["the N3 tunnel between the target access network and the UPF is being prepared, and the UPF has its tunnel endpoint for uplink data"]] },
  { deed := "gives the handover state PREPARED", cases := [["the SMF knows the N3 tunnel to the target access network, whose endpoint for downlink data will be used when the handover is executed"]] },
  { deed := "gives the handover state COMPLETED", cases := [["the handover of the PDU session is completed with success"]] },
  { deed := "gives the handover state CANCELLED", cases := [["the handover of the PDU session is cancelled"]] }]
/-- The handover state of an SM context tells of the PDU session: NONE, no handover is in progress; PREPARING, the SMF prepares the N3 tunnel to the target access network, with the endpoint of the UPF assigned; PREPARED, the SMF has the tunnel to the target access network; COMPLETED, the handover ended with success; CANCELLED, it was cancelled. -/
abbrev handoverStateTellsWhereItIs : Rule (AmfDeed "handover state tells where it is") where
  sources := [⟨"29.502", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x handoverStateTellsWhereItIsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the handover state NONE", told := [("no handover of the PDU session is in progress", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the handover state CANCELLED", told := [("the handover of the PDU session is cancelled", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverStateTellsWhereItIs.watch : Watch handoverStateTellsWhereItIs where read := amfDeeds "handover state tells where it is"

/-- The states that do not fit. -/
def handoverStateIsNotFalseDuties : List StepDuty := [
  { deed := "gives the handover state NONE", cases := [["the N3 tunnel between the target access network and the UPF is being prepared, and the UPF has its tunnel endpoint for uplink data"], ["the SMF knows the N3 tunnel to the target access network, whose endpoint for downlink data will be used when the handover is executed"]] },
  { deed := "gives the handover state PREPARING", cases := [["no handover of the PDU session is in progress"]] },
  { deed := "gives the handover state PREPARED", cases := [["no handover of the PDU session is in progress"]] }]
/-- The handover state is not NONE while a handover is being prepared or is prepared, and it is not another one while none is in progress. -/
abbrev handoverStateIsNotFalse : Rule (AmfDeed "handover state is not false") where
  sources := [⟨"29.502", "5.2.2.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x handoverStateIsNotFalseDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "gives the handover state NONE", told := [("the N3 tunnel between the target access network and the UPF is being prepared, and the UPF has its tunnel endpoint for uplink data", true)], done := false }
  broken := { nfType := "SMF", deed := "gives the handover state PREPARED", told := [("no handover of the PDU session is in progress", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverStateIsNotFalse.watch : Watch handoverStateIsNotFalse where read := amfDeeds "handover state is not false"

/-! ## Preparation of a handover -/

/-- What the request has. -/
def preparationIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to prepare the N2 based handover of the PDU session"]], has := [([["hoState"]], ["PREPARING"]), ([["targetId"]], []), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_REQUIRED"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the AMF changes"]], has := [([["targetServingNfId"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the AMF supports a feature of 6.1.8"]], has := [([["supportedFeatures"]], [])] }]
/-- To prepare an N2 based handover of a PDU session, the AMF sends the handover state PREPARING, the target of the handover that the source NG-RAN gave, the handover required transfer of this NG-RAN, the identity of the target AMF when the AMF changes, and the features that it supports, when it supports one. -/
abbrev preparationIsAskedFor : Rule (AmfSent "preparation is asked for") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x preparationIsAskedForRows).isEmpty
  demands x := (stepsOf x preparationIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"hoState\":\"PREPARING\",\"targetId\":{\"ranNodeId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"}},\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"HANDOVER_REQUIRED\"}", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the AMF supports a feature of 6.1.8", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationIsAskedFor.watch : Watch preparationIsAskedFor where read := amfMessages "preparation is asked for"

/-- Whose identity it is. -/
def preparationNamesTheTargetAmfDuties : List StepDuty := [
  { deed := "sets targetServingNfId to the identity of the target AMF", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the AMF changes"]] }]
/-- With a change of the AMF, this identity is the one of the target AMF. -/
abbrev preparationNamesTheTargetAmf : Rule (AmfDeed "preparation names the target amf") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x preparationNamesTheTargetAmfDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sets targetServingNfId to the identity of the target AMF", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the AMF changes", true)], done := true }
  broken := { nfType := "AMF", deed := "sets targetServingNfId to the identity of the target AMF", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the AMF changes", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationNamesTheTargetAmf.watch : Watch preparationNamesTheTargetAmf where read := amfDeeds "preparation names the target amf"

/-- What the answer has. -/
def preparationAsksTheTargetRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to prepare the N2 based handover of the PDU session"]], has := [([["hoState"]], ["PREPARING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the SMF supports a feature of 6.1.8 for the SM context"]], asks := [(["supportedFeatures"], "")], has := [([["supportedFeatures"]], [])] }]
/-- When the SMF can go on with the preparation, its answer has the handover state PREPARING, N2 SM information that asks the target access network for resources, and its features when the request had some and it supports one. -/
abbrev preparationAsksTheTarget : Rule (AmfSent "preparation asks the target") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x preparationAsksTheTargetRows).isEmpty
  demands x := (stepsOf x preparationAsksTheTargetRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"hoState\":\"PREPARING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200 "" (asked := "{\"supportedFeatures\":\"1\"}"), told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the SMF supports a feature of 6.1.8 for the SM context", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationAsksTheTarget.watch : Watch preparationAsksTheTarget where read := amfMessages "preparation asks the target"

/-- What the SMF keeps. -/
def preparationIsKeptInTheContextDuties : List StepDuty := [
  { deed := "sets the handover state to PREPARING", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the SMF can go on with the preparation of the handover"]] },
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the SMF can go on with the preparation of the handover"]] },
  { deed := "stores targetServingNfId", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "targetServingNfId was received"]] },
  { deed := "considers the AMF received before in servingNfId as the serving AMF of the UE", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "targetServingNfId was received"]] }]
/-- The SMF then sets the handover state to PREPARING, puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information, and stores the identity of the target AMF if it got one; but it still takes the AMF of `servingNfId` as the one that serves the UE. -/
abbrev preparationIsKeptInTheContext : Rule (AmfDeed "preparation is kept in the context") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x preparationIsKeptInTheContextDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the handover state to PREPARING", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the SMF can go on with the preparation of the handover", true)], done := true }
  broken := { nfType := "SMF", deed := "considers the AMF received before in servingNfId as the serving AMF of the UE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("targetServingNfId was received", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationIsKeptInTheContext.watch : Watch preparationIsKeptInTheContext where read := amfDeeds "preparation is kept in the context"

/-- What the SMF does not conclude. -/
def targetAmfDoesNotServeYetDuties : List StepDuty := [
  { deed := "considers the AMF of targetServingNfId as the serving AMF of the UE", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "targetServingNfId was received"]] }]
/-- The SMF does not take the target AMF as the serving AMF of the UE during the preparation. -/
abbrev targetAmfDoesNotServeYet : Rule (AmfDeed "target amf does not serve yet") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x targetAmfDoesNotServeYetDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "considers the AMF of targetServingNfId as the serving AMF of the UE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("targetServingNfId was received", true)], done := false }
  broken := { nfType := "SMF", deed := "considers the AMF of targetServingNfId as the serving AMF of the UE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("targetServingNfId was received", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfDoesNotServeYet.watch : Watch targetAmfDoesNotServeYet where read := amfDeeds "target amf does not serve yet"

/-- What a failed preparation asks for. -/
def failedPreparationEndsDuties : List StepDuty := [
  { deed := "sets the handover state to NONE", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the SMF cannot go on with the preparation of the handover"], ["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the SMF cannot go on with the preparation of the handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the SMF cannot go on with the preparation of the handover"]] },
  { deed := "answers with an error 4xx or 5xx", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "the SMF cannot go on with the preparation of the handover"], ["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the SMF cannot go on with the preparation of the handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the SMF cannot go on with the preparation of the handover"]] },
  { deed := "releases the resources reserved for the handover to the target access network", cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the SMF cannot go on with the preparation of the handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the SMF cannot go on with the preparation of the handover"]] }]
/-- When the SMF cannot go on with the preparation, at the first request or at the second one, it sets the handover state to NONE and answers with an error. At the second one it also releases the resources reserved for the handover to the target. -/
abbrev failedPreparationEnds : Rule (AmfDeed "failed preparation ends") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x failedPreparationEndsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the handover state to NONE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("the SMF cannot go on with the preparation of the handover", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the resources reserved for the handover to the target access network", told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true), ("the SMF cannot go on with the preparation of the handover", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPreparationEnds.watch : Watch failedPreparationEnds where read := amfDeeds "failed preparation ends"

/-- What the refusal has. -/
def failedPreparationTellsTheSourceRows : List StepContent := [
  { ops := [.updateContext], turn := .error, cases := [["the AMF asks to prepare the N2 based handover of the PDU session"], ["the AMF tells what the target access network answered in the preparation of an N2 based handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_PREP_FAIL"]), ([["error", "cause"]], [])] }]
/-- The refusal of one of these two requests has the N2 SM information of an unsuccessful handover preparation, with the cause of the failure, and an application error in `error`. -/
abbrev failedPreparationTellsTheSource : Rule (AmfSent "failed preparation tells the source") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x failedPreparationTellsTheSourceRows).isEmpty
  demands x := (stepsOf x failedPreparationTellsTheSourceRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"x\"},\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"HANDOVER_PREP_FAIL\"}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 403, told := [("the AMF asks to prepare the N2 based handover of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPreparationTellsTheSource.watch : Watch failedPreparationTellsTheSource where read := amfMessages "failed preparation tells the source"

/-- The refusals, each with its case. -/
def targetWithoutResourcesIsNamedCases : List StepRefusal := [
  { ops := [.updateContext], cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the access network could not set up the resources of the PDU session"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the access network could not set up the resources of the PDU session"]], code := 403, causes := ["HANDOVER_RESOURCE_ALLOCATION_FAILURE"] }]
/-- When the target access network could not set up the resources of the PDU session, the refusal has the cause HANDOVER_RESOURCE_ALLOCATION_FAILURE, whose status code is 403. -/
abbrev targetWithoutResourcesIsNamed : Rule (AmfSent "target without resources is named") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x targetWithoutResourcesIsNamedCases).isEmpty
  demands x := (refusalsFor x targetWithoutResourcesIsNamedCases).any (refusesSo x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"HANDOVER_RESOURCE_ALLOCATION_FAILURE\"},\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"HANDOVER_PREP_FAIL\"}" (headers := [("content-type", "application/json")]), told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true), ("the access network could not set up the resources of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true), ("the access network could not set up the resources of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetWithoutResourcesIsNamed.watch : Watch targetWithoutResourcesIsNamed where read := amfMessages "target without resources is named"

/-- What the AMF concludes. -/
def refusedPreparationIsNoHandoverDuties : List StepDuty := [
  { deed := "takes the handover state of the SM context to be NONE", cases := [["the AMF asks to prepare the N2 based handover of the PDU session", "an answer 4xx or 5xx came from the SMF"], ["the AMF tells what the target access network answered in the preparation of an N2 based handover", "an answer 4xx or 5xx came from the SMF"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "an answer 4xx or 5xx came from the SMF"]] }]
/-- After an answer 4xx or 5xx to one of these requests, the AMF takes the handover state of the SM context to be NONE. -/
abbrev refusedPreparationIsNoHandover : Rule (AmfDeed "refused preparation is no handover") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x refusedPreparationIsNoHandoverDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the handover state of the SM context to be NONE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("an answer 4xx or 5xx came from the SMF", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the handover state of the SM context to be NONE", told := [("the AMF asks to prepare the N2 based handover of the PDU session", true), ("an answer 4xx or 5xx came from the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedPreparationIsNoHandover.watch : Watch refusedPreparationIsNoHandover where read := amfDeeds "refused preparation is no handover"

/-- What the second request has. -/
def targetAnswerIsPassedOnRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS"]], has := [([["hoState"]], ["PREPARED"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the access network set up the resources of the PDU session"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the access network set up the resources of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_REQ_ACK"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the access network could not set up the resources of the PDU session"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the access network could not set up the resources of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_RES_ALLOC_FAIL"])] }]
/-- After an answer 200 to the first request, the AMF sends the handover state PREPARED with the N2 SM information of the target access network: the acknowledgement of the handover request when the resources are there, and the unsuccessful allocation of resources when they are not. -/
abbrev targetAnswerIsPassedOn : Rule (AmfSent "target answer is passed on") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x targetAnswerIsPassedOnRows).isEmpty
  demands x := (stepsOf x targetAnswerIsPassedOnRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"hoState\":\"PREPARED\"}", told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true), ("the access network could not set up the resources of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAnswerIsPassedOn.watch : Watch targetAnswerIsPassedOn where read := amfMessages "target answer is passed on"

/-- How the preparation goes on. -/
def preparationIsCarriedThroughDuties : List StepDuty := [
  { deed := "sends the handover state PREPARED and the N2 SM information of the target access network to the SMF", cases := [["it is the AMF", "the SMF accepted to prepare the N2 based handover"], ["it is the AMF", "the SMF accepted to prepare the handover from EPS"]] },
  { deed := "sets the handover state to PREPARED", cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the access network set up the resources of the PDU session"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS", "the access network set up the resources of the PDU session"]] },
  { deed := "asks the SMF to cancel the handover of the PDU session", cases := [["it is the AMF", "the target access network answered the preparation of the N2 based handover with HANDOVER FAILURE"]] }]
/-- The AMF sends this second request after each answer 200 to the first, or 201 for a handover from EPS. The SMF sets the handover state to PREPARED when the resources were set up. When the preparation fails as a whole at the target access network, with a handover failure on N2, the AMF asks the SMF to cancel the handover. -/
abbrev preparationIsCarriedThrough : Rule (AmfDeed "preparation is carried through") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x preparationIsCarriedThroughDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the handover state PREPARED and the N2 SM information of the target access network to the SMF", told := [("it is the AMF", true), ("the SMF accepted to prepare the N2 based handover", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to cancel the handover of the PDU session", told := [("it is the AMF", true), ("the target access network answered the preparation of the N2 based handover with HANDOVER FAILURE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparationIsCarriedThrough.watch : Watch preparationIsCarriedThrough where read := amfDeeds "preparation is carried through"

/-- What the second answer has. -/
def preparedHandoverIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover"], ["the AMF tells what the target access network answered in the preparation of a handover from EPS"]], has := [([["hoState"]], ["PREPARED"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the data are forwarded"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_CMD"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells what the target access network answered in the preparation of a handover from EPS"]], has := [([["epsBearerSetup"]], [])] }]
/-- When the target access network set up the resources, the answer has the handover state PREPARED. In an N2 based handover with data forwarding, direct or indirect, it has the handover command transfer as N2 SM information; in a handover from EPS it has in `epsBearerSetup` the EPS bearer contexts that were handed over. -/
abbrev preparedHandoverIsAnswered : Rule (AmfSent "prepared handover is answered") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x preparedHandoverIsAnsweredRows).isEmpty
  demands x := (stepsOf x preparedHandoverIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"hoState\":\"PREPARED\"}", told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF tells what the target access network answered in the preparation of a handover from EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedHandoverIsAnswered.watch : Watch preparedHandoverIsAnswered where read := amfMessages "prepared handover is answered"

/-- What this answer leaves out. -/
def preparedMoveFromEpsHasNoCommandRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells what the target access network answered in the preparation of a handover from EPS"]], has := [([["n2SmInfoType"]], ["HANDOVER_CMD"])] }]
/-- In a handover from EPS, this answer has no N2 SM information for downlink forwarding tunnels. -/
abbrev preparedMoveFromEpsHasNoCommand : Rule (AmfSent "prepared move from eps has no command") where
  sources := [⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x preparedMoveFromEpsHasNoCommandRows).isEmpty
  demands x := (stepsOf x preparedMoveFromEpsHasNoCommandRows).all (hasNoneOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"hoState\":\"PREPARED\",\"epsBearerSetup\":[\"x\"]}", told := [("the AMF tells what the target access network answered in the preparation of a handover from EPS", true)] }
  broken := { sent := sessionAnswer .updateContext 200 "{\"n2SmInfoType\":\"HANDOVER_CMD\"}", told := [("the AMF tells what the target access network answered in the preparation of a handover from EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedMoveFromEpsHasNoCommand.watch : Watch preparedMoveFromEpsHasNoCommand where read := amfMessages "prepared move from eps has no command"

/-- The tunnels for forwarding. -/
def preparedForwardingHasItsTunnelsDuties : List StepDuty := [
  { deed := "puts the downlink forwarding tunnel information in the handover command transfer", cases := [["the AMF tells what the target access network answered in the preparation of an N2 based handover", "the data are forwarded"]] },
  { deed := "puts tunnel information of the core network, made from the accepted QoS flow identities, in epsBearerSetup", cases := [["the AMF tells what the target access network answered in the preparation of a handover from EPS", "indirect forwarding of the downlink data applies"]] },
  { deed := "puts the tunnel endpoint of the NG-RAN for each accepted E-RAB, as received, in epsBearerSetup", cases := [["the AMF tells what the target access network answered in the preparation of a handover from EPS", "direct forwarding of the downlink data applies"]] }]
/-- The handover command transfer has the tunnel information for the forwarding of downlink data. In a handover from EPS, the list of bearers has this information: tunnels of the core network, made from the QoS flows that the NG-RAN accepted, for indirect forwarding; the tunnel endpoints of the NG-RAN for each E-RAB, as it gave them, for direct forwarding. -/
abbrev preparedForwardingHasItsTunnels : Rule (AmfDeed "prepared forwarding has its tunnels") where
  sources := [⟨"29.502", "5.2.2.3.4.2"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x preparedForwardingHasItsTunnelsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the downlink forwarding tunnel information in the handover command transfer", told := [("the AMF tells what the target access network answered in the preparation of an N2 based handover", true), ("the data are forwarded", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the tunnel endpoint of the NG-RAN for each accepted E-RAB, as received, in epsBearerSetup", told := [("the AMF tells what the target access network answered in the preparation of a handover from EPS", true), ("direct forwarding of the downlink data applies", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedForwardingHasItsTunnels.watch : Watch preparedForwardingHasItsTunnels where read := amfDeeds "prepared forwarding has its tunnels"

/-- The clauses that apply. -/
def moveFromEpsFollowsTheN2HandoverDuties : List StepDuty := [
  { deed := "applies the preparation of 5.2.2.3.4.2, with the creation of the SM context of 5.2.2.2.3 as its first steps", cases := [["a handover from EPS to 5GS over N26 is being prepared"]] },
  { deed := "applies the execution of 5.2.2.3.4.3", cases := [["a handover from EPS to 5GS over N26 is being executed"]] },
  { deed := "applies the cancellation of 5.2.2.3.4.4", cases := [["the AMF asks to cancel the handover of the PDU session from EPS"], ["the AMF tells that the handover from EPS failed"]] }]
/-- The handover of a PDN connection from EPS to 5GS over N26 follows the rules of the N2 based handover, 5.2.2.3.4, with its own changes: the preparation those of 5.2.2.3.4.2, the execution those of 5.2.2.3.4.3, the cancellation and the failure those of 5.2.2.3.4.4. Its first request is that of 5.2.2.2.3. -/
abbrev moveFromEpsFollowsTheN2Handover : Rule (AmfDeed "move from eps follows the n2 handover") where
  sources := [⟨"29.502", "5.2.2.3.8.1"⟩, ⟨"29.502", "5.2.2.3.8.2"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x moveFromEpsFollowsTheN2HandoverDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "applies the preparation of 5.2.2.3.4.2, with the creation of the SM context of 5.2.2.2.3 as its first steps", told := [("a handover from EPS to 5GS over N26 is being prepared", true)], done := true }
  broken := { nfType := "AMF", deed := "applies the cancellation of 5.2.2.3.4.4", told := [("the AMF asks to cancel the handover of the PDU session from EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveFromEpsFollowsTheN2Handover.watch : Watch moveFromEpsFollowsTheN2Handover where read := amfDeeds "move from eps follows the n2 handover"

/-! ## Execution of a handover -/

/-- What the request has. -/
def executionIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"]], has := [([["hoState"]], ["COMPLETED"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the AMF changes"], ["the AMF asks to complete the handover of the PDU session from EPS", "the AMF changes"]], has := [([["servingNfId"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the DNN is one of a LADN"], ["the AMF asks to complete the handover of the PDU session from EPS", "the DNN is one of a LADN"]], has := [([["presenceInLadn"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the source access network sent a report of data over a secondary RAT"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["SECONDARY_RAT_USAGE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to complete the handover of the PDU session from EPS", "the source MME sent reports of data over a secondary RAT for the PDU session"]], has := [([["secondaryRatUsageDataReportContainer"]], [])] }]
/-- When the target access network tells that the handover succeeded, the AMF sends the handover state COMPLETED; the identity of the new serving AMF when the AMF changed; whether the UE is in the service area when the DNN is one of a LADN; and the report of data over a secondary RAT, if there is one: as N2 SM information of the source access network in an N2 based handover, and in `secondaryRatUsageDataReportContainer` when the source MME sent it. -/
abbrev executionIsAskedFor : Rule (AmfSent "execution is asked for") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x executionIsAskedForRows).isEmpty
  demands x := (stepsOf x executionIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"hoState\":\"COMPLETED\"}", told := [("the AMF asks to complete the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to complete the handover of the PDU session from EPS", true), ("the source MME sent reports of data over a secondary RAT for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executionIsAskedFor.watch : Watch executionIsAskedFor where read := amfMessages "execution is asked for"

/-- For which PDU sessions it is asked. -/
def executionIsForTheSessionsThatMadeItDuties : List StepDuty := [
  { deed := "asks the SMF to complete the handover of the PDU session", cases := [["it is the AMF", "the PDU session completed the N2 based handover with success", "the target access network notified the handover"], ["it is the AMF", "the PDU session completed the handover from EPS with success", "the target access network notified the handover"]] },
  { deed := "sets servingNfId to the identity of the new serving AMF", cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the AMF changes"], ["the AMF asks to complete the handover of the PDU session from EPS", "the AMF changes"]] }]
/-- The AMF asks the SMF to complete the handover of each PDU session that completed it with success, once the target access network told of this success, and names the new serving AMF when it changed. -/
abbrev executionIsForTheSessionsThatMadeIt : Rule (AmfDeed "execution is for the sessions that made it") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x executionIsForTheSessionsThatMadeItDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to complete the handover of the PDU session", told := [("it is the AMF", true), ("the PDU session completed the N2 based handover with success", true), ("the target access network notified the handover", true)], done := true }
  broken := { nfType := "AMF", deed := "sets servingNfId to the identity of the new serving AMF", told := [("the AMF asks to complete the N2 based handover of the PDU session", true), ("the AMF changes", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executionIsForTheSessionsThatMadeIt.watch : Watch executionIsForTheSessionsThatMadeIt where read := amfDeeds "execution is for the sessions that made it"

/-- For which PDU sessions it is not. -/
def executionIsNotForTheOthersDuties : List StepDuty := [
  { deed := "asks the SMF to complete the handover of the PDU session", cases := [["it is the AMF", "the PDU session failed in the N2 based handover"], ["it is the AMF", "the PDU session failed in the handover from EPS"]] },
  { deed := "asks the SMF to complete the handover of the PDU session", cases := [["it is the AMF", "an N2 based handover is going on"]], fails := ["the target access network notified the handover"] }]
/-- The AMF does not ask to complete the handover of a PDU session that did not complete it with success, nor before the target access network told of the success. -/
abbrev executionIsNotForTheOthers : Rule (AmfDeed "execution is not for the others") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x executionIsNotForTheOthersDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "asks the SMF to complete the handover of the PDU session", told := [("it is the AMF", true), ("the PDU session failed in the N2 based handover", true)], done := false }
  broken := { nfType := "AMF", deed := "asks the SMF to complete the handover of the PDU session", told := [("it is the AMF", true), ("an N2 based handover is going on", true), ("the target access network notified the handover", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executionIsNotForTheOthers.watch : Watch executionIsNotForTheOthers where read := amfDeeds "execution is not for the others"

/-- What the answer has. -/
def executionIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"]], has := [([["hoState"]], ["COMPLETED"])] }]
/-- The answer has the handover state COMPLETED. -/
abbrev executionIsAnswered : Rule (AmfSent "execution is answered") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x executionIsAnsweredRows).isEmpty
  demands x := (stepsOf x executionIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"hoState\":\"COMPLETED\"}", told := [("the AMF asks to complete the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF asks to complete the N2 based handover of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executionIsAnswered.watch : Watch executionIsAnswered where read := amfMessages "execution is answered"

/-- What the SMF does. -/
def executionIsCarriedOutDuties : List StepDuty := [
  { deed := "completes the execution of the handover", cases := [["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"]] },
  { deed := "switches the PDU session to the tunnel endpoint of the target access network for downlink data", cases := [["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"]] },
  { deed := "sets the handover state to NONE", cases := [["the AMF asks to complete the N2 based handover of the PDU session"], ["the AMF asks to complete the handover of the PDU session from EPS"]] },
  { deed := "deletes the targetServingNfId that it stored", cases := [["the AMF asks to complete the N2 based handover of the PDU session", "a targetServingNfId is stored"], ["the AMF asks to complete the handover of the PDU session from EPS", "a targetServingNfId is stored"]] },
  { deed := "asks the anchor SMF with the operation Update to switch the PDU session to the I-UPF", cases := [["the AMF asks to complete the N2 based handover of the PDU session", "an I-SMF is inserted", "it is the I-SMF"], ["the AMF asks to complete the handover of the PDU session from EPS", "an I-SMF is inserted", "it is the I-SMF"]] },
  { deed := "asks the H-SMF with the operation Update to switch the PDU session to the V-UPF", cases := [["the AMF asks to complete the handover of the PDU session from EPS", "the PDU session is a home-routed one", "it is the V-SMF"]] }]
/-- The SMF completes the handover: it switches the PDU session to the tunnel endpoint of the target access network for downlink data, sets the handover state to NONE and deletes the identity of a target AMF that it stored. An inserted I-SMF, and the SMF of the visited network of a home-routed PDU session that comes from EPS, do so with an Update towards the anchor SMF. -/
abbrev executionIsCarriedOut : Rule (AmfDeed "execution is carried out") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x executionIsCarriedOutDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "completes the execution of the handover", told := [("the AMF asks to complete the N2 based handover of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the H-SMF with the operation Update to switch the PDU session to the V-UPF", told := [("the AMF asks to complete the handover of the PDU session from EPS", true), ("the PDU session is a home-routed one", true), ("it is the V-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executionIsCarriedOut.watch : Watch executionIsCarriedOut where read := amfDeeds "execution is carried out"

/-- What the silence of the AMF means. -/
def handoverOutOfTheLadnDuties : List StepDuty := [
  { deed := "takes the UE to be outside of the service area of the LADN", cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the request does not say whether the UE is in the service area of the LADN", "the SMF finds that the DNN is one of a LADN"], ["the AMF asks to complete the handover of the PDU session from EPS", "the request does not say whether the UE is in the service area of the LADN", "the SMF finds that the DNN is one of a LADN"]] },
  { deed := "goes on as 23.501 5.6.5 says for a UE outside of the service area of a LADN", cases := [["the AMF asks to complete the N2 based handover of the PDU session", "the SMF takes the UE to be outside of the service area of the LADN"], ["the AMF asks to complete the handover of the PDU session from EPS", "the SMF takes the UE to be outside of the service area of the LADN"]] }]
/-- When such a request does not say whether the UE is in the service area and the SMF finds that the DNN is one of a LADN, it takes the UE to be outside, and goes on as 23.501 5.6.5 says. -/
abbrev handoverOutOfTheLadn : Rule (AmfDeed "handover out of the ladn") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩, ⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x handoverOutOfTheLadnDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the UE to be outside of the service area of the LADN", told := [("the AMF asks to complete the N2 based handover of the PDU session", true), ("the request does not say whether the UE is in the service area of the LADN", true), ("the SMF finds that the DNN is one of a LADN", true)], done := true }
  broken := { nfType := "SMF", deed := "goes on as 23.501 5.6.5 says for a UE outside of the service area of a LADN", told := [("the AMF asks to complete the N2 based handover of the PDU session", true), ("the SMF takes the UE to be outside of the service area of the LADN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverOutOfTheLadn.watch : Watch handoverOutOfTheLadn where read := amfDeeds "handover out of the ladn"

/-- What the request has. -/
def lateSessionIsReportedRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time"]], has := [([["cause"]], ["HO_FAILURE"])] }]
/-- For a PDU session that failed because the SMF did not answer in time in the preparation, the AMF sends the cause HO_FAILURE. -/
abbrev lateSessionIsReported : Rule (AmfSent "late session is reported") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x lateSessionIsReportedRows).isEmpty
  demands x := (stepsOf x lateSessionIsReportedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"cause\":\"HO_FAILURE\"}", told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateSessionIsReported.watch : Watch lateSessionIsReported where read := amfMessages "late session is reported"

/-- What the AMF does for them. -/
def lateSessionsAreAllReportedDuties : List StepDuty := [
  { deed := "tells the SMF with the cause HO_FAILURE that the PDU session failed in the handover", cases := [["it is the AMF", "the PDU session failed in the preparation of the N2 based handover because the SMF answered too late or not at all", "the target access network notified the handover"]] },
  { deed := "asks the SMF to cancel the handover of the PDU session", cases := [["it is the AMF", "the execution of the N2 based handover failed as a whole at the target access network, without HANDOVER NOTIFY"]] }]
/-- The AMF does so for each of these PDU sessions when the target access network notifies the handover. When this notification does not come, so that the execution fails as a whole, it asks the SMF to cancel the handover. -/
abbrev lateSessionsAreAllReported : Rule (AmfDeed "late sessions are all reported") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x lateSessionsAreAllReportedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "tells the SMF with the cause HO_FAILURE that the PDU session failed in the handover", told := [("it is the AMF", true), ("the PDU session failed in the preparation of the N2 based handover because the SMF answered too late or not at all", true), ("the target access network notified the handover", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to cancel the handover of the PDU session", told := [("it is the AMF", true), ("the execution of the N2 based handover failed as a whole at the target access network, without HANDOVER NOTIFY", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateSessionsAreAllReported.watch : Watch lateSessionsAreAllReported where read := amfDeeds "late sessions are all reported"

/-- What the SMF does. -/
def lateSessionIsDeactivatedDuties : List StepDuty := [
  { deed := "considers that the PDU session is deactivated", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time"]] },
  { deed := "considers that the handover of the PDU session is terminated", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time"]] },
  { deed := "sets the handover state to NONE", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", "the SMF keeps the PDU session after a failed handover"]] },
  { deed := "deletes the targetServingNfId that it stored", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", "the SMF keeps the PDU session after a failed handover", "a targetServingNfId is stored"]] },
  { deed := "activates the user plane connection through the target AMF", cases := [["the PDU session was kept after its N2 based handover failed", "downlink data arrived"]] },
  { deed := "handles the failure of the handover as 5.2.2.8.2.12 says", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", "an I-SMF is inserted", "it is the I-SMF"]] }]
/-- The SMF then takes the PDU session as deactivated and its handover as ended. When it keeps the PDU session, it sets the handover state to NONE, deletes the identity of the target AMF that it stored, and forwards downlink data to the target access network, by activating the user plane through the target AMF when such data arrive. An inserted I-SMF handles the failure as 5.2.2.8.2.12 says. -/
abbrev lateSessionIsDeactivated : Rule (AmfDeed "late session is deactivated") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x lateSessionIsDeactivatedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "considers that the PDU session is deactivated", told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true)], done := true }
  broken := { nfType := "SMF", deed := "handles the failure of the handover as 5.2.2.8.2.12 says", told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true), ("an I-SMF is inserted", true), ("it is the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateSessionIsDeactivated.watch : Watch lateSessionIsDeactivated where read := amfDeeds "late session is deactivated"

/-- The choice of the SMF. -/
def lateSessionLeavesAChoiceDuties : List StepDuty := [
  { deed := "releases the PDU session", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time"]] },
  { deed := "keeps the PDU session with its user plane connection deactivated", cases := [["the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time"]] }]
/-- The SMF may afterwards release this PDU session, or keep it with a deactivated user plane. -/
abbrev lateSessionLeavesAChoice : Rule (AmfDeed "late session leaves a choice") where
  sources := [⟨"29.502", "5.2.2.3.4.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x lateSessionLeavesAChoiceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases the PDU session", told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the PDU session with its user plane connection deactivated", told := [("the AMF tells that the PDU session failed in the N2 based handover because the SMF did not answer in time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateSessionLeavesAChoice.watch : Watch lateSessionLeavesAChoice where read := amfDeeds "late session leaves a choice"

/-- What the AMF does. -/
def lateSessionFromEpsIsForgottenDuties : List StepDuty := [
  { deed := "considers that the MME will release the PDU session", cases := [["the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all"]] },
  { deed := "removes the context of the PDU session from the context of the UE", cases := [["the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all"]] },
  { deed := "releases the SM context in the V-SMF or the I-SMF only", cases := [["the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all", "the PDU session is a home-routed one"], ["the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all", "the PDU session has an I-SMF"]] }]
/-- In a handover from EPS, the AMF takes such a PDU session as one that the MME will release, and removes its context from the context of the UE. For a home-routed PDU session, or one with an I-SMF, it also releases the SM context in the V-SMF or the I-SMF alone. -/
abbrev lateSessionFromEpsIsForgotten : Rule (AmfDeed "late session from eps is forgotten") where
  sources := [⟨"29.502", "5.2.2.3.8.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x lateSessionFromEpsIsForgottenDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "considers that the MME will release the PDU session", told := [("the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the SM context in the V-SMF or the I-SMF only", told := [("the PDU session failed in the preparation of the handover from EPS because the SMF answered too late or not at all", true), ("the PDU session is a home-routed one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateSessionFromEpsIsForgotten.watch : Watch lateSessionFromEpsIsForgotten where read := amfDeeds "late session from eps is forgotten"

/-! ## Cancellation of a handover -/

/-- What the request has. -/
def cancellationIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to cancel the N2 based handover of the PDU session"], ["the AMF asks to cancel the handover of the PDU session from EPS"]], has := [([["hoState"]], ["CANCELLED"]), ([["cause"], ["ngApCause"], ["5gMmCauseValue"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells that the handover from EPS failed"]], has := [([["hoState"]], ["CANCELLED"]), ([["cause"]], ["HO_FAILURE"])] }]
/-- To cancel a handover, the AMF sends the handover state CANCELLED and the cause; when a handover from EPS failed, as when the target NG-RAN rejected it, this cause is HO_FAILURE. -/
abbrev cancellationIsAskedFor : Rule (AmfSent "cancellation is asked for") where
  sources := [⟨"29.502", "5.2.2.3.4.4"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x cancellationIsAskedForRows).isEmpty
  demands x := (stepsOf x cancellationIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"hoState\":\"CANCELLED\",\"cause\":\"REL_DUE_TO_HO\"}", told := [("the AMF asks to cancel the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF tells that the handover from EPS failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationIsAskedFor.watch : Watch cancellationIsAskedFor where read := amfMessages "cancellation is asked for"

/-- What the answer has. -/
def cancellationIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to cancel the N2 based handover of the PDU session"], ["the AMF asks to cancel the handover of the PDU session from EPS"], ["the AMF tells that the handover from EPS failed"]], has := [([["hoState"]], ["CANCELLED"])] }]
/-- The answer has the handover state CANCELLED. -/
abbrev cancellationIsAnswered : Rule (AmfSent "cancellation is answered") where
  sources := [⟨"29.502", "5.2.2.3.4.4"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x cancellationIsAnsweredRows).isEmpty
  demands x := (stepsOf x cancellationIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"hoState\":\"CANCELLED\"}", told := [("the AMF asks to cancel the N2 based handover of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF asks to cancel the N2 based handover of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationIsAnswered.watch : Watch cancellationIsAnswered where read := amfMessages "cancellation is answered"

/-- What the SMF does. -/
def cancellationIsCarriedOutDuties : List StepDuty := [
  { deed := "releases the resources reserved for the handover to the target access network", cases := [["the AMF asks to cancel the N2 based handover of the PDU session"], ["the AMF asks to cancel the handover of the PDU session from EPS"], ["the AMF tells that the handover from EPS failed"]] },
  { deed := "sets the handover state to NONE", cases := [["the AMF asks to cancel the N2 based handover of the PDU session"], ["the AMF asks to cancel the handover of the PDU session from EPS"], ["the AMF tells that the handover from EPS failed"]] },
  { deed := "deletes the targetServingNfId that it stored", cases := [["the AMF asks to cancel the N2 based handover of the PDU session", "a targetServingNfId is stored"], ["the AMF asks to cancel the handover of the PDU session from EPS", "a targetServingNfId is stored"], ["the AMF tells that the handover from EPS failed", "a targetServingNfId is stored"]] },
  { deed := "asks the anchor SMF with the operation Update to release the resources reserved for the handover", cases := [["the AMF asks to cancel the N2 based handover of the PDU session", "an I-SMF is inserted", "it is the I-SMF"], ["the AMF asks to cancel the handover of the PDU session from EPS", "an I-SMF is inserted", "it is the I-SMF"], ["the AMF tells that the handover from EPS failed", "an I-SMF is inserted", "it is the I-SMF"]] },
  { deed := "asks the H-SMF with the operation Update to release the resources reserved for the handover", cases := [["the AMF asks to cancel the handover of the PDU session from EPS", "the PDU session is a home-routed one", "it is the V-SMF"], ["the AMF tells that the handover from EPS failed", "the PDU session is a home-routed one", "it is the V-SMF"]] }]
/-- The SMF cancels the handover: it releases the resources reserved for the target access network, sets the handover state to NONE and deletes the identity of a target AMF that it stored. An inserted I-SMF, and the V-SMF of a home-routed PDU session in a handover from EPS, have the resources at the anchor SMF and its UPF released with an Update. -/
abbrev cancellationIsCarriedOut : Rule (AmfDeed "cancellation is carried out") where
  sources := [⟨"29.502", "5.2.2.3.4.4"⟩, ⟨"29.502", "5.2.2.3.8.4"⟩, ⟨"29.502", "5.2.2.3.8.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x cancellationIsCarriedOutDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases the resources reserved for the handover to the target access network", told := [("the AMF asks to cancel the N2 based handover of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the H-SMF with the operation Update to release the resources reserved for the handover", told := [("the AMF asks to cancel the handover of the PDU session from EPS", true), ("the PDU session is a home-routed one", true), ("it is the V-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationIsCarriedOut.watch : Watch cancellationIsCarriedOut where read := amfDeeds "cancellation is carried out"

/-! ## Change of the access or of the AMF, and move of QoS flows -/

/-- The operation in each case. -/
def accessHandoverIsSupportedDuties : List StepDuty := [
  { deed := "supports the handover of a PDU session between 3GPP and untrusted non-3GPP access", cases := [[]] },
  { deed := "asks for the handover of the PDU session with Update SM Context", cases := [["it is the AMF", "the PDU session is handed over between 3GPP and untrusted non-3GPP access", "the target AMF is the source AMF, or is in the same network"]] },
  { deed := "asks for the handover of the PDU session with Create SM Context", cases := [["it is the AMF", "the PDU session is handed over between 3GPP and untrusted non-3GPP access", "the target AMF is in another network than the source AMF"]] }]
/-- The handover of a PDU session between 3GPP and untrusted non-3GPP access is supported. The AMF uses Update SM Context when it stays the same or the target AMF is in the same network, and Create SM Context when the target AMF is in another network. -/
abbrev accessHandoverIsSupported : Rule (AmfDeed "access handover is supported") where
  sources := [⟨"29.502", "5.2.2.3.5.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x accessHandoverIsSupportedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports the handover of a PDU session between 3GPP and untrusted non-3GPP access", done := true }
  broken := { nfType := "AMF", deed := "asks for the handover of the PDU session with Create SM Context", told := [("it is the AMF", true), ("the PDU session is handed over between 3GPP and untrusted non-3GPP access", true), ("the target AMF is in another network than the source AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessHandoverIsSupported.watch : Watch accessHandoverIsSupported where read := amfDeeds "access handover is supported"

/-- Where the target AMF is. -/
def targetAmfMayBeInEitherNetworkDuties : List StepDuty := [
  { deed := "is the target AMF in the visited network", cases := [["the PDU session is a home-routed one", "the PDU session is handed over between 3GPP and untrusted non-3GPP access"]] },
  { deed := "is the target AMF in the home network", cases := [["the PDU session is a home-routed one", "the PDU session is handed over between 3GPP and untrusted non-3GPP access", "the N3IWF is in the home network"]] }]
/-- For a home-routed PDU session, the target AMF may be in the visited network, or in the home network when the N3IWF is there. -/
abbrev targetAmfMayBeInEitherNetwork : Rule (AmfDeed "target amf may be in either network") where
  sources := [⟨"29.502", "5.2.2.3.5.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x targetAmfMayBeInEitherNetworkDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "is the target AMF in the visited network", told := [("the PDU session is a home-routed one", true), ("the PDU session is handed over between 3GPP and untrusted non-3GPP access", true)], done := true }
  broken := { nfType := "AMF", deed := "is the target AMF in the home network", told := [("the PDU session is a home-routed one", true), ("the PDU session is handed over between 3GPP and untrusted non-3GPP access", true), ("the N3IWF is in the home network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfMayBeInEitherNetwork.watch : Watch targetAmfMayBeInEitherNetwork where read := amfDeeds "target amf may be in either network"

/-- What the request and the refusal have. -/
def accessHandoverGivesTheTargetRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access"]], has := [([["anType"]], ["3GPP_ACCESS", "NON_3GPP_ACCESS"])] },
  { ops := [.updateContext], turn := .error, cases := [["the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access"]], has := [([["n1SmMsg"]], [])] }]
/-- To hand a PDU session over to the other access, the AMF sends the target access type in `anType`, 3GPP_ACCESS or NON_3GPP_ACCESS. When the SMF cannot go on, its refusal has N1 SM information that rejects the request of the UE. -/
abbrev accessHandoverGivesTheTarget : Rule (AmfSent "access handover gives the target") where
  sources := [⟨"29.502", "5.2.2.3.5.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x accessHandoverGivesTheTargetRows).isEmpty
  demands x := (stepsOf x accessHandoverGivesTheTargetRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"anType\":\"3GPP_ACCESS\"}", told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessHandoverGivesTheTarget.watch : Watch accessHandoverGivesTheTarget where read := amfMessages "access handover gives the target"

/-- What goes with this handover. -/
def accessHandoverKeepsTheVsmfDuties : List StepDuty := [
  { deed := "sets anType to the target access type", cases := [["it is the AMF", "the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access"]] },
  { deed := "uses the same V-SMF before and after the handover", cases := [["it is the AMF", "the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", "the PDU session is a roaming one"]] },
  { deed := "answers with an error 4xx or 5xx", cases := [["the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", "the SMF cannot hand the PDU session over to the target access"]] }]
/-- The access type that the AMF sends is that of the target access. The V-SMF stays the same in this handover. An SMF that cannot hand the PDU session over answers with an error. -/
abbrev accessHandoverKeepsTheVsmf : Rule (AmfDeed "access handover keeps the vsmf") where
  sources := [⟨"29.502", "5.2.2.3.5.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x accessHandoverKeepsTheVsmfDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sets anType to the target access type", told := [("it is the AMF", true), ("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)], done := true }
  broken := { nfType := "AMF", deed := "answers with an error 4xx or 5xx", told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true), ("the SMF cannot hand the PDU session over to the target access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessHandoverKeepsTheVsmf.watch : Watch accessHandoverKeepsTheVsmf where read := amfDeeds "access handover keeps the vsmf"

/-- What may come before the move. -/
def anchorMayControlTheAdmissionDuties : List StepDuty := [
  { deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", cases := [["the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access"]] }]
/-- The anchor SMF may have the admission to the slice controlled before the PDU session moves to the target access, that is before its N3 tunnel is established. -/
abbrev anchorMayControlTheAdmission : Rule (AmfDeed "anchor may control the admission") where
  sources := [⟨"29.502", "5.2.2.3.5.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorMayControlTheAdmissionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the AMF asks to hand the PDU session over to the other of 3GPP and untrusted non-3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorMayControlTheAdmission.watch : Watch anchorMayControlTheAdmission where read := amfDeeds "anchor may control the admission"

/-- What the request has. -/
def newAmfIntroducesItselfRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the new AMF tells that it has taken over the role of serving the UE"]], has := [([["servingNfId"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the new AMF tells that it has taken over the role of serving the UE", "the AMF supports a feature of 6.1.8"]], has := [([["supportedFeatures"]], [])] }]
/-- A new AMF that serves the UE sends its identity in `servingNfId`, and the features that it supports, when it supports one. -/
abbrev newAmfIntroducesItself : Rule (AmfSent "new amf introduces itself") where
  sources := [⟨"29.502", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x newAmfIntroducesItselfRows).isEmpty
  demands x := (stepsOf x newAmfIntroducesItselfRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", told := [("the new AMF tells that it has taken over the role of serving the UE", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the new AMF tells that it has taken over the role of serving the UE", true), ("the AMF supports a feature of 6.1.8", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfIntroducesItself.watch : Watch newAmfIntroducesItself where read := amfMessages "new amf introduces itself"

/-- When the new AMF does so. -/
def newAmfTellsTheSmfDuties : List StepDuty := [
  { deed := "tells the SMF with Update SM Context that it serves the UE now", cases := [["it is the new AMF", "23.501 or 23.502 requires to tell the SMF of the change of the AMF"]] },
  { deed := "sets servingNfId to the identity of the new serving AMF", cases := [["the new AMF tells that it has taken over the role of serving the UE"]] }]
/-- The new AMF tells the SMF that it has taken over the role of serving the UE where 23.501 or 23.502 asks for it, and gives its own identity. -/
abbrev newAmfTellsTheSmf : Rule (AmfDeed "new amf tells the smf") where
  sources := [⟨"29.502", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x newAmfTellsTheSmfDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "tells the SMF with Update SM Context that it serves the UE now", told := [("it is the new AMF", true), ("23.501 or 23.502 requires to tell the SMF of the change of the AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "sets servingNfId to the identity of the new serving AMF", told := [("the new AMF tells that it has taken over the role of serving the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfTellsTheSmf.watch : Watch newAmfTellsTheSmf where read := amfDeeds "new amf tells the smf"

/-- An option of the request. -/
def newAmfMayAskForMoreRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the new AMF tells that it has taken over the role of serving the UE"]], has := [([["upCnxState"]], ["ACTIVATING"])] }]
/-- In the same request the new AMF may ask to activate the user plane connection. -/
abbrev newAmfMayAskForMore : Rule (AmfSent "new amf may ask for more") where
  sources := [⟨"29.502", "5.2.2.3.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x newAmfMayAskForMoreRows).isEmpty
  demands x := (stepsOf x newAmfMayAskForMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"ACTIVATING\",\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", told := [("the new AMF tells that it has taken over the role of serving the UE", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the new AMF tells that it has taken over the role of serving the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfMayAskForMore.watch : Watch newAmfMayAskForMore where read := amfMessages "new amf may ask for more"

/-- What the answer has. -/
def newAmfIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the new AMF tells that it has taken over the role of serving the UE", "the SMF supports a feature of 6.1.8 for the SM context"]], asks := [(["supportedFeatures"], "")], has := [([["supportedFeatures"]], [])] },
  { ops := [.updateContext], turn := .success, cases := [["the new AMF tells that it has taken over the role of serving the UE", "the SMF fails to set up the user plane connection"]], asks := [(["upCnxState"], "ACTIVATING")], has := [([["upCnxState"]], ["DEACTIVATED"]), ([["cause"]], [])] },
  { ops := [.updateContext], turn := .success, cases := [["the new AMF tells that it has taken over the role of serving the UE", "the SMF can go on with the activation"]], asks := [(["upCnxState"], "ACTIVATING")], has := [([["upCnxState"]], ["ACTIVATING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] }]
/-- The answer to the new AMF has the features of the SMF when the request had some and the SMF supports one. When the request asked to activate the user plane connection and the SMF accepts the new AMF, the answer has the state DEACTIVATED and the cause of the failure if the connection cannot be set up, and otherwise the state ACTIVATING with N2 SM information that asks the access network for resources. -/
abbrev newAmfIsAnswered : Rule (AmfSent "new amf is answered") where
  sources := [⟨"29.502", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x newAmfIsAnsweredRows).isEmpty
  demands x := (stepsOf x newAmfIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"supportedFeatures\":\"1\"}" (asked := "{\"supportedFeatures\":\"1\"}"), told := [("the new AMF tells that it has taken over the role of serving the UE", true), ("the SMF supports a feature of 6.1.8 for the SM context", true)] }
  broken := { sent := sessionAnswer .updateContext 200 "" (asked := "{\"upCnxState\":\"ACTIVATING\"}"), told := [("the new AMF tells that it has taken over the role of serving the UE", true), ("the SMF can go on with the activation", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfIsAnswered.watch : Watch newAmfIsAnswered where read := amfMessages "new amf is answered"

/-- The N2 SM information of the three messages. -/
def movedFlowsAreNegotiatedRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_MOD_IND"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_MOD_CFM"])] },
  { ops := [.updateContext], turn := .error, cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_MOD_IND_FAIL"])] }]
/-- To have the PDU session modified as the NG-RAN indicates, such as when QoS flows go to a secondary node, the AMF sends the modify indication transfer of the NG-RAN. The answer has the modify confirm transfer when the SMF can switch the QoS flows, and the refusal the N2 SM information of an unsuccessful modify indication when it cannot. -/
abbrev movedFlowsAreNegotiated : Rule (AmfSent "moved flows are negotiated") where
  sources := [⟨"29.502", "5.2.2.3.7"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x movedFlowsAreNegotiatedRows).isEmpty
  demands x := (stepsOf x movedFlowsAreNegotiatedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_MOD_IND\"}", told := [("the AMF passes on what the NG-RAN indicates on the modification of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF passes on what the NG-RAN indicates on the modification of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedFlowsAreNegotiated.watch : Watch movedFlowsAreNegotiated where read := amfMessages "moved flows are negotiated"

/-- What the SMF does. -/
def movedFlowsAreListedDuties : List StepDuty := [
  { deed := "lists the QoS flows that were modified in the modify confirm transfer", cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session", "the SMF can switch the QoS flows of the PDU session"]] },
  { deed := "lists the QoS flows that could not be modified in the modify confirm transfer", cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session", "the SMF can switch the QoS flows of the PDU session", "QoS flows could not be modified"]] },
  { deed := "answers with an error 4xx or 5xx", cases := [["the AMF passes on what the NG-RAN indicates on the modification of the PDU session", "the SMF cannot switch the QoS flows of the PDU session"]] }]
/-- The confirmation lists the QoS flows that were modified, and those that could not be, if there are any. When the SMF cannot switch the QoS flows, it answers with an error. -/
abbrev movedFlowsAreListed : Rule (AmfDeed "moved flows are listed") where
  sources := [⟨"29.502", "5.2.2.3.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x movedFlowsAreListedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "lists the QoS flows that were modified in the modify confirm transfer", told := [("the AMF passes on what the NG-RAN indicates on the modification of the PDU session", true), ("the SMF can switch the QoS flows of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the AMF passes on what the NG-RAN indicates on the modification of the PDU session", true), ("the SMF cannot switch the QoS flows of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedFlowsAreListed.watch : Watch movedFlowsAreListed where read := amfDeeds "moved flows are listed"

/-! ## Handover to EPS -/

/-- When the AMF turns to the SMF. -/
def forwardingToEpsIsManagedDuties : List StepDuty := [
  { deed := "asks the SMF to set up the data forwarding tunnels", cases := [["the UE is handed over from 5GS to EPS over N26", "direct or indirect data forwarding applies"]] },
  { deed := "asks the SMF to remove the indirect data forwarding tunnels", cases := [["the UE is handed over from 5GS to EPS over N26", "indirect data forwarding tunnels were set up", "the handover is cancelled or failed"]] }]
/-- In a handover from 5GS to EPS over N26, the AMF asks the SMF to set up tunnels when direct or indirect data forwarding applies, and to remove the indirect ones when the handover is cancelled or failed. -/
abbrev forwardingToEpsIsManaged : Rule (AmfDeed "forwarding to eps is managed") where
  sources := [⟨"29.502", "5.2.2.3.9.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x forwardingToEpsIsManagedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to set up the data forwarding tunnels", told := [("the UE is handed over from 5GS to EPS over N26", true), ("direct or indirect data forwarding applies", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to remove the indirect data forwarding tunnels", told := [("the UE is handed over from 5GS to EPS over N26", true), ("indirect data forwarding tunnels were set up", true), ("the handover is cancelled or failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsIsManaged.watch : Watch forwardingToEpsIsManaged where read := amfDeeds "forwarding to eps is managed"

/-- When the AMF should leave it. -/
def forwardingToEpsShouldBePossibleDuties : List StepDuty := [
  { deed := "asks the SMF to set up the data forwarding tunnels", cases := [["the UE is handed over from 5GS to EPS over N26"]], fails := ["data forwarding is enabled"] },
  { deed := "asks the SMF to set up the data forwarding tunnels", cases := [["the UE is handed over from 5GS to EPS over N26"]], fails := ["the MME gave data forwarding tunnel endpoints for the PDN connection"] }]
/-- The AMF should not start the set-up of the tunnels when data forwarding is not enabled, or when the MME gave no tunnel endpoint for the PDN connection in its forward relocation response. -/
abbrev forwardingToEpsShouldBePossible : Rule (AmfDeed "forwarding to eps should be possible") where
  sources := [⟨"29.502", "5.2.2.3.9.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x forwardingToEpsShouldBePossibleDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "asks the SMF to set up the data forwarding tunnels", told := [("the UE is handed over from 5GS to EPS over N26", true), ("data forwarding is enabled", false)], done := false }
  broken := { nfType := "AMF", deed := "asks the SMF to set up the data forwarding tunnels", told := [("the UE is handed over from 5GS to EPS over N26", true), ("the MME gave data forwarding tunnel endpoints for the PDN connection", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsShouldBePossible.watch : Watch forwardingToEpsShouldBePossible where read := amfDeeds "forwarding to eps should be possible"

/-- What the request has. -/
def forwardingToEpsIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS"]], has := [([["dataForwarding"]], ["true"]), ([["epsBearerSetup"]], [])] }]
/-- To set up the tunnels, the AMF sends `dataForwarding` at true and the EPS bearer contexts that the MME gave. -/
abbrev forwardingToEpsIsAskedFor : Rule (AmfSent "forwarding to eps is asked for") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x forwardingToEpsIsAskedForRows).isEmpty
  demands x := (stepsOf x forwardingToEpsIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"dataForwarding\":true,\"epsBearerSetup\":[\"x\"]}", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsIsAskedFor.watch : Watch forwardingToEpsIsAskedFor where read := amfMessages "forwarding to eps is asked for"

/-- What the bearer contexts have. -/
def forwardingToEpsPassesTheEndpointsDuties : List StepDuty := [
  { deed := "gives the tunnel endpoints for forwarded downlink data that the MME sent, in the EPS bearer contexts", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS"]] }]
/-- The bearer contexts have the tunnel endpoints for forwarded downlink data, towards the target eNB for direct forwarding and towards the forwarding SGW for indirect forwarding. -/
abbrev forwardingToEpsPassesTheEndpoints : Rule (AmfDeed "forwarding to eps passes the endpoints") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x forwardingToEpsPassesTheEndpointsDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the tunnel endpoints for forwarded downlink data that the MME sent, in the EPS bearer contexts", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the tunnel endpoints for forwarded downlink data that the MME sent, in the EPS bearer contexts", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsPassesTheEndpoints.watch : Watch forwardingToEpsPassesTheEndpoints where read := amfDeeds "forwarding to eps passes the endpoints"

/-- What the answer has. -/
def forwardingToEpsIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .code 200, cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_CMD"])] }]
/-- The answer 200 has the handover command transfer as N2 SM information for the source access network. -/
abbrev forwardingToEpsIsAnswered : Rule (AmfSent "forwarding to eps is answered") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x forwardingToEpsIsAnsweredRows).isEmpty
  demands x := (stepsOf x forwardingToEpsIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"HANDOVER_CMD\"}", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsIsAnswered.watch : Watch forwardingToEpsIsAnswered where read := amfMessages "forwarding to eps is answered"

/-- What the SMF does. -/
def forwardingToEpsHasItsTunnelsDuties : List StepDuty := [
  { deed := "maps the EPS bearers for data forwarding to the QoS flows by the association of their identities", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "indirect forwarding of the downlink data applies"]] },
  { deed := "puts the address and the tunnel endpoint of the UPF and the QoS flows for data forwarding in the handover command transfer", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "indirect forwarding of the downlink data applies"]] },
  { deed := "puts the E-UTRAN tunnel information for each EPS bearer, as the MME gave it, in the handover command transfer", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "direct forwarding of the downlink data applies"]] },
  { deed := "answers with an error 4xx or 5xx", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "the SMF cannot go on with the request"]] }]
/-- For indirect forwarding, the SMF maps the EPS bearers to the QoS flows by the association of their identities, and the handover command transfer has the address and the tunnel endpoint of the UPF with the QoS flows for which data are forwarded. For direct forwarding it has the E-UTRAN tunnels for each EPS bearer that the MME gave. When the SMF cannot go on, it answers with an error. -/
abbrev forwardingToEpsHasItsTunnels : Rule (AmfDeed "forwarding to eps has its tunnels") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x forwardingToEpsHasItsTunnelsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "maps the EPS bearers for data forwarding to the QoS flows by the association of their identities", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("indirect forwarding of the downlink data applies", true)], done := true }
  broken := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("the SMF cannot go on with the request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingToEpsHasItsTunnels.watch : Watch forwardingToEpsHasItsTunnels where read := amfDeeds "forwarding to eps has its tunnels"

/-- The refusals, each with its case. -/
def forwardingWithoutEndpointIsRefusedCases : List StepRefusal := [
  { ops := [.updateContext], cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "no EPS bearer context of the request has an F-TEID for the forwarding of downlink data"]], code := 403, causes := ["NO_DATA_FORWARDING"] }]
/-- When no EPS bearer context of the request has a tunnel endpoint for forwarded downlink data, the SMF answers 403 with the cause NO_DATA_FORWARDING. -/
abbrev forwardingWithoutEndpointIsRefused : Rule (AmfSent "forwarding without endpoint is refused") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x forwardingWithoutEndpointIsRefusedCases).isEmpty
  demands x := (refusalsFor x forwardingWithoutEndpointIsRefusedCases).any (refusesSo x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"NO_DATA_FORWARDING\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("no EPS bearer context of the request has an F-TEID for the forwarding of downlink data", true)] }
  broken := { sent := sessionAnswer .updateContext 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("no EPS bearer context of the request has an F-TEID for the forwarding of downlink data", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingWithoutEndpointIsRefused.watch : Watch forwardingWithoutEndpointIsRefused where read := amfMessages "forwarding without endpoint is refused"

/-- What the AMF does. -/
def handoverGoesOnWithoutForwardingDuties : List StepDuty := [
  { deed := "goes on with the handover as if data forwarding was disabled", cases := [["the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", "the SMF answered with the cause NO_DATA_FORWARDING"]] }]
/-- After this refusal the AMF goes on with the handover as if data forwarding was disabled. -/
abbrev handoverGoesOnWithoutForwarding : Rule (AmfDeed "handover goes on without forwarding") where
  sources := [⟨"29.502", "5.2.2.3.9.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x handoverGoesOnWithoutForwardingDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "goes on with the handover as if data forwarding was disabled", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("the SMF answered with the cause NO_DATA_FORWARDING", true)], done := true }
  broken := { nfType := "AMF", deed := "goes on with the handover as if data forwarding was disabled", told := [("the AMF gives the data forwarding information of the MME for a handover from 5GS to EPS", true), ("the SMF answered with the cause NO_DATA_FORWARDING", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverGoesOnWithoutForwarding.watch : Watch handoverGoesOnWithoutForwarding where read := amfDeeds "handover goes on without forwarding"

/-- What the request has. -/
def endOfTheMoveToEpsIsToldRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up"]], has := [([["cause"]], ["HO_CANCEL"]), ([["dataForwarding"]], ["false"]), ([["epsBearerSetup"]], ["[]"])] },
  { ops := [.updateContext], turn := .request, cases := [["no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS"]], has := [([["cause"]], ["HO_FAILURE"]), ([["epsBearerSetup"]], ["[]"])] }]
/-- When the handover is cancelled after indirect tunnels were set up, the AMF sends the cause HO_CANCEL, `dataForwarding` at false and an empty list of EPS bearer contexts. When no resources could be assigned for the EPS bearers of any PDU session, it sends the cause HO_FAILURE and an empty list. -/
abbrev endOfTheMoveToEpsIsTold : Rule (AmfSent "end of the move to eps is told") where
  sources := [⟨"29.502", "5.2.2.3.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x endOfTheMoveToEpsIsToldRows).isEmpty
  demands x := (stepsOf x endOfTheMoveToEpsIsToldRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"cause\":\"HO_CANCEL\",\"dataForwarding\":false,\"epsBearerSetup\":[]}", told := [("the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfTheMoveToEpsIsTold.watch : Watch endOfTheMoveToEpsIsTold where read := amfMessages "end of the move to eps is told"

/-- What the request leaves out. -/
def failedMoveToEpsIsSilentOnForwardingRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS"]], has := [([["dataForwarding"]], [])] }]
/-- In this second case the request leaves `dataForwarding` out. -/
abbrev failedMoveToEpsIsSilentOnForwarding : Rule (AmfSent "failed move to eps is silent on forwarding") where
  sources := [⟨"29.502", "5.2.2.3.9.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x failedMoveToEpsIsSilentOnForwardingRows).isEmpty
  demands x := (stepsOf x failedMoveToEpsIsSilentOnForwardingRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .updateContext "{\"cause\":\"HO_FAILURE\",\"epsBearerSetup\":[]}", told := [("no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS", true)] }
  broken := { sent := sessionAsk .updateContext "{\"dataForwarding\":true}", told := [("no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedMoveToEpsIsSilentOnForwarding.watch : Watch failedMoveToEpsIsSilentOnForwarding where read := amfMessages "failed move to eps is silent on forwarding"

/-- What follows. -/
def endOfTheMoveToEpsIsCarriedOutDuties : List StepDuty := [
  { deed := "updates the SMF with the end of the handover to EPS", cases := [["it is the AMF", "the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up"], ["it is the AMF", "no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS"]] },
  { deed := "releases the resources prepared for the handover to EPS", cases := [["it is the SMF", "the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up"], ["it is the SMF", "no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS"]] },
  { deed := "goes on with the PDU session as if no handover had taken place", cases := [["it is the SMF", "the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up"], ["it is the SMF", "no resources could be assigned for the EPS bearers of any PDU session of the handover from 5GS to EPS"]] }]
/-- The AMF sends this update in both cases. The SMF then releases the resources prepared for the handover, and goes on with the PDU session as if there had been none. -/
abbrev endOfTheMoveToEpsIsCarriedOut : Rule (AmfDeed "end of the move to eps is carried out") where
  sources := [⟨"29.502", "5.2.2.3.9.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x endOfTheMoveToEpsIsCarriedOutDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "updates the SMF with the end of the handover to EPS", told := [("it is the AMF", true), ("the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up", true)], done := true }
  broken := { nfType := "AMF", deed := "goes on with the PDU session as if no handover had taken place", told := [("it is the SMF", true), ("the handover from 5GS to EPS is cancelled after indirect data forwarding tunnels were set up", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfTheMoveToEpsIsCarriedOut.watch : Watch endOfTheMoveToEpsIsCarriedOut where read := amfDeeds "end of the move to eps is carried out"

end FiveG.Smf
