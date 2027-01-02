import FiveG.Amf.ProceduresServices

/-! How the context of a UE moves from one AMF to another: what each of the two sends, and what it does before and after (29.518 5.2.2.2). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## Which operation, and how it is asked for -/

/-- The occasions of the operations. -/
def contextOperationsHaveTheirOccasionCases : List CommonDuty := [
  ⟨"asks the source AMF for the context of the UE with UEContextTransfer", [["it received a registration request with the 5G-GUTI of the UE", "the serving AMF has changed since the last registration"], ["the UE is authenticated, after an integrity check that failed"]]⟩,
  ⟨"tells the source AMF the status of the registration with RegistrationStatusUpdate", [["it asked the source AMF for the context of the UE before"]]⟩,
  ⟨"creates the context in the target AMF with CreateUEContext", [["an N2 handover is being prepared", "it cannot serve the UE and has selected a target AMF"]]⟩,
  ⟨"releases the context in the target AMF with ReleaseUEContext", [["it created the context in the target AMF for an N2 handover", "it received a handover cancel from the access network"]]⟩,
  ⟨"moves the context to the target AMF with RelocateUEContext", [["a handover from EPS to 5GS over N26 is going on", "the AMF is re-allocated"]]⟩,
  ⟨"has the target AMF release the context with CancelRelocateUEContext", [["a handover from EPS to 5GS over N26 is going on", "the AMF is re-allocated", "it received a forward cancel request from the source MME"]]⟩]
/-- An AMF uses each operation on the context of a UE on its occasion: UEContextTransfer to get the context from the AMF that served the UE before, when a registration request with a 5G-GUTI arrives and the serving AMF has changed, and again once the UE is authenticated after a failed integrity check; RegistrationStatusUpdate to tell this AMF how the registration ended; CreateUEContext when it cannot serve the UE of a handover and has selected a target AMF; ReleaseUEContext when the access network cancels this handover; RelocateUEContext in a handover from EPS with a change of the AMF; CancelRelocateUEContext when the source MME cancels that one. -/
abbrev contextOperationsHaveTheirOccasion : Rule (AmfDeed "context operations have their occasion") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue contextOperationsHaveTheirOccasionCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the source AMF for the context of the UE with UEContextTransfer", told := [("it received a registration request with the 5G-GUTI of the UE", true), ("the serving AMF has changed since the last registration", true)], done := true }
  broken := { nfType := "AMF", deed := "has the target AMF release the context with CancelRelocateUEContext", told := [("a handover from EPS to 5GS over N26 is going on", true), ("the AMF is re-allocated", true), ("it received a forward cancel request from the source MME", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextOperationsHaveTheirOccasion.watch : Watch contextOperationsHaveTheirOccasion where read := amfDeeds "context operations have their occasion"

/-- The operations of this rule. -/
def contextRequestsHaveTheirMethodAndUriOperations : List String := ["UEContextTransfer", "RegistrationStatusUpdate", "CreateUEContext", "ReleaseUEContext", "RelocateUEContext", "CancelRelocateUEContext"]
/-- A request on the context of a UE has the method and the URI of its operation (`commRows`): a PUT on the individual context to create it, and otherwise a POST on a custom operation of this context: `transfer`, `transfer-update`, `release`, `relocate` or `cancel-relocate`. -/
abbrev contextRequestsHaveTheirMethodAndUri : Rule (AmfSent "context requests have their method and uri") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.3.2"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩,
    ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.intent.any contextRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "UEContextTransfer" "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\"}", intent := some "UEContextTransfer" }
  broken := { sent := { procedureAsk "CancelRelocateUEContext" with request := { (procedureAsk "CancelRelocateUEContext").request with method := "HEAD" } }, intent := some "CancelRelocateUEContext" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextRequestsHaveTheirMethodAndUri.watch : Watch contextRequestsHaveTheirMethodAndUri where read := amfMessages "context requests have their method and uri"

/-- In the URI of UEContextTransfer and of RegistrationStatusUpdate the UE has its 5G-GUTI. Only when the context is asked for after an authentication that followed a failed integrity check is it the SUPI. -/
abbrev registrationNamesTheUeAsItsTargetKnowsIt : Rule (AmfSent "registration names the ue as its target knows it") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["UEContextTransfer", "RegistrationStatusUpdate"] && (ueContextIdIn x.request.path).isSome
  demands x := ueKindOf x == some (if x.procedureIn ["UEContextTransfer"] && (x.is "the UE is authenticated, after an integrity check that failed" || x.shows (["reason"], "MOBI_REG_UE_VALIDATED")) then "SUPI" else "5G-GUTI")
  respected := { sent := procedureAsk "UEContextTransfer" "{\"reason\":\"MOBI_REG_UE_VALIDATED\",\"accessType\":\"3GPP_ACCESS\"}" (ids := ["imsi-123450000000001"]), told := [("the UE is authenticated, after an integrity check that failed", true)] }
  broken := { sent := procedureAsk "RegistrationStatusUpdate" (ids := ["imsi-123450000000001"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationNamesTheUeAsItsTargetKnowsIt.watch : Watch registrationNamesTheUeAsItsTargetKnowsIt where read := amfMessages "registration names the ue as its target knows it"

/-- The attributes that each request has in all cases. -/
def contextRequestsHaveTheirContentContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 0, [[]], [], [], ["reason"], []⟩,
  ⟨"UEContextTransfer", 0, [[]], [], [], ["accessType"], []⟩,
  ⟨"RegistrationStatusUpdate", 0, [[]], [], [], ["transferStatus"], []⟩,
  ⟨"CreateUEContext", 0, [[]], [], [], ["ueContext"], []⟩,
  ⟨"CreateUEContext", 0, [[]], [], [], ["targetId"], []⟩,
  ⟨"CreateUEContext", 0, [[]], [], [], ["sourceToTargetData"], []⟩,
  ⟨"CreateUEContext", 0, [[]], [], [], ["pduSessionList"], []⟩,
  ⟨"CreateUEContext", 0, [[]], [], [], ["n2NotifyUri"], []⟩,
  ⟨"ReleaseUEContext", 0, [[]], [], [], ["ngapCause"], []⟩,
  ⟨"RelocateUEContext", 0, [[]], [], [], ["ueContext"], []⟩,
  ⟨"RelocateUEContext", 0, [[]], [], [], ["targetId"], []⟩,
  ⟨"RelocateUEContext", 0, [[]], [], [], ["sourceToTargetData"], []⟩,
  ⟨"RelocateUEContext", 0, [[]], [], [], ["forwardRelocationRequest"], []⟩,
  ⟨"CancelRelocateUEContext", 0, [[]], [], [], ["relocationCancelRequest"], []⟩]
/-- A request on the context of a UE has the mandatory attributes of its data type: the reason and the access type in UeContextTransferReqData; the status of the transfer in UeRegStatusUpdateReqData; the context, the target, the data from the source to the target and the PDU sessions in UeContextCreateData; the cause in UEContextRelease; the context, the target, these data and the forward relocation request in UeContextRelocateData; the relocation cancel request in UeContextCancelRelocateData. CreateUEContext also has the URI for the notification of N2 information. -/
abbrev contextRequestsHaveTheirContent : Rule (AmfSent "context requests have their content") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents contextRequestsHaveTheirContentContents).isEmpty
  demands x := (x.contents contextRequestsHaveTheirContentContents).all x.contains
  respected := { sent := procedureAsk "RegistrationStatusUpdate" "{\"transferStatus\":\"TRANSFERRED\"}" }
  broken := { sent := procedureAsk "CancelRelocateUEContext" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextRequestsHaveTheirContent.watch : Watch contextRequestsHaveTheirContent where read := amfMessages "context requests have their content"

/-- What a request for the context says of the registration. -/
def registrationIsToldToTheSourceContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 0, [["the transfer is triggered by an initial registration"], ["the transfer is triggered by a mobility registration"], ["the transfer is triggered by an initial registration for disaster roaming"], ["the transfer is triggered by a mobility registration for disaster roaming"]], [], [], ["reason"], ["INIT_REG", "MOBI_REG"]⟩,
  ⟨"UEContextTransfer", 0, [["the transfer is triggered by an initial registration"], ["the transfer is triggered by a mobility registration"], ["the transfer is triggered by an initial registration for disaster roaming"], ["the transfer is triggered by a mobility registration for disaster roaming"]], [], [], ["regRequest"], []⟩,
  ⟨"UEContextTransfer", 0, [["the UE is authenticated, after an integrity check that failed"]], [], [], ["reason"], ["MOBI_REG_UE_VALIDATED"]⟩]
/-- When an initial or a mobility registration, also one for disaster roaming, triggers the transfer of the context, the request has as its reason `INIT_REG` or `MOBI_REG`, and the registration request of the UE, protected in its integrity. After an authentication that followed a failed integrity check, its reason is `MOBI_REG_UE_VALIDATED`. -/
abbrev registrationIsToldToTheSource : Rule (AmfSent "registration is told to the source") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents registrationIsToldToTheSourceContents).isEmpty
  demands x := (x.contents registrationIsToldToTheSourceContents).all x.contains
  respected := { sent := procedureAsk "UEContextTransfer" "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\",\"regRequest\":{\"x\":1}}", told := [("the transfer is triggered by an initial registration", true)] }
  broken := { sent := procedureAsk "UEContextTransfer" (ids := ["imsi-123450000000001"]), told := [("the UE is authenticated, after an integrity check that failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationIsToldToTheSource.watch : Watch registrationIsToldToTheSource where read := amfMessages "registration is told to the source"

/-- What this request leaves out. -/
def validatedUeNeedsNoRegistrationRequestContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 0, [["the UE is authenticated, after an integrity check that failed"]], [], [], ["regRequest"], []⟩,
  ⟨"UEContextTransfer", 0, [[]], [(["reason"], "MOBI_REG_UE_VALIDATED")], [], ["regRequest"], []⟩]
/-- A request for the context after the authentication of the UE does not include the registration request. -/
abbrev validatedUeNeedsNoRegistrationRequest : Rule (AmfSent "validated ue needs no registration request") where
  sources := [⟨"29.518", "5.2.2.2.1.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents validatedUeNeedsNoRegistrationRequestContents).isEmpty
  demands x := (x.contents validatedUeNeedsNoRegistrationRequestContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "UEContextTransfer" "{\"reason\":\"MOBI_REG_UE_VALIDATED\",\"accessType\":\"3GPP_ACCESS\"}" (ids := ["imsi-123450000000001"]), told := [("the UE is authenticated, after an integrity check that failed", true)] }
  broken := { sent := procedureAsk "UEContextTransfer" "{\"reason\":\"MOBI_REG_UE_VALIDATED\",\"regRequest\":{\"x\":1}}" (ids := ["imsi-123450000000001"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validatedUeNeedsNoRegistrationRequest.watch : Watch validatedUeNeedsNoRegistrationRequest where read := amfMessages "validated ue needs no registration request"

/-! ## How the request is answered -/

/-- The code of each success. -/
def contextSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"UEContextTransfer", [[]], [], [200]⟩,
  ⟨"RegistrationStatusUpdate", [[]], [], [200]⟩,
  ⟨"CreateUEContext", [[]], [], [201]⟩,
  ⟨"RelocateUEContext", [[]], [], [201]⟩,
  ⟨"ReleaseUEContext", [[]], [], [204]⟩,
  ⟨"CancelRelocateUEContext", [[]], [], [204]⟩]
/-- An operation on the context of a UE that succeeds is answered with its code: 200 for a transfer and for the status of a registration, 201 for a creation and for a relocation, 204 for a release and for a cancelled relocation. -/
abbrev contextSuccessHasItsCode : Rule (AmfSent "context success has its code") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers contextSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers contextSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"x\":1}}" }
  broken := { sent := procedureAnswer "CancelRelocateUEContext" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextSuccessHasItsCode.watch : Watch contextSuccessHasItsCode where read := amfMessages "context success has its code"

/-- The content of each successful answer. -/
def contextAnswersHaveTheirContentContents : List ProcedureContent := [
  ⟨"CreateUEContext", 201, [[]], [], [], ["(header)", "location"], []⟩,
  ⟨"CreateUEContext", 201, [[]], [], [], ["ueContext"], []⟩,
  ⟨"CreateUEContext", 201, [[]], [], [], ["targetToSourceData"], []⟩,
  ⟨"CreateUEContext", 201, [[]], [], [], ["pduSessionList"], []⟩,
  ⟨"UEContextTransfer", 200, [[]], [], [], ["ueContext"], []⟩,
  ⟨"RegistrationStatusUpdate", 200, [[]], [], [], ["regStatusTransferComplete"], []⟩,
  ⟨"RelocateUEContext", 201, [[]], [], [], ["ueContext"], []⟩,
  ⟨"RelocateUEContext", 201, [[]], [], [], ["(header)", "location"], []⟩]
/-- The answer has what its data type requires: the context of the UE for a transfer, a creation and a relocation; with a creation also the data from the target to the source and the PDU sessions; and the confirmation of a status. An answer 201 has the URI of the new context in its Location header. -/
abbrev contextAnswersHaveTheirContent : Rule (AmfSent "context answers have their content") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents contextAnswersHaveTheirContentContents).isEmpty
  demands x := (x.contents contextAnswersHaveTheirContentContents).all x.contains
  respected := { sent := procedureAnswer "CreateUEContext" 201 "{\"ueContext\":{\"x\":1},\"targetToSourceData\":{\"x\":1},\"pduSessionList\":{\"x\":1}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "RelocateUEContext" 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextAnswersHaveTheirContent.watch : Watch contextAnswersHaveTheirContent where read := amfMessages "context answers have their content"

/-- The operations of this rule. -/
def releasedContextHasAnEmptyAnswerOperations : List String := ["ReleaseUEContext", "CancelRelocateUEContext"]
/-- The answer 204 to the release of a context, or to a cancelled relocation, has no content. -/
abbrev releasedContextHasAnEmptyAnswer : Rule (AmfSent "released context has an empty answer") where
  sources := [⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && x.status != 200 && x.procedureIn releasedContextHasAnEmptyAnswerOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "ReleaseUEContext" 204 }
  broken := { sent := procedureAnswer "CancelRelocateUEContext" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedContextHasAnEmptyAnswer.watch : Watch releasedContextHasAnEmptyAnswer where read := amfMessages "released context has an empty answer"

/-- The codes and the application errors of each operation, from the tables of 6.1.3.2. -/
def contextProcedureFailures : List ProcedureFailure := [
  commFailureRow .createContext "error",
  commFailureRow .transferContext,
  commFailureRow .updateRegistration,
  commFailureRow .releaseContext,
  commFailureRow .relocateContext,
  commFailureRow .cancelRelocation]
/-- An operation on the context of a UE that fails or is redirected is answered with a code that the table of its operation lists (`contextProcedureFailures`), or with an error code that 29.500 makes mandatory for the method, which a note under each of these tables keeps. -/
abbrev contextFailureHasAListedCode : Rule (AmfSent "context failure has alisted code") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.3.2"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures contextProcedureFailures).isEmpty
  demands x := (x.failures contextProcedureFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"HANDOVER_FAILURE\"}}" }
  broken := { sent := procedureAnswer "CancelRelocateUEContext" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextFailureHasAListedCode.watch : Watch contextFailureHasAListedCode where read := amfMessages "context failure has alisted code"

/-- An answer 4xx or 5xx has problem details. Where the table of the operation has application errors for the code, their cause is one of these, or one that 29.500 has for this code. For CreateUEContext the problem details stand in `error` of a UeContextCreateError. -/
abbrev contextFailureIsExplained : Rule (AmfSent "context failure is explained") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.3.2"⟩, ⟨"29.518", "5.2.2.2.4.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩, ⟨"29.518", "5.2.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures contextProcedureFailures).isEmpty
  demands x := (x.failures contextProcedureFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"HANDOVER_FAILURE\"}}" }
  broken := { sent := procedureAnswer "CancelRelocateUEContext" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextFailureIsExplained.watch : Watch contextFailureIsExplained where read := amfMessages "context failure is explained"

/-- When no PDU session of the handover could be prepared, such as when the SMF did not answer in time, the refusal of CreateUEContext has the cause `HANDOVER_FAILURE` in `error`. -/
abbrev failedHandoverHasItsCause : Rule (AmfSent "failed handover has its cause") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && x.is "all the PDU sessions failed" && x.procedureIn ["CreateUEContext"]
  demands x := x.shows (["error", "cause"], "HANDOVER_FAILURE")
  respected := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"HANDOVER_FAILURE\"}}", told := [("all the PDU sessions failed", true)] }
  broken := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"UNSPECIFIED\"}}", told := [("all the PDU sessions failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedHandoverHasItsCause.watch : Watch failedHandoverHasItsCause where read := amfMessages "failed handover has its cause"

/-- The refusal of CreateUEContext has the NGAP cause when there is one. It has the failure container from the target to the source when the target NG-RAN sent it and the source AMF supports the feature NPN. -/
abbrev refusedHandoverTellsWhatTheRanSaid : Rule (AmfSent "refused handover tells what the ran said") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && (x.is "an NGAP cause is available" || x.holds [["the target NG-RAN sent a failure container for the source", "the source AMF supports the feature NPN"]]) && x.procedureIn ["CreateUEContext"]
  demands x := (!x.is "an NGAP cause is available" || x.shows (["ngapCause"], "")) && (!x.holds [["the target NG-RAN sent a failure container for the source", "the source AMF supports the feature NPN"]] || x.shows (["targetToSourceFailureData"], ""))
  respected := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"HANDOVER_FAILURE\"},\"ngapCause\":{\"group\":0,\"value\":1}}", told := [("an NGAP cause is available", true)] }
  broken := { sent := procedureAnswer "CreateUEContext" 403 "{\"error\":{\"cause\":\"HANDOVER_FAILURE\"}}", told := [("the target NG-RAN sent a failure container for the source", true), ("the source AMF supports the feature NPN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedHandoverTellsWhatTheRanSaid.watch : Watch refusedHandoverTellsWhatTheRanSaid where read := amfMessages "refused handover tells what the ran said"

/-! ## What the context contains -/

/-- Where the trace data stand. -/
def contextHasItsTraceDataContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 200, [["a trace based on signalling is active"]], [], [], ["ueContext", "traceData"], []⟩,
  ⟨"CreateUEContext", 0, [["a trace based on signalling is active"]], [], [], ["ueContext", "traceData"], []⟩,
  ⟨"RelocateUEContext", 0, [["a trace based on signalling is active"]], [], [], ["ueContext", "traceData"], []⟩]
/-- The context that is transferred, created or relocated has the parameters of the trace when a trace based on signalling is active. -/
abbrev contextHasItsTraceData : Rule (AmfSent "context has its trace data") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents contextHasItsTraceDataContents).isEmpty
  demands x := (x.contents contextHasItsTraceDataContents).all x.contains
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"traceData\":{\"x\":1}}}", told := [("a trace based on signalling is active", true)] }
  broken := { sent := procedureAsk "RelocateUEContext", told := [("a trace based on signalling is active", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsTraceData.watch : Watch contextHasItsTraceData where read := amfMessages "context has its trace data"

/-- Where the subscriptions stand. -/
def contextHasItsSubscriptionsContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 200, [["the source AMF has analytics subscriptions for the UE", "both AMFs support the feature ASUC"]], [], [], ["ueContext", "analyticsSubscriptionList"], []⟩,
  ⟨"CreateUEContext", 0, [["the source AMF has analytics subscriptions for the UE", "both AMFs support the feature ASUC"]], [], [], ["ueContext", "analyticsSubscriptionList"], []⟩,
  ⟨"UEContextTransfer", 200, [["a consumer has subscribed to events of this UE"], ["a consumer has subscribed to events of a group of the UE"]], [], [], ["ueContext", "eventSubscriptionList"], []⟩,
  ⟨"CreateUEContext", 0, [["a consumer has subscribed to events of this UE"], ["a consumer has subscribed to events of a group of the UE"]], [], [], ["ueContext", "eventSubscriptionList"], []⟩]
/-- The context that is transferred or created has the analytics subscriptions when the source AMF created some at an NWDAF for the UE and both AMFs support the feature ASUC, and the event subscriptions when a consumer subscribed to events of this UE or of a group to which it belongs. -/
abbrev contextHasItsSubscriptions : Rule (AmfSent "context has its subscriptions") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents contextHasItsSubscriptionsContents).isEmpty
  demands x := (x.contents contextHasItsSubscriptionsContents).all x.contains
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"analyticsSubscriptionList\":{\"x\":1}}}", told := [("the source AMF has analytics subscriptions for the UE", true), ("both AMFs support the feature ASUC", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("a consumer has subscribed to events of this UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsSubscriptions.watch : Watch contextHasItsSubscriptions where read := amfMessages "context has its subscriptions"

/-- Where the policies stand. -/
def contextHasItsPoliciesContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 200, [["the AM policy indicator is received, with the value true"]], [], [], ["ueContext", "amPolicyInd"], ["true"]⟩,
  ⟨"CreateUEContext", 0, [["the AM policy indicator is received, with the value true"]], [], [], ["ueContext", "amPolicyInd"], ["true"]⟩,
  ⟨"UEContextTransfer", 200, [["the AM policy indicator is received, with the value false"]], [], [], ["ueContext", "amPolicyInd"], ["false"]⟩,
  ⟨"CreateUEContext", 0, [["the AM policy indicator is received, with the value false"]], [], [], ["ueContext", "amPolicyInd"], ["false"]⟩,
  ⟨"UEContextTransfer", 200, [["the UE policy indicator is received, with the value true"]], [], [], ["ueContext", "uePolicyInd"], ["true"]⟩,
  ⟨"CreateUEContext", 0, [["the UE policy indicator is received, with the value true"]], [], [], ["ueContext", "uePolicyInd"], ["true"]⟩,
  ⟨"UEContextTransfer", 200, [["the UE policy indicator is received, with the value false"]], [], [], ["ueContext", "uePolicyInd"], ["false"]⟩,
  ⟨"CreateUEContext", 0, [["the UE policy indicator is received, with the value false"]], [], [], ["ueContext", "uePolicyInd"], ["false"]⟩,
  ⟨"UEContextTransfer", 200, [["the UE sent a policy container, and the source AMF stored it"]], [], [], ["ueContext", "uePolicyContainer"], []⟩,
  ⟨"CreateUEContext", 0, [["the UE sent a policy container, and the source AMF stored it"]], [], [], ["ueContext", "uePolicyContainer"], []⟩,
  ⟨"UEContextTransfer", 200, [["the PCF sent access and mobility policy information"], ["the PCF configured timers to deregister inactive slices"]], [], [], ["ueContext", "amPolicyInfoContainer"], []⟩,
  ⟨"CreateUEContext", 0, [["the PCF sent access and mobility policy information"], ["the PCF configured timers to deregister inactive slices"]], [], [], ["ueContext", "amPolicyInfoContainer"], []⟩]
/-- The context that is transferred or created has what the source AMF knows of the policies: the indicators on the AM and the UE policy association with the values that it received, the policy container that the UE sent and that it stored, the access and mobility policy information of the PCF, and in `amPolicyInfoContainer` also the values that the PCF configured for the timers that deregister inactive slices. -/
abbrev contextHasItsPolicies : Rule (AmfSent "context has its policies") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents contextHasItsPoliciesContents).isEmpty
  demands x := (x.contents contextHasItsPoliciesContents).all x.contains
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"amPolicyInd\":true}}", told := [("the AM policy indicator is received, with the value true", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("the PCF sent access and mobility policy information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsPolicies.watch : Watch contextHasItsPolicies where read := amfMessages "context has its policies"

/-- Where the onboarding and the timers stand. -/
def contextHasItsOnboardingAndTimersContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 200, [["the UE is registered for onboarding in an SNPN"]], [], [], ["ueContext", "snpnOnboardInd"], ["true"]⟩,
  ⟨"CreateUEContext", 0, [["the UE is registered for onboarding in an SNPN"]], [], [], ["ueContext", "snpnOnboardInd"], ["true"]⟩,
  ⟨"UEContextTransfer", 200, [["timers to deregister inactive slices of the UE are running"]], [], [], ["ueContext", "mmContextList", "*", "deregInactTimerList"], []⟩,
  ⟨"CreateUEContext", 0, [["timers to deregister inactive slices of the UE are running"]], [], [], ["ueContext", "mmContextList", "*", "deregInactTimerList"], []⟩]
/-- The context that is transferred or created says that the UE is registered for onboarding in an SNPN when it is, and has the timers that run to deregister inactive slices, such as when they expire. -/
abbrev contextHasItsOnboardingAndTimers : Rule (AmfSent "context has its onboarding and timers") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents contextHasItsOnboardingAndTimersContents).isEmpty
  demands x := (x.contents contextHasItsOnboardingAndTimersContents).all x.contains
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"snpnOnboardInd\":true}}", told := [("the UE is registered for onboarding in an SNPN", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("timers to deregister inactive slices of the UE are running", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsOnboardingAndTimers.watch : Watch contextHasItsOnboardingAndTimers where read := amfMessages "context has its onboarding and timers"

/-- Where the data for SRVCC stand. -/
def srvccDataAreInTheRequestContents : List ProcedureContent := [
  ⟨"CreateUEContext", 0, [["the UE supports 5G-SRVCC", "the Mobile Station Classmark 2 is available"]], [], [], ["ueContext", "msClassmark2"], []⟩,
  ⟨"CreateUEContext", 0, [["the UE supports 5G-SRVCC", "the STN-SR is available"]], [], [], ["ueContext", "stnSr"], []⟩,
  ⟨"CreateUEContext", 0, [["the UE supports 5G-SRVCC", "the C-MSISDN is available"]], [], [], ["ueContext", "cMsisdn"], []⟩,
  ⟨"CreateUEContext", 0, [["the UE supports 5G-SRVCC", "the list of supported codecs is available"]], [], [], ["ueContext", "supportedCodecList"], []⟩]
/-- For a UE that supports 5G-SRVCC, CreateUEContext has the classmark 2, the STN-SR, the C-MSISDN and the list of codecs, each when it is available. -/
abbrev srvccDataAreInTheRequest : Rule (AmfSent "srvcc data are in the request") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents srvccDataAreInTheRequestContents).isEmpty
  demands x := (x.contents srvccDataAreInTheRequestContents).all x.contains
  respected := { sent := procedureAsk "CreateUEContext" "{\"ueContext\":{\"msClassmark2\":{\"x\":1}},\"targetId\":{\"x\":1},\"sourceToTargetData\":{\"x\":1},\"pduSessionList\":{\"x\":1},\"n2NotifyUri\":\"http://smf1.example.com/n\"}", told := [("the UE supports 5G-SRVCC", true), ("the Mobile Station Classmark 2 is available", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("the UE supports 5G-SRVCC", true), ("the list of supported codecs is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srvccDataAreInTheRequest.watch : Watch srvccDataAreInTheRequest where read := amfMessages "srvcc data are in the request"

/-- The occasion to store. -/
def policyInformationIsStoredCases : List CommonDuty := [
  ⟨"stores the access and mobility policy information in the UE context", [["it received this information from the PCF"]]⟩]
/-- An AMF that receives access and mobility policy information from the PCF, such as when a slice is replaced, stores it in the context of the UE. -/
abbrev policyInformationIsStored : Rule (AmfDeed "policy information is stored") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue policyInformationIsStoredCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "stores the access and mobility policy information in the UE context", told := [("it received this information from the PCF", true)], done := true }
  broken := { nfType := "AMF", deed := "stores the access and mobility policy information in the UE context", told := [("it received this information from the PCF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyInformationIsStored.watch : Watch policyInformationIsStored where read := amfDeeds "policy information is stored"

/-! ## Which parts of the context move -/

/-- When the context is transferred because of an initial registration, the answer has no PDU session context of the access type that the request names. -/
abbrev askedAccessHasNoSessionsAtInitialRegistration : Rule (AmfSent "asked access has no sessions at initial registration") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 200 && x.asked (["reason"], "INIT_REG") && x.procedureIn ["UEContextTransfer"]
  demands x := !((placesIn ["ueContext", "sessionContextList", "*", "accessType"] x.json).filterMap Json.string?).any fun t => x.asked (["accessType"], t)
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"sessionContextList\":[{\"accessType\":\"NON_3GPP_ACCESS\"}]}}" (asked := "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\"}") }
  broken := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"sessionContextList\":[{\"accessType\":\"3GPP_ACCESS\"}]}}" (asked := "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def askedAccessHasNoSessionsAtInitialRegistration.watch : Watch askedAccessHasNoSessionsAtInitialRegistration where read := amfMessages "asked access has no sessions at initial registration"

/-- The parts that the source AMF gives. -/
def contextMovesWithItsPartsCases : List CommonDuty := [
  ⟨"gives the PDU session contexts of the access type that the request does not name", [["the reason of the transfer is INIT_REG", "the UE is registered over this other access type", "the source AMF has not found that the N2 interface cannot be relocated to the target AMF"]]⟩,
  ⟨"gives the MM and PDU session contexts that it has", [["the reason of the transfer is MOBI_REG", "the UE is registered over one access type only"], ["the reason of the transfer is MOBI_REG", "the source AMF has not found that the N2 interface cannot be relocated to the target AMF"]]⟩,
  ⟨"gives the contexts of both access types", [["the reason of the transfer is MOBI_REG", "the UE is registered over both access types", "the target PLMN is the source PLMN"], ["an N2 handover to another AMF is being prepared", "the UE is registered over both access types", "the target PLMN is the source PLMN"]]⟩,
  ⟨"gives the contexts of 3GPP access and none of non-3GPP access", [["the reason of the transfer is MOBI_REG", "the UE is registered over both access types", "the N2 interface for non-3GPP access cannot be relocated to the target AMF"], ["an N2 handover to another AMF is being prepared", "the N2 interface for non-3GPP access cannot be relocated to the target AMF"]]⟩,
  ⟨"gives the available PDU session contexts", [["the reason of the transfer is MOBI_REG_UE_VALIDATED"]]⟩]
/-- Which parts of the context the source AMF gives. At an initial registration, the PDU session contexts of the other access type over which the UE is registered, unless it found that the N2 interface for non-3GPP access cannot move to the target AMF. At a mobility registration, when the UE is registered over one access type or the N2 interface can move, the MM and PDU session contexts that it has. At a mobility registration and in a handover, for a UE that is registered over both access types: those of both when the target PLMN is that of the source, and those of 3GPP access alone when it found that the N2 interface for non-3GPP access cannot move. After an authentication that followed a failed integrity check, the available PDU session contexts. -/
abbrev contextMovesWithItsParts : Rule (AmfDeed "context moves with its parts") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.1.2"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue contextMovesWithItsPartsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the PDU session contexts of the access type that the request does not name", told := [("the reason of the transfer is INIT_REG", true), ("the UE is registered over this other access type", true), ("the source AMF has not found that the N2 interface cannot be relocated to the target AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the available PDU session contexts", told := [("the reason of the transfer is MOBI_REG_UE_VALIDATED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMovesWithItsParts.watch : Watch contextMovesWithItsParts where read := amfDeeds "context moves with its parts"

/-- The case in which the SUPI is enough. -/
def theSupiMayBeAllThatIsGivenCases : List CommonDuty := [
  ⟨"gives a context with the SUPI alone", [["the reason of the transfer is INIT_REG", "the UE is registered at the source AMF over a different access type", "the N2 interface cannot be relocated to the target AMF, by its PLMN"]]⟩]
/-- At an initial registration, the source AMF may give a context with the SUPI alone when the UE is registered at it over another access type and the PLMN of the target AMF shows that the N2 interface cannot move there. -/
abbrev theSupiMayBeAllThatIsGiven : Rule (AmfDeed "the supi may be all that is given") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue theSupiMayBeAllThatIsGivenCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives a context with the SUPI alone", told := [("the reason of the transfer is INIT_REG", true), ("the UE is registered at the source AMF over a different access type", true), ("the N2 interface cannot be relocated to the target AMF, by its PLMN", true)], done := true }
  broken := { nfType := "AMF", deed := "gives a context with the SUPI alone", told := [("the reason of the transfer is INIT_REG", true), ("the UE is registered at the source AMF over a different access type", true), ("the N2 interface cannot be relocated to the target AMF, by its PLMN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def theSupiMayBeAllThatIsGiven.watch : Watch theSupiMayBeAllThatIsGiven where read := amfDeeds "the supi may be all that is given"

/-- The cases in which the SUPI is not enough. -/
def moreThanTheSupiIsGivenCases : List CommonDuty := [
  ⟨"gives a context with the SUPI alone", [["the reason of the transfer is INIT_REG", "the source AMF has not found that the N2 interface cannot be relocated to the target AMF"], ["the reason of the transfer is INIT_REG", "the UE is registered at the source AMF over no different access type"], ["the reason of the transfer is MOBI_REG"]]⟩]
/-- The source AMF does not give the SUPI alone when it has not found that the N2 interface cannot move to the target AMF, when the UE is registered over no other access type, or when the transfer is for a mobility registration. -/
abbrev moreThanTheSupiIsGiven : Rule (AmfDeed "more than the supi is given") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue moreThanTheSupiIsGivenCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "gives a context with the SUPI alone", told := [("the reason of the transfer is INIT_REG", true), ("the source AMF has not found that the N2 interface cannot be relocated to the target AMF", true)], done := false }
  broken := { nfType := "AMF", deed := "gives a context with the SUPI alone", told := [("the reason of the transfer is INIT_REG", true), ("the source AMF has not found that the N2 interface cannot be relocated to the target AMF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moreThanTheSupiIsGiven.watch : Watch moreThanTheSupiIsGiven where read := amfDeeds "more than the supi is given"

/-- What this context leaves out. -/
def validatedContextHasNoSeafContents : List ProcedureContent := [
  ⟨"UEContextTransfer", 200, [[]], [], [(["reason"], "MOBI_REG_UE_VALIDATED")], ["ueContext", "seafData"], []⟩]
/-- The context that is given after the authentication of the UE has no SEAF data. -/
abbrev validatedContextHasNoSeaf : Rule (AmfSent "validated context has no seaf") where
  sources := [⟨"29.518", "5.2.2.2.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents validatedContextHasNoSeafContents).isEmpty
  demands x := (x.contents validatedContextHasNoSeafContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"x\":1}}" (asked := "{\"reason\":\"MOBI_REG_UE_VALIDATED\"}") }
  broken := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{\"seafData\":{\"x\":1}}}" (asked := "{\"reason\":\"MOBI_REG_UE_VALIDATED\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validatedContextHasNoSeaf.watch : Watch validatedContextHasNoSeaf where read := amfMessages "validated context has no seaf"

/-- When there is no check. -/
def validatedUeIsNotCheckedAgainCases : List CommonDuty := [
  ⟨"checks the integrity of the registration request", [["the reason of the transfer is MOBI_REG_UE_VALIDATED"]]⟩]
/-- The source AMF does not check the integrity when the context is asked for after the authentication of the UE. -/
abbrev validatedUeIsNotCheckedAgain : Rule (AmfDeed "validated ue is not checked again") where
  sources := [⟨"29.518", "5.2.2.2.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue validatedUeIsNotCheckedAgainCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "checks the integrity of the registration request", told := [("the reason of the transfer is MOBI_REG_UE_VALIDATED", true)], done := false }
  broken := { nfType := "AMF", deed := "checks the integrity of the registration request", told := [("the reason of the transfer is MOBI_REG_UE_VALIDATED", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validatedUeIsNotCheckedAgain.watch : Watch validatedUeIsNotCheckedAgain where read := amfDeeds "validated ue is not checked again"

/-! ## What the target makes of the context -/

/-- The steps of the trace. -/
def traceGoesOnCases : List CommonDuty := [
  ⟨"starts the trace with the parameters received", [["the context received has trace data"]]⟩,
  ⟨"replaces the trace requirements of the other AMF by those of the UDM", [["the context received has trace data", "it received subscription data with trace requirements from the UDM"]]⟩]
/-- The AMF that received trace data in the context starts the trace with them. Once the subscription data are there, what the UDM asks for the trace takes the place of what the other AMF gave. -/
abbrev traceGoesOn : Rule (AmfDeed "trace goes on") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩, ⟨"29.518", "5.2.2.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue traceGoesOnCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "starts the trace with the parameters received", told := [("the context received has trace data", true)], done := true }
  broken := { nfType := "AMF", deed := "replaces the trace requirements of the other AMF by those of the UDM", told := [("the context received has trace data", true), ("it received subscription data with trace requirements from the UDM", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceGoesOn.watch : Watch traceGoesOn where read := amfDeeds "trace goes on"

/-- When they can be taken over. -/
def analyticsMayBeTakenOverCases : List CommonDuty := [
  ⟨"takes over the analytics subscriptions", [["the context received has analytics subscriptions"]]⟩]
/-- The target AMF may take over the analytics subscriptions that came with the context. -/
abbrev analyticsMayBeTakenOver : Rule (AmfDeed "analytics may be taken over") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue analyticsMayBeTakenOverCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes over the analytics subscriptions", told := [("the context received has analytics subscriptions", true)], done := true }
  broken := { nfType := "AMF", deed := "takes over the analytics subscriptions", told := [("the context received has analytics subscriptions", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def analyticsMayBeTakenOver.watch : Watch analyticsMayBeTakenOver where read := amfDeeds "analytics may be taken over"

/-- Where the list stands. -/
def analyticsNotTakenOverAreListedContents : List ProcedureContent := [
  ⟨"RegistrationStatusUpdate", 0, [["the target AMF received analytics subscriptions", "it does not take over some of them"]], [], [], ["analyticsNotUsedList"], []⟩,
  ⟨"CreateUEContext", 201, [["the target AMF received analytics subscriptions", "it does not take over some of them"]], [], [], ["analyticsNotUsedList"], []⟩]
/-- The target AMF lists in `analyticsNotUsedList` the analytics subscriptions that it received and does not take over: when it tells the status of the registration, and when it answers CreateUEContext. -/
abbrev analyticsNotTakenOverAreListed : Rule (AmfSent "analytics not taken over are listed") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents analyticsNotTakenOverAreListedContents).isEmpty
  demands x := (x.contents analyticsNotTakenOverAreListedContents).all x.contains
  respected := { sent := procedureAsk "RegistrationStatusUpdate" "{\"transferStatus\":\"TRANSFERRED\",\"analyticsNotUsedList\":{\"x\":1}}", told := [("the target AMF received analytics subscriptions", true), ("it does not take over some of them", true)] }
  broken := { sent := procedureAnswer "CreateUEContext" 201, told := [("the target AMF received analytics subscriptions", true), ("it does not take over some of them", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def analyticsNotTakenOverAreListed.watch : Watch analyticsNotTakenOverAreListed where read := amfMessages "analytics not taken over are listed"

/-- When they end. -/
def unusedAnalyticsShouldEndCases : List CommonDuty := [
  ⟨"unsubscribes from the analytics subscriptions in analyticsNotUsedList", [["it received this list with the status of a registration"]]⟩]
/-- After a registration, the source AMF should end the analytics subscriptions of the UE that the target AMF lists as not used. -/
abbrev unusedAnalyticsShouldEnd : Rule (AmfDeed "unused analytics should end") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unusedAnalyticsShouldEndCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "unsubscribes from the analytics subscriptions in analyticsNotUsedList", told := [("it received this list with the status of a registration", true)], done := true }
  broken := { nfType := "AMF", deed := "unsubscribes from the analytics subscriptions in analyticsNotUsedList", told := [("it received this list with the status of a registration", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedAnalyticsShouldEnd.watch : Watch unusedAnalyticsShouldEnd where read := amfDeeds "unused analytics should end"

/-- When they may end. -/
def unusedAnalyticsMayEndCases : List CommonDuty := [
  ⟨"unsubscribes from the analytics subscriptions in analyticsNotUsedList", [["it received this list in the answer to CreateUEContext"]]⟩]
/-- After CreateUEContext, the source AMF may end the analytics subscriptions of the UE that the target AMF lists as not used. -/
abbrev unusedAnalyticsMayEnd : Rule (AmfDeed "unused analytics may end") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unusedAnalyticsMayEndCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "unsubscribes from the analytics subscriptions in analyticsNotUsedList", told := [("it received this list in the answer to CreateUEContext", true)], done := true }
  broken := { nfType := "AMF", deed := "unsubscribes from the analytics subscriptions in analyticsNotUsedList", told := [("it received this list in the answer to CreateUEContext", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedAnalyticsMayEnd.watch : Watch unusedAnalyticsMayEnd where read := amfDeeds "unused analytics may end"

/-- What is done with the event subscriptions. -/
def movedEventSubscriptionsAreCreatedCases : List CommonDuty := [
  ⟨"creates event subscriptions for the events of the UE", [["the context received has subscriptions to events of this UE"]]⟩,
  ⟨"creates an event subscription for the group", [["the context received has a subscription to events of a group", "it has no subscription with this group identity, subsChangeNotifyUri and subsChangeNotifyCorrelationId"]]⟩,
  ⟨"takes into account the event details of the single UE in the group", [["the context received has a subscription to events of a group"]]⟩,
  ⟨"allocates a new subscription identity", [["it created an event subscription from a context received", "a new subscription identity is necessary"]]⟩,
  ⟨"sends the new subscription identity and the notification correlation identity for its change to the notification endpoint", [["it created an event subscription from a context received", "it allocated a new subscription identity"]]⟩]
/-- The target AMF creates the event subscriptions that came with the context: those to events of this UE, and one for a group when it has none with the same group identity, URI and correlation identity for the change of the subscription. It takes into account what the context says of this UE within the group, such as how many reports are left. For each subscription created it allocates a new identity if one is needed, and sends an allocated identity to the notification endpoint, with the correlation identity for the change. -/
abbrev movedEventSubscriptionsAreCreated : Rule (AmfDeed "moved event subscriptions are created") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue movedEventSubscriptionsAreCreatedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "creates event subscriptions for the events of the UE", told := [("the context received has subscriptions to events of this UE", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the new subscription identity and the notification correlation identity for its change to the notification endpoint", told := [("it created an event subscription from a context received", true), ("it allocated a new subscription identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedEventSubscriptionsAreCreated.watch : Watch movedEventSubscriptionsAreCreated where read := amfDeeds "moved event subscriptions are created"

/-- When there is one already. -/
def groupIsNotSubscribedTwiceCases : List CommonDuty := [
  ⟨"creates an event subscription for the group", [["the context received has a subscription to events of a group", "it has a subscription with this group identity, subsChangeNotifyUri and subsChangeNotifyCorrelationId"]]⟩]
/-- The target AMF creates no event subscription for a group when it has one already with the same group identity, URI and correlation identity for the change of the subscription. -/
abbrev groupIsNotSubscribedTwice : Rule (AmfDeed "group is not subscribed twice") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue groupIsNotSubscribedTwiceCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "creates an event subscription for the group", told := [("the context received has a subscription to events of a group", true), ("it has a subscription with this group identity, subsChangeNotifyUri and subsChangeNotifyCorrelationId", true)], done := false }
  broken := { nfType := "AMF", deed := "creates an event subscription for the group", told := [("the context received has a subscription to events of a group", true), ("it has a subscription with this group identity, subsChangeNotifyUri and subsChangeNotifyCorrelationId", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIsNotSubscribedTwice.watch : Watch groupIsNotSubscribedTwice where read := amfDeeds "group is not subscribed twice"

/-- What the details are. -/
def groupDetailsFitTheUeCases : List CommonDuty := [
  ⟨"gives the event details that apply to this UE in the group", [["it puts a subscription to events of a group in the context"]]⟩]
/-- When the source AMF gives a subscription to events of a group, its event details are those that concern this UE within the group, such as the number of reports. -/
abbrev groupDetailsFitTheUe : Rule (AmfDeed "group details fit the ue") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue groupDetailsFitTheUeCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the event details that apply to this UE in the group", told := [("it puts a subscription to events of a group in the context", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the event details that apply to this UE in the group", told := [("it puts a subscription to events of a group in the context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupDetailsFitTheUe.watch : Watch groupDetailsFitTheUe where read := amfDeeds "group details fit the ue"

/-- When this is possible. -/
def eventsMayBeSynchronizedWithTheUdmCases : List CommonDuty := [
  ⟨"starts the synchronization of event subscriptions with the UDM", [["it got the context in a mobility registration from EPS to 5GS over N26", "the target AMF and the UDM support the feature ESSYNC"]]⟩]
/-- When the context comes from the old AMF in a mobility registration from EPS over N26, the target AMF may also start to synchronize the event subscriptions with the UDM (5.3.2.4.2), if both of them support the feature ESSYNC. -/
abbrev eventsMayBeSynchronizedWithTheUdm : Rule (AmfDeed "events may be synchronized with the udm") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue eventsMayBeSynchronizedWithTheUdmCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "starts the synchronization of event subscriptions with the UDM", told := [("it got the context in a mobility registration from EPS to 5GS over N26", true), ("the target AMF and the UDM support the feature ESSYNC", true)], done := true }
  broken := { nfType := "AMF", deed := "starts the synchronization of event subscriptions with the UDM", told := [("it got the context in a mobility registration from EPS to 5GS over N26", true), ("the target AMF and the UDM support the feature ESSYNC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsMayBeSynchronizedWithTheUdm.watch : Watch eventsMayBeSynchronizedWithTheUdm where read := amfDeeds "events may be synchronized with the udm"

/-- When it is not possible. -/
def synchronizationNeedsTheFeatureCases : List CommonDuty := [
  ⟨"starts the synchronization of event subscriptions with the UDM", [["it got the context in a mobility registration from EPS to 5GS over N26", "the target AMF does not support the feature ESSYNC"], ["it got the context in a mobility registration from EPS to 5GS over N26", "the UDM does not support the feature ESSYNC"]]⟩]
/-- The target AMF does not start this synchronization when one of the two, itself or the UDM, does not support the feature ESSYNC. -/
abbrev synchronizationNeedsTheFeature : Rule (AmfDeed "synchronization needs the feature") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue synchronizationNeedsTheFeatureCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "starts the synchronization of event subscriptions with the UDM", told := [("it got the context in a mobility registration from EPS to 5GS over N26", true), ("the target AMF does not support the feature ESSYNC", true)], done := false }
  broken := { nfType := "AMF", deed := "starts the synchronization of event subscriptions with the UDM", told := [("it got the context in a mobility registration from EPS to 5GS over N26", true), ("the target AMF does not support the feature ESSYNC", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationNeedsTheFeature.watch : Watch synchronizationNeedsTheFeature where read := amfDeeds "synchronization needs the feature"

/-- When the subscription stays. -/
def groupSubscriptionOutlivesItsUesCases : List CommonDuty := [
  ⟨"deletes the event subscription of the group", [["the last UE context of the group has moved to another AMF", "the event subscription has not expired"]]⟩]
/-- When the context that leaves is the last one of a group with a subscription, the source AMF does not delete the subscription of the group before it expires. -/
abbrev groupSubscriptionOutlivesItsUes : Rule (AmfDeed "group subscription outlives its ues") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue groupSubscriptionOutlivesItsUesCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "deletes the event subscription of the group", told := [("the last UE context of the group has moved to another AMF", true), ("the event subscription has not expired", true)], done := false }
  broken := { nfType := "AMF", deed := "deletes the event subscription of the group", told := [("the last UE context of the group has moved to another AMF", true), ("the event subscription has not expired", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupSubscriptionOutlivesItsUes.watch : Watch groupSubscriptionOutlivesItsUes where read := amfDeeds "group subscription outlives its ues"

/-- What the target may decide. -/
def movedSubscriptionsMayBeAuthorizedCases : List CommonDuty := [
  ⟨"authorizes the event subscriptions received", [["the context received has event subscriptions"]]⟩,
  ⟨"takes the subscription as not authorized", [["the subscription received has no access token", "its local policy allows it"], ["the access token of the subscription received is invalid", "its local policy allows it"]]⟩]
/-- The target AMF may authorize the event subscriptions that came with the context, as 33.501 says. By its local policy it may take those without an access token, or with an invalid one, as not authorized. -/
abbrev movedSubscriptionsMayBeAuthorized : Rule (AmfDeed "moved subscriptions may be authorized") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue movedSubscriptionsMayBeAuthorizedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "authorizes the event subscriptions received", told := [("the context received has event subscriptions", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the subscription as not authorized", told := [("the subscription received has no access token", true), ("its local policy allows it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedSubscriptionsMayBeAuthorized.watch : Watch movedSubscriptionsMayBeAuthorized where read := amfDeeds "moved subscriptions may be authorized"

/-- When it is not active. -/
def unauthorizedSubscriptionIsNotActiveCases : List CommonDuty := [
  ⟨"regards the event subscription as active", [["the target AMF did not authorize the subscription received"]]⟩]
/-- The target AMF does not regard as active a subscription that came with the context and that it did not authorize. -/
abbrev unauthorizedSubscriptionIsNotActive : Rule (AmfDeed "unauthorized subscription is not active") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue unauthorizedSubscriptionIsNotActiveCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "regards the event subscription as active", told := [("the target AMF did not authorize the subscription received", true)], done := false }
  broken := { nfType := "AMF", deed := "regards the event subscription as active", told := [("the target AMF did not authorize the subscription received", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSubscriptionIsNotActive.watch : Watch unauthorizedSubscriptionIsNotActive where read := amfDeeds "unauthorized subscription is not active"

/-- When the end is reported. -/
def unauthorizedSubscriptionIsReportedCases : List CommonDuty := [
  ⟨"notifies the end of the subscription with the cause SUBSCRIPTION_NOT_AUTHORIZED", [["the target AMF did not authorize the subscription received", "the target AMF supports the feature STEN", "the consumer asked for a notification of the end of the subscription"]]⟩]
/-- When the target AMF did not authorize a subscription that came with the context, supports the feature STEN, and the consumer asked to be told of the end of the subscription, it notifies the consumer of this end with the cause `SUBSCRIPTION_NOT_AUTHORIZED`. -/
abbrev unauthorizedSubscriptionIsReported : Rule (AmfDeed "unauthorized subscription is reported") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue unauthorizedSubscriptionIsReportedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the end of the subscription with the cause SUBSCRIPTION_NOT_AUTHORIZED", told := [("the target AMF did not authorize the subscription received", true), ("the target AMF supports the feature STEN", true), ("the consumer asked for a notification of the end of the subscription", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the end of the subscription with the cause SUBSCRIPTION_NOT_AUTHORIZED", told := [("the target AMF did not authorize the subscription received", true), ("the target AMF supports the feature STEN", true), ("the consumer asked for a notification of the end of the subscription", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSubscriptionIsReported.watch : Watch unauthorizedSubscriptionIsReported where read := amfDeeds "unauthorized subscription is reported"

/-! ## PDU sessions, onboarding and timers -/

/-- Which ones stay. -/
def unsupportedSessionsAreNotTransferredCases : List CommonDuty := [
  ⟨"transfers the PDU session to the target AMF", [["the target AMF does not support the PDU session"]]⟩]
/-- The source AMF does not transfer the PDU sessions that the target AMF does not support, such as an MA PDU session when the target AMF does not support ATSSS. -/
abbrev unsupportedSessionsAreNotTransferred : Rule (AmfDeed "unsupported sessions are not transferred") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unsupportedSessionsAreNotTransferredCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "transfers the PDU session to the target AMF", told := [("the target AMF does not support the PDU session", true)], done := false }
  broken := { nfType := "AMF", deed := "transfers the PDU session to the target AMF", told := [("the target AMF does not support the PDU session", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedSessionsAreNotTransferred.watch : Watch unsupportedSessionsAreNotTransferred where read := amfDeeds "unsupported sessions are not transferred"

/-- When they are released. -/
def unsupportedSessionsAreReleasedCases : List CommonDuty := [
  ⟨"releases the PDU session", [["the PDU session was not transferred, as the target AMF does not support it", "it has answered the update of the registration status"], ["the PDU session was not transferred, as the target AMF does not support it", "the target AMF has created the context"]]⟩]
/-- The source AMF releases the PDU sessions that were not transferred because the target AMF does not support them; after a registration, it does so once it has answered the status update. -/
abbrev unsupportedSessionsAreReleased : Rule (AmfDeed "unsupported sessions are released") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unsupportedSessionsAreReleasedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the PDU session", told := [("the PDU session was not transferred, as the target AMF does not support it", true), ("it has answered the update of the registration status", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the PDU session", told := [("the PDU session was not transferred, as the target AMF does not support it", true), ("it has answered the update of the registration status", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedSessionsAreReleased.watch : Watch unsupportedSessionsAreReleased where read := amfDeeds "unsupported sessions are released"

/-- When there may be a timer. -/
def onboardedUeMayBeTimedCases : List CommonDuty := [
  ⟨"starts a timer to deregister the UE registered for onboarding", [["the context received has the SNPN onboarding indication"]]⟩]
/-- When the context says that the UE is registered for onboarding in an SNPN, the target AMF may start a timer of its own to deregister this UE. -/
abbrev onboardedUeMayBeTimed : Rule (AmfDeed "onboarded ue may be timed") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue onboardedUeMayBeTimedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "starts a timer to deregister the UE registered for onboarding", told := [("the context received has the SNPN onboarding indication", true)], done := true }
  broken := { nfType := "AMF", deed := "starts a timer to deregister the UE registered for onboarding", told := [("the context received has the SNPN onboarding indication", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardedUeMayBeTimed.watch : Watch onboardedUeMayBeTimed where read := amfDeeds "onboarded ue may be timed"

/-- When there is none. -/
def onlyOnboardedUesAreTimedCases : List CommonDuty := [
  ⟨"starts a timer to deregister the UE registered for onboarding", [["the context received has no SNPN onboarding indication"]]⟩]
/-- The target AMF starts no such timer for a UE whose context does not have this indication. -/
abbrev onlyOnboardedUesAreTimed : Rule (AmfDeed "only onboarded ues are timed") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue onlyOnboardedUesAreTimedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "starts a timer to deregister the UE registered for onboarding", told := [("the context received has no SNPN onboarding indication", true)], done := false }
  broken := { nfType := "AMF", deed := "starts a timer to deregister the UE registered for onboarding", told := [("the context received has no SNPN onboarding indication", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyOnboardedUesAreTimed.watch : Watch onlyOnboardedUesAreTimed where read := amfDeeds "only onboarded ues are timed"

/-- When it is needed. -/
def onboardingNeedsATargetThatSupportsItCases : List CommonDuty := [
  ⟨"supports SNPN onboarding", [["it is the target AMF of a handover", "the UE is registered for onboarding in an SNPN"]]⟩]
/-- In a handover of a UE that is registered for onboarding in an SNPN, the target AMF supports this onboarding. -/
abbrev onboardingNeedsATargetThatSupportsIt : Rule (AmfDeed "onboarding needs atarget that supports it") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue onboardingNeedsATargetThatSupportsItCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports SNPN onboarding", told := [("it is the target AMF of a handover", true), ("the UE is registered for onboarding in an SNPN", true)], done := true }
  broken := { nfType := "AMF", deed := "supports SNPN onboarding", told := [("it is the target AMF of a handover", true), ("the UE is registered for onboarding in an SNPN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingNeedsATargetThatSupportsIt.watch : Watch onboardingNeedsATargetThatSupportsIt where read := amfDeeds "onboarding needs atarget that supports it"

/-- Which timers go on. -/
def inactivityTimersShouldGoOnCases : List CommonDuty := [
  ⟨"resumes the timer to deregister the inactive slice", [["the context received has this timer", "the slice is allowed for the UE in the target AMF"]]⟩]
/-- The target AMF should go on with the timers that it received to deregister inactive slices, for the slices that it allows to the UE. -/
abbrev inactivityTimersShouldGoOn : Rule (AmfDeed "inactivity timers should go on") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .should
  actors := ["NF service consumer", "AMF"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue inactivityTimersShouldGoOnCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "resumes the timer to deregister the inactive slice", told := [("the context received has this timer", true), ("the slice is allowed for the UE in the target AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "resumes the timer to deregister the inactive slice", told := [("the context received has this timer", true), ("the slice is allowed for the UE in the target AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityTimersShouldGoOn.watch : Watch inactivityTimersShouldGoOn where read := amfDeeds "inactivity timers should go on"

/-! ## How the registration ended -/

/-- What the status says. -/
def registrationStatusIsTrueContents : List ProcedureContent := [
  ⟨"RegistrationStatusUpdate", 0, [["the transfer of the context was completed"], ["the transfer brought the SUPI alone"]], [], [], ["transferStatus"], ["TRANSFERRED"]⟩,
  ⟨"RegistrationStatusUpdate", 0, [["the transfer of the context was not completed"]], [], [], ["transferStatus"], ["NOT_TRANSFERRED"]⟩]
/-- The status that the target AMF tells is `TRANSFERRED` when the transfer of the context was completed, also when it brought the SUPI alone, and `NOT_TRANSFERRED` otherwise. -/
abbrev registrationStatusIsTrue : Rule (AmfSent "registration status is true") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents registrationStatusIsTrueContents).isEmpty
  demands x := (x.contents registrationStatusIsTrueContents).all x.contains
  respected := { sent := procedureAsk "RegistrationStatusUpdate" "{\"transferStatus\":\"TRANSFERRED\"}", told := [("the transfer of the context was completed", true)] }
  broken := { sent := procedureAsk "RegistrationStatusUpdate", told := [("the transfer of the context was not completed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationStatusIsTrue.watch : Watch registrationStatusIsTrue where read := amfMessages "registration status is true"

/-- What the status update lists. -/
def registrationStatusNamesWhatEndsContents : List ProcedureContent := [
  ⟨"RegistrationStatusUpdate", 0, [["PDU sessions have slices that are no longer available"]], [], [], ["toReleaseSessionList"], []⟩,
  ⟨"RegistrationStatusUpdate", 0, [["PDU sessions cannot continue between the two networks"]], [], [], ["toReleaseSessionInfo", "*", "releaseSessionList"], []⟩,
  ⟨"RegistrationStatusUpdate", 0, [["PDU sessions cannot continue between the two networks"]], [], [], ["toReleaseSessionInfo", "*", "releaseCause"], []⟩,
  ⟨"RegistrationStatusUpdate", 0, [["the I-SMF or the V-SMF of a PDU session was changed"], ["the I-SMF or the V-SMF of a PDU session was removed"]], [], [], ["smfChangeInfoList", "*", "pduSessionIdList"], []⟩,
  ⟨"RegistrationStatusUpdate", 0, [["the I-SMF or the V-SMF of a PDU session was changed"]], [], [], ["smfChangeInfoList", "*", "smfChangeInd"], ["CHANGED"]⟩,
  ⟨"RegistrationStatusUpdate", 0, [["the I-SMF or the V-SMF of a PDU session was removed"]], [], [], ["smfChangeInfoList", "*", "smfChangeInd"], ["REMOVED"]⟩]
/-- With the status, the target AMF names in `toReleaseSessionList` the PDU sessions whose slices are no longer available, and in `toReleaseSessionInfo`, with the cause of their release, those that cannot go on between the two networks. For each PDU session whose I-SMF or V-SMF was changed or removed, `smfChangeInfoList` has its identity with `CHANGED` or `REMOVED`. -/
abbrev registrationStatusNamesWhatEnds : Rule (AmfSent "registration status names what ends") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents registrationStatusNamesWhatEndsContents).isEmpty
  demands x := (x.contents registrationStatusNamesWhatEndsContents).all x.contains
  respected := { sent := procedureAsk "RegistrationStatusUpdate" "{\"transferStatus\":\"TRANSFERRED\",\"toReleaseSessionList\":{\"x\":1}}", told := [("PDU sessions have slices that are no longer available", true)] }
  broken := { sent := procedureAsk "RegistrationStatusUpdate", told := [("the I-SMF or the V-SMF of a PDU session was removed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationStatusNamesWhatEnds.watch : Watch registrationStatusNamesWhatEnds where read := amfMessages "registration status names what ends"

/-- Where this is told. -/
def newPcfIsToldContents : List ProcedureContent := [
  ⟨"RegistrationStatusUpdate", 0, [["the target AMF selected another PCF for the AM policy"], ["the target AMF selected another PCF for the UE policy"]], [], [], ["pcfReselectedInd"], ["true"]⟩,
  ⟨"CreateUEContext", 201, [["the target AMF selected another PCF for the AM policy"]], [], [], ["pcfReselectedInd"], ["true"]⟩]
/-- The target AMF sets `pcfReselectedInd` to true when it selected another PCF than the one in the context: after a registration, for the AM policy or the UE policy; in the answer to CreateUEContext, for the AM policy. -/
abbrev newPcfIsTold : Rule (AmfSent "new pcf is told") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩, ⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.byNf && !(x.contents newPcfIsToldContents).isEmpty
  demands x := (x.contents newPcfIsToldContents).all x.contains
  respected := { sent := procedureAsk "RegistrationStatusUpdate" "{\"transferStatus\":\"TRANSFERRED\",\"pcfReselectedInd\":true}", told := [("the target AMF selected another PCF for the AM policy", true)] }
  broken := { sent := procedureAnswer "CreateUEContext" 201, told := [("the target AMF selected another PCF for the AM policy", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPcfIsTold.watch : Watch newPcfIsTold where read := amfMessages "new pcf is told"

/-- What follows from the status. -/
def sourceFollowsTheStatusCases : List CommonDuty := [
  ⟨"releases the PDU sessions in toReleaseSessionList", [["transferStatus is TRANSFERRED", "the source AMF had transferred the complete context"], ["transferStatus is TRANSFERRED", "the source AMF had not transferred the contexts for non-3GPP access"]]⟩,
  ⟨"removes the individual UE context", [["transferStatus is TRANSFERRED", "the source AMF had transferred the complete context", "no timer supervises the release"]]⟩,
  ⟨"keeps of the UE context only what belongs to non-3GPP access", [["transferStatus is TRANSFERRED", "the source AMF had not transferred the contexts for non-3GPP access", "no timer supervises the release"]]⟩,
  ⟨"terminates the AM and UE policy associations that it has with the old PCF", [["transferStatus is TRANSFERRED", "the source AMF had transferred the complete context", "pcfReselectedInd is true"]]⟩,
  ⟨"releases the SM context at the I-SMF or V-SMF only", [["the PDU session is in smfChangeInfoList, with CHANGED or REMOVED"]]⟩,
  ⟨"keeps the UE context as if there had been no transfer", [["transferStatus is NOT_TRANSFERRED"]]⟩]
/-- What the source AMF does with the status that it received. After `TRANSFERRED` it releases the PDU sessions in `toReleaseSessionList`; it removes the context when it had transferred it whole and no timer of its own still keeps it; it keeps only the MM context and the PDU sessions of non-3GPP access when it had not transferred these, and no timer keeps the rest. After `NOT_TRANSFERRED` it keeps the context as if nothing had been transferred. It ends its policy associations with the old PCF when `pcfReselectedInd` is true, and releases the SM context at the I-SMF or V-SMF alone for each PDU session of `smfChangeInfoList`. -/
abbrev sourceFollowsTheStatus : Rule (AmfDeed "source follows the status") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sourceFollowsTheStatusCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the PDU sessions in toReleaseSessionList", told := [("transferStatus is TRANSFERRED", true), ("the source AMF had transferred the complete context", true)], done := true }
  broken := { nfType := "AMF", deed := "keeps the UE context as if there had been no transfer", told := [("transferStatus is NOT_TRANSFERRED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceFollowsTheStatus.watch : Watch sourceFollowsTheStatus where read := amfDeeds "source follows the status"

/-- What a timer allows. -/
def sourceMayTakeItsTimeCases : List CommonDuty := [
  ⟨"starts a timer to supervise the release of the UE context", [["transferStatus is TRANSFERRED", "the source AMF had transferred the complete context"], ["transferStatus is TRANSFERRED", "the source AMF had not transferred the contexts for non-3GPP access"]]⟩,
  ⟨"keeps the individual UE context", [["transferStatus is TRANSFERRED", "the source AMF had transferred the complete context", "the timer that supervises the release is running"]]⟩,
  ⟨"keeps the MM context and PDU sessions of 3GPP access", [["transferStatus is TRANSFERRED", "the source AMF had not transferred the contexts for non-3GPP access", "the timer that supervises the release is running"]]⟩]
/-- The source AMF may start a timer that supervises the release, and until it expires keep the context, or, when the contexts of non-3GPP access were not transferred, the MM context and the PDU sessions of 3GPP access. -/
abbrev sourceMayTakeItsTime : Rule (AmfDeed "source may take its time") where
  sources := [⟨"29.518", "5.2.2.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sourceMayTakeItsTimeCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "starts a timer to supervise the release of the UE context", told := [("transferStatus is TRANSFERRED", true), ("the source AMF had transferred the complete context", true)], done := true }
  broken := { nfType := "AMF", deed := "keeps the MM context and PDU sessions of 3GPP access", told := [("transferStatus is TRANSFERRED", true), ("the source AMF had not transferred the contexts for non-3GPP access", true), ("the timer that supervises the release is running", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceMayTakeItsTime.watch : Watch sourceMayTakeItsTime where read := amfDeeds "source may take its time"

/-- When it ends. -/
def oldAmPolicyAssociationEndsCases : List CommonDuty := [
  ⟨"terminates the AM policy association with the old PCF", [["it received an answer to CreateUEContext", "pcfReselectedInd is true"]]⟩]
/-- When the answer to CreateUEContext has `pcfReselectedInd` with the value true, the source AMF ends its AM policy association with the old PCF. -/
abbrev oldAmPolicyAssociationEnds : Rule (AmfDeed "old am policy association ends") where
  sources := [⟨"29.518", "5.2.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue oldAmPolicyAssociationEndsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "terminates the AM policy association with the old PCF", told := [("it received an answer to CreateUEContext", true), ("pcfReselectedInd is true", true)], done := true }
  broken := { nfType := "AMF", deed := "terminates the AM policy association with the old PCF", told := [("it received an answer to CreateUEContext", true), ("pcfReselectedInd is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmPolicyAssociationEnds.watch : Watch oldAmPolicyAssociationEnds where read := amfDeeds "old am policy association ends"

/-! ## Creation with a relocation -/

/-- When this is possible. -/
def contextMayBeRelocatedCases : List CommonDuty := [
  ⟨"relocates the UE context to a target AMF", [["it is the initial AMF of an N2 handover between two PLMNs"]]⟩]
/-- In an N2 handover between two PLMNs, the initial AMF may relocate the context to a target AMF, such as when it cannot serve the slices. -/
abbrev contextMayBeRelocated : Rule (AmfDeed "context may be relocated") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue contextMayBeRelocatedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "relocates the UE context to a target AMF", told := [("it is the initial AMF of an N2 handover between two PLMNs", true)], done := true }
  broken := { nfType := "AMF", deed := "relocates the UE context to a target AMF", told := [("it is the initial AMF of an N2 handover between two PLMNs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMayBeRelocated.watch : Watch contextMayBeRelocated where read := amfDeeds "context may be relocated"

/-- The steps of the initial AMF. -/
def relocationPassesOnWhatWasReceivedCases : List CommonDuty := [
  ⟨"selects a target AMF and creates the UE context there with CreateUEContext", [["the initial AMF relocates the UE context to a target AMF"]]⟩,
  ⟨"passes on in its request the information that it received from the source AMF", [["the initial AMF relocates the UE context to a target AMF"]]⟩,
  ⟨"passes on in its answer the UE context and the other information that it received from the target AMF", [["the initial AMF relocates the UE context to a target AMF", "the target AMF has created the context"]]⟩]
/-- An initial AMF that relocates the context selects a target AMF and creates the context there with CreateUEContext (5.2.2.2.3.1). Its request has what it received from the source AMF, such as the serving network and the supported features. Its own answer to the source AMF has the context and the rest that it received from the target AMF. -/
abbrev relocationPassesOnWhatWasReceived : Rule (AmfDeed "relocation passes on what was received") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue relocationPassesOnWhatWasReceivedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "selects a target AMF and creates the UE context there with CreateUEContext", told := [("the initial AMF relocates the UE context to a target AMF", true)], done := true }
  broken := { nfType := "AMF", deed := "passes on in its answer the UE context and the other information that it received from the target AMF", told := [("the initial AMF relocates the UE context to a target AMF", true), ("the target AMF has created the context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocationPassesOnWhatWasReceived.watch : Watch relocationPassesOnWhatWasReceived where read := amfDeeds "relocation passes on what was received"

/-- What is kept. -/
def relocatedCreationKeepsNetworkAndFeaturesContents : List ProcedureContent := [
  ⟨"CreateUEContext", 0, [["the initial AMF relocates the UE context to a target AMF", "the source AMF gave the serving network"]], [], [], ["servingNetwork"], []⟩,
  ⟨"CreateUEContext", 0, [["the initial AMF relocates the UE context to a target AMF", "the source AMF gave its supported features"]], [], [], ["supportedFeatures"], []⟩]
/-- When the initial AMF received the serving network and the supported features from the source AMF, its own CreateUEContext has them too. -/
abbrev relocatedCreationKeepsNetworkAndFeatures : Rule (AmfSent "relocated creation keeps network and features") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents relocatedCreationKeepsNetworkAndFeaturesContents).isEmpty
  demands x := (x.contents relocatedCreationKeepsNetworkAndFeaturesContents).all x.contains
  respected := { sent := procedureAsk "CreateUEContext" "{\"ueContext\":{\"x\":1},\"targetId\":{\"x\":1},\"sourceToTargetData\":{\"x\":1},\"pduSessionList\":{\"x\":1},\"n2NotifyUri\":\"http://smf1.example.com/n\",\"servingNetwork\":{\"x\":1}}", told := [("the initial AMF relocates the UE context to a target AMF", true), ("the source AMF gave the serving network", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("the initial AMF relocates the UE context to a target AMF", true), ("the source AMF gave its supported features", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocatedCreationKeepsNetworkAndFeatures.watch : Watch relocatedCreationKeepsNetworkAndFeatures where read := amfMessages "relocated creation keeps network and features"

/-- Where the mapping stands. -/
def sliceMappingIsPassedOnContents : List ProcedureContent := [
  ⟨"CreateUEContext", 0, [["the initial AMF relocates the UE context to a target AMF", "the serving network is a visited PLMN", "the NSSF gave the slice mapping"]], [], [], ["ueContext", "mmContextList", "*", "allowedNssai"], []⟩,
  ⟨"CreateUEContext", 0, [["the initial AMF relocates the UE context to a target AMF", "the serving network is a visited PLMN", "the NSSF gave the slice mapping"]], [], [], ["ueContext", "mmContextList", "*", "nssaiMappingList"], []⟩,
  ⟨"CreateUEContext", 0, [["the initial AMF relocates the UE context to a target AMF", "the serving network is a visited PLMN", "the NSSF gave the slice mapping"]], [], [], ["pduSessionList", "*", "sNssai"], []⟩]
/-- When the serving network is a visited PLMN and the NSSF gave the mapping of the slices, the request of the initial AMF has it: the allowed NSSAI of the serving PLMN and the list of mappings in the MM context, and for each active PDU session in `pduSessionList` the S-NSSAI of the serving PLMN. -/
abbrev sliceMappingIsPassedOn : Rule (AmfSent "slice mapping is passed on") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents sliceMappingIsPassedOnContents).isEmpty
  demands x := (x.contents sliceMappingIsPassedOnContents).all x.contains
  respected := { sent := procedureAsk "CreateUEContext" "{\"ueContext\":{\"mmContextList\":[{\"allowedNssai\":{\"x\":1},\"nssaiMappingList\":{\"x\":1}}]},\"targetId\":{\"x\":1},\"sourceToTargetData\":{\"x\":1},\"pduSessionList\":[{\"sNssai\":{\"x\":1}}],\"n2NotifyUri\":\"http://smf1.example.com/n\"}", told := [("the initial AMF relocates the UE context to a target AMF", true), ("the serving network is a visited PLMN", true), ("the NSSF gave the slice mapping", true)] }
  broken := { sent := procedureAsk "CreateUEContext", told := [("the initial AMF relocates the UE context to a target AMF", true), ("the serving network is a visited PLMN", true), ("the NSSF gave the slice mapping", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceMappingIsPassedOn.watch : Watch sliceMappingIsPassedOn where read := amfMessages "slice mapping is passed on"

/-- When this root is used. -/
def locationHasTheApiRootBetweenPlmnsCases : List CommonDuty := [
  ⟨"gives in the Location header a URI with the inter-PLMN API root", [["it is the target AMF", "it creates the UE context", "the serving network received differs from its PLMN"]]⟩]
/-- When the serving network received is not the PLMN of the target AMF, the URI in the Location header of its answer 201 has the API root for use between PLMNs. -/
abbrev locationHasTheApiRootBetweenPlmns : Rule (AmfDeed "location has the api root between plmns") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue locationHasTheApiRootBetweenPlmnsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives in the Location header a URI with the inter-PLMN API root", told := [("it is the target AMF", true), ("it creates the UE context", true), ("the serving network received differs from its PLMN", true)], done := true }
  broken := { nfType := "AMF", deed := "gives in the Location header a URI with the inter-PLMN API root", told := [("it is the target AMF", true), ("it creates the UE context", true), ("the serving network received differs from its PLMN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationHasTheApiRootBetweenPlmns.watch : Watch locationHasTheApiRootBetweenPlmns where read := amfDeeds "location has the api root between plmns"

/-- The Location header that the initial AMF gives to the source AMF has the URI that the target AMF gave in its own answer 201. -/
abbrev relocatedContextIsAtTheTarget : Rule (AmfSent "relocated context is at the target") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 201 && x.is "the initial AMF relocates the UE context to a target AMF" && x.procedureIn ["CreateUEContext"] && ((x.follows.bind (·.response)).bind fun r => headerIn r.headers "location").isSome
  demands x := x.header "location" == (x.follows.bind (·.response)).bind fun r => headerIn r.headers "location"
  respected := { sent := procedureAnswer "CreateUEContext" 201 "{}" [("location", "http://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001"), ("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a03")], told := [("the initial AMF relocates the UE context to a target AMF", true)], follows := some (commTurn .createContext "{}" 201 "{}" [("location", "http://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001")]) }
  broken := { sent := procedureAnswer "CreateUEContext" 201 "{}" [("location", "http://amf1.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001")], told := [("the initial AMF relocates the UE context to a target AMF", true)], follows := some (commTurn .createContext "{}" 201 "{}" [("location", "http://amf2.example.com/namf-comm/v1/ue-contexts/imsi-123450000000001")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocatedContextIsAtTheTarget.watch : Watch relocatedContextIsAtTheTarget where read := amfMessages "relocated context is at the target"

/-- When it has relocated the context, the initial AMF puts a header 3gpp-Sbi-Producer-Id in its answer 201 that names the target AMF. `known`, "instance of the target AMF": its identity. -/
abbrev targetAmfIsNamedToTheSource : Rule (AmfSent "target amf is named to the source") where
  sources := [⟨"29.518", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 201 && x.is "the initial AMF relocates the UE context to a target AMF" && x.procedureIn ["CreateUEContext"]
  demands x := (x.header "3gpp-sbi-producer-id").any fun h => (x.known "instance of the target AMF").all (mentions h ·)
  respected := { sent := procedureAnswer "CreateUEContext" 201 "{}" [("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a03")] [.known "instance of the target AMF" "7c1b2c3d-2222-4bc1-b9da-47c9c5d14a03"], told := [("the initial AMF relocates the UE context to a target AMF", true)] }
  broken := { sent := procedureAnswer "CreateUEContext" 201 "{}" [("3gpp-sbi-producer-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a01")] [.known "instance of the target AMF" "7c1b2c3d-2222-4bc1-b9da-47c9c5d14a03"], told := [("the initial AMF relocates the UE context to a target AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfIsNamedToTheSource.watch : Watch targetAmfIsNamedToTheSource where read := amfMessages "target amf is named to the source"

/-! ## Handover from EPS -/

/-- What the initial AMF sends. -/
def relocationFromEpsHasItsSlicesAndTunnelsCases : List CommonDuty := [
  ⟨"sends for each PDU session the S-NSSAI of the serving PLMN", [["a handover from EPS to 5GS with a change of the AMF is going on"]]⟩,
  ⟨"sends the address and the TEID of the MME on the control plane", [["a handover from EPS to 5GS with a change of the AMF is going on"]]⟩,
  ⟨"sends the configured S-NSSAI for interworking", [["a handover from EPS to 5GS with a change of the AMF is going on", "the initial AMF uses a configured S-NSSAI for interworking for the PDU session"]]⟩,
  ⟨"derives the S-NSSAI of the serving PLMN from the S-NSSAI of the home PLMN given by the SMF+PGW-C", [["a handover from EPS to 5GS with a change of the AMF is going on", "the PDU session is home routed"]]⟩]
/-- In a handover from EPS with a change of the AMF, RelocateUEContext carries for each PDU session the S-NSSAI of the serving PLMN and the address and the TEID of the MME on the control plane, and also the configured S-NSSAI for interworking when the initial AMF uses one. For a home routed PDU session, the initial AMF derives the S-NSSAI of the serving PLMN from that of the home PLMN, which the combined SMF and PGW-C gave. -/
abbrev relocationFromEpsHasItsSlicesAndTunnels : Rule (AmfDeed "relocation from eps has its slices and tunnels") where
  sources := [⟨"29.518", "5.2.2.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && ["AMF"].contains x.nfType && x.isDue relocationFromEpsHasItsSlicesAndTunnelsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends for each PDU session the S-NSSAI of the serving PLMN", told := [("a handover from EPS to 5GS with a change of the AMF is going on", true)], done := true }
  broken := { nfType := "AMF", deed := "derives the S-NSSAI of the serving PLMN from the S-NSSAI of the home PLMN given by the SMF+PGW-C", told := [("a handover from EPS to 5GS with a change of the AMF is going on", true), ("the PDU session is home routed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relocationFromEpsHasItsSlicesAndTunnels.watch : Watch relocationFromEpsHasItsSlicesAndTunnels where read := amfDeeds "relocation from eps has its slices and tunnels"

/-- When this is sent. -/
def rejectedHandoverIsToldToTheMmeCases : List CommonDuty := [
  ⟨"sends a Forward Relocation Response with the appropriate cause directly to the source MME over N26", [["it is the target AMF of a handover from EPS to 5GS", "the target RAN rejected the handover request"]]⟩]
/-- When the target RAN rejects the handover request, the target AMF sends the forward relocation response with the fitting cause to the source MME itself, over N26. -/
abbrev rejectedHandoverIsToldToTheMme : Rule (AmfDeed "rejected handover is told to the mme") where
  sources := [⟨"29.518", "5.2.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue rejectedHandoverIsToldToTheMmeCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a Forward Relocation Response with the appropriate cause directly to the source MME over N26", told := [("it is the target AMF of a handover from EPS to 5GS", true), ("the target RAN rejected the handover request", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a Forward Relocation Response with the appropriate cause directly to the source MME over N26", told := [("it is the target AMF of a handover from EPS to 5GS", true), ("the target RAN rejected the handover request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedHandoverIsToldToTheMme.watch : Watch rejectedHandoverIsToldToTheMme where read := amfDeeds "rejected handover is told to the mme"

end FiveG.Amf
