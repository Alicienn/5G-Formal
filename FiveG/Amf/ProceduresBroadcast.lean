import FiveG.Amf.ProceduresServices

/-! How a network function such as an MB-SMF starts, updates and ends a broadcast session in the AMF, and how the AMF tells it what the NG-RAN nodes do (29.518 5.6). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## To start, update and end a broadcast session -/

/-- The operations of a consumer on a broadcast session, each with the procedures where it is used, as `about` names them. -/
def broadcastOccasions : List (String × List String) := [("creates a broadcast MBS session context with ContextCreate", ["MBS session start for broadcast", "MBS session update for broadcast", "local broadcast service"]),
  ("updates the broadcast MBS session context with ContextUpdate", ["MBS session update for broadcast", "broadcast MBS session restoration by the MB-SMF", "selection of another AMF at AMF failure"]),
  ("releases the broadcast MBS session context with ContextRelease", ["MBS session release for broadcast", "MBS session update for broadcast"])]

/-- A network function such as an MB-SMF has the AMF create, update or release the context of a broadcast session with the operation for it, in the procedures of `broadcastOccasions`: the start, the update and the release of a session, a local broadcast service, the restoration of a session after a failure of an NG-RAN node, and the choice of another AMF when one failed. -/
abbrev broadcastOperationsHaveTheirProcedures : Rule (AmfDeed "broadcast operations have their procedures") where
  sources := [⟨"29.518", "5.6.1"⟩, ⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && (broadcastOccasions.any fun o => o.1 == x.deed && o.2.contains x.about) && x.holds ["the procedure needs this operation at the AMF"]
  demands x := x.done
  respected := { nfType := "MB_SMF", deed := "creates a broadcast MBS session context with ContextCreate", about := "MBS session start for broadcast", told := [("the procedure needs this operation at the AMF", true)], done := true }
  broken := { nfType := "MB_SMF", deed := "releases the broadcast MBS session context with ContextRelease", about := "MBS session update for broadcast", told := [("the procedure needs this operation at the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastOperationsHaveTheirProcedures.watch : Watch broadcastOperationsHaveTheirProcedures where read := amfDeeds "broadcast operations have their procedures"

/-- When there is no second one. -/
def broadcastSessionHasOneContextCases : List CommonDuty := [
  ⟨"creates a further broadcast MBS session context", [["a context exists for the MBS session", "the MBS session is not a location dependent broadcast service"], ["a context exists for the MBS session and the area session identity"]]⟩]
/-- There is one context for each MBS session, or, for a service that depends on the location, for each MBS session and area session identity. The AMF creates no second one. -/
abbrev broadcastSessionHasOneContext : Rule (AmfDeed "broadcast session has one context") where
  sources := [⟨"29.518", "5.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue broadcastSessionHasOneContextCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "creates a further broadcast MBS session context", told := [("a context exists for the MBS session", true), ("the MBS session is not a location dependent broadcast service", true)], done := false }
  broken := { nfType := "AMF", deed := "creates a further broadcast MBS session context", told := [("a context exists for the MBS session", true), ("the MBS session is not a location dependent broadcast service", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastSessionHasOneContext.watch : Watch broadcastSessionHasOneContext where read := amfDeeds "broadcast session has one context"

/-- The operations of this rule. -/
def broadcastRequestsHaveTheirMethodAndUriOperations : List String := ["Broadcast ContextCreate", "Broadcast ContextUpdate", "Broadcast ContextRelease", "Broadcast ContextStatusNotify"]
/-- A request on a broadcast session has the method and the URI of its operation (`broadcastProcedures`): a POST on the collection of contexts, a POST to update one of them, a DELETE on one of them; a notification is a POST on the URI that the consumer gave. -/
abbrev broadcastRequestsHaveTheirMethodAndUri : Rule (AmfSent "broadcast requests have their method and uri") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any broadcastRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "Broadcast ContextCreate" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1},\"notifyUri\":\"http://smf1.example.com/notify/7\",\"snssai\":{\"x\":1}}", intent := some "Broadcast ContextCreate" }
  broken := { sent := { procedureAsk "Broadcast ContextStatusNotify" with request := { (procedureAsk "Broadcast ContextStatusNotify").request with method := "HEAD" } }, intent := some "Broadcast ContextStatusNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastRequestsHaveTheirMethodAndUri.watch : Watch broadcastRequestsHaveTheirMethodAndUri where read := amfMessages "broadcast requests have their method and uri"

/-- What the request has. -/
def broadcastStartHasItsContentContents : List ProcedureContent := [
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["mbsSessionId"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["n2MbsSmInfo"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["notifyUri"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["snssai"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [["the MBS session is a location dependent broadcast service"]], [], [], ["mbsServiceAreaInfoList"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [["the MBS session is a local broadcast service"]], [], [], ["mbsServiceArea"], []⟩]
/-- The request to create a context has the identity of the MBS session, the container for the NG-RAN, the URI for the notifications and the S-NSSAI. For a service that depends on the location it has the area session identities with their areas, and for a local one the area of the service. -/
abbrev broadcastStartHasItsContent : Rule (AmfSent "broadcast start has its content") where
  sources := [⟨"29.518", "5.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents broadcastStartHasItsContentContents).isEmpty
  demands x := (x.contents broadcastStartHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Broadcast ContextCreate" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1},\"notifyUri\":\"http://smf1.example.com/notify/7\",\"snssai\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Broadcast ContextCreate", told := [("the MBS session is a local broadcast service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastStartHasItsContent.watch : Watch broadcastStartHasItsContent where read := amfMessages "broadcast start has its content"

/-- What it may have. -/
def broadcastStartMayHaveMoreContents : List ProcedureContent := [
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["maxResponseTime"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["mbsmfId"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["mbsmfServiceInstId"], []⟩,
  ⟨"Broadcast ContextCreate", 0, [[]], [], [], ["associatedSessionId"], []⟩]
/-- It may also have the longest time for the answers, the identities of the MB-SMF and of its service instance, with which the AMF can follow the status of the MB-SMF, and the identity of the associated session, by which the NG-RAN knows the sessions that carry the same content. -/
abbrev broadcastStartMayHaveMore : Rule (AmfSent "broadcast start may have more") where
  sources := [⟨"29.518", "5.6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents broadcastStartMayHaveMoreContents).isEmpty
  demands x := (x.contents broadcastStartMayHaveMoreContents).any x.contains
  respected := { sent := procedureAsk "Broadcast ContextCreate" "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfo\":{\"x\":1},\"notifyUri\":\"http://smf1.example.com/notify/7\",\"snssai\":{\"x\":1},\"maxResponseTime\":{\"x\":1},\"mbsmfId\":{\"x\":1},\"mbsmfServiceInstId\":{\"x\":1},\"associatedSessionId\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Broadcast ContextCreate" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastStartMayHaveMore.watch : Watch broadcastStartMayHaveMore where read := amfMessages "broadcast start may have more"

/-- What it may have. -/
def broadcastUpdateMayHaveItsContentContents : List ProcedureContent := [
  ⟨"Broadcast ContextUpdate", 0, [[]], [], [], ["n2MbsSmInfo"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [[]], [], [], ["n2MbsInfoChangeInd"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [[]], [], [], ["maxResponseTime"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the consumer wishes to modify the notification URI"]], [], [], ["notifyUri"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the MBS session is a local broadcast service"]], [], [], ["mbsServiceArea"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the MBS session is a location dependent broadcast service"]], [], [], ["mbsServiceAreaInfoList"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the broadcast MBS session is restored after an NG-RAN failure with restart"]], [], [], ["ranIdList"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the original AMF of an AMF set has failed without restart", "the MB-SMF selected another AMF to take over the MBS session", "no NGAP signalling towards NG-RANs is needed"]], [], [], ["noNgapSignallingInd"], []⟩]
/-- The request to update a context may have a container for the NG-RAN, a new URI for the notifications, the new area of a local service or the new list of areas of a service that depends on the location, the indication whether the container has changed, and the longest time for the answers. When a session is restored after an NG-RAN node failed and restarted, it may have the nodes where the session is to be set up; when another AMF is chosen because one of its set failed without a restart, it may say that no signalling to the NG-RAN is needed. -/
abbrev broadcastUpdateMayHaveItsContent : Rule (AmfSent "broadcast update may have its content") where
  sources := [⟨"29.518", "5.6.2.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents broadcastUpdateMayHaveItsContentContents).isEmpty
  demands x := (x.contents broadcastUpdateMayHaveItsContentContents).any x.contains
  respected := { sent := procedureAsk "Broadcast ContextUpdate" "{\"n2MbsSmInfo\":{\"x\":1},\"n2MbsInfoChangeInd\":{\"x\":1},\"maxResponseTime\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Broadcast ContextUpdate" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastUpdateMayHaveItsContent.watch : Watch broadcastUpdateMayHaveItsContent where read := amfMessages "broadcast update may have its content"

/-- What it lacks. -/
def restorationHasItsOwnOptionsContents : List ProcedureContent := [
  ⟨"Broadcast ContextUpdate", 0, [["the update is not part of a restoration after an NG-RAN failure with restart"]], [], [], ["ranIdList"], []⟩,
  ⟨"Broadcast ContextUpdate", 0, [["the update is not part of a restoration after an AMF failure without restart"]], [], [], ["noNgapSignallingInd"], []⟩]
/-- Outside these two restorations, the request to update a context has neither the list of NG-RAN nodes nor the indication that no signalling is needed. -/
abbrev restorationHasItsOwnOptions : Rule (AmfSent "restoration has its own options") where
  sources := [⟨"29.518", "5.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents restorationHasItsOwnOptionsContents).isEmpty
  demands x := (x.contents restorationHasItsOwnOptionsContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Broadcast ContextUpdate", told := [("the update is not part of a restoration after an NG-RAN failure with restart", true)] }
  broken := { sent := procedureAsk "Broadcast ContextUpdate" "{\"noNgapSignallingInd\":{\"x\":1}}", told := [("the update is not part of a restoration after an AMF failure without restart", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationHasItsOwnOptions.watch : Watch restorationHasItsOwnOptions where read := amfMessages "restoration has its own options"

/-- The answer 204 to an update or to the release of a context has no content. -/
abbrev broadcastReleaseHasNoContent : Rule (AmfSent "broadcast release has no content") where
  sources := [⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 204 && x.procedureIn ["Broadcast ContextUpdate", "Broadcast ContextRelease"]
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "Broadcast ContextUpdate" 204 }
  broken := { sent := procedureAnswer "Broadcast ContextRelease" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastReleaseHasNoContent.watch : Watch broadcastReleaseHasNoContent where read := amfMessages "broadcast release has no content"

/-! ## The answers -/

/-- The codes of success. -/
def broadcastSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"Broadcast ContextCreate", [[]], [], [201]⟩,
  ⟨"Broadcast ContextUpdate", [["additional information has to be returned"]], [], [200]⟩,
  ⟨"Broadcast ContextUpdate", [["no additional information has to be returned"]], [], [204]⟩,
  ⟨"Broadcast ContextRelease", [[]], [], [204]⟩]
/-- The AMF that succeeds answers 201 when it created a context; 200 to an update when there is something to return, and 204 when there is not; 204 when it released a context. -/
abbrev broadcastSuccessHasItsCode : Rule (AmfSent "broadcast success has its code") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers broadcastSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers broadcastSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 201 "{\"mbsSessionId\":{\"x\":1}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "Broadcast ContextRelease" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastSuccessHasItsCode.watch : Watch broadcastSuccessHasItsCode where read := amfMessages "broadcast success has its code"

/-- What the answer has. -/
def broadcastAnswerHasItsContentContents : List ProcedureContent := [
  ⟨"Broadcast ContextCreate", 201, [[]], [], [], ["mbsSessionId"], []⟩,
  ⟨"Broadcast ContextCreate", 201, [["all involved NG-RANs have responded"]], [], [], ["operationStatus"], ["MBS_SESSION_START_COMPLETE"]⟩,
  ⟨"Broadcast ContextUpdate", 200, [["all involved NG-RANs have responded"]], [], [], ["operationStatus"], ["MBS_SESSION_UPDATE_COMPLETE"]⟩]
/-- The answer 201 has the identity of the MBS session. When all the NG-RAN nodes have answered already, the answer 201, or 200 to an update, says that the operation is complete in all of them. -/
abbrev broadcastAnswerHasItsContent : Rule (AmfSent "broadcast answer has its content") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents broadcastAnswerHasItsContentContents).isEmpty
  demands x := (x.contents broadcastAnswerHasItsContentContents).all x.contains
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 201 "{\"mbsSessionId\":{\"x\":1}}" (headers := [("location", "http://amf1.example.com/x/7")]) }
  broken := { sent := procedureAnswer "Broadcast ContextUpdate" 200, told := [("all involved NG-RANs have responded", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastAnswerHasItsContent.watch : Watch broadcastAnswerHasItsContent where read := amfMessages "broadcast answer has its content"

/-- What it does not say then. -/
def broadcastAnswerIsNotCompleteEarlyContents : List ProcedureContent := [
  ⟨"Broadcast ContextCreate", 201, [["an involved NG-RAN has not responded yet"]], [], [], ["operationStatus"], ["MBS_SESSION_START_COMPLETE"]⟩,
  ⟨"Broadcast ContextUpdate", 200, [["an involved NG-RAN has not responded yet"]], [], [], ["operationStatus"], ["MBS_SESSION_UPDATE_COMPLETE"]⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["an involved NG-RAN has not responded yet"]], [], [], ["operationStatus"], ["MBS_SESSION_START_COMPLETE", "MBS_SESSION_UPDATE_COMPLETE"]⟩]
/-- While a node has not answered, neither the answer nor a notification says that the operation is complete. -/
abbrev broadcastAnswerIsNotCompleteEarly : Rule (AmfSent "broadcast answer is not complete early") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents broadcastAnswerIsNotCompleteEarlyContents).isEmpty
  demands x := (x.contents broadcastAnswerIsNotCompleteEarlyContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 201 "{\"mbsSessionId\":{\"x\":1}}" (headers := [("location", "http://amf1.example.com/x/7")]), told := [("an involved NG-RAN has not responded yet", true)] }
  broken := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"operationStatus\":\"MBS_SESSION_START_COMPLETE\"}", told := [("an involved NG-RAN has not responded yet", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastAnswerIsNotCompleteEarly.watch : Watch broadcastAnswerIsNotCompleteEarly where read := amfMessages "broadcast answer is not complete early"

/-- When there may be some. -/
def broadcastAnswerMayHaveContainersContents : List ProcedureContent := [
  ⟨"Broadcast ContextCreate", 201, [["information of NG-RANs has to be transferred to the MB-SMF"]], [], [], ["n2MbsSmInfoList"], []⟩,
  ⟨"Broadcast ContextUpdate", 200, [["information of NG-RANs has to be transferred to the MB-SMF"]], [], [], ["n2MbsSmInfoList"], []⟩]
/-- The answer 201 or 200 may have containers with what the NG-RAN nodes sent for the MB-SMF. -/
abbrev broadcastAnswerMayHaveContainers : Rule (AmfSent "broadcast answer may have containers") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents broadcastAnswerMayHaveContainersContents).isEmpty
  demands x := (x.contents broadcastAnswerMayHaveContainersContents).all x.contains
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 201 "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfoList\":[{\"ranId\":{\"x\":1}}]}" (headers := [("location", "http://amf1.example.com/x/7")]), told := [("information of NG-RANs has to be transferred to the MB-SMF", true)] }
  broken := { sent := procedureAnswer "Broadcast ContextUpdate" 200, told := [("information of NG-RANs has to be transferred to the MB-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastAnswerMayHaveContainers.watch : Watch broadcastAnswerMayHaveContainers where read := amfMessages "broadcast answer may have containers"

/-- When it should answer. -/
def broadcastStartShouldBeAnsweredEarlyCases : List CommonDuty := [
  ⟨"responds with success to ContextCreate", [["it received the first successful response of an NG-RAN", "it has not responded yet"]]⟩]
/-- The AMF should answer with success to the creation of a context as soon as the first NG-RAN node has answered with success. -/
abbrev broadcastStartShouldBeAnsweredEarly : Rule (AmfDeed "broadcast start should be answered early") where
  sources := [⟨"29.518", "5.6.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue broadcastStartShouldBeAnsweredEarlyCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "responds with success to ContextCreate", told := [("it received the first successful response of an NG-RAN", true), ("it has not responded yet", true)], done := true }
  broken := { nfType := "AMF", deed := "responds with success to ContextCreate", told := [("it received the first successful response of an NG-RAN", true), ("it has not responded yet", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastStartShouldBeAnsweredEarly.watch : Watch broadcastStartShouldBeAnsweredEarly where read := amfDeeds "broadcast start should be answered early"

/-- The codes, from the tables of 6.5.3. -/
def broadcastFailures : List ProcedureFailure := [
  ⟨"Broadcast ContextCreate", [(307, []), (308, [])], ""⟩,
  ⟨"Broadcast ContextUpdate", [(307, []), (308, [])], ""⟩,
  ⟨"Broadcast ContextRelease", [(307, []), (308, [])], ""⟩]
/-- A request on a broadcast session, or a notification about one, that fails or is redirected is answered with a code that the table of its operation lists (`broadcastFailures`): only redirections stand there. Otherwise it has an error code that 29.500 makes mandatory for the method. -/
abbrev failedBroadcastRequestHasAListedCode : Rule (AmfSent "failed broadcast request has alisted code") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures broadcastFailures).isEmpty
  demands x := (x.failures broadcastFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "Broadcast ContextRelease" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedBroadcastRequestHasAListedCode.watch : Watch failedBroadcastRequestHasAListedCode where read := amfMessages "failed broadcast request has alisted code"

/-- An answer 4xx or 5xx may have problem details with a cause. -/
abbrev failedBroadcastMayBeExplained : Rule (AmfSent "failed broadcast may be explained") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && 400 ≤ x.status && x.procedureIn broadcastRequestsHaveTheirMethodAndUriOperations
  demands x := x.shows (["cause"], "")
  respected := { sent := procedureAnswer "Broadcast ContextCreate" 403 "{\"cause\":\"MODIFICATION_NOT_ALLOWED\"}" }
  broken := { sent := procedureAnswer "Broadcast ContextCreate" 403 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedBroadcastMayBeExplained.watch : Watch failedBroadcastMayBeExplained where read := amfMessages "failed broadcast may be explained"

/-! ## What the AMF tells later -/

/-- When it notifies. -/
def laterRanAnswersAreNotifiedCases : List CommonDuty := [
  ⟨"transfers the information to the MB-SMF with ContextStatusNotify", [["it has answered a ContextCreate request with success", "a further NG-RAN responded", "the response has information for the MB-SMF"], ["it has answered a ContextUpdate request with success", "a further NG-RAN responded", "the response has information for the MB-SMF"]]⟩]
/-- After its answer to a creation or an update, the AMF sends what further NG-RAN nodes answer for the MB-SMF in notifications ContextStatusNotify. -/
abbrev laterRanAnswersAreNotified : Rule (AmfDeed "later ran answers are notified") where
  sources := [⟨"29.518", "5.6.1"⟩, ⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue laterRanAnswersAreNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "transfers the information to the MB-SMF with ContextStatusNotify", told := [("it has answered a ContextCreate request with success", true), ("a further NG-RAN responded", true), ("the response has information for the MB-SMF", true)], done := true }
  broken := { nfType := "AMF", deed := "transfers the information to the MB-SMF with ContextStatusNotify", told := [("it has answered a ContextCreate request with success", true), ("a further NG-RAN responded", true), ("the response has information for the MB-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRanAnswersAreNotified.watch : Watch laterRanAnswersAreNotified where read := amfDeeds "later ran answers are notified"

/-- When it should tell this. -/
def incompleteBroadcastShouldBeToldCases : List CommonDuty := [
  ⟨"sends one ContextStatusNotify request that indicates the incompletion", [["it received a ContextCreate request with a maximum response time", "the maximum response time has elapsed since the request", "an NG-RAN has not responded"], ["it received a ContextUpdate request with a maximum response time", "the maximum response time has elapsed since the request", "an NG-RAN has not responded"]]⟩]
/-- When the longest time for the answers has passed since a creation or an update, and some nodes have not answered, the AMF should tell with one notification that the operation is not complete. -/
abbrev incompleteBroadcastShouldBeTold : Rule (AmfDeed "incomplete broadcast should be told") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue incompleteBroadcastShouldBeToldCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends one ContextStatusNotify request that indicates the incompletion", told := [("it received a ContextCreate request with a maximum response time", true), ("the maximum response time has elapsed since the request", true), ("an NG-RAN has not responded", true)], done := true }
  broken := { nfType := "AMF", deed := "sends one ContextStatusNotify request that indicates the incompletion", told := [("it received a ContextCreate request with a maximum response time", true), ("the maximum response time has elapsed since the request", true), ("an NG-RAN has not responded", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incompleteBroadcastShouldBeTold.watch : Watch incompleteBroadcastShouldBeTold where read := amfDeeds "incomplete broadcast should be told"

/-- When it is too early. -/
def incompletionIsNotToldEarlyCases : List CommonDuty := [
  ⟨"sends one ContextStatusNotify request that indicates the incompletion", [["the request had no maximum response time"], ["the maximum response time has not elapsed since the request"], ["all involved NG-RANs have responded"]]⟩]
/-- The AMF does not tell that an operation is not complete when the request gave no longest time for the answers, when this time has not passed, or when all the nodes have answered. -/
abbrev incompletionIsNotToldEarly : Rule (AmfDeed "incompletion is not told early") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue incompletionIsNotToldEarlyCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends one ContextStatusNotify request that indicates the incompletion", told := [("the request had no maximum response time", true)], done := false }
  broken := { nfType := "AMF", deed := "sends one ContextStatusNotify request that indicates the incompletion", told := [("the request had no maximum response time", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incompletionIsNotToldEarly.watch : Watch incompletionIsNotToldEarly where read := amfDeeds "incompletion is not told early"

/-- What it may tell. -/
def ranFailuresMayBeToldCases : List CommonDuty := [
  ⟨"sends a ContextStatusNotify request with operationEvents", [["it fails to reach an NG-RAN for a ContextCreate, ContextUpdate or ContextRelease request"], ["an NG-RAN of the broadcast MBS session has failed, with or without restart"], ["it took over the control of the broadcast MBS session from an AMF that failed"]]⟩]
/-- After a creation, an update or a release, the AMF may tell in notifications, with `operationEvents`, that it cannot reach some NG-RAN nodes. It may tell so that a node has failed, with or without a restart, and that it has taken over the session from an AMF that failed. -/
abbrev ranFailuresMayBeTold : Rule (AmfDeed "ran failures may be told") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.4"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ranFailuresMayBeToldCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a ContextStatusNotify request with operationEvents", told := [("it fails to reach an NG-RAN for a ContextCreate, ContextUpdate or ContextRelease request", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a ContextStatusNotify request with operationEvents", told := [("it fails to reach an NG-RAN for a ContextCreate, ContextUpdate or ContextRelease request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranFailuresMayBeTold.watch : Watch ranFailuresMayBeTold where read := amfDeeds "ran failures may be told"

/-- Which nodes. -/
def unaffectedNodesMayBeLeftAloneCases : List CommonDuty := [
  ⟨"does not contact the NG-RAN", [["n2MbsInfoChangeInd is false in the ContextUpdate request", "the change of the MBS service area does not affect the NG-RAN"]]⟩]
/-- When the update says that the container has not changed, with `n2MbsInfoChangeInd` false, the AMF may leave alone the NG-RAN nodes that the change of the area does not concern. -/
abbrev unaffectedNodesMayBeLeftAlone : Rule (AmfDeed "unaffected nodes may be left alone") where
  sources := [⟨"29.518", "5.6.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue unaffectedNodesMayBeLeftAloneCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "does not contact the NG-RAN", told := [("n2MbsInfoChangeInd is false in the ContextUpdate request", true), ("the change of the MBS service area does not affect the NG-RAN", true)], done := true }
  broken := { nfType := "AMF", deed := "does not contact the NG-RAN", told := [("n2MbsInfoChangeInd is false in the ContextUpdate request", true), ("the change of the MBS service area does not affect the NG-RAN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unaffectedNodesMayBeLeftAlone.watch : Watch unaffectedNodesMayBeLeftAlone where read := amfDeeds "unaffected nodes may be left alone"

/-- Which nodes it contacts. -/
def affectedNodesAreContactedCases : List CommonDuty := [
  ⟨"does not contact the NG-RAN", [["it accepted a ContextUpdate request", "n2MbsInfoChangeInd is false in the ContextUpdate request", "the change of the MBS service area affects the NG-RAN"], ["it accepted a ContextUpdate request", "the ContextUpdate request has a new N2 MBS Session Management container", "the NG-RAN serves the broadcast MBS session", "n2MbsInfoChangeInd is absent or true in the ContextUpdate request", "noNgapSignallingInd is not true in the ContextUpdate request"]]⟩]
/-- The AMF does not leave alone a node that the change of the area concerns, nor one of the session when the update does not say that the container is the same. -/
abbrev affectedNodesAreContacted : Rule (AmfDeed "affected nodes are contacted") where
  sources := [⟨"29.518", "5.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue affectedNodesAreContactedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "does not contact the NG-RAN", told := [("it accepted a ContextUpdate request", true), ("n2MbsInfoChangeInd is false in the ContextUpdate request", true), ("the change of the MBS service area affects the NG-RAN", true)], done := false }
  broken := { nfType := "AMF", deed := "does not contact the NG-RAN", told := [("it accepted a ContextUpdate request", true), ("n2MbsInfoChangeInd is false in the ContextUpdate request", true), ("the change of the MBS service area affects the NG-RAN", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def affectedNodesAreContacted.watch : Watch affectedNodesAreContacted where read := amfDeeds "affected nodes are contacted"

/-! ## The notification -/

/-- What it has. -/
def broadcastNoticeHasItsContentContents : List ProcedureContent := [
  ⟨"Broadcast ContextStatusNotify", 0, [[]], [], [], ["mbsSessionId"], []⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the MBS session is a location dependent broadcast service"]], [], [], ["areaSessionId"], []⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["information of NG-RANs has to be transferred to the MB-SMF"]], [], [], ["n2MbsSmInfoList"], []⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the consumer requested to establish the broadcast MBS session context and all NG-RANs have responded"]], [], [], ["operationStatus"], ["MBS_SESSION_START_COMPLETE"]⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the consumer requested to update the broadcast MBS session context and all NG-RANs have responded"]], [], [], ["operationStatus"], ["MBS_SESSION_UPDATE_COMPLETE"]⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the maximum response time of the establishment elapsed before all NG-RANs responded"]], [], [], ["operationStatus"], ["MBS_SESSION_START_INCOMPLETE"]⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the maximum response time of the update elapsed before all NG-RANs responded"]], [], [], ["operationStatus"], ["MBS_SESSION_UPDATE_INCOMPLETE"]⟩]
/-- The notification has the identity of the MBS session; for a service that depends on the location, the area session identity; the containers that NG-RAN nodes sent for the consumer; and, after a creation or an update, `operationStatus`: that it is complete, when all the nodes have answered, or that it is not, when the longest time passed before. -/
abbrev broadcastNoticeHasItsContent : Rule (AmfSent "broadcast notice has its content") where
  sources := [⟨"29.518", "5.6.2.5"⟩, ⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents broadcastNoticeHasItsContentContents).isEmpty
  demands x := (x.contents broadcastNoticeHasItsContentContents).all x.contains
  respected := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"mbsSessionId\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Broadcast ContextStatusNotify", told := [("the maximum response time of the update elapsed before all NG-RANs responded", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastNoticeHasItsContent.watch : Watch broadcastNoticeHasItsContent where read := amfMessages "broadcast notice has its content"

/-- The containers of NG-RAN nodes in an answer or a notification about a broadcast session. -/
def AmfSent.ranContainers {a : String} (x : AmfSent a) : List Json := if x.procedureIn ["Broadcast ContextCreate", "Broadcast ContextUpdate", "Broadcast ContextStatusNotify"] && (x.isRequest == x.procedureIn ["Broadcast ContextStatusNotify"] || x.isSuccess) then placesIn ["n2MbsSmInfoList", "*"] x.json else []

/-- Each container that goes to the MB-SMF, or, in its answer to a notification, to the AMF, has the identity of the NG-RAN node that sent it or that it is for. -/
abbrev containersNameTheirNode : Rule (AmfSent "containers name their node") where
  sources := [⟨"29.518", "5.6.2.2"⟩, ⟨"29.518", "5.6.2.3"⟩, ⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.ranContainers.isEmpty
  demands x := x.ranContainers.all fun c => c.has "ranId"
  respected := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"mbsSessionId\":{},\"n2MbsSmInfoList\":[{\"ranId\":{}}]}" }
  broken := { sent := procedureAnswer "Broadcast ContextCreate" 201 "{\"mbsSessionId\":{},\"n2MbsSmInfoList\":[{\"ngapIeType\":\"x\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containersNameTheirNode.watch : Watch containersNameTheirNode where read := amfMessages "containers name their node"

/-- What it may do. -/
def releaseRequiredByNodesMayBeHandledCases : List CommonDuty := [
  ⟨"reports the release to the MB-SMF with operationEvents", [["NG-RANs required the release of the broadcast MBS session"]]⟩,
  ⟨"attempts to re-establish the MBS session in these NG-RANs after some time", [["NG-RANs required the release of the broadcast MBS session"]]⟩]
/-- When NG-RAN nodes ask for the release of the session, the AMF may, by the policy of the operator, tell it to the MB-SMF, or try after some time to set the session up again in these nodes. -/
abbrev releaseRequiredByNodesMayBeHandled : Rule (AmfDeed "release required by nodes may be handled") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue releaseRequiredByNodesMayBeHandledCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "reports the release to the MB-SMF with operationEvents", told := [("NG-RANs required the release of the broadcast MBS session", true)], done := true }
  broken := { nfType := "AMF", deed := "attempts to re-establish the MBS session in these NG-RANs after some time", told := [("NG-RANs required the release of the broadcast MBS session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRequiredByNodesMayBeHandled.watch : Watch releaseRequiredByNodesMayBeHandled where read := amfDeeds "release required by nodes may be handled"

/-- What it has then. -/
def requiredReleaseIsDescribedContents : List ProcedureContent := [
  ⟨"Broadcast ContextStatusNotify", 0, [["the notification reports that NG-RANs required the release of the broadcast MBS session"]], [], [], ["operationEvents", "*", "opEventType"], ["NG_RAN_EVENT"]⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the notification reports that NG-RANs required the release of the broadcast MBS session"]], [], [], ["operationEvents", "*", "ngranFailureEventList", "*", "ngranId"], []⟩,
  ⟨"Broadcast ContextStatusNotify", 0, [["the notification reports that NG-RANs required the release of the broadcast MBS session"]], [], [], ["operationEvents", "*", "ngranFailureEventList", "*", "ngranFailureIndication"], ["NG_RAN_REQUIRED_RELEASE"]⟩]
/-- When it tells this, `operationEvents` has the type `NG_RAN_EVENT` and an entry for each of these nodes, with the indication `NG_RAN_REQUIRED_RELEASE`. -/
abbrev requiredReleaseIsDescribed : Rule (AmfSent "required release is described") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents requiredReleaseIsDescribedContents).isEmpty
  demands x := (x.contents requiredReleaseIsDescribedContents).all x.contains
  respected := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"mbsSessionId\":{\"x\":1},\"operationEvents\":[{\"opEventType\":\"NG_RAN_EVENT\",\"ngranFailureEventList\":[{\"ngranId\":{\"x\":1},\"ngranFailureIndication\":\"NG_RAN_REQUIRED_RELEASE\"}]}]}", told := [("the notification reports that NG-RANs required the release of the broadcast MBS session", true)] }
  broken := { sent := procedureAsk "Broadcast ContextStatusNotify", told := [("the notification reports that NG-RANs required the release of the broadcast MBS session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredReleaseIsDescribed.watch : Watch requiredReleaseIsDescribed where read := amfMessages "required release is described"

/-- What it may do. -/
def sessionMayBeRestoredByTheConsumerCases : List CommonDuty := [
  ⟨"attempts to re-establish the MBS session in these NG-RANs after some time", [["it was notified that NG-RANs required the release of the broadcast MBS session"]]⟩]
/-- Told of this, the MB-SMF may try after some time to set the session up again in these nodes, by its policies. -/
abbrev sessionMayBeRestoredByTheConsumer : Rule (AmfDeed "session may be restored by the consumer") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .may
  actors := ["MB-SMF"]
  applies x := x.isNf && ["MB_SMF"].contains x.nfType && x.isDue sessionMayBeRestoredByTheConsumerCases
  demands x := x.done
  respected := { nfType := "MB_SMF", deed := "attempts to re-establish the MBS session in these NG-RANs after some time", told := [("it was notified that NG-RANs required the release of the broadcast MBS session", true)], done := true }
  broken := { nfType := "MB_SMF", deed := "attempts to re-establish the MBS session in these NG-RANs after some time", told := [("it was notified that NG-RANs required the release of the broadcast MBS session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayBeRestoredByTheConsumer.watch : Watch sessionMayBeRestoredByTheConsumer where read := amfDeeds "session may be restored by the consumer"

/-- What it does. -/
def sessionReleasedByAllNodesEndsCases : List CommonDuty := [
  ⟨"releases the broadcast MBS session context", [["all NG-RANs that serve the broadcast MBS session required its release"]]⟩,
  ⟨"sends a ContextStatusNotify request that the context is released", [["all NG-RANs that serve the broadcast MBS session required its release"]]⟩]
/-- When all the nodes that serve the session ask for its release, the AMF releases the context and tells the MB-SMF so. -/
abbrev sessionReleasedByAllNodesEnds : Rule (AmfDeed "session released by all nodes ends") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue sessionReleasedByAllNodesEndsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the broadcast MBS session context", told := [("all NG-RANs that serve the broadcast MBS session required its release", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a ContextStatusNotify request that the context is released", told := [("all NG-RANs that serve the broadcast MBS session required its release", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleasedByAllNodesEnds.watch : Watch sessionReleasedByAllNodesEnds where read := amfDeeds "session released by all nodes ends"

/-- What it has. -/
def releasedSessionIsMarkedContents : List ProcedureContent := [
  ⟨"Broadcast ContextStatusNotify", 0, [["the notification reports that the broadcast MBS session context is released"]], [], [], ["releasedInd"], ["true"]⟩]
/-- This notification has `releasedInd` with the value true. -/
abbrev releasedSessionIsMarked : Rule (AmfSent "released session is marked") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents releasedSessionIsMarkedContents).isEmpty
  demands x := (x.contents releasedSessionIsMarkedContents).all x.contains
  respected := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"mbsSessionId\":{\"x\":1},\"releasedInd\":true}", told := [("the notification reports that the broadcast MBS session context is released", true)] }
  broken := { sent := procedureAsk "Broadcast ContextStatusNotify", told := [("the notification reports that the broadcast MBS session context is released", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedSessionIsMarked.watch : Watch releasedSessionIsMarked where read := amfMessages "released session is marked"

/-- What it then lacks. -/
def keptSessionIsNotMarkedContents : List ProcedureContent := [
  ⟨"Broadcast ContextStatusNotify", 0, [["the broadcast MBS session context is not released"]], [], [], ["releasedInd"], ["true"]⟩]
/-- Without such a release, a notification does not have `releasedInd` with the value true. -/
abbrev keptSessionIsNotMarked : Rule (AmfSent "kept session is not marked") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents keptSessionIsNotMarkedContents).isEmpty
  demands x := (x.contents keptSessionIsNotMarkedContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"mbsSessionId\":{\"x\":1}}", told := [("the broadcast MBS session context is not released", true)] }
  broken := { sent := procedureAsk "Broadcast ContextStatusNotify" "{\"releasedInd\":true}", told := [("the broadcast MBS session context is not released", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionIsNotMarked.watch : Watch keptSessionIsNotMarked where read := amfMessages "kept session is not marked"

/-- The codes of success. -/
def broadcastNoticeIsAcknowledgedCodes : List ProcedureAnswer := [
  ⟨"Broadcast ContextStatusNotify", [["the notification has no container with a Broadcast Session Transport Request Transfer"]], [], [204]⟩,
  ⟨"Broadcast ContextStatusNotify", [[]], [(["n2MbsSmInfoList", "*", "ngapIeType"], "BC_TRA_REQ")], [200]⟩]
/-- The consumer that accepts the notification answers 204, and 200 when it has a request for the transport of the session. -/
abbrev broadcastNoticeIsAcknowledged : Rule (AmfSent "broadcast notice is acknowledged") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isSuccess && !(x.answers broadcastNoticeIsAcknowledgedCodes).isEmpty
  demands x := (x.answers broadcastNoticeIsAcknowledgedCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "Broadcast ContextStatusNotify" 204, told := [("the notification has no container with a Broadcast Session Transport Request Transfer", true)] }
  broken := { sent := procedureAnswer "Broadcast ContextStatusNotify" 204 (asked := "{\"n2MbsSmInfoList\":[{\"ngapIeType\":\"BC_TRA_REQ\"}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastNoticeIsAcknowledged.watch : Watch broadcastNoticeIsAcknowledged where read := amfMessages "broadcast notice is acknowledged"

/-- What it has. -/
def transportRequestIsAnsweredContents : List ProcedureContent := [
  ⟨"Broadcast ContextStatusNotify", 200, [[]], [], [(["n2MbsSmInfoList", "*", "ngapIeType"], "BC_TRA_REQ")], ["n2MbsSmInfoList", "*", "ngapIeType"], ["BC_TRA_RSP", "BC_TRA_FAIL"]⟩,
  ⟨"Broadcast ContextStatusNotify", 200, [[]], [], [(["n2MbsSmInfoList", "*", "ngapIeType"], "BC_TRA_REQ")], ["n2MbsSmInfoList", "*", "ngapData"], []⟩]
/-- This answer 200 has containers with the response to the request for the transport, or with its failure. -/
abbrev transportRequestIsAnswered : Rule (AmfSent "transport request is answered") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.byNf && !(x.contents transportRequestIsAnsweredContents).isEmpty
  demands x := (x.contents transportRequestIsAnsweredContents).all x.contains
  respected := { sent := procedureAnswer "Broadcast ContextStatusNotify" 200 "{\"mbsSessionId\":{\"x\":1},\"n2MbsSmInfoList\":[{\"ranId\":{\"x\":1},\"ngapData\":{\"x\":1},\"ngapIeType\":\"BC_TRA_RSP\"}]}" (asked := "{\"n2MbsSmInfoList\":[{\"ngapIeType\":\"BC_TRA_REQ\"}]}") }
  broken := { sent := procedureAnswer "Broadcast ContextStatusNotify" 200 (asked := "{\"n2MbsSmInfoList\":[{\"ngapIeType\":\"BC_TRA_REQ\"}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportRequestIsAnswered.watch : Watch transportRequestIsAnswered where read := amfMessages "transport request is answered"

/-- A notification that fails or is redirected is answered 307 or 308, as its table has no other, or with an error code that 29.500 makes mandatory for a POST. -/
abbrev refusedBroadcastNoticeHasAListedCode : Rule (AmfSent "refused broadcast notice has alisted code") where
  sources := [⟨"29.518", "5.6.2.5"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && x.isFailure && x.procedureIn ["Broadcast ContextStatusNotify"]
  demands x := x.failsAsListed ⟨"Broadcast ContextStatusNotify", [(307, []), (308, [])], ""⟩
  respected := { sent := procedureAnswer "Broadcast ContextStatusNotify" 307 "" [("location", "http://smf2.example.com/notify/7")] }
  broken := { sent := procedureAnswer "Broadcast ContextStatusNotify" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedBroadcastNoticeHasAListedCode.watch : Watch refusedBroadcastNoticeHasAListedCode where read := amfMessages "refused broadcast notice has alisted code"

end FiveG.Amf
