import FiveG.Amf.ProceduresServices
import FiveG.Amf.Deeds
import FiveG.Amf.Enumerations
import FiveG.Amf.ObjectNotes

/-! What the readings of 29.518 5.2 and 6.1 of January 2027 found missing in the communication service of the AMF: one rule for each demand, beside those of the other files. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## What is supported -/

/-- Multipart messages are supported in the answers that give a UE context to another AMF, those of UEContextTransfer and of CreateUEContext: they too have binary parts, such as the radio capability of the UE or the N2 information for the source. `about`: the operation; `known`: that it is the answer. -/
abbrev contextAnswersSupportMultipart : Rule (AmfDeed "context answers support multipart") where
  sources := [⟨"29.518", "6.1.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports multipart messages in an operation" && x.knows "message" == ["response"] && ["UEContextTransfer", "CreateUEContext"].contains x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "UEContextTransfer", known := [("message", "response")], done := true }
  broken := { nfType := "AMF", deed := "supports multipart messages in an operation", about := "CreateUEContext", known := [("message", "response")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextAnswersSupportMultipart.watch : Watch contextAnswersSupportMultipart where read := amfDeeds "context answers support multipart"

/-- The operations whose tables have ProblemDetails for an answer, with its status codes, where the error is not one that an SCP alone makes. The other bodies are in `commBodies`. -/
def errorBodies : List (String × List String) := [
  ("ReleaseUEContext", ["403", "404"]), ("UEContextTransfer", ["403", "404"]), ("RegistrationStatusUpdate", ["403", "404"]), ("RelocateUEContext", ["403"]), ("CancelRelocateUEContext", ["403", "404"]),
  ("N1N2MessageUnSubscribe", ["404"]), ("N1N2MessageTransfer", ["403", "404"]), ("AMFStatusChangeSubscribe", ["403"]), ("AMFStatusChangeUnSubscribe", ["404"]), ("AMFStatusChangeSubscribe, to change a subscription", ["403"]),
  ("NonUeN2InfoSubscribe", ["403"]), ("NonUeN2InfoUnSubscribe", ["404"]), ("AMFStatusChangeNotify", ["404"]), ("N1MessageNotify", ["403"])]
example : errorBodies.all (fun (o, _) => (CommOp.ofName o).isSome) = true := by decide +kernel

/-- ProblemDetails is supported as the body of the answers of `errorBodies`, which the tables of these operations give for an error of the AMF, or of the consumer for a notification. `about`: the operation; `known`: the type and the status code. -/
abbrev errorBodiesAreSupported : Rule (AmfDeed "error bodies are supported") where
  sources := [⟨"29.518", "6.1.3.2.4.2.2"⟩, ⟨"29.518", "6.1.3.2.4.4.2"⟩, ⟨"29.518", "6.1.3.2.4.5.2"⟩, ⟨"29.518", "6.1.3.2.4.6.2"⟩, ⟨"29.518", "6.1.3.2.4.7.2"⟩, ⟨"29.518", "6.1.3.4.3.1"⟩, ⟨"29.518", "6.1.3.5.3.1"⟩, ⟨"29.518", "6.1.3.6.3.1"⟩, ⟨"29.518", "6.1.3.7.3.1"⟩, ⟨"29.518", "6.1.3.7.3.2"⟩, ⟨"29.518", "6.1.3.9.3.1"⟩, ⟨"29.518", "6.1.3.10.3.1"⟩, ⟨"29.518", "6.1.5.2.3.1"⟩, ⟨"29.518", "6.1.5.4.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a data structure in an operation" && (x.knows "type").contains "ProblemDetails" && errorBodies.any fun (o, l) => o == x.about && l.any (x.knows "message").contains
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a data structure in an operation", about := "ReleaseUEContext", known := [("type", "ProblemDetails"), ("message", "404")], done := true }
  broken := { nfType := "AMF", deed := "supports a data structure in an operation", about := "N1N2MessageTransfer", known := [("type", "ProblemDetails"), ("message", "403")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorBodiesAreSupported.watch : Watch errorBodiesAreSupported where read := amfDeeds "error bodies are supported"

/-- The header 3gpp-Sbi-Producer-Id of a 201 answer names another AMF, in which the UE context was created. When the context is in the AMF that answers, the header is not there. -/
abbrev ownContextNeedsNoProducerIdentity : Rule (AmfSent "own context needs no producer identity") where
  sources := [⟨"29.518", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.answersTo [.createContext] && x.status == 201 && x.is "the UE context was created in the AMF that answers"
  demands x := (x.header "3gpp-sbi-producer-id").isNone
  respected := { sent := commAnswer .createContext 201 "{\"ueContext\":{}}", told := [("the UE context was created in the AMF that answers", true)] }
  broken := { sent := commAnswer .createContext 201 "{\"ueContext\":{}}" (headers := [("3gpp-sbi-producer-id", "nfinst=4947a69a-f61b-4bc1-b9da-47c9c5d14b64")]), told := [("the UE context was created in the AMF that answers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownContextNeedsNoProducerIdentity.watch : Watch ownContextNeedsNoProducerIdentity where read := amfMessages "own context needs no producer identity"

/-- What the answer has, for which request. -/
def releasedIdentitiesAreAnsweredContents : List ProcedureContent := [
  ⟨"EBIAssignment", 200, [[]], [], [(["releasedEbiList"], "")], ["releasedEbiList"], []⟩]
/-- When the request to assign EPS bearer identities has `releasedEbiList`, the answer 200 has this list too: the identities that the AMF released. -/
abbrev releasedIdentitiesAreAnswered : Rule (AmfSent "released identities are answered") where
  sources := [⟨"29.518", "6.1.3.2.4.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents releasedIdentitiesAreAnsweredContents).isEmpty
  demands x := (x.contents releasedIdentitiesAreAnsweredContents).all x.contains
  respected := { sent := procedureAnswer "EBIAssignment" 200 "{\"pduSessionId\":5,\"assignedEbiList\":[],\"releasedEbiList\":[6]}" (asked := "{\"pduSessionId\":5,\"releasedEbiList\":[6]}") }
  broken := { sent := procedureAnswer "EBIAssignment" 200 "{\"pduSessionId\":5,\"assignedEbiList\":[]}" (asked := "{\"pduSessionId\":5,\"releasedEbiList\":[6]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedIdentitiesAreAnswered.watch : Watch releasedIdentitiesAreAnswered where read := amfMessages "released identities are answered"

/-- What is not done, and when. -/
def correlationIdentityComesFromTheAmfCases : List CommonDuty := [
  ⟨"names the UE by this LCS correlation identity in N1N2MessageTransfer", [["the AMF gave the LMF no such identity in a request for a location"]]⟩]
/-- An LCS correlation identity stands for the UE in the URI of N1N2MessageTransfer only when the AMF gave it to the LMF in an earlier request for a location. -/
abbrev correlationIdentityComesFromTheAmf : Rule (AmfDeed "correlation identity comes from the amf") where
  sources := [⟨"29.518", "6.1.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue correlationIdentityComesFromTheAmfCases
  demands x := x.done == false
  respected := { nfType := "LMF", deed := "names the UE by this LCS correlation identity in N1N2MessageTransfer", told := [("the AMF gave the LMF no such identity in a request for a location", true)], done := false }
  broken := { nfType := "LMF", deed := "names the UE by this LCS correlation identity in N1N2MessageTransfer", told := [("the AMF gave the LMF no such identity in a request for a location", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIdentityComesFromTheAmf.watch : Watch correlationIdentityComesFromTheAmf where read := amfDeeds "correlation identity comes from the amf"

/-- What the answer may have, and when. -/
def retryMayBePutOffContents : List ProcedureContent := [
  ⟨"N1N2MessageTransfer", 409, [["the consumer is to hold back its further transfers"]], [], [], ["errInfo", "retryAfter"], []⟩,
  ⟨"N1N2MessageTransfer", 504, [["the consumer is to hold back its further transfers"]], [], [], ["errInfo", "retryAfter"], []⟩]
/-- The AMF may add to the error of a message transfer, with 409 or 504, the time after which the consumer may try again, so that it sends no further requests meanwhile. -/
abbrev retryMayBePutOff : Rule (AmfSent "retry may be put off") where
  sources := [⟨"29.518", "6.1.3.5.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents retryMayBePutOffContents).isEmpty
  demands x := (x.contents retryMayBePutOffContents).any x.contains
  respected := { sent := procedureAnswer "N1N2MessageTransfer" 504 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"},\"errInfo\":{\"retryAfter\":10}}", told := [("the consumer is to hold back its further transfers", true)] }
  broken := { sent := procedureAnswer "N1N2MessageTransfer" 409 "{\"error\":{\"cause\":\"HIGHER_PRIORITY_REQUEST_ONGOING\"}}", told := [("the consumer is to hold back its further transfers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retryMayBePutOff.watch : Watch retryMayBePutOff where read := amfMessages "retry may be put off"

/-- The AMF may add to the notification of a failed transfer the time after which the consumer may try again, so that it sends no further requests meanwhile. -/
abbrev failureNoticeMayPutOffARetry : Rule (AmfSent "failure notice may put off a retry") where
  sources := [⟨"29.518", "6.1.5.6.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && x.asksFor [.notifyFailure] && x.is "the consumer is to hold back its further transfers"
  demands x := x.json.has "retryAfter"
  respected := { sent := commAsk .notifyFailure "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\",\"retryAfter\":10}", told := [("the consumer is to hold back its further transfers", true)] }
  broken := { sent := commAsk .notifyFailure "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}", told := [("the consumer is to hold back its further transfers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoticeMayPutOffARetry.watch : Watch failureNoticeMayPutOffARetry where read := amfMessages "failure notice may put off a retry"

/-- The types that Namf_Communication takes from the common data types of 29.571. -/
def commonTypesOfTheAmf : List String := [
  "Snssai", "Arp", "PduSessionId", "Guami", "AmfName", "Supi", "Cause", "ProblemDetails", "SupportedFeatures", "TimeZone", "UserLocation", "AccessType", "NfInstanceId", "Uri", "Ecgi", "Ncgi",
  "Uint16", "5Qi", "Pei", "Dnn", "Gpsi", "GroupId", "PlmnId", "RfspIndex", "TraceData", "NgApCause", "Area", "ServiceAreaRestriction", "CoreNetworkType", "Ambr", "SliceMbr", "GlobalRanNodeId",
  "NfGroupId", "DurationSec", "StnSr", "CMsisdn", "DateTime", "SmallDataRateStatus", "NfSetId", "NfServiceSetId", "PlmnAssiUeRadioCapId", "ManAssiUeRadioCapId", "NrV2xAuth", "LteV2xAuth", "BitRate",
  "Pc5QoSPara", "PduSessionInfo", "PcfUeCallbackInfo", "MoExpDataCounter", "NssaaStatus", "JobType", "MeasurementLteForMdt", "MeasurementNrForMdt", "ReportingTrigger", "ReportIntervalMdt",
  "ReportAmountMdt", "CollectionPeriodRmmLteMdt", "MeasurementPeriodLteMdt", "AreaScope", "PositioningMethodMdt", "ReportIntervalNrMdt", "CollectionPeriodRmmNrMdt", "SensorMeasurement",
  "ScheduledCommunicationTime", "StationaryIndication", "TrafficProfile", "BatteryIndication", "UeAuth", "PartitioningCriteria", "RedirectResponse", "CagId", "PresenceInfo", "Fqdn", "PresenceState",
  "SatelliteBackhaulCategory", "WirelineServiceAreaRestriction", "PartiallyAllowedSnssai", "VarRepPeriod", "SliceUsageControlInfo", "BluetoothMeasurement", "WlanMeasurement", "Tai",
  "RefToBinaryData", "Uinteger", "PlmnIdNid", "EnergySavingIndicator"]
def commonTypePlace (t : String) : Option String := if t == "NFType" then some "29.510" else if t == "AmfEventSubscription" then some "29.518 6.2" else if commonTypesOfTheAmf.contains t then some "29.571" else none

/-- A data type of `commonTypesOfTheAmf` is the one of 29.571; `NFType` is the one of 29.510, and `AmfEventSubscription` the one that the event exposure service of the AMF defines (29.518 6.2). `about`: the type; `known`: the specification. The types from other places are in `commTypesFromElsewhere`. -/
abbrev commonTypesComeFromTheirPlaces : Rule (AmfDeed "common types come from their places") where
  sources := [⟨"29.518", "6.1.6.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "takes a data type from a specification" && x.done && (commonTypePlace x.about).isSome && !(x.knows "specification").isEmpty
  demands x := (x.knows "specification").all fun s => commonTypePlace x.about == some s
  respected := { nfType := "AMF", deed := "takes a data type from a specification", about := "Guami", known := [("specification", "29.571")], done := true }
  broken := { nfType := "AMF", deed := "takes a data type from a specification", about := "NFType", known := [("specification", "29.571")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonTypesComeFromTheirPlaces.watch : Watch commonTypesComeFromTheirPlaces where read := amfDeeds "common types come from their places"

/-! ## Objects and values -/

/-- `extBufSupport` is true only when extended buffering is permitted in the procedure for which the message is transferred. -/
abbrev extendedBufferingNeedsItsPermission : Rule (CommonValue "extended buffering needs its permission") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "N1N2MessageTransferReqData" && someFails x.told ["extended buffering is permitted in the procedure"]
  demands x := x.text "extBufSupport" != "true"
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"extBufSupport\":false}", told := [("extended buffering is permitted in the procedure", false)] }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{\"extBufSupport\":true}", told := [("extended buffering is permitted in the procedure", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedBufferingNeedsItsPermission.watch : Watch extendedBufferingNeedsItsPermission where read := commValues "extended buffering needs its permission"

/-- What is not done, and when. -/
def messageTakesTheAccessNamedCases : List CommonDuty := [
  ⟨"sends the N1 message or the N2 information over another access type than the one of targetAccess", [["the request to transfer the message has targetAccess"]]⟩]
/-- When `targetAccess` is in the request, the AMF sends the message to the UE over this access: for an SMF the N2 information of a multi-access PDU session, for an LMF the LPP message. -/
abbrev messageTakesTheAccessNamed : Rule (AmfDeed "message takes the access named") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue messageTakesTheAccessNamedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends the N1 message or the N2 information over another access type than the one of targetAccess", told := [("the request to transfer the message has targetAccess", true)], done := false }
  broken := { nfType := "AMF", deed := "sends the N1 message or the N2 information over another access type than the one of targetAccess", told := [("the request to transfer the message has targetAccess", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageTakesTheAccessNamed.watch : Watch messageTakesTheAccessNamed where read := amfDeeds "message takes the access named"

/-- What is done and when. -/
def eventSubscriptionShouldKeepItsBackgroundCases : List CommonDuty := [
  ⟨"gives with the event subscription the binding indications that it received for its notifications or for its changes", [["it gives the event subscription in a UE context", "it supports the binding procedures", "it received such binding indications"]]⟩,
  ⟨"gives with the event subscription the type of the network function that created it", [["it gives the event subscription in a UE context", "it knows this type"]]⟩]
/-- The source AMF should pass on, with an event subscription in the UE context, what it knows of its creator: the binding indications that it received, when it supports the binding procedures, and the type of the network function that created the subscription. -/
abbrev eventSubscriptionShouldKeepItsBackground : Rule (AmfDeed "event subscription should keep its background") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue eventSubscriptionShouldKeepItsBackgroundCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives with the event subscription the binding indications that it received for its notifications or for its changes", told := [("it gives the event subscription in a UE context", true), ("it supports the binding procedures", true), ("it received such binding indications", true)], done := true }
  broken := { nfType := "AMF", deed := "gives with the event subscription the type of the network function that created it", told := [("it gives the event subscription in a UE context", true), ("it knows this type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventSubscriptionShouldKeepItsBackground.watch : Watch eventSubscriptionShouldKeepItsBackground where read := amfDeeds "event subscription should keep its background"

/-- What is done and when. -/
def failedSmfInstanceMayBeLookedUpCases : List CommonDuty := [
  ⟨"finds the affected PDU session contexts by their smfServiceInstanceId", [["a service instance of an SMF failed or restarted"]]⟩]
/-- From `smfServiceInstanceId` the AMF may see which PDU sessions are affected when a service instance of an SMF fails or restarts. -/
abbrev failedSmfInstanceMayBeLookedUp : Rule (AmfDeed "failed smf instance may be looked up") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue failedSmfInstanceMayBeLookedUpCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "finds the affected PDU session contexts by their smfServiceInstanceId", told := [("a service instance of an SMF failed or restarted", true)], done := true }
  broken := { nfType := "AMF", deed := "finds the affected PDU session contexts by their smfServiceInstanceId", told := [("a service instance of an SMF failed or restarted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedSmfInstanceMayBeLookedUp.watch : Watch failedSmfInstanceMayBeLookedUp where read := amfDeeds "failed smf instance may be looked up"

/-- The error of the application, of an EBI assignment or of the creation of a UE context that fails, is in the `cause` of the ProblemDetails in `error`. -/
abbrev applicationErrorIsTheCause : Rule (CommonValue "application error is the cause") where
  sources := [⟨"29.518", "6.1.6.2.40"⟩, ⟨"29.518", "6.1.6.2.43"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AssignEbiError", "UeContextCreateError"].contains x.type && !(x.knows "application error").isEmpty
  demands x := (placesIn ["error", "cause"] x.value).any fun c => (x.knows "application error").contains (plainText c)
  respected := { type := "UeContextCreateError", value := readJson "{\"error\":{\"status\":403,\"cause\":\"HANDOVER_FAILURE\"}}", known := [("application error", "HANDOVER_FAILURE")] }
  broken := { type := "AssignEbiError", value := readJson "{\"error\":{\"status\":403,\"detail\":\"EBI_EXHAUSTED\"},\"failureDetails\":{}}", known := [("application error", "EBI_EXHAUSTED")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationErrorIsTheCause.watch : Watch applicationErrorIsTheCause where read := commValues "application error is the cause"

/-- When a transfer of N2 information that belongs to no UE fails, the ProblemDetails in `error` has a `cause`, which tells more of the error. -/
abbrev failedTransferOfNoUeHasACause : Rule (CommonValue "failed transfer of no ue has a cause") where
  sources := [⟨"29.518", "6.1.6.2.45"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "N2InformationTransferError"
  demands x := !(placesIn ["error", "cause"] x.value).isEmpty
  respected := { type := "N2InformationTransferError", value := readJson "{\"error\":{\"status\":403,\"cause\":\"UNSPECIFIED\"}}" }
  broken := { type := "N2InformationTransferError", value := readJson "{\"error\":{\"status\":403}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedTransferOfNoUeHasACause.watch : Watch failedTransferOfNoUeHasACause where read := commValues "failed transfer of no ue has a cause"

/-- The procedure codes of the responses to warnings, as 38.413 9.4.7 has them. -/
def warningCodes : List (String × String) := [("WRITE-REPLACE WARNING RESPONSE", "51"), ("PWS CANCEL RESPONSE", "32")]

/-- `ngapMessageType` is the procedure code that NGAP gives to the response: 51 for the one to a warning that is written or replaced, 32 for the one to its cancellation (`warningCodes`). -/
abbrev warningResponseHasItsCode : Rule (CommonValue "warning response has its code") where
  sources := [⟨"29.518", "6.1.6.2.46"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "PWSResponseData" && warningCodes.any fun (m, _) => (x.knows "NGAP message").contains m
  demands x := warningCodes.any fun (m, c) => (x.knows "NGAP message").contains m && x.text "ngapMessageType" == c
  respected := { type := "PWSResponseData", value := readJson "{\"ngapMessageType\":51,\"serialNumber\":1,\"messageIdentifier\":4370}", known := [("NGAP message", "WRITE-REPLACE WARNING RESPONSE")] }
  broken := { type := "PWSResponseData", value := readJson "{\"ngapMessageType\":51,\"serialNumber\":1,\"messageIdentifier\":4370}", known := [("NGAP message", "PWS CANCEL RESPONSE")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def warningResponseHasItsCode.watch : Watch warningResponseHasItsCode where read := commValues "warning response has its code"

def keysUnder (j : Json) (field : String) : List String := (j.values field).flatMap fun | .object l => l.map (·.1) | _ => []
/-- The event has an area at this place of this list. -/
def hasAreaAt (event : Json) (list key : String) : Bool := (event.values list).any fun
  | .array l => list == "areaList" && (List.range l.length).any (toString · == key)
  | v => list == "presenceInfoList" && v.has key
/-- The JSON pointer leads to an area of an event of this subscription. -/
def leadsToAnArea (subscription : Json) (pointer : String) : Bool := match cut '/' pointer with
  | ["", list, key] => (placesIn ["eventList", "*"] subscription).any (hasAreaAt · list key)
  | ["", "eventList", n, list, key] => (subscription.values "eventList").any fun | .array l => (List.range l.length).any fun i => toString i == n && (l[i]?).any (hasAreaAt · list key) | _ => false
  | _ => false

/-- Each key of `aoiStateList` leads to an area of an event of the subscription: to an element of its `areaList`, or to an entry of its `presenceInfoList`. The path may begin at the subscription or at the event. -/
abbrev areaStateBelongsToAnArea : Rule (CommonValue "area state belongs to an area") where
  sources := [⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "ExtAmfEventSubscription" && !(keysUnder x.value "aoiStateList").isEmpty
  demands x := (keysUnder x.value "aoiStateList").all (leadsToAnArea x.value)
  respected := { type := "ExtAmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{}}]}],\"aoiStateList\":{\"/eventList/0/areaList/0\":{\"presence\":\"IN_AREA\"}}}" }
  broken := { type := "ExtAmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{}}]}],\"aoiStateList\":{\"/eventList/0/areaList/1\":{\"presence\":\"IN_AREA\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaStateBelongsToAnArea.watch : Watch areaStateBelongsToAnArea where read := commValues "area state belongs to an area"

/-- What is not done, and when. -/
def ratOfTheTransferChoosesItsNodesCases : List CommonDuty := [
  ⟨"sends the N2 information to a gNB", [["the ratSelector of the request is E-UTRA"]]⟩,
  ⟨"sends the N2 information to an ng-eNB", [["the ratSelector of the request is NR"]]⟩]
/-- With `ratSelector` E-UTRA the N2 information goes to ng-eNBs only, and with NR to gNBs only. -/
abbrev ratOfTheTransferChoosesItsNodes : Rule (AmfDeed "rat of the transfer chooses its nodes") where
  sources := [⟨"29.518", "6.1.6.3.16"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ratOfTheTransferChoosesItsNodesCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "sends the N2 information to a gNB", told := [("the ratSelector of the request is E-UTRA", true)], done := false }
  broken := { nfType := "AMF", deed := "sends the N2 information to an ng-eNB", told := [("the ratSelector of the request is NR", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratOfTheTransferChoosesItsNodes.watch : Watch ratOfTheTransferChoosesItsNodes where read := amfDeeds "rat of the transfer chooses its nodes"

/-- What happens when the UE moves, and the value that tells it. -/
def changesBetweenNetworks : List (List String × String) := [
  (["the UE moves from its home network to a visited one", "a V-SMF is inserted", "the I-SMF is removed"], "CHANGED"),
  (["the UE moves from a visited network to its home network", "an I-SMF is inserted", "the V-SMF is removed"], "CHANGED"),
  (["the UE moves from a visited network to its home network", "the V-SMF is removed", "no I-SMF is inserted"], "REMOVED")]

/-- When the UE moves between its home network and a visited one, `smfChangeInd` is `CHANGED` if a V-SMF takes the place of an I-SMF or an I-SMF that of a V-SMF, and `REMOVED` if the V-SMF goes and no I-SMF comes (`changesBetweenNetworks`). -/
abbrev changeBetweenNetworksHasItsValue : Rule (CommonValue "change between networks has its value") where
  sources := [⟨"29.518", "6.1.6.3.19"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmfChangeInfo" && changesBetweenNetworks.any fun (c, _) => x.holds c
  demands x := changesBetweenNetworks.any fun (c, v) => x.holds c && x.text "smfChangeInd" == v
  respected := { type := "SmfChangeInfo", value := readJson "{\"pduSessionIdList\":[5],\"smfChangeInd\":\"CHANGED\"}", told := [("the UE moves from its home network to a visited one", true), ("a V-SMF is inserted", true), ("the I-SMF is removed", true)] }
  broken := { type := "SmfChangeInfo", value := readJson "{\"pduSessionIdList\":[5],\"smfChangeInd\":\"CHANGED\"}", told := [("the UE moves from a visited network to its home network", true), ("the V-SMF is removed", true), ("no I-SMF is inserted", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeBetweenNetworksHasItsValue.watch : Watch changeBetweenNetworksHasItsValue where read := commValues "change between networks has its value"

/-- What N2 information of the class RAN encodes is an NGAP message in uplink that belongs to one UE, whichever it is. -/
abbrev ranInformationIsAnUplinkMessage : Rule (AmfDeed "ran information is an uplink message") where
  sources := [⟨"29.518", "6.1.6.4.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "encodes this message as N2 information of the class RAN" && x.done
  demands x := x.holds ["it is an NGAP message", "it is sent in uplink", "it belongs to one UE"]
  respected := { nfType := "AMF", deed := "encodes this message as N2 information of the class RAN", told := [("it is an NGAP message", true), ("it is sent in uplink", true), ("it belongs to one UE", true)], done := true }
  broken := { nfType := "AMF", deed := "encodes this message as N2 information of the class RAN", told := [("it is an NGAP message", true), ("it is sent in uplink", false), ("it belongs to one UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranInformationIsAnUplinkMessage.watch : Watch ranInformationIsAnUplinkMessage where read := amfDeeds "ran information is an uplink message"

/-- What is done and when. -/
def handoverFeatureNamesTheOldAccessCases : List CommonDuty := [
  ⟨"sets targetAccess of N1N2MessageTransfer to the old access type", [["it supports the feature 3GA-N3GA-HO", "the PDU session is handed over between 3GPP and non-3GPP access", "it releases the N2 resources of the PDU session in the old access"]]⟩]
/-- An SMF that supports the feature 3GA-N3GA-HO names in `targetAccess` the old access type when it releases there the N2 resources of a PDU session, in a handover between 3GPP and non-3GPP access. -/
abbrev handoverFeatureNamesTheOldAccess : Rule (AmfDeed "handover feature names the old access") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue handoverFeatureNamesTheOldAccessCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets targetAccess of N1N2MessageTransfer to the old access type", told := [("it supports the feature 3GA-N3GA-HO", true), ("the PDU session is handed over between 3GPP and non-3GPP access", true), ("it releases the N2 resources of the PDU session in the old access", true)], done := true }
  broken := { nfType := "SMF", deed := "sets targetAccess of N1N2MessageTransfer to the old access type", told := [("it supports the feature 3GA-N3GA-HO", true), ("the PDU session is handed over between 3GPP and non-3GPP access", true), ("it releases the N2 resources of the PDU session in the old access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverFeatureNamesTheOldAccess.watch : Watch handoverFeatureNamesTheOldAccess where read := amfDeeds "handover feature names the old access"

/-! ## Service operations of Namf_Communication -/

/-- The source AMF does not answer 200 to the request for the context of a UE, at an initial or a mobility registration, when the registration request did not pass the integrity check. -/
abbrev uncheckedRequestGetsNoContext : Rule (AmfSent "unchecked request gets no context") where
  sources := [⟨"29.518", "5.2.2.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.answersTo [.transferContext] && (x.asked (["reason"], "INIT_REG") || x.asked (["reason"], "MOBI_REG")) && x.isNot "the registration request passes the integrity check"
  demands x := x.status != 200
  respected := { sent := procedureAnswer "UEContextTransfer" 403 "{\"cause\":\"INTEGRITY_CHECK_FAIL\"}" (asked := "{\"reason\":\"MOBI_REG\",\"accessType\":\"3GPP_ACCESS\"}"), told := [("the registration request passes the integrity check", false)] }
  broken := { sent := procedureAnswer "UEContextTransfer" 200 "{\"ueContext\":{}}" (asked := "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\"}"), told := [("the registration request passes the integrity check", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uncheckedRequestGetsNoContext.watch : Watch uncheckedRequestGetsNoContext where read := amfMessages "unchecked request gets no context"

/-- The cause in the notification of a failed transfer of messages is one of those that the description of the notification allows (`failureCauses`). -/
abbrev failedTransferIsToldWithAKnownCause : Rule (AmfSent "failed transfer is told with a known cause") where
  sources := [⟨"29.518", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.asksFor [.notifyFailure]
  demands x := (textAt x.json "cause").any failureCauses.contains
  respected := { sent := commAsk .notifyFailure "{\"cause\":\"AN_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}" }
  broken := { sent := commAsk .notifyFailure "{\"cause\":\"N1_MSG_NOT_TRANSFERRED\",\"n1n2MsgDataUri\":\"http:\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedTransferIsToldWithAKnownCause.watch : Watch failedTransferIsToldWithAKnownCause where read := amfMessages "failed transfer is told with a known cause"

/-- A notification, the subscription that it rests on, the attribute of the subscription with the class, and the place of the class in the notification.
From: 29.518 5.2.2.3.5.1, 29.518 5.2.2.3.6.1, 29.518 5.2.2.4.4.1 -/
structure SubscribedClass where
  notice : String
  subscription : String
  wanted : String
  way : List String
def subscribedClasses : List SubscribedClass := [
  ⟨"N1MessageNotify", "N1N2MessageSubscribe", "n1MessageClass", ["n1MessageContainer", "n1MessageClass"]⟩,
  ⟨"N2InfoNotify", "N1N2MessageSubscribe", "n2InformationClass", ["n2InfoContainer", "n2InformationClass"]⟩,
  ⟨"NonUeN2InfoNotify", "NonUeN2InfoSubscribe", "n2InformationClass", ["n2InfoContainer", "n2InformationClass"]⟩]

/-- What the AMF notifies is what the consumer subscribed to: the N1 message, the N2 information of a UE or the N2 information of no UE has the class that the subscription gives (`subscribedClasses`). -/
abbrev noticeHasTheClassSubscribedTo : Rule (AmfSent "notice has the class subscribed to") where
  sources := [⟨"29.518", "5.2.2.3.5.1"⟩, ⟨"29.518", "5.2.2.3.6.1"⟩, ⟨"29.518", "5.2.2.4.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isRequest && x.procedureBefore.any fun (o, b) => subscribedClasses.any fun c => x.procedureIn [c.notice] && o == c.subscription && b.has c.wanted
  demands x := x.procedureBefore.any fun (o, b) => subscribedClasses.any fun c => x.procedureIn [c.notice] && o == c.subscription && (placesIn c.way x.json).all fun v => (b.values c.wanted).any (plainText · == plainText v)
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageClass\":\"LPP\"}}", follows := some (commTurn .subscribeMessages "{\"n1MessageClass\":\"LPP\",\"n1NotifyCallbackUri\":\"http://smf1.example.com/notify/7\"}" 201 "{}") }
  broken := { sent := procedureAsk "N2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"NRPPa\"}}", follows := some (commTurn .subscribeMessages "{\"n2InformationClass\":\"RAN\",\"n2NotifyCallbackUri\":\"http://smf1.example.com/notify/7\"}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeHasTheClassSubscribedTo.watch : Watch noticeHasTheClassSubscribedTo where read := amfMessages "notice has the class subscribed to"

/-- What the notification has, and when. -/
def laterTimingResponseHasItsPlaceContents : List ProcedureContent := [
  ⟨"NonUeN2InfoNotify", 0, [["a further response of an NG-RAN node came after the answer 200 to the transfer"]], [(["n2InfoContainer", "n2InformationClass"], "TSS")], [], ["n2InfoContainer", "tssInfo", "tssRspPerNgranList"], []⟩]
/-- A failure or a response of an NG-RAN node on the timing synchronisation status, which came after the answer 200, is told to the TSCTSF in `tssRspPerNgranList` of the TSS information. -/
abbrev laterTimingResponseHasItsPlace : Rule (AmfSent "later timing response has its place") where
  sources := [⟨"29.518", "5.2.2.4.1.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents laterTimingResponseHasItsPlaceContents).isEmpty
  demands x := (x.contents laterTimingResponseHasItsPlaceContents).all x.contains
  respected := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{\"tssRspPerNgranList\":[{\"ngranId\":{}}]}}}", told := [("a further response of an NG-RAN node came after the answer 200 to the transfer", true)] }
  broken := { sent := procedureAsk "NonUeN2InfoNotify" "{\"n2NotifySubscriptionId\":\"s7\",\"n2InfoContainer\":{\"n2InformationClass\":\"TSS\",\"tssInfo\":{}}}", told := [("a further response of an NG-RAN node came after the answer 200 to the transfer", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterTimingResponseHasItsPlace.watch : Watch laterTimingResponseHasItsPlace where read := amfMessages "later timing response has its place"

/-! ## Subjects -/

def amfRepairSubject1 : Subject where
  title := "5G AMF: what the readings found missing in the resources of Namf_Communication (29.518)"
  members := [⟨contextAnswersSupportMultipart.watch⟩, ⟨errorBodiesAreSupported.watch⟩, ⟨ownContextNeedsNoProducerIdentity.watch⟩, ⟨releasedIdentitiesAreAnswered.watch⟩, ⟨correlationIdentityComesFromTheAmf.watch⟩, ⟨retryMayBePutOff.watch⟩, ⟨failureNoticeMayPutOffARetry.watch⟩, ⟨commonTypesComeFromTheirPlaces.watch⟩]
  scenario := courseOfAmfDeed 1 contextAnswersSupportMultipart.respected ++
    courseOfAmfDeed 2 errorBodiesAreSupported.respected ++
    courseOfAmfMessage 3 ownContextNeedsNoProducerIdentity.respected ++
    courseOfAmfMessage 4 releasedIdentitiesAreAnswered.respected ++
    courseOfAmfDeed 5 correlationIdentityComesFromTheAmf.respected ++
    courseOfAmfMessage 6 retryMayBePutOff.respected ++
    courseOfAmfMessage 7 failureNoticeMayPutOffARetry.respected ++
    courseOfAmfDeed 8 commonTypesComeFromTheirPlaces.respected
  together := Or.inr (by decide +kernel)

def amfRepairSubject2 : Subject where
  title := "5G AMF: what the readings found missing in the objects of Namf_Communication (29.518)"
  members := [⟨extendedBufferingNeedsItsPermission.watch⟩, ⟨messageTakesTheAccessNamed.watch⟩, ⟨eventSubscriptionShouldKeepItsBackground.watch⟩, ⟨failedSmfInstanceMayBeLookedUp.watch⟩, ⟨applicationErrorIsTheCause.watch⟩, ⟨failedTransferOfNoUeHasACause.watch⟩, ⟨warningResponseHasItsCode.watch⟩, ⟨areaStateBelongsToAnArea.watch⟩, ⟨ratOfTheTransferChoosesItsNodes.watch⟩, ⟨changeBetweenNetworksHasItsValue.watch⟩, ⟨ranInformationIsAnUplinkMessage.watch⟩, ⟨handoverFeatureNamesTheOldAccess.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 extendedBufferingNeedsItsPermission.respected ++
    courseOfAmfDeed 2 messageTakesTheAccessNamed.respected ++
    courseOfAmfDeed 3 eventSubscriptionShouldKeepItsBackground.respected ++
    courseOfAmfDeed 4 failedSmfInstanceMayBeLookedUp.respected ++
    SmPolicy.courseOfPolicyValue 5 applicationErrorIsTheCause.respected ++
    SmPolicy.courseOfPolicyValue 6 failedTransferOfNoUeHasACause.respected ++
    SmPolicy.courseOfPolicyValue 7 warningResponseHasItsCode.respected ++
    SmPolicy.courseOfPolicyValue 8 areaStateBelongsToAnArea.respected ++
    courseOfAmfDeed 9 ratOfTheTransferChoosesItsNodes.respected ++
    SmPolicy.courseOfPolicyValue 10 changeBetweenNetworksHasItsValue.respected ++
    courseOfAmfDeed 11 ranInformationIsAnUplinkMessage.respected ++
    courseOfAmfDeed 12 handoverFeatureNamesTheOldAccess.respected
  together := Or.inr (by decide +kernel)

def amfRepairSubject3 : Subject where
  title := "5G AMF: what the readings found missing in the procedures of Namf_Communication (29.518)"
  members := [⟨uncheckedRequestGetsNoContext.watch⟩, ⟨failedTransferIsToldWithAKnownCause.watch⟩, ⟨noticeHasTheClassSubscribedTo.watch⟩, ⟨laterTimingResponseHasItsPlace.watch⟩]
  scenario := courseOfAmfMessage 1 uncheckedRequestGetsNoContext.respected ++
    courseOfAmfMessage 2 failedTransferIsToldWithAKnownCause.respected ++
    courseOfAmfMessage 3 noticeHasTheClassSubscribedTo.respected ++
    courseOfAmfMessage 4 laterTimingResponseHasItsPlace.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
