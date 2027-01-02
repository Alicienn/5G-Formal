import FiveG.Amf.ProceduresServices

/-! How a network function has the AMF locate a UE, is told of the events of a location, asks for what the network knows of the place of a UE, and cancels the reports of its location (29.518 5.5). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## To locate a UE -/

/-- The procedures in which a consumer such as a GMLC asks for the location of a UE with ProvidePositioningInfo, as `about` names them. -/
def positioningProcedures : List String := ["5GC-MT-LR without UDM query", "5GC-MT-LR", "initiation and reporting of location events", "location continuity for the handover of an emergency session from NG-RAN", "5GC-MT-LR for multiple locations without UDM query", "SL-MT-LR with an LMF",
  "SL-MT-LR for periodic or triggered location events", "5GC-MT-LR with sidelink positioning"]

/-- In the procedures of `positioningProcedures`, a network function such as a GMLC asks for the present or the deferred location of a UE with ProvidePositioningInfo. -/
abbrev locationIsAskedForInItsProcedures : Rule (AmfDeed "location is asked for in its procedures") where
  sources := [⟨"29.518", "5.5.1"⟩, ⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.deed == "invokes ProvidePositioningInfo" && positioningProcedures.contains x.about && x.holds ["it needs the current or deferred location of the UE"]
  demands x := x.done
  respected := { nfType := "GMLC", deed := "invokes ProvidePositioningInfo", about := "5GC-MT-LR", told := [("it needs the current or deferred location of the UE", true)], done := true }
  broken := { nfType := "GMLC", deed := "invokes ProvidePositioningInfo", about := "SL-MT-LR with an LMF", told := [("it needs the current or deferred location of the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationIsAskedForInItsProcedures.watch : Watch locationIsAskedForInItsProcedures where read := amfDeeds "location is asked for in its procedures"

/-- The occasions. -/
def otherLocationOperationsHaveTheirUseCases : List CommonDuty := [
  ⟨"invokes ProvideLocationInfo", [["it needs the Network Provided Location Information of the UE"]]⟩,
  ⟨"invokes CancelLocation", [["periodic or event triggered location reports of the UE are to be cancelled"]]⟩]
/-- A network function such as a UDM asks with ProvideLocationInfo for what the network knows of the location of a UE. One such as a GMLC cancels with CancelLocation the reports of a location in periods or at events, when an application function or an external client wants them no more. -/
abbrev otherLocationOperationsHaveTheirUse : Rule (AmfDeed "other location operations have their use") where
  sources := [⟨"29.518", "5.5.1"⟩, ⟨"29.518", "5.5.2.4.1"⟩, ⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue otherLocationOperationsHaveTheirUseCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes ProvideLocationInfo", told := [("it needs the Network Provided Location Information of the UE", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes CancelLocation", told := [("periodic or event triggered location reports of the UE are to be cancelled", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherLocationOperationsHaveTheirUse.watch : Watch otherLocationOperationsHaveTheirUse where read := amfDeeds "other location operations have their use"

/-- The operations of this rule. -/
def locationRequestsHaveTheirMethodAndUriOperations : List String := ["ProvidePositioningInfo", "ProvideLocationInfo", "CancelLocation"]
/-- A request of this service is a POST on its custom operation of the context of the UE: `provide-pos-info`, `provide-loc-info` or `cancel-pos-info` (`locationProcedures`). -/
abbrev locationRequestsHaveTheirMethodAndUri : Rule (AmfSent "location requests have their method and uri") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩, ⟨"29.518", "5.5.2.4.1"⟩, ⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.intent.any locationRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "ProvidePositioningInfo" "{\"lcsClientType\":{\"x\":1},\"lcsLocation\":{\"x\":1}}", intent := some "ProvidePositioningInfo" }
  broken := { sent := { procedureAsk "CancelLocation" with request := { (procedureAsk "CancelLocation").request with method := "HEAD" } }, intent := some "CancelLocation" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationRequestsHaveTheirMethodAndUri.watch : Watch locationRequestsHaveTheirMethodAndUri where read := amfMessages "location requests have their method and uri"

/-- What follows. -/
def lmfIsAskedForTheLocationCases : List CommonDuty := [
  ⟨"invokes the location service of an LMF", [["it accepted a ProvidePositioningInfo request", "the location of the UE has to be determined"]]⟩]
/-- A request for the location makes the AMF ask an LMF. -/
abbrev lmfIsAskedForTheLocation : Rule (AmfDeed "lmf is asked for the location") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue lmfIsAskedForTheLocationCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "invokes the location service of an LMF", told := [("it accepted a ProvidePositioningInfo request", true), ("the location of the UE has to be determined", true)], done := true }
  broken := { nfType := "AMF", deed := "invokes the location service of an LMF", told := [("it accepted a ProvidePositioningInfo request", true), ("the location of the UE has to be determined", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lmfIsAskedForTheLocation.watch : Watch lmfIsAskedForTheLocation where read := amfDeeds "lmf is asked for the location"

/-- What it may have. -/
def locationRequestMayHaveItsOptionsContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["lcsClientType"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["lcsQoS"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["mappedQoSEps"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["lcsSupportedGADShapes"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["scheduledLocTime"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["reliableLocReq"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["ueUnawareInd"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["lmfId"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["reportingInd"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["integrityRequirements"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["requestedRangingSlResult"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [[]], [], [], ["relatedUes"], []⟩]
/-- The request for the location may say: whether an emergency service or a commercial one asks; the quality that the location must have, also in the terms of EPS; the shapes that are supported; the time for which it is wanted; that it must be reliable; that the UE is not to know; the LMF to take; where reports are allowed; the requirements on integrity; which results of ranging and sidelink positioning are wanted, and the other UEs that take part. -/
abbrev locationRequestMayHaveItsOptions : Rule (AmfSent "location request may have its options") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents locationRequestMayHaveItsOptionsContents).isEmpty
  demands x := (x.contents locationRequestMayHaveItsOptionsContents).any x.contains
  respected := { sent := procedureAsk "ProvidePositioningInfo" "{\"lcsClientType\":{\"x\":1},\"lcsLocation\":{\"x\":1},\"lcsQoS\":{\"x\":1},\"mappedQoSEps\":{\"x\":1},\"lcsSupportedGADShapes\":{\"x\":1},\"scheduledLocTime\":{\"x\":1},\"reliableLocReq\":{\"x\":1},\"ueUnawareInd\":{\"x\":1},\"lmfId\":{\"x\":1},\"reportingInd\":{\"x\":1},\"integrityRequirements\":{\"x\":1},\"requestedRangingSlResult\":{\"x\":1},\"relatedUes\":{\"x\":1}}" }
  broken := { sent := procedureAsk "ProvidePositioningInfo" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationRequestMayHaveItsOptions.watch : Watch locationRequestMayHaveItsOptions where read := amfMessages "location request may have its options"

/-- When the URI is there. -/
def wantedLocationEventsHaveTheirUriContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 0, [["the consumer wants to be notified of location change information or deferred location information"]], [], [], ["locationNotificationUri"], []⟩]
/-- When the consumer wants to be told of a change of the location or of a deferred location, its request has the URI for the notification. -/
abbrev wantedLocationEventsHaveTheirUri : Rule (AmfSent "wanted location events have their uri") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents wantedLocationEventsHaveTheirUriContents).isEmpty
  demands x := (x.contents wantedLocationEventsHaveTheirUriContents).all x.contains
  respected := { sent := procedureAsk "ProvidePositioningInfo" "{\"lcsClientType\":{\"x\":1},\"lcsLocation\":{\"x\":1},\"locationNotificationUri\":{\"x\":1}}", told := [("the consumer wants to be notified of location change information or deferred location information", true)] }
  broken := { sent := procedureAsk "ProvidePositioningInfo", told := [("the consumer wants to be notified of location change information or deferred location information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wantedLocationEventsHaveTheirUri.watch : Watch wantedLocationEventsHaveTheirUri where read := amfMessages "wanted location events have their uri"

/-- What it may add. -/
def severalLocationsMayBeAskedForContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 0, [["the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service"]], [], [], ["intermediateLocationInd"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [["the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service"]], [], [], ["maxRespTime"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [["the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service"]], [], [], ["lirGmlcCallBackUri"], []⟩,
  ⟨"ProvidePositioningInfo", 0, [["the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service"]], [], [], ["lirReference"], []⟩]
/-- For several locations in turn, asked for by a regulatory service, the request may also say that intermediate answers are accepted, the longest time for the answer, the address of the GMLC for them and the reference number of the request. -/
abbrev severalLocationsMayBeAskedFor : Rule (AmfSent "several locations may be asked for") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents severalLocationsMayBeAskedForContents).isEmpty
  demands x := (x.contents severalLocationsMayBeAskedForContents).any x.contains
  respected := { sent := procedureAsk "ProvidePositioningInfo" "{\"lcsClientType\":{\"x\":1},\"lcsLocation\":{\"x\":1},\"intermediateLocationInd\":{\"x\":1},\"maxRespTime\":{\"x\":1},\"lirGmlcCallBackUri\":{\"x\":1},\"lirReference\":{\"x\":1}}", told := [("the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service", true)] }
  broken := { sent := procedureAsk "ProvidePositioningInfo", told := [("the request belongs to a 5GC-MT-LR procedure for multiple locations for a regulatory location service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalLocationsMayBeAskedFor.watch : Watch severalLocationsMayBeAskedFor where read := amfMessages "several locations may be asked for"

/-- What it then lacks. -/
def singleLocationHasNoIntermediateOnesContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 0, [["the request does not belong to a 5GC-MT-LR procedure for multiple locations for a regulatory location service"]], [], [], ["intermediateLocationInd"], ["true"]⟩]
/-- Outside such a procedure, the request does not say that intermediate answers are accepted. -/
abbrev singleLocationHasNoIntermediateOnes : Rule (AmfSent "single location has no intermediate ones") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents singleLocationHasNoIntermediateOnesContents).isEmpty
  demands x := (x.contents singleLocationHasNoIntermediateOnesContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "ProvidePositioningInfo" "{\"lcsClientType\":{\"x\":1},\"lcsLocation\":{\"x\":1}}", told := [("the request does not belong to a 5GC-MT-LR procedure for multiple locations for a regulatory location service", true)] }
  broken := { sent := procedureAsk "ProvidePositioningInfo" "{\"intermediateLocationInd\":true}", told := [("the request does not belong to a 5GC-MT-LR procedure for multiple locations for a regulatory location service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleLocationHasNoIntermediateOnes.watch : Watch singleLocationHasNoIntermediateOnes where read := amfMessages "single location has no intermediate ones"

/-! ## The answer -/

/-- The codes of success. -/
def locationSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"ProvidePositioningInfo", [["the location of the UE was requested for now"]], [], [200]⟩,
  ⟨"ProvidePositioningInfo", [["a deferred location is accepted"]], [], [204]⟩]
/-- The AMF that succeeds answers 200 to a request for the location, or 204 when it takes on a deferred one. -/
abbrev locationSuccessHasItsCode : Rule (AmfSent "location success has its code") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers locationSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers locationSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 200, told := [("the location of the UE was requested for now", true)] }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 200, told := [("a deferred location is accepted", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationSuccessHasItsCode.watch : Watch locationSuccessHasItsCode where read := amfMessages "location success has its code"

/-- The operations of this rule. -/
def deferredLocationHasNoContentOperations : List String := ["ProvidePositioningInfo"]
/-- The answer 204 has no content. -/
abbrev deferredLocationHasNoContent : Rule (AmfSent "deferred location has no content") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && x.status != 200 && x.procedureIn deferredLocationHasNoContentOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 204 }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredLocationHasNoContent.watch : Watch deferredLocationHasNoContent where read := amfMessages "deferred location has no content"

/-- What it may have. -/
def locationAnswerMayHaveItsResultsContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 200, [[]], [], [], ["locationEstimate"], []⟩,
  ⟨"ProvidePositioningInfo", 200, [[]], [], [], ["ageOfLocationEstimate"], []⟩,
  ⟨"ProvidePositioningInfo", 200, [[]], [], [], ["accuracyFulfilmentIndicator"], []⟩,
  ⟨"ProvidePositioningInfo", 200, [[]], [], [], ["positioningDataList"], []⟩]
/-- The answer 200 may have the location, its age and its accuracy, and how it was found. -/
abbrev locationAnswerMayHaveItsResults : Rule (AmfSent "location answer may have its results") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationAnswerMayHaveItsResultsContents).isEmpty
  demands x := (x.contents locationAnswerMayHaveItsResultsContents).any x.contains
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 200 "{\"locationEstimate\":{\"x\":1},\"ageOfLocationEstimate\":{\"x\":1},\"accuracyFulfilmentIndicator\":{\"x\":1},\"positioningDataList\":{\"x\":1}}" }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAnswerMayHaveItsResults.watch : Watch locationAnswerMayHaveItsResults where read := amfMessages "location answer may have its results"

/-- What it has in these cases. -/
def locationAnswerNamesWhatFollowsContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 200, [["the request was invoked during a handover"]], [], [], ["targetServingNode"], []⟩,
  ⟨"ProvidePositioningInfo", 200, [["the LMF sends the location determination to the GMLC directly"]], [], [], ["directReportInd"], ["true"]⟩,
  ⟨"ProvidePositioningInfo", 200, [["the LMF sends the location determination to the GMLC directly"]], [], [], ["supportedFeatures"], []⟩]
/-- In a handover, the answer 200 has the identity of the target AMF. When the LMF is to send the location to the GMLC directly, it has `directReportInd` with the value true, and the supported features. -/
abbrev locationAnswerNamesWhatFollows : Rule (AmfSent "location answer names what follows") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationAnswerNamesWhatFollowsContents).isEmpty
  demands x := (x.contents locationAnswerNamesWhatFollowsContents).all x.contains
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 200 "{\"targetServingNode\":{\"x\":1}}", told := [("the request was invoked during a handover", true)] }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 200, told := [("the LMF sends the location determination to the GMLC directly", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAnswerNamesWhatFollows.watch : Watch locationAnswerNamesWhatFollows where read := amfMessages "location answer names what follows"

/-- When it is not true. -/
def directReportIsNotToldInVainContents : List ProcedureContent := [
  ⟨"ProvidePositioningInfo", 200, [["the LMF does not send the location determination to the GMLC directly"]], [], [], ["directReportInd"], ["true"]⟩]
/-- `directReportInd` is not true when the LMF does not send the location to the GMLC directly. -/
abbrev directReportIsNotToldInVain : Rule (AmfSent "direct report is not told in vain") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents directReportIsNotToldInVainContents).isEmpty
  demands x := (x.contents directReportIsNotToldInVainContents).all fun r => !x.contains r
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 200, told := [("the LMF does not send the location determination to the GMLC directly", true)] }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 200 "{\"directReportInd\":true}", told := [("the LMF does not send the location determination to the GMLC directly", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportIsNotToldInVain.watch : Watch directReportIsNotToldInVain where read := amfMessages "direct report is not told in vain"

/-- How it is refused. -/
def missingLmfShouldBeToldCases : List ProcedureRefusal := [
  ⟨"ProvidePositioningInfo", [["the AMF finds no LMF with the LMF identity of the request", "no other LMF is configured as backup"]], [(["lmfId"], "")], 403, "REQUESTED_LMF_NOT_AVAILABLE"⟩]
/-- When the AMF finds no LMF with the identity that the consumer gave, and no other is configured to take its place, it should answer 403 with `REQUESTED_LMF_NOT_AVAILABLE`. -/
abbrev missingLmfShouldBeTold : Rule (AmfSent "missing lmf should be told") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals missingLmfShouldBeToldCases).isEmpty
  demands x := (x.refusals missingLmfShouldBeToldCases).any x.refusesAs
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 403 "{\"cause\":\"REQUESTED_LMF_NOT_AVAILABLE\"}" (asked := "{\"lmfId\":{\"x\":1}}"), told := [("the AMF finds no LMF with the LMF identity of the request", true), ("no other LMF is configured as backup", true)] }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 400 (asked := "{\"lmfId\":{\"x\":1}}"), told := [("the AMF finds no LMF with the LMF identity of the request", true), ("no other LMF is configured as backup", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingLmfShouldBeTold.watch : Watch missingLmfShouldBeTold where read := amfMessages "missing lmf should be told"

/-- A request for the location that fails for another reason does not have the error `REQUESTED_LMF_NOT_AVAILABLE`. -/
abbrev missingLmfIsNotToldOtherwise : Rule (AmfSent "missing lmf is not told otherwise") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && x.is "the failure is not that an LMF asked for by its identity is missing without a backup" && x.procedureIn ["ProvidePositioningInfo"]
  demands x := (x.errorGiven == some "REQUESTED_LMF_NOT_AVAILABLE") == false
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 403 "{\"cause\":\"POSITIONING_DENIED\"}", told := [("the failure is not that an LMF asked for by its identity is missing without a backup", true)] }
  broken := { sent := procedureAnswer "ProvidePositioningInfo" 403 "{\"cause\":\"REQUESTED_LMF_NOT_AVAILABLE\"}", told := [("the failure is not that an LMF asked for by its identity is missing without a backup", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingLmfIsNotToldOtherwise.watch : Watch missingLmfIsNotToldOtherwise where read := amfMessages "missing lmf is not told otherwise"

/-- The codes and the application errors, from the tables of 6.4.3. -/
def locationFailures : List ProcedureFailure := [
  ⟨"ProvidePositioningInfo", [(307, []), (308, []), (403, ["USER_UNKNOWN", "DETACHED_USER", "POSITIONING_DENIED", "UNSPECIFIED", "REQUESTED_LMF_NOT_AVAILABLE"]), (409, ["HO_TO_EPS"]), (500, ["POSITIONING_FAILED"]), (504, ["UNREACHABLE_USER", "PEER_NOT_RESPONDING"])], ""⟩,
  ⟨"ProvideLocationInfo", [(307, []), (308, []), (403, ["UNSPECIFIED"]), (404, ["CONTEXT_NOT_FOUND"])], ""⟩,
  ⟨"CancelLocation", [(307, []), (308, []), (403, ["USER_UNKNOWN", "LOCATION_SESSION_UNKNOWN", "UNSPECIFIED"]), (504, ["UNREACHABLE_USER", "PEER_NOT_RESPONDING"])], ""⟩]
/-- A request of this service that fails or is redirected is answered with a code that the table of its operation lists (`locationFailures`), or with an error code that 29.500 makes mandatory for a POST. -/
abbrev failedLocationRequestHasAListedCode : Rule (AmfSent "failed location request has alisted code") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩, ⟨"29.518", "5.5.2.4.1"⟩, ⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures locationFailures).isEmpty
  demands x := (x.failures locationFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 403 "{\"cause\":\"POSITIONING_DENIED\"}" }
  broken := { sent := procedureAnswer "CancelLocation" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedLocationRequestHasAListedCode.watch : Watch failedLocationRequestHasAListedCode where read := amfMessages "failed location request has alisted code"

/-- An answer 4xx or 5xx has problem details. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedLocationRequestIsExplained : Rule (AmfSent "failed location request is explained") where
  sources := [⟨"29.518", "5.5.2.2.1"⟩, ⟨"29.518", "5.5.2.4.1"⟩, ⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures locationFailures).isEmpty
  demands x := (x.failures locationFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "ProvidePositioningInfo" 403 "{\"cause\":\"POSITIONING_DENIED\"}" }
  broken := { sent := procedureAnswer "CancelLocation" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedLocationRequestIsExplained.watch : Watch failedLocationRequestIsExplained where read := amfMessages "failed location request is explained"

/-! ## Notification of events -/

/-- The occasions. -/
def locationEventsAreNotifiedCases : List CommonDuty := [
  ⟨"notifies the GMLC with EventNotify", [["the event belongs to a regulatory service", "an emergency session of the UE is initiated", "the GMLC is to be notified"], ["the event belongs to a regulatory service", "an emergency session of the UE is handed over", "the GMLC is to be notified"], ["the event belongs to a regulatory service", "an emergency session of the UE is terminated", "the GMLC is to be notified"], ["the event belongs to a deferred location request", "the deferred location for periodic, area or motion events is activated"], ["the event belongs to a deferred location request", "an event report of the deferred location is to be delivered"]]⟩]
/-- The AMF tells the GMLC with EventNotify of the events of a location: that an emergency session begins, is handed over or ends; and, for a deferred location, that it is activated, or that an event to report has come, such as that the UE is available. -/
abbrev locationEventsAreNotified : Rule (AmfDeed "location events are notified") where
  sources := [⟨"29.518", "5.5.1"⟩, ⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue locationEventsAreNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "notifies the GMLC with EventNotify", told := [("the event belongs to a regulatory service", true), ("an emergency session of the UE is initiated", true), ("the GMLC is to be notified", true)], done := true }
  broken := { nfType := "AMF", deed := "notifies the GMLC with EventNotify", told := [("the event belongs to a regulatory service", true), ("an emergency session of the UE is initiated", true), ("the GMLC is to be notified", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationEventsAreNotified.watch : Watch locationEventsAreNotified where read := amfDeeds "location events are notified"

/-- Where it goes. -/
def regulatoryEventsHaveTheirUriCases : List CommonDuty := [
  ⟨"sends the notification to the callback URI registered in the NRF or to the GMLC URI provisioned in the AMF", [["the event belongs to a regulatory service", "the GMLC registered notification endpoints for location notifications in the NRF"]]⟩,
  ⟨"sends the notification to the GMLC URI provisioned in the AMF", [["the event belongs to a regulatory service", "the GMLC registered no notification endpoint for location notifications in the NRF"]]⟩]
/-- For an event of a regulatory service, the notification goes to the URI that the GMLC registered in the NRF for the notifications of a location, if it did, or to the URI of the GMLC that the AMF is configured with. -/
abbrev regulatoryEventsHaveTheirUri : Rule (AmfDeed "regulatory events have their uri") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue regulatoryEventsHaveTheirUriCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the notification to the callback URI registered in the NRF or to the GMLC URI provisioned in the AMF", told := [("the event belongs to a regulatory service", true), ("the GMLC registered notification endpoints for location notifications in the NRF", true)], done := true }
  broken := { nfType := "AMF", deed := "sends the notification to the GMLC URI provisioned in the AMF", told := [("the event belongs to a regulatory service", true), ("the GMLC registered no notification endpoint for location notifications in the NRF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regulatoryEventsHaveTheirUri.watch : Watch regulatoryEventsHaveTheirUri where read := amfDeeds "regulatory events have their uri"

/-- A notification about a location is a POST; for a deferred location it goes to the URI that the GMLC gave in its request for the location. -/
abbrev deferredEventsGoToTheUriGiven : Rule (AmfSent "deferred events go to the uri given") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isRequest && x.byAmf && x.intent == some "Location EventNotify"
  demands x := x.asksAs "Location EventNotify"
  respected := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":{\"x\":1},\"supi\":\"imsi-123450000000001\"}", intent := some "Location EventNotify" }
  broken := { sent := { procedureAsk "Location EventNotify" with request := { (procedureAsk "Location EventNotify").request with method := "PUT" } }, intent := some "Location EventNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredEventsGoToTheUriGiven.watch : Watch deferredEventsGoToTheUriGiven where read := amfMessages "deferred events go to the uri given"

/-- The notification has the kind of the event and the identity of the UE, its SUPI or its PEI. -/
abbrev locationNoticeNamesItsEventAndUe : Rule (AmfSent "location notice names its event and ue") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isRequest && x.byAmf && x.procedureIn ["Location EventNotify"]
  demands x := x.shows (["locationEvent"], "") && (x.shows (["supi"], "") || x.shows (["pei"], ""))
  respected := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":\"EMERGENCY_CALL_RELEASE\",\"pei\":\"imei-123450000000001\"}" }
  broken := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":\"EMERGENCY_CALL_RELEASE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationNoticeNamesItsEventAndUe.watch : Watch locationNoticeNamesItsEventAndUe where read := amfMessages "location notice names its event and ue"

/-- What it may have. -/
def locationNoticeMayHaveMoreContents : List ProcedureContent := [
  ⟨"Location EventNotify", 0, [[]], [], [], ["gpsi"], []⟩,
  ⟨"Location EventNotify", 0, [[]], [], [], ["locationEstimate"], []⟩,
  ⟨"Location EventNotify", 0, [[]], [], [], ["localLocationEstimate"], []⟩,
  ⟨"Location EventNotify", 0, [[]], [], [], ["civicAddress"], []⟩,
  ⟨"Location EventNotify", 0, [[]], [], [], ["mscServerId"], []⟩,
  ⟨"Location EventNotify", 0, [[]], [], [], ["positioningDataList"], []⟩,
  ⟨"Location EventNotify", 0, [["the notification is about the activation of periodic or triggered location"]], [], [], ["servingLMFIdentification"], []⟩]
/-- It may also have the GPSI, the location as a shape, as a local or as a civic one, the identity of the MSC server and how the location was found; and the LMF that serves, when periodic or triggered reports are activated. -/
abbrev locationNoticeMayHaveMore : Rule (AmfSent "location notice may have more") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationNoticeMayHaveMoreContents).isEmpty
  demands x := (x.contents locationNoticeMayHaveMoreContents).any x.contains
  respected := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":{\"x\":1},\"supi\":\"imsi-123450000000001\",\"gpsi\":{\"x\":1},\"locationEstimate\":{\"x\":1},\"localLocationEstimate\":{\"x\":1},\"civicAddress\":{\"x\":1},\"mscServerId\":{\"x\":1},\"positioningDataList\":{\"x\":1}}" }
  broken := { sent := procedureAsk "Location EventNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationNoticeMayHaveMore.watch : Watch locationNoticeMayHaveMore where read := amfMessages "location notice may have more"

/-- When it is there. -/
def periodicEstimatesAreMarkedContents : List ProcedureContent := [
  ⟨"Location EventNotify", 0, [["the notification belongs to a deferred periodic location procedure", "the LMF indicated that the periodic location estimates are based on NRPPa periodic measurement"]], [], [], ["nrppaPeriodicInd"], ["true"]⟩]
/-- In the reports of a deferred periodic location, the notification has `nrppaPeriodicInd` with the value true when the LMF said that the estimates come from periodic measurements of NRPPa. -/
abbrev periodicEstimatesAreMarked : Rule (AmfSent "periodic estimates are marked") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents periodicEstimatesAreMarkedContents).isEmpty
  demands x := (x.contents periodicEstimatesAreMarkedContents).all x.contains
  respected := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":{\"x\":1},\"supi\":\"imsi-123450000000001\",\"nrppaPeriodicInd\":true}", told := [("the notification belongs to a deferred periodic location procedure", true), ("the LMF indicated that the periodic location estimates are based on NRPPa periodic measurement", true)] }
  broken := { sent := procedureAsk "Location EventNotify", told := [("the notification belongs to a deferred periodic location procedure", true), ("the LMF indicated that the periodic location estimates are based on NRPPa periodic measurement", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicEstimatesAreMarked.watch : Watch periodicEstimatesAreMarked where read := amfMessages "periodic estimates are marked"

/-- When it is not there. -/
def otherEstimatesAreNotMarkedContents : List ProcedureContent := [
  ⟨"Location EventNotify", 0, [["the LMF did not indicate that the periodic location estimates are based on NRPPa periodic measurement"]], [], [], ["nrppaPeriodicInd"], []⟩]
/-- It does not have it when the LMF did not say so. -/
abbrev otherEstimatesAreNotMarked : Rule (AmfSent "other estimates are not marked") where
  sources := [⟨"29.518", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents otherEstimatesAreNotMarkedContents).isEmpty
  demands x := (x.contents otherEstimatesAreNotMarkedContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "Location EventNotify" "{\"locationEvent\":{\"x\":1},\"supi\":\"imsi-123450000000001\"}", told := [("the LMF did not indicate that the periodic location estimates are based on NRPPa periodic measurement", true)] }
  broken := { sent := procedureAsk "Location EventNotify" "{\"nrppaPeriodicInd\":{\"x\":1}}", told := [("the LMF did not indicate that the periodic location estimates are based on NRPPa periodic measurement", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherEstimatesAreNotMarked.watch : Watch otherEstimatesAreNotMarked where read := amfMessages "other estimates are not marked"

/-! ## What the network knows of the location -/

/-- The request says which information is wanted (RequestLocInfo). -/
abbrev locationInformationIsNamed : Rule (AmfSent "location information is named") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["ProvideLocationInfo"]
  demands x := x.json.isObject && ["req5gsLoc", "reqCurrentLoc", "reqRatType", "reqTimeZone"].any x.json.has
  respected := { sent := procedureAsk "ProvideLocationInfo" "{\"req5gsLoc\":true}" }
  broken := { sent := procedureAsk "ProvideLocationInfo" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationInformationIsNamed.watch : Watch locationInformationIsNamed where read := amfMessages "location information is named"

/-- How it is asked for. -/
def currentLocationIsAskedForContents : List ProcedureContent := [
  ⟨"ProvideLocationInfo", 0, [["the consumer desires the current location of the UE"]], [], [], ["reqCurrentLoc"], ["true"]⟩]
/-- A consumer that wants the present location sets `reqCurrentLoc` to true. -/
abbrev currentLocationIsAskedFor : Rule (AmfSent "current location is asked for") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents currentLocationIsAskedForContents).isEmpty
  demands x := (x.contents currentLocationIsAskedForContents).all x.contains
  respected := { sent := procedureAsk "ProvideLocationInfo" "{\"reqCurrentLoc\":true}", told := [("the consumer desires the current location of the UE", true)] }
  broken := { sent := procedureAsk "ProvideLocationInfo", told := [("the consumer desires the current location of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentLocationIsAskedFor.watch : Watch currentLocationIsAskedFor where read := amfMessages "current location is asked for"

/-- The codes of success. -/
def locationInformationSuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"ProvideLocationInfo", [[]], [], [200]⟩,
  ⟨"CancelLocation", [[]], [], [204]⟩]
/-- The AMF that gives this information answers 200, and the AMF that accepts to cancel the reports 204. -/
abbrev locationInformationSuccessHasItsCode : Rule (AmfSent "location information success has its code") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩, ⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers locationInformationSuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers locationInformationSuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "ProvideLocationInfo" 200 }
  broken := { sent := procedureAnswer "CancelLocation" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationInformationSuccessHasItsCode.watch : Watch locationInformationSuccessHasItsCode where read := amfMessages "location information success has its code"

/-- The answer 200 has the location information of the UE (ProvideLocInfo). -/
abbrev locationInformationIsGiven : Rule (AmfSent "location information is given") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 200 && x.asked (["req5gsLoc"], "true") && x.procedureIn ["ProvideLocationInfo"]
  demands x := x.shows (["location"], "") || x.shows (["additionalLocation"], "") || x.shows (["geoInfo"], "")
  respected := { sent := procedureAnswer "ProvideLocationInfo" 200 "{\"location\":{\"nrLocation\":{}}}" (asked := "{\"req5gsLoc\":true}") }
  broken := { sent := procedureAnswer "ProvideLocationInfo" 200 "" (asked := "{\"req5gsLoc\":true}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationInformationIsGiven.watch : Watch locationInformationIsGiven where read := amfMessages "location information is given"

/-- What the AMF does. -/
def currentLocationIsLookedForCases : List CommonDuty := [
  ⟨"initiates a paging procedure to the UE", [["a request has reqCurrentLoc set to true", "the UE is in RM-REGISTERED over 3GPP access", "the UE is in CM-IDLE"]]⟩,
  ⟨"triggers a single standalone location report of the NG-RAN with the event type direct", [["a request has reqCurrentLoc set to true", "the UE is in RM-REGISTERED over 3GPP access", "the UE is in CM-CONNECTED"]]⟩]
/-- For a request for the present location, the AMF pages a UE that is idle over 3GPP access. For one that is connected there, it has the NG-RAN report the location once, with the event type `direct` in the Location Reporting Control message. -/
abbrev currentLocationIsLookedFor : Rule (AmfDeed "current location is looked for") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue currentLocationIsLookedForCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "initiates a paging procedure to the UE", told := [("a request has reqCurrentLoc set to true", true), ("the UE is in RM-REGISTERED over 3GPP access", true), ("the UE is in CM-IDLE", true)], done := true }
  broken := { nfType := "AMF", deed := "triggers a single standalone location report of the NG-RAN with the event type direct", told := [("a request has reqCurrentLoc set to true", true), ("the UE is in RM-REGISTERED over 3GPP access", true), ("the UE is in CM-CONNECTED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentLocationIsLookedFor.watch : Watch currentLocationIsLookedFor where read := amfDeeds "current location is looked for"

/-- What it says. -/
def locationSaysIfItIsCurrentContents : List ProcedureContent := [
  ⟨"ProvideLocationInfo", 200, [["the UE is in RM-REGISTERED over 3GPP access", "the paging of the UE succeeded"], ["the UE is in RM-REGISTERED over 3GPP access", "the NG-RAN reported the current location of the UE"]], [], [(["reqCurrentLoc"], "true")], ["location"], []⟩,
  ⟨"ProvideLocationInfo", 200, [["the UE is in RM-REGISTERED over 3GPP access", "the paging of the UE succeeded"], ["the UE is in RM-REGISTERED over 3GPP access", "the NG-RAN reported the current location of the UE"]], [], [(["reqCurrentLoc"], "true")], ["currentLoc"], ["true"]⟩,
  ⟨"ProvideLocationInfo", 200, [["the UE is in RM-REGISTERED over 3GPP access", "the UE did not respond to the paging"], ["the UE is in RM-REGISTERED over 3GPP access", "the NG-RAN reported the last known location of the UE with a timestamp"]], [], [(["reqCurrentLoc"], "true")], ["location"], []⟩,
  ⟨"ProvideLocationInfo", 200, [["the UE is in RM-REGISTERED over 3GPP access", "the UE did not respond to the paging"], ["the UE is in RM-REGISTERED over 3GPP access", "the NG-RAN reported the last known location of the UE with a timestamp"]], [], [(["reqCurrentLoc"], "true")], ["currentLoc"], ["false"]⟩]
/-- The answer to such a request has the location and says what it is: `currentLoc` is true when the page succeeded or the NG-RAN reported the present location; it is false, with the last known location, when the UE did not answer the page or the NG-RAN reported this one with its time. -/
abbrev locationSaysIfItIsCurrent : Rule (AmfSent "location says if it is current") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents locationSaysIfItIsCurrentContents).isEmpty
  demands x := (x.contents locationSaysIfItIsCurrentContents).all x.contains
  respected := { sent := procedureAnswer "ProvideLocationInfo" 200 "{\"location\":{\"x\":1},\"currentLoc\":true}" (asked := "{\"reqCurrentLoc\":true}"), told := [("the UE is in RM-REGISTERED over 3GPP access", true), ("the paging of the UE succeeded", true)] }
  broken := { sent := procedureAnswer "ProvideLocationInfo" 200 (asked := "{\"reqCurrentLoc\":true}"), told := [("the UE is in RM-REGISTERED over 3GPP access", true), ("the UE did not respond to the paging", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationSaysIfItIsCurrent.watch : Watch locationSaysIfItIsCurrent where read := amfMessages "location says if it is current"

/-- For a UE registered over non-3GPP access, the answer 200 has the latest location of this access. -/
abbrev otherAccessLocationIsGiven : Rule (AmfSent "other access location is given") where
  sources := [⟨"29.518", "5.5.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 200 && x.is "the UE is in RM-REGISTERED over non-3GPP access" && x.procedureIn ["ProvideLocationInfo"]
  demands x := x.shows (["location", "n3gaLocation"], "") || x.shows (["additionalLocation", "n3gaLocation"], "")
  respected := { sent := procedureAnswer "ProvideLocationInfo" 200 "{\"location\":{\"n3gaLocation\":{}}}" (asked := "{\"req5gsLoc\":true}"), told := [("the UE is in RM-REGISTERED over non-3GPP access", true)] }
  broken := { sent := procedureAnswer "ProvideLocationInfo" 200 "{\"location\":{\"nrLocation\":{}}}" (asked := "{\"req5gsLoc\":true}"), told := [("the UE is in RM-REGISTERED over non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessLocationIsGiven.watch : Watch otherAccessLocationIsGiven where read := amfMessages "other access location is given"

/-! ## To cancel the reports -/

/-- What the request has. -/
def cancellationNamesItsReportsContents : List ProcedureContent := [
  ⟨"CancelLocation", 0, [[]], [], [], ["supi"], []⟩,
  ⟨"CancelLocation", 0, [[]], [], [], ["hgmlcCallBackURI"], []⟩,
  ⟨"CancelLocation", 0, [[]], [], [], ["ldrReference"], []⟩]
/-- The request to cancel the reports says which ones (CancelPosInfo): of which UE, for which address of the GMLC and with which reference. -/
abbrev cancellationNamesItsReports : Rule (AmfSent "cancellation names its reports") where
  sources := [⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents cancellationNamesItsReportsContents).isEmpty
  demands x := (x.contents cancellationNamesItsReportsContents).all x.contains
  respected := { sent := procedureAsk "CancelLocation" "{\"supi\":\"imsi-123450000000001\",\"hgmlcCallBackURI\":\"http://smf1.example.com/notify/7\",\"ldrReference\":\"ab\"}" }
  broken := { sent := procedureAsk "CancelLocation" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationNamesItsReports.watch : Watch cancellationNamesItsReports where read := amfMessages "cancellation names its reports"

/-- The operations of this rule. -/
def cancellationHasNoContentOperations : List String := ["CancelLocation"]
/-- The answer 204 to it has no content. -/
abbrev cancellationHasNoContent : Rule (AmfSent "cancellation has no content") where
  sources := [⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && x.status != 200 && x.procedureIn cancellationHasNoContentOperations
  demands x := x.sent.body.isEmpty
  respected := { sent := procedureAnswer "CancelLocation" 204 }
  broken := { sent := procedureAnswer "CancelLocation" 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cancellationHasNoContent.watch : Watch cancellationHasNoContent where read := amfMessages "cancellation has no content"

/-- When the UE is left alone. -/
def networkMeasurementsAreCancelledWithoutTheUeCases : List CommonDuty := [
  ⟨"starts the procedures to cancel the location towards the UE", [["it received a CancelLocation request", "the request has nrppaPeriodicInd with the value true"]]⟩]
/-- When the request has `nrppaPeriodicInd` with the value true, the AMF does nothing towards the UE to cancel its location. -/
abbrev networkMeasurementsAreCancelledWithoutTheUe : Rule (AmfDeed "network measurements are cancelled without the ue") where
  sources := [⟨"29.518", "5.5.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue networkMeasurementsAreCancelledWithoutTheUeCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "starts the procedures to cancel the location towards the UE", told := [("it received a CancelLocation request", true), ("the request has nrppaPeriodicInd with the value true", true)], done := false }
  broken := { nfType := "AMF", deed := "starts the procedures to cancel the location towards the UE", told := [("it received a CancelLocation request", true), ("the request has nrppaPeriodicInd with the value true", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMeasurementsAreCancelledWithoutTheUe.watch : Watch networkMeasurementsAreCancelledWithoutTheUe where read := amfDeeds "network measurements are cancelled without the ue"

end FiveG.Amf
