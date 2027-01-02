import FiveG.Amf.ProceduresServices

/-! The services of the AMF, their operations and the names of their interfaces (29.518 5.1 and the introductions of 5.2 to 5.8). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## The services -/

/-- The services of the AMF with their operations, as 5.1 and the introduction of each service list them. -/
def amfOperations : List (String × List String) := [
  ("Namf_Communication", ["UEContextTransfer", "RegistrationStatusUpdate", "CreateUEContext", "ReleaseUEContext", "RelocateUEContext", "CancelRelocateUEContext", "N1MessageNotify", "N2InfoNotify", "N1N2MessageSubscribe", "N1N2MessageUnSubscribe", "N1N2MessageTransfer",
    "N1N2TransferFailureNotification", "NonUeN2MessageTransfer", "NonUeN2InfoSubscribe", "NonUeN2InfoUnSubscribe", "NonUeN2InfoNotify", "EBIAssignment", "AMFStatusChangeSubscribe", "AMFStatusChangeUnSubscribe", "AMFStatusChangeNotify"]),
  ("Namf_EventExposure", ["Subscribe", "Unsubscribe", "Notify"]), ("Namf_MT", ["EnableUEReachability", "ProvideDomainSelectionInfo", "EnableGroupReachability", "UEReachabilityInfoNotify"]),
  ("Namf_Location", ["ProvidePositioningInfo", "EventNotify", "ProvideLocationInfo", "CancelLocation"]), ("Namf_MBSBroadcast", ["ContextCreate", "ContextUpdate", "ContextRelease", "ContextStatusNotify"]),
  ("Namf_MBSCommunication", ["N2MessageTransfer", "Notify"]), ("Namf_AIoT", ["MessageDelivery", "Notify"])]

/-- A service that the AMF offers has all its operations (`amfOperations`). `about`: the service; `known`: the operation. Whether an AMF offers a service at all is not asked here. -/
abbrev amfOffersItsOperations : Rule (AmfDeed "amf offers its operations") where
  sources := [⟨"29.518", "5.1"⟩, ⟨"29.518", "5.2.2.1"⟩, ⟨"29.518", "5.3.2.1"⟩, ⟨"29.518", "5.4.2.1"⟩, ⟨"29.518", "5.5.2.1"⟩, ⟨"29.518", "5.6.2.1"⟩, ⟨"29.518", "5.7.2.1"⟩, ⟨"29.518", "5.8.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "supports an operation of a service that it offers" && amfOperations.any fun s => s.1 == x.about && (x.knows "operation").any s.2.contains
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports an operation of a service that it offers", about := "Namf_MT", known := [("operation", "EnableUEReachability")], done := true }
  broken := { nfType := "AMF", deed := "supports an operation of a service that it offers", about := "Namf_AIoT", known := [("operation", "Notify")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOffersItsOperations.watch : Watch amfOffersItsOperations where read := amfDeeds "amf offers its operations"

/-- A request for an operation has in its URI the name of the API of its service: `namf-comm`, `namf-evts`, `namf-mt`, `namf-loc`, `namf-mbs-bc`, `namf-mbs-com` or `namf-aiot`. A notification goes to a URI of the consumer, so that it is not concerned. -/
abbrev procedureRequestsUseTheirApi : Rule (AmfSent "procedure requests use their api") where
  sources := [⟨"29.518", "5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest && x.byNf && x.intent.any fun o => procedureServices.any (servesProcedure · o) && !((serviceOfProcedure o).row o).isNotification
  demands x := x.intent.any fun o => (Nrf.afterSegment (serviceOfProcedure o).api x.request.path).isSome
  respected := { sent := procedureAsk "EnableUEReachability", intent := some "EnableUEReachability" }
  broken := { sent := procedureAsk "EnableUEReachability", intent := some "AIoT MessageDelivery" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureRequestsUseTheirApi.watch : Watch procedureRequestsUseTheirApi where read := amfMessages "procedure requests use their api"

/-- The functions of the communication service. -/
def communicationServiceHasItsFunctionsCases : List CommonDuty := [
  ⟨"carries N1 messages of other network functions to the UE", [["a consumer of Namf_Communication asks for it"]]⟩,
  ⟨"lets a network function subscribe to certain N1 messages of the UE, and end this", [["a consumer of Namf_Communication asks for it"]]⟩,
  ⟨"lets a network function subscribe to certain information of the access network, and end this", [["a consumer of Namf_Communication asks for it"]]⟩,
  ⟨"starts N2 messages towards the access network for other network functions", [["a consumer of Namf_Communication asks for it"]]⟩,
  ⟨"manages the security context of the UE", [["a consumer of Namf_Communication asks for it"]]⟩,
  ⟨"manages and transfers the information on the UE with its security context", [["a consumer of Namf_Communication asks for it"]]⟩]
/-- Through its communication service the AMF lets other network functions reach the UE and the access network: it carries N1 messages to the UE, starts N2 messages towards the access network, takes and ends subscriptions to N1 messages and to information of the access network, manages the security context, and manages and transfers what is known of the UE, its security context included. -/
abbrev communicationServiceHasItsFunctions : Rule (AmfDeed "communication service has its functions") where
  sources := [⟨"29.518", "5.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue communicationServiceHasItsFunctionsCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "carries N1 messages of other network functions to the UE", told := [("a consumer of Namf_Communication asks for it", true)], done := true }
  broken := { nfType := "AMF", deed := "manages and transfers the information on the UE with its security context", told := [("a consumer of Namf_Communication asks for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def communicationServiceHasItsFunctions.watch : Watch communicationServiceHasItsFunctions where read := amfDeeds "communication service has its functions"

end FiveG.Amf
