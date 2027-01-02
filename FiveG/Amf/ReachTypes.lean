import FiveG.Amf.ExposureReports

/-! The data types of the service of the AMF for mobile terminated signalling and data, Namf_MT (29.518 6.3.6).
The rows come from the tables of each clause. A condition on the value itself is written with the words of `FiveG/SmPolicy/Conditions.lean`; the others are told by the sender, or read from the message around the value (`reachPlaces`). -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook rowsIn has saysTrue gives lists notSo)

/-! ## Circumstances -/

/-- A network triggered resume of an inactive UE, whose downlink data wait in the core network. -/
def resumeWithCnHandling : String := "an SMF takes part in a network triggered resume of an inactive UE with the handling of mobile terminated communication in the core network"
/-- The class of information that the request asks for. -/
def asksInfoClass (name : String) : String := "the request asks for the class of information " ++ name
def overWlan : String := "the UE is registered over WLAN non-3GPP access"
def someUesConnected : String := "a UE of the request is connected already"
def supportedFeaturesRow : CommonAttribute := cond "supportedFeatures" (one "SupportedFeatures") "the features of this service that the sender supports" [[someFeatureSupported]]
def oldGuamiRow : CommonAttribute := cond "oldGuami" (one "Guami") "the GUAMI of the AMF that served the UE" [[plannedRemoval]]

/-! ## Tables -/

def reachEnumerations : List CommonEnumeration := (reportEnumerations.filter (·.name == "UeReachability")) ++ [⟨"UeContextInfoClass", "6.3.6.3.3", [("TADS", "the information with which the domain of a terminating IMS voice call is selected")]⟩]
/-- The types of the service, without the one that puts two others together. -/
def reachPlainTypes : List CommonType := [
  ⟨"EnableUeReachabilityReqData", "6.3.6.2.2", [
    need "reachability" (one "UeReachability") "the reachability that is wanted", supportedFeaturesRow, oldGuamiRow,
    cond "extBufSupport" .flagValue "whether extended buffering is supported" [["the consumer supports extended buffering"]], offer "qosFlowInfoList" (many "QosFlowInfo") "the QoS flows for which the procedure was started" [[resumeWithCnHandling]],
    offer "pduSessionId" (one "PduSessionId") "the PDU session for which the procedure was started" [[resumeWithCnHandling]]], []⟩,
  ⟨"EnableUeReachabilityRspData", "6.3.6.2.3", [need "reachability" (one "UeReachability") "the current reachability of the UE", supportedFeaturesRow], []⟩,
  ⟨"UeContextInfo", "6.3.6.2.4", [
    cond "supportVoPS" .flagValue "whether IMS voice over PS is supported in the registration areas of the UE over 3GPP access" [[asksInfoClass "TADS"]],
    cond "supportVoPSn3gpp" .flagValue "whether IMS voice over PS is supported in the WLAN where the UE is registered" [[asksInfoClass "TADS", overWlan]],
    cond "lastActTime" (one "DateTime") "when the UE last had radio contact" [[asksInfoClass "TADS"]], cond "accessType" (one "AccessType") "the current access type of the UE" [[asksInfoClass "TADS"]],
    cond "ratType" (one "RatType") "the current RAT type of the UE" [[asksInfoClass "TADS"]], supportedFeaturesRow], []⟩,
  ⟨"AdditionInfoEnableUeReachability", "6.3.6.2.6", [held "maxWaitingTime" (one "DurationSec") "the greatest time to wait that the AMF expects"], []⟩,
  ⟨"EnableGroupReachabilityReqData", "6.3.6.2.7", [
    need "ueInfoList" (many "UeInfo") "the UEs to make reachable", need "tmgi" (one "Tmgi") "the TMGI of the MBS session", free "reachabilityNotifyUri" (one "Uri") "where the reachability of the UEs is notified",
    free "mbsServiceAreaInfoList" (many "MbsServiceAreaInfo") "the service areas of the MBS session with their area session identities", free "mbsServiceArea" (one "MbsServiceArea") "the service area of a local MBS session",
    free "arp" (one "Arp") "the most demanding allocation and retention priority of the QoS flows of the MBS session", free "5qi" (one "5Qi") "the most demanding 5QI of the QoS flows of the MBS session", supportedFeaturesRow], []⟩,
  ⟨"EnableGroupReachabilityRspData", "6.3.6.2.8", [cond "ueConnectedList" (many "Supi") "the UEs of the request that are connected" [[someUesConnected]], supportedFeaturesRow], []⟩,
  ⟨"UeInfo", "6.3.6.2.9", [need "ueList" (many "Supi") "the UEs to make reachable for the MBS session", free "pduSessionId" (one "PduSessionId") "the PDU session associated with the MBS session"], []⟩,
  ⟨"ReachabilityNotificationData", "6.3.6.2.10", [
    cond "reachableUeList" (many "ReachableUeInfo") "the UEs that are reachable" [["some of the UEs are reachable"]], cond "unreachableUeList" (many "Supi") "the UEs that are not reachable" [["some of the UEs are not reachable"]]], []⟩,
  ⟨"ReachableUeInfo", "6.3.6.2.11", [need "ueList" (many "Supi") "the UEs that are reachable here", held "userLocation" (one "UserLocation") "the location of these UEs"], []⟩,
  ⟨"QosFlowInfo", "6.3.6.2.12", [
    need "qfi" (one "Qfi") "the QoS flow for which the procedure was started", free "ppi" (one "Ppi") "the paging policy to apply", free "arp" (one "Arp") "the allocation and retention priority of the QoS flow", free "5qi" (one "5Qi") "the 5QI of the QoS flow",
    free "dlDataSize" (one "Uint16") "how many octets of downlink data the AMF tells the NG-RAN"], []⟩]
/-- The error of a request for reachability: the common problem details with the additional information beside them. -/
def reachProblem : CommonType := ⟨"ProblemDetailsEnableUeReachability", "6.3.6.2.5", rowsIn allObjects "ProblemDetails" ++ rowsIn reachPlainTypes "AdditionInfoEnableUeReachability", []⟩
def reachObjects : List CommonType := reachPlainTypes ++ [reachProblem]
/-- The paging policy indicator is a whole number from 0 to 7, which 29.518 6.1.6.3.2 defines. -/
def reachBook : TypeBook := { simple := [("Ppi", .whole (some 0) (some 7))], enumerations := reachEnumerations, objects := reachObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : reachBook.mentioned.all (fun t => reachBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : reachBook.names.eraseDups.length = reachBook.names.length := by decide +kernel
/-- The error has the rows of the common problem details. -/
example : ["status", "cause", "maxWaitingTime"].all (fun a => reachProblem.attributes.any (·.name == a)) = true := by decide +kernel

end FiveG.Amf
