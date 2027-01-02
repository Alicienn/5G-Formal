import FiveG.Amf.Enumerations
import FiveG.Amf.NoticeTypes
import FiveG.Amf.TransferTypes
import FiveG.Amf.InformationTypes
import FiveG.Amf.ContextTypes
import FiveG.Amf.UeTypes
import FiveG.Amf.SessionTypes

/-! The book of the data types of the communication service of the AMF, with what stands beside the tables of the attributes: what the attributes of an object ask of each other, and what the values of the flags mean (29.518 6.1.6). -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (TypeBook PolicyBond PolicyMeaning rowsIn meaningsIn)

/-- An event subscription in the context of a UE puts two types together: the AmfEventSubscription of 29.518 6.2.6.2.2, of which only the mandatory attributes stand here, and the additional information. -/
def subscriptionInContext : CommonType := ⟨"ExtAmfEventSubscription", "6.1.6.2.65", [
  need "eventList" (.listFrom 1 none .anyObject) "the events subscribed to", need "eventNotifyUri" (one "Uri") "where the events are notified", need "notifyCorrelationId" words "the correlation identity of the notifications",
  need "nfId" (one "NfInstanceId") "the network function instance that subscribed"] ++ rowsIn ueTypes "AmfEventSubscriptionAddInfo", []⟩
def ueContextTypes : List CommonType := ueTypes ++ [subscriptionInContext]
def commObjects : List CommonType := noticeTypes ++ transferTypes ++ informationTypes ++ contextTypes ++ ueContextTypes ++ sessionContextTypes
def commBook : TypeBook := { simple := commSimpleTypes ++ commTypesFromElsewhere.map fun (t, _, f) => (t, f), enumerations := commEnumerations, objects := commObjects }

/-- Every type that a table mentions is in the book or among the common types, and no name stands twice. -/
example : commBook.mentioned.all (fun t => commBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : commBook.names.eraseDups.length = commBook.names.length := by decide +kernel

/-- What the notes under the tables ask of attributes of one object: an analytics subscription has the instance or the set of the NWDAF; the identifier of the public key of the home network goes with the routing indicator. -/
def commBonds : List PolicyBond := [⟨"AnalyticsSubscription", [], .someOf ["nwdafId", "nwdafSetId"]⟩, ⟨"UeContext", [], .onlyWith "hNwPubKeyId" ["routingIndicator"]⟩]

/-! ## The values of the flags -/

/-- A flag: its type and its name, what true and false mean, and whether an absent flag means false.
From: 29.518 6.1.6.2 -/
structure AmfFlag where
  type : String
  field : String
  whenTrue : String
  whenFalse : String
  byDefault : Bool := true
/-- The flags on transfers, notifications and N2 information. -/
def transferFlags : List AmfFlag := [
  ⟨"UEContextRelease", "unauthenticatedSupi", "the SUPI is not authenticated", "the SUPI is authenticated", true⟩,
  ⟨"N2InformationNotification", "notifySourceNgRan", "the source NG-RAN is told of the success of the handover", "the source NG-RAN is not told of the success of the handover", true⟩,
  ⟨"N1MessageNotification", "cIoT5GSOptimisation", "the UE used the Control Plane CIoT 5GS Optimisation and nothing is pending for it at the AMF", "the UE did not use the Control Plane CIoT 5GS Optimisation, or something is pending for it at the AMF", true⟩,
  ⟨"N1N2MessageTransferReqData", "skipInd", "the N1 message is not sent to an idle UE", "the N1 message is sent to the UE", true⟩,
  ⟨"N1N2MessageTransferReqData", "smfReallocationInd", "the SMF is asked to be reallocated", "the SMF is not asked to be reallocated", true⟩,
  ⟨"N1N2MessageTransferReqData", "maAcceptedInd", "the PDU session is a multi-access one", "the PDU session has a single access", true⟩,
  ⟨"N1N2MessageTransferReqData", "extBufSupport", "extended buffering applies", "extended buffering does not apply", true⟩,
  ⟨"PwsInformation", "sendRanResponse", "the answers of the RAN are sent to the consumer", "the answers of the RAN are not sent to the consumer", true⟩,
  ⟨"RegistrationContextContainer", "ueContextRequest", "the NG-RAN needs the UE context with its security", "the NG-RAN does not need the UE context with its security", true⟩,
  ⟨"RegistrationContextContainer", "iabNodeInd", "the access network is an IAB node", "the access network is not an IAB node", true⟩,
  ⟨"RegistrationContextContainer", "mbsrNodeInd", "the access network is an MBSR node", "the access network is not an MBSR node", true⟩,
  ⟨"RegistrationContextContainer", "authenticatedInd", "the access network authenticated the UE", "the access network did not authenticate the UE", true⟩,
  ⟨"CeModeBInd", "ceModeBSupportInd", "CE mode B is supported", "CE mode B is not supported", false⟩,
  ⟨"LteMInd", "lteCatMInd", "the UE indicated LTE-M", "the UE did not indicate LTE-M", false⟩,
  ⟨"UeRegStatusUpdateRspData", "regStatusTransferComplete", "the transfer of the context was completed with success", "the transfer of the context was not completed with success", false⟩]
/-- The flags in the context of a UE. An absent `ecRestrictionDataNb` and an absent `ecModeARestricted` mean the same as false; for the flags of a PDU session on breakout and offloading, absence says nothing. -/
def contextFlags : List AmfFlag := [
  ⟨"UeContext", "supiUnauthInd", "the SUPI is not authenticated", "the SUPI is authenticated", false⟩,
  ⟨"UeContext", "lteCatMInd", "the UE is of LTE category M", "the UE is not of LTE category M", true⟩, ⟨"UeContext", "redCapInd", "the UE is an NR RedCap UE", "the UE is not an NR RedCap UE", true⟩,
  ⟨"UeContext", "eRedCapInd", "the UE is an NR eRedCap UE", "the UE is not an NR eRedCap UE", true⟩, ⟨"UeContext", "managementMdtInd", "management based MDT is allowed", "management based MDT is not allowed", true⟩,
  ⟨"UeContext", "ecRestrictionDataNb", "enhanced coverage is restricted in NB-N1 mode", "enhanced coverage is allowed in NB-N1 mode", true⟩, ⟨"UeContext", "iabOperationAllowed", "the UE may operate as IAB", "the UE may not operate as IAB", false⟩,
  ⟨"UeContext", "snpnOnboardInd", "the UE is registered for onboarding in an SNPN", "the UE is not registered for onboarding in an SNPN", true⟩,
  ⟨"UeContext", "astiDistributionIndication", "the time distribution over the access stratum is activated", "the time distribution over the access stratum is deactivated", true⟩,
  ⟨"UeContext", "disasterRoamingInd", "the UE is registered for disaster roaming", "the UE is not registered for disaster roaming", true⟩,
  ⟨"UeContext", "reconnectInd", "the UE reconnects when the report identity changed", "the UE has no indication to reconnect when the report identity changed", true⟩,
  ⟨"UeContext", "amPolicyInd", "the AM policy association is enabled", "the AM policy association is disabled", false⟩, ⟨"UeContext", "uePolicyInd", "the UE policy association is enabled", "the UE policy association is disabled", false⟩,
  ⟨"AmfEventSubscriptionAddInfo", "eventSyncInd", "the subscription is synchronised with the UDM", "the subscription is not synchronised with the UDM", false⟩,
  ⟨"ExtAmfEventSubscription", "eventSyncInd", "the subscription is synchronised with the UDM", "the subscription is not synchronised with the UDM", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeARestricted", "enhanced coverage mode A is restricted", "enhanced coverage mode A is not restricted", true⟩, ⟨"EcRestrictionDataWb", "ecModeBRestricted", "enhanced coverage mode B is restricted", "enhanced coverage mode B is not restricted", false⟩,
  ⟨"MmContext", "voSupportMatchInd", "the radio capabilities of the UE fit the network", "the radio capabilities of the UE do not fit the network", false⟩,
  ⟨"PduSessionContext", "maPduSession", "the PDU session is a multi-access one", "the PDU session is not a multi-access one", true⟩,
  ⟨"PduSessionContext", "anchorSmfOauth2Required", "the anchor SMF requires OAuth 2.0", "the anchor SMF does not require OAuth 2.0", false⟩,
  ⟨"PduSessionContext", "hrsboAllowedInd", "session breakout is allowed for the home-routed PDU session", "session breakout is not allowed for the home-routed PDU session", false⟩,
  ⟨"PduSessionContext", "localOffloadingMgtAllowedInd", "the I-SMF may manage local offloading", "the I-SMF may not manage local offloading", false⟩]
/-- The meanings of the flags, those of an absent flag included. -/
def flagMeanings (l : List AmfFlag) : List PolicyMeaning := l.flatMap fun f =>
  [⟨f.type, f.field, "true", f.whenTrue, false⟩, ⟨f.type, f.field, "false", f.whenFalse, false⟩] ++ if f.byDefault then [⟨f.type, f.field, "", f.whenFalse, false⟩] else []
/-- Each flag is a flag in the table of its type. -/
example : (transferFlags ++ contextFlags).all (fun f => (rowsIn commObjects f.type).any fun r => r.name == f.field && r.form matches .flagValue) = true := by decide +kernel

/-- The causes of an error on a warning message, by their numbers.
From: 29.518 6.1.6.2.47 -/
def warningCauses : List (Nat × String) := [(0, "the message is accepted"), (1, "a parameter is not recognised"), (2, "the value of a parameter is not valid"), (3, "the message is not identified"), (4, "the tracking area is not valid"),
  (5, "the message is not recognised"), (6, "a mandatory element is missing"), (7, "the AMF has no capacity left"), (8, "the AMF has no memory left"), (9, "the broadcast of warnings is not supported"), (10, "the broadcast of warnings is not in operation"),
  (11, "the message reference is already in use"), (12, "an error that is not said"), (13, "the transfer syntax is wrong"), (14, "the meaning is wrong"), (15, "the message does not fit the state of the receiver")]
/-- What else an absent attribute, or a number, means: an absent list of GUAMIs or of RAN nodes and access types stands for all of them; without `ecRestrictionDataWb`, enhanced coverage is not restricted in WB-N1 mode; without `validityTime`, the parameters do not expire. -/
def otherMeanings : List PolicyMeaning := [
  ⟨"SubscriptionData", "guamiList", "", "the status of every GUAMI of the AMF is subscribed to", false⟩, ⟨"UeContext", "ecRestrictionDataWb", "", "enhanced coverage is not restricted in WB-N1 mode", false⟩,
  ⟨"UeDifferentiationInfo", "validityTime", "", "the parameters do not expire", false⟩] ++ warningCauses.map fun (n, s) => ⟨"PWSErrorData", "namfCause", toString n, s, false⟩
def commMeanings : List PolicyMeaning := meaningsIn commEnumerations ++ flagMeanings (transferFlags ++ contextFlags) ++ otherMeanings

end FiveG.Amf
