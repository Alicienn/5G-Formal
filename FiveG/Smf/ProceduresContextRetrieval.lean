import FiveG.Smf.ProceduresServices

/-! How an AMF, an I-SMF, a V-SMF or an SMF gets the SM context of a PDU session from the SMF that holds it (29.502 5.2.2.6). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The request for an SM context -/

/-- The procedures in which an SM context is retrieved. -/
def contextIsRetrievedOnItsOccasionDuties : List StepDuty := [
  { deed := "gets the SM context with Retrieve SM Context", cases := [["it is the AMF", "the UE is handed over from 5GS to EPS over N26", "the PDU session is associated with 3GPP access"], ["it is the AMF", "the UE moves from 5GS to EPS in idle mode over N26", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "an I-SMF is inserted in a service request"], ["it is the SMF that takes over", "the I-SMF changes in a service request"], ["it is the SMF that takes over", "the I-SMF is removed in a service request"], ["it is the SMF that takes over", "the V-SMF changes in a service request"], ["it is the SMF that takes over", "a V-SMF is inserted or removed in a service request"], ["it is the SMF that takes over", "an I-SMF is inserted in an Xn based handover", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "an I-SMF is inserted in an N2 based handover", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "the I-SMF changes in an N2 based handover", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "a V-SMF is inserted or changes in an N2 based handover", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred", "the PDU session is associated with 3GPP access"], ["it is the SMF that takes over", "an I-SMF is selected for a DNAI"], ["it is the SMF that takes over", "the anchor of a PDU session of SSC mode 3 changes with several PDU sessions, and the old SMF and the AF coordinate at run time"], ["it is the SMF that takes over", "the network starts a change of the edge server of a PDU session with session breakout"], ["it is the SMF that takes over", "the V-SMF of a PDU session with session breakout is inserted, changed or removed in a handover or in a mobility registration"]] }]
/-- In a move of the UE to EPS over N26, the AMF gets the SM context of each PDU session over 3GPP access with the operation Retrieve SM Context. In the insertion, the change or the removal of an I-SMF or a V-SMF, in the transfer of an SMF context, in a change for a DNAI or of the anchor of a PDU session of SSC mode 3, and in the moves of a PDU session with session breakout, the SMF that takes over does so. -/
abbrev contextIsRetrievedOnItsOccasion : Rule (AmfDeed "context is retrieved on its occasion") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x contextIsRetrievedOnItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gets the SM context with Retrieve SM Context", told := [("it is the AMF", true), ("the UE is handed over from 5GS to EPS over N26", true), ("the PDU session is associated with 3GPP access", true)], done := true }
  broken := { nfType := "AMF", deed := "gets the SM context with Retrieve SM Context", told := [("it is the AMF", true), ("the UE is handed over from 5GS to EPS over N26", true), ("the PDU session is associated with 3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIsRetrievedOnItsOccasion.watch : Watch contextIsRetrievedOnItsOccasion where read := amfDeeds "context is retrieved on its occasion"

/-- The procedures, each with its operation. -/
def retrievalGoesToItsContextPurposes : List (String × SmfOp) := [
  ("the PDN connection of the UE in EPS is asked for", .retrieveContext),
  ("the complete SM context is asked for", .retrieveContext),
  ("the coordination information of the AF is asked for", .retrieveContext)]
/-- The request is a POST on the custom operation `retrieve` of the SM context. -/
abbrev retrievalGoesToItsContext : Rule (AmfSent "retrieval goes to its context") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantOps x retrievalGoesToItsContextPurposes).isEmpty
  demands x := (meantOps x retrievalGoesToItsContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .retrieveContext "{\"targetMmeCap\":{\"nonIpSupported\":true}}", told := [("the PDN connection of the UE in EPS is asked for", true)] }
  broken := { sent := { sessionAsk .retrieveContext with request := { (sessionAsk .retrieveContext).request with method := "PUT" } }, told := [("the coordination information of the AF is asked for", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalGoesToItsContext.watch : Watch retrievalGoesToItsContext where read := amfMessages "retrieval goes to its context"

/-- The options of the request, with their cases. -/
def retrievalMayTellWhatItNeedsRows : List StepContent := [
  { ops := [.retrieveContext], turn := .request, cases := [["the capabilities of the target MME are available"]], has := [([["targetMmeCap"]], [])] },
  { ops := [.retrieveContext], turn := .request, cases := [["the complete SM context is asked for", "an I-SMF or a V-SMF is inserted, changed or removed, or the SMF context is transferred"]], has := [([["smContextType"]], ["SM_CONTEXT"])] },
  { ops := [.retrieveContext], turn := .request, cases := [["the coordination information of the AF is asked for", "the anchor of a PDU session of SSC mode 3 changes with several PDU sessions", "the old SMF and the AF coordinate at run time"]], has := [([["smContextType"]], ["AF_COORDINATION_INFO"])] },
  { ops := [.retrieveContext], turn := .request, cases := [["a new V-SMF asks, which supports the insertion or the change of a V-SMF between networks"], ["a new I-SMF asks, which is being inserted"]], has := [([["servingNetwork"]], [])] },
  { ops := [.retrieveContext], turn := .request, cases := [["the PDN connection of the UE in EPS is asked for", "the UE moves to EPS", "the target MME does not support 15 EPS bearers"]], has := [([["notToTransferEbiList"]], [])] },
  { ops := [.retrieveContext], turn := .request, cases := [["the UE is connected", "the tunnel information of the NG-RAN is needed"]], has := [([["ranUnchangedInd"]], ["true"])] },
  { ops := [.retrieveContext], turn := .request, cases := [["a target V-SMF that supports HR-SBO asks"]], has := [([["hrsboSupportInd"]], ["true"])] },
  { ops := [.retrieveContext], turn := .request, cases := [["a target I-SMF that supports ISMF-LOM asks"]], has := [([["ismfLomSupportInd"]], ["true"])] },
  { ops := [.retrieveContext], turn := .request, cases := [["the target V-SMF has stored offload identifiers of the home network of the PDU session"], ["the target I-SMF has stored offload identifiers of the network of the PDU session"]], has := [([["storedOffloadIds"]], [])] }]
/-- The request may have: the capabilities of the target MME, when they are available; the type of context, which asks for the complete SM context in a change of the I-SMF, of the V-SMF or of the SMF, and for the coordination with the AF when the anchor of a PDU session of SSC mode 3 changes and the old SMF and the AF coordinate at run time; the serving network of the new V-SMF that supports a change between networks, or of a new I-SMF; the EPS bearers that are not to be transferred, when the target MME does not support 15 of them; the indication that the NG-RAN is unchanged, when its tunnel is needed; the support of session breakout or of the management of local offloading; and the offload identifiers that the new V-SMF or I-SMF has stored. -/
abbrev retrievalMayTellWhatItNeeds : Rule (AmfSent "retrieval may tell what it needs") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x retrievalMayTellWhatItNeedsRows).isEmpty
  demands x := (stepsOf x retrievalMayTellWhatItNeedsRows).any (hasAllOf x)
  respected := { sent := sessionAsk .retrieveContext "{\"targetMmeCap\":{\"nonIpSupported\":true}}", told := [("the capabilities of the target MME are available", true)] }
  broken := { sent := sessionAsk .retrieveContext, told := [("the target V-SMF has stored offload identifiers of the home network of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalMayTellWhatItNeeds.watch : Watch retrievalMayTellWhatItNeeds where read := amfMessages "retrieval may tell what it needs"

/-- What the request leaves out. -/
def retrievalDoesNotSayMoreRows : List StepContent := [
  { ops := [.retrieveContext], turn := .request, cases := [["the complete SM context is asked for"], ["the coordination information of the AF is asked for"]], has := [([["notToTransferEbiList"]], [])] },
  { ops := [.retrieveContext], turn := .request, shows := [(["smContextType"], "SM_CONTEXT")], has := [([["notToTransferEbiList"]], [])] },
  { ops := [.retrieveContext], turn := .request, shows := [(["smContextType"], "AF_COORDINATION_INFO")], has := [([["notToTransferEbiList"]], [])] },
  { ops := [.retrieveContext], turn := .request, fails := ["a target V-SMF that supports HR-SBO asks"], has := [([["hrsboSupportInd"]], ["true"])] },
  { ops := [.retrieveContext], turn := .request, fails := ["a target I-SMF that supports ISMF-LOM asks"], has := [([["ismfLomSupportInd"]], ["true"])] }]
/-- The request does not list EPS bearers that are not to be transferred when it asks for the complete SM context or for the coordination with the AF, and it does not say that a feature is supported that the SMF that asks has not. -/
abbrev retrievalDoesNotSayMore : Rule (AmfSent "retrieval does not say more") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x retrievalDoesNotSayMoreRows).isEmpty
  demands x := (stepsOf x retrievalDoesNotSayMoreRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .retrieveContext "{\"targetMmeCap\":{\"nonIpSupported\":true}}", told := [("the complete SM context is asked for", true)] }
  broken := { sent := sessionAsk .retrieveContext "{\"ismfLomSupportInd\":true}", told := [("a target I-SMF that supports ISMF-LOM asks", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalDoesNotSayMore.watch : Watch retrievalDoesNotSayMore where read := amfMessages "retrieval does not say more"

/-! ## The SM context that is given -/

/-- The code of the success in each case. -/
def retrievedContextHasItsCodeCodes : List StepAnswer := [
  { ops := [.retrieveContext], codes := [200] }]
/-- A retrieval that succeeds is answered with 200. -/
abbrev retrievedContextHasItsCode : Rule (AmfSent "retrieved context has its code") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x retrievedContextHasItsCodeCodes).isEmpty
  demands x := (codesFor x retrievedContextHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\"}" }
  broken := { sent := sessionAnswer .retrieveContext 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedContextHasItsCode.watch : Watch retrievedContextHasItsCode where read := amfMessages "retrieved context has its code"

/-- What each request gets. -/
def retrievedContextIsTheOneAskedForRows : List StepContent := [
  { ops := [.retrieveContext], turn := .code 200, cases := [["the PDN connection of the UE in EPS is asked for"]], has := [([["ueEpsPdnConnection"]], [])] },
  { ops := [.retrieveContext], turn := .code 200, asks := [(["smContextType"], "EPS_PDN_CONNECTION")], has := [([["ueEpsPdnConnection"]], [])] },
  { ops := [.retrieveContext], turn := .code 200, cases := [["the complete SM context is asked for"]], has := [([["smContext"]], [])] },
  { ops := [.retrieveContext], turn := .code 200, asks := [(["smContextType"], "SM_CONTEXT")], has := [([["smContext"]], [])] },
  { ops := [.retrieveContext], turn := .code 200, cases := [["the coordination information of the AF is asked for"]], has := [([["afCoordinationInfo"]], [])] },
  { ops := [.retrieveContext], turn := .code 200, asks := [(["smContextType"], "AF_COORDINATION_INFO")], has := [([["afCoordinationInfo"]], [])] }]
/-- The answer has the EPS bearer contexts when the PDN connection in EPS was asked for, the complete SM context when it was asked for, and the coordination information of the AF when it was asked for. -/
abbrev retrievedContextIsTheOneAskedFor : Rule (AmfSent "retrieved context is the one asked for") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x retrievedContextIsTheOneAskedForRows).isEmpty
  demands x := (stepsOf x retrievedContextIsTheOneAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\"}", told := [("the PDN connection of the UE in EPS is asked for", true)] }
  broken := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\"}" (asked := "{\"smContextType\":\"AF_COORDINATION_INFO\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedContextIsTheOneAskedFor.watch : Watch retrievedContextIsTheOneAskedFor where read := amfMessages "retrieved context is the one asked for"

/-- The PDN type of each PDU session. -/
def pdnTypeFitsTheMmeDuties : List StepDuty := [
  { deed := "returns an EPS bearer context with the non-IP PDN type", cases := [["the PDN connection of the UE in EPS is asked for", "targetMmeCap was received", "the type of the PDU session is Unstructured", "the target MME supports the non-IP PDN type"], ["the PDN connection of the UE in EPS is asked for", "targetMmeCap was received", "the type of the PDU session is Ethernet", "the target MME does not support the Ethernet PDN type", "the target MME supports the non-IP PDN type"]] },
  { deed := "returns an EPS bearer context with the Ethernet PDN type", cases := [["the PDN connection of the UE in EPS is asked for", "targetMmeCap was received", "the type of the PDU session is Ethernet", "the target MME supports the Ethernet PDN type"]] }]
/-- For a request on the PDN connection in EPS that has the capabilities of the target MME, the SMF gives an unstructured PDU session as an EPS bearer context of the non-IP type when the MME supports it; an Ethernet one as of the Ethernet type when the MME supports it, and as of the non-IP type when it supports this one only. -/
abbrev pdnTypeFitsTheMme : Rule (AmfDeed "pdn type fits the mme") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x pdnTypeFitsTheMmeDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "returns an EPS bearer context with the non-IP PDN type", told := [("the PDN connection of the UE in EPS is asked for", true), ("targetMmeCap was received", true), ("the type of the PDU session is Unstructured", true), ("the target MME supports the non-IP PDN type", true)], done := true }
  broken := { nfType := "SMF", deed := "returns an EPS bearer context with the Ethernet PDN type", told := [("the PDN connection of the UE in EPS is asked for", true), ("targetMmeCap was received", true), ("the type of the PDU session is Ethernet", true), ("the target MME supports the Ethernet PDN type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdnTypeFitsTheMme.watch : Watch pdnTypeFitsTheMme where read := amfDeeds "pdn type fits the mme"

/-- What the SMF does not give. -/
def excludedBearersStayOutDuties : List StepDuty := [
  { deed := "provides an EPS bearer context whose identity is in notToTransferEbiList", cases := [["notToTransferEbiList was received"]] }]
/-- The SMF gives no EPS bearer context whose identity stands in `notToTransferEbiList`. -/
abbrev excludedBearersStayOut : Rule (AmfDeed "excluded bearers stay out") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x excludedBearersStayOutDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "provides an EPS bearer context whose identity is in notToTransferEbiList", told := [("notToTransferEbiList was received", true)], done := false }
  broken := { nfType := "SMF", deed := "provides an EPS bearer context whose identity is in notToTransferEbiList", told := [("notToTransferEbiList was received", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedBearersStayOut.watch : Watch excludedBearersStayOut where read := amfDeeds "excluded bearers stay out"

/-- What the SM context says. -/
def bufferedDataAreAnnouncedRows : List StepContent := [
  { ops := [.retrieveContext], turn := .code 200, cases := [["the complete SM context is asked for", "downlink data are buffered at the I-UPF"]], has := [([["smContext", "forwardingInd"]], ["true"])] }]
/-- The complete SM context says with `forwardingInd` at true that downlink data are buffered at the I-UPF, when there are some. -/
abbrev bufferedDataAreAnnounced : Rule (AmfSent "buffered data are announced") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x bufferedDataAreAnnouncedRows).isEmpty
  demands x := (stepsOf x bufferedDataAreAnnouncedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\",\"smContext\":{\"forwardingInd\":true}}", told := [("the complete SM context is asked for", true), ("downlink data are buffered at the I-UPF", true)] }
  broken := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\"}", told := [("the complete SM context is asked for", true), ("downlink data are buffered at the I-UPF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedDataAreAnnounced.watch : Watch bufferedDataAreAnnounced where read := amfMessages "buffered data are announced"

/-- What the consumer does. -/
def bufferedDataGetATunnelDuties : List StepDuty := [
  { deed := "sets up a forwarding tunnel for the buffered downlink data", cases := [["forwardingInd was received with true"]] }]
/-- The consumer that gets this indication sets up a tunnel to receive the buffered data. -/
abbrev bufferedDataGetATunnel : Rule (AmfDeed "buffered data get a tunnel") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF", "AMF"]
  applies x := ["SMF", "AMF"].contains x.nfType && isStep x bufferedDataGetATunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets up a forwarding tunnel for the buffered downlink data", told := [("forwardingInd was received with true", true)], done := true }
  broken := { nfType := "SMF", deed := "sets up a forwarding tunnel for the buffered downlink data", told := [("forwardingInd was received with true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedDataGetATunnel.watch : Watch bufferedDataGetATunnel where read := amfDeeds "buffered data get a tunnel"

/-- What the SM context leaves out. -/
def chargingStaysInTheNetworkRows : List StepContent := [
  { ops := [.retrieveContext], turn := .code 200, cases := [["the complete SM context is asked for", "the serving network of the request is not the network of this SMF", "it is the old V-SMF"]], has := [([["smContext", "chargingInfo"]], []), ([["smContext", "roamingChargingProfile"]], [])] }]
/-- When the V-SMF changes between networks, as the serving network of the request shows, the old V-SMF gives neither the charging information nor the roaming charging profile in the SM context. -/
abbrev chargingStaysInTheNetwork : Rule (AmfSent "charging stays in the network") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x chargingStaysInTheNetworkRows).isEmpty
  demands x := (stepsOf x chargingStaysInTheNetworkRows).all (hasNoneOf x)
  respected := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\",\"smContext\":{\"dnn\":\"internet\",\"pduSessionId\":1,\"pduSessionType\":\"IPV4\",\"qosFlowsList\":[{\"qfi\":1,\"qosRules\":\"AAAA\"}],\"sNssai\":{\"sst\":1},\"sessionAmbr\":{\"downlink\":\"10 Mbps\",\"uplink\":\"10 Mbps\"}}}", told := [("the complete SM context is asked for", true), ("the serving network of the request is not the network of this SMF", true), ("it is the old V-SMF", true)] }
  broken := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\",\"smContext\":{\"chargingInfo\":{\"primaryChfAddress\":\"http://smf2.example.com/x/7\"},\"roamingChargingProfile\":{\"triggers\":[{\"triggerCategory\":\"IMMEDIATE_REPORT\"}]}}}", told := [("the complete SM context is asked for", true), ("the serving network of the request is not the network of this SMF", true), ("it is the old V-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingStaysInTheNetwork.watch : Watch chargingStaysInTheNetwork where read := amfMessages "charging stays in the network"

/-- What the anchor SMF should do. -/
def insertedPartShouldBeRecognizedDuties : List StepDuty := [
  { deed := "determines from servingNetwork whether an I-SMF or a V-SMF is inserted", cases := [["the complete SM context is asked for", "an I-SMF or a V-SMF is inserted", "it is the anchor SMF"]] },
  { deed := "gives hSmfUri, hSmfInstanceId and hSmfServiceInstanceId in the SM context", cases := [["the complete SM context is asked for", "a V-SMF is inserted", "it is the anchor SMF"]] },
  { deed := "gives smfUri, smfInstanceId and smfServiceInstanceId in the SM context", cases := [["the complete SM context is asked for", "an I-SMF is inserted", "it is the anchor SMF"]] },
  { deed := "gives in pduSessionRef the URI for signalling between networks or within one that applies", cases := [["the complete SM context is asked for", "an I-SMF or a V-SMF is inserted", "it is the anchor SMF", "other URIs are used for the PDU session between networks than within one"]] }]
/-- In the insertion of an I-SMF or a V-SMF, the anchor SMF should find out by the serving network of the request which of the two it is, and give the attributes that are for it, such as the URI and the identities of an H-SMF to a V-SMF and of an SMF to an I-SMF, and the URI of the PDU session for signalling between networks or within one, when they differ. -/
abbrev insertedPartShouldBeRecognized : Rule (AmfDeed "inserted part should be recognized") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x insertedPartShouldBeRecognizedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "determines from servingNetwork whether an I-SMF or a V-SMF is inserted", told := [("the complete SM context is asked for", true), ("an I-SMF or a V-SMF is inserted", true), ("it is the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "gives in pduSessionRef the URI for signalling between networks or within one that applies", told := [("the complete SM context is asked for", true), ("an I-SMF or a V-SMF is inserted", true), ("it is the anchor SMF", true), ("other URIs are used for the PDU session between networks than within one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def insertedPartShouldBeRecognized.watch : Watch insertedPartShouldBeRecognized where read := amfDeeds "inserted part should be recognized"

/-- What the PDN connection has. -/
def securityPolicyGoesToEpsDuties : List StepDuty := [
  { deed := "includes the user plane security policy in the context of the PDN connection of the UE", cases := [["the PDN connection of the UE in EPS is asked for", "the UE, the target MME and the AMF support user plane integrity protection in EPS", "the SMF has enabled user plane integrity protection"]] }]
/-- When the UE, the target MME and the AMF support user plane integrity protection in EPS and the SMF has enabled it, the SMF puts the user plane security policy in the context of the PDN connection. -/
abbrev securityPolicyGoesToEps : Rule (AmfDeed "security policy goes to eps") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x securityPolicyGoesToEpsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "includes the user plane security policy in the context of the PDN connection of the UE", told := [("the PDN connection of the UE in EPS is asked for", true), ("the UE, the target MME and the AMF support user plane integrity protection in EPS", true), ("the SMF has enabled user plane integrity protection", true)], done := true }
  broken := { nfType := "SMF", deed := "includes the user plane security policy in the context of the PDN connection of the UE", told := [("the PDN connection of the UE in EPS is asked for", true), ("the UE, the target MME and the AMF support user plane integrity protection in EPS", true), ("the SMF has enabled user plane integrity protection", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityPolicyGoesToEps.watch : Watch securityPolicyGoesToEps where read := amfDeeds "security policy goes to eps"

/-- Which URI counts. -/
def retrievedAnchorPrevailsDuties : List StepDuty := [
  { deed := "creates the PDU session at the anchor SMF of smfUri or hSmfUri in the retrieved SM context", cases := [["an I-SMF or a V-SMF is inserted", "it is the V-SMF or the I-SMF of the PDU session", "the retrieved SM context has another smfUri or hSmfUri than the request of the AMF"]] }]
/-- When an I-SMF or a V-SMF is inserted and the URI of the anchor SMF in the SM context is not the one that the AMF gave in Create SM Context, the I-SMF or the V-SMF creates the PDU session at the one of the SM context. -/
abbrev retrievedAnchorPrevails : Rule (AmfDeed "retrieved anchor prevails") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x retrievedAnchorPrevailsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "creates the PDU session at the anchor SMF of smfUri or hSmfUri in the retrieved SM context", told := [("an I-SMF or a V-SMF is inserted", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("the retrieved SM context has another smfUri or hSmfUri than the request of the AMF", true)], done := true }
  broken := { nfType := "SMF", deed := "creates the PDU session at the anchor SMF of smfUri or hSmfUri in the retrieved SM context", told := [("an I-SMF or a V-SMF is inserted", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("the retrieved SM context has another smfUri or hSmfUri than the request of the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedAnchorPrevails.watch : Watch retrievedAnchorPrevails where read := amfDeeds "retrieved anchor prevails"

/-- An option of the answer. -/
def breakoutInformationMayBeGivenRows : List StepContent := [
  { ops := [.retrieveContext], turn := .code 200, cases := [["the PDU session is a home-routed one with session breakout", "the target V-SMF supports HR-SBO"]], has := [([["smContext", "hrsboAuthResult"], ["smContext", "hDnsAddr"], ["smContext", "hPlmnAddr"], ["smContext", "vplmnOffloadingInfoList"], ["smContext", "offloadIds"]], [])] }]
/-- For a PDU session with session breakout, the answer may have the information on it when the target V-SMF supports HR-SBO. -/
abbrev breakoutInformationMayBeGiven : Rule (AmfSent "breakout information may be given") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x breakoutInformationMayBeGivenRows).isEmpty
  demands x := (stepsOf x breakoutInformationMayBeGivenRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\",\"smContext\":{\"hrsboAuthResult\":true}}", told := [("the PDU session is a home-routed one with session breakout", true), ("the target V-SMF supports HR-SBO", true)] }
  broken := { sent := sessionAnswer .retrieveContext 200 "{\"ueEpsPdnConnection\":\"x\"}", told := [("the PDU session is a home-routed one with session breakout", true), ("the target V-SMF supports HR-SBO", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def breakoutInformationMayBeGiven.watch : Watch breakoutInformationMayBeGiven where read := amfMessages "breakout information may be given"

/-- What the source gives. -/
def offloadingIsGivenOnceDuties : List StepDuty := [
  { deed := "determines from storedOffloadIds whether the target knows the offloading information of each offload identifier", cases := [["it is the source V-SMF", "the V-SMF changes within one network", "offload identifiers apply to the PDU session"], ["it is the source I-SMF", "offload identifiers apply to the PDU session"]] },
  { deed := "gives the offload identifier only, in offloadIds", cases := [["it is the source V-SMF", "the V-SMF changes within one network", "the offload identifier is among the storedOffloadIds of the request"], ["it is the source I-SMF", "the offload identifier is among the storedOffloadIds of the request"]] },
  { deed := "gives the offload identifier with its information in vplmnOffloadingInfoList", cases := [["it is the source V-SMF", "the V-SMF changes within one network", "the offload identifier is not among the storedOffloadIds of the request"]] },
  { deed := "gives the offload identifier with its information in localOffloadingInfoList", cases := [["it is the source I-SMF", "the offload identifier is not among the storedOffloadIds of the request", "the offload identifier is not preconfigured at the source I-SMF"]] }]
/-- When the V-SMF changes within one network, the source V-SMF finds out from the stored offload identifiers of the request whether the target one already has the offloading information for an identifier. It gives the identifier alone when the target knows it, and otherwise the identifier with its information. The source I-SMF does the same with the information on the management of local offloading, for the identifiers that it has not by its configuration. -/
abbrev offloadingIsGivenOnce : Rule (AmfDeed "offloading is given once") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x offloadingIsGivenOnceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "determines from storedOffloadIds whether the target knows the offloading information of each offload identifier", told := [("it is the source V-SMF", true), ("the V-SMF changes within one network", true), ("offload identifiers apply to the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the offload identifier with its information in localOffloadingInfoList", told := [("it is the source I-SMF", true), ("the offload identifier is not among the storedOffloadIds of the request", true), ("the offload identifier is not preconfigured at the source I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingIsGivenOnce.watch : Watch offloadingIsGivenOnce where read := amfDeeds "offloading is given once"

/-- What the target does. -/
def monitoringGoesOnAtTheTargetDuties : List StepDuty := [
  { deed := "selects an I-UPF or a V-UPF that supports QoS monitoring of a QoS flow over GTP-U", cases := [["it is the target I-SMF or V-SMF of an insertion or a change", "qosMonitoringInd was received with true in the SM context", "such a UPF can be selected"]] },
  { deed := "instructs the UPF to activate the monitoring of the GTP-U path towards the target NG-RAN", cases := [["it is the target I-SMF or V-SMF of an insertion or a change", "qosMonitoringInd was received with true in the SM context"]], fails := ["the GTP-U path monitoring towards the target NG-RAN is already active"] },
  { deed := "instructs the UPF to activate the QoS monitoring over GTP-U for the QoS flows that QosFlowSetupItem marks", cases := [["it is the target I-SMF or V-SMF of an insertion or a change", "qosMonitoringInd was received with true in the SM context"]] }]
/-- When the complete SM context says that QoS monitoring is on, the target I-SMF or V-SMF of an insertion or a change selects a UPF that supports the monitoring of the packet delay of a QoS flow over GTP-U, if possible; has it monitor the GTP-U path to the target NG-RAN, unless this is done already; and has it monitor the QoS flows that are marked for it. -/
abbrev monitoringGoesOnAtTheTarget : Rule (AmfDeed "monitoring goes on at the target") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x monitoringGoesOnAtTheTargetDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "selects an I-UPF or a V-UPF that supports QoS monitoring of a QoS flow over GTP-U", told := [("it is the target I-SMF or V-SMF of an insertion or a change", true), ("qosMonitoringInd was received with true in the SM context", true), ("such a UPF can be selected", true)], done := true }
  broken := { nfType := "SMF", deed := "instructs the UPF to activate the QoS monitoring over GTP-U for the QoS flows that QosFlowSetupItem marks", told := [("it is the target I-SMF or V-SMF of an insertion or a change", true), ("qosMonitoringInd was received with true in the SM context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringGoesOnAtTheTarget.watch : Watch monitoringGoesOnAtTheTarget where read := amfDeeds "monitoring goes on at the target"

/-! ## Refused retrievals -/

/-- A retrieval that fails or is redirected is answered with a status code that table 6.1.3.3.4.4.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev retrievalFailureHasAListedCode : Rule (AmfSent "retrieval failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.retrieveContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"TARGET_MME_CAPABILITY\"}" }
  broken := { sent := sessionAnswer .retrieveContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalFailureHasAListedCode.watch : Watch retrievalFailureHasAListedCode where read := amfMessages "retrieval failure has a listed code"

/-- An error 4xx or 5xx to a retrieval has problem details, with an application error of this table as its cause. -/
abbrev retrievalFailureIsExplained : Rule (AmfSent "retrieval failure is explained") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.retrieveContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"TARGET_MME_CAPABILITY\"}" }
  broken := { sent := sessionAnswer .retrieveContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalFailureIsExplained.watch : Watch retrievalFailureIsExplained where read := amfMessages "retrieval failure is explained"

/-- The refusals, each with its case. -/
def retrievalIsRefusedForItsReasonCases : List StepRefusal := [
  { ops := [.retrieveContext], cases := [["the EPS bearer identity of the QoS flow of the default QoS rule is in notToTransferEbiList"]], code := 403, causes := ["DEFAULT_EBI_NOT_TRANSFERRED"] },
  { ops := [.retrieveContext], cases := [["the PDN connection of the UE in EPS is asked for", "the target MME is not capable of supporting the PDU session"]], code := 403, causes := ["TARGET_MME_CAPABILITY"] }]
/-- The SMF refuses a retrieval with the cause DEFAULT_EBI_NOT_TRANSFERRED when the EPS bearer identity of the QoS flow of the default QoS rule is among those not to transfer, and one of the PDN connection in EPS with 403 and the cause TARGET_MME_CAPABILITY when the target MME is not capable of supporting the PDU session, as when this one needs user plane integrity protection that the MME does not have. -/
abbrev retrievalIsRefusedForItsReason : Rule (AmfSent "retrieval is refused for its reason") where
  sources := [⟨"29.502", "5.2.2.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x retrievalIsRefusedForItsReasonCases).isEmpty
  demands x := (refusalsFor x retrievalIsRefusedForItsReasonCases).any (refusesSo x)
  respected := { sent := sessionAnswer .retrieveContext 403 "{\"cause\":\"DEFAULT_EBI_NOT_TRANSFERRED\"}", told := [("the EPS bearer identity of the QoS flow of the default QoS rule is in notToTransferEbiList", true)] }
  broken := { sent := sessionAnswer .retrieveContext 500 "{\"cause\":\"SYSTEM_FAILURE\"}", told := [("the PDN connection of the UE in EPS is asked for", true), ("the target MME is not capable of supporting the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievalIsRefusedForItsReason.watch : Watch retrievalIsRefusedForItsReason where read := amfMessages "retrieval is refused for its reason"

end FiveG.Smf
