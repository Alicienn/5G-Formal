import FiveG.Smf.Service
import FiveG.SmPolicy.Shared
import FiveG.Amf.Conditions

/-! What the AMF and the SMFs of a PDU session do with what the messages of the service give them, as the descriptions and the notes of the data types and the clauses on notifications and redirections ask (29.502 6.1.5, 6.1.6.2, 6.1.10). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds homeRouted)
open FiveG.SmPolicy (valuesAlong)

/-- The part of an SMF in a PDU session that two SMFs serve. -/
def visitedPart : String := "it is the V-SMF or the I-SMF of the PDU session"
def anchorPart : String := "it is the H-SMF, or the SMF behind an I-SMF"

/-! ## What the AMF does -/

/-- What an AMF does with what an SMF or a PCF told it on a PDU session. -/
def amfSessionDuties : List CommonDuty := [
  ⟨"uses pduSessionPrio for the priority of what it sends later on the PDU session", [["the SMF gave pduSessionPrio"]]⟩,
  ⟨"puts interPlmnApiRoot in the place of the root of smContextRef and sends the result to the target SMF", [["it is the target AMF of a mobility between networks", "interPlmnApiRoot is available"]]⟩,
  ⟨"finds out whether the DNN and the slice of the PDU session are among those for which the PCF for the UE wants the events of SM policy associations", [["it has the callback information of the PCF for the UE, and the PDU sessions that this PCF names", "a PDU session without roaming or with local breakout is being created"], ["it has the callback information of the PCF for the UE, and the PDU sessions that this PCF names", "a PDU session without roaming or with local breakout is going on"]]⟩,
  ⟨"updates the SM context with smPolicyNotifyInd and the callback information of the PCF for the UE", [["the PDU session is going on and the PCF for the UE now wants the events of its SM policy association", "the PDU session is not a home-routed one"]]⟩]

/-- An AMF takes the priority of a PDU session from `pduSessionPrio`; replaces the root of the URI of an SM context in a mobility between networks; finds out which PDU sessions the PCF for the UE wants to follow, and updates the SM contexts of those that are going on (`amfSessionDuties`). -/
abbrev amfUsesWhatItWasTold : Rule (AmfDeed "amf uses what it was told") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue amfSessionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses pduSessionPrio for the priority of what it sends later on the PDU session", told := [("the SMF gave pduSessionPrio", true)], done := true }
  broken := { nfType := "AMF", deed := "uses pduSessionPrio for the priority of what it sends later on the PDU session", told := [("the SMF gave pduSessionPrio", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesWhatItWasTold.watch : Watch amfUsesWhatItWasTold where read := amfDeeds "amf uses what it was told"

/-- What an AMF may do. -/
def amfSessionOptions : List CommonDuty := [
  ⟨"sends moExpDataCounter to the SMF later", [["its configuration allows it", "the counter of MO exception data changed"]]⟩,
  ⟨"leaves the SMF without an update on smPolicyNotifyInd", [["the PCF for the UE ended its subscription for the PDU session"]]⟩,
  ⟨"derives epsInterworkingInd from the capabilities of the UE, its subscription and the configuration", [["it gives epsInterworkingInd"]]⟩,
  ⟨"finds with smfServiceInstanceId the PDU sessions that a failure or a restart of the SMF service touches", [["the SMF gave smfServiceInstanceId"]]⟩]

/-- An AMF may send the counter of MO exception data later, need not tell the SMF that the PCF for the UE ended its subscription, may derive the interworking with EPS from several sources, and may use the identity of the SMF service instance after a failure (`amfSessionOptions`). -/
abbrev amfMayHandleSessionsSo : Rule (AmfDeed "amf may handle sessions so") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.47"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue amfSessionOptions
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends moExpDataCounter to the SMF later", told := [("its configuration allows it", true), ("the counter of MO exception data changed", true)], done := true }
  broken := { nfType := "AMF", deed := "sends moExpDataCounter to the SMF later", told := [("its configuration allows it", true), ("the counter of MO exception data changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayHandleSessionsSo.watch : Watch amfMayHandleSessionsSo where read := amfDeeds "amf may handle sessions so"

/-- What an AMF should do. -/
def amfSessionAdvice : List CommonDuty := [
  ⟨"knows by its configuration whether the MME supports non-IP and Ethernet PDN types and the integrity protection of the user plane", [["it gives the capabilities of the target MME"]]⟩]

/-- An AMF should know by its configuration what the MME supports (`amfSessionAdvice`). -/
abbrev amfShouldKnowTheMme : Rule (AmfDeed "amf should know the mme") where
  sources := [⟨"29.502", "6.1.6.2.38"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue amfSessionAdvice
  demands x := x.done
  respected := { nfType := "AMF", deed := "knows by its configuration whether the MME supports non-IP and Ethernet PDN types and the integrity protection of the user plane", told := [("it gives the capabilities of the target MME", true)], done := true }
  broken := { nfType := "AMF", deed := "knows by its configuration whether the MME supports non-IP and Ethernet PDN types and the integrity protection of the user plane", told := [("it gives the capabilities of the target MME", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfShouldKnowTheMme.watch : Watch amfShouldKnowTheMme where read := amfDeeds "amf should know the mme"

/-! ## How an SMF finds the other nodes -/

/-- How an SMF turns to other nodes with what it received. -/
def selectionDuties : List CommonDuty := [
  ⟨"sends the request to create the PDU session to another anchor SMF of the list", [[visitedPart, "additionalHsmfUri or additionalSmfUri was given", "no response came from the anchor SMF of hSmfUri or smfUri"]]⟩,
  ⟨"uses the NRF of nrfUri to select the PCF", [["nrfUri was given", "it selects a PCF"]]⟩,
  ⟨"gives the NF instance identity of the next SMF in its request for an access token", [["it needs an access token for the next SMF", "it knows that the next SMF requires OAuth 2.0"], ["it needs an access token for the next SMF", "the next SMF answered 401"]]⟩,
  ⟨"fetches the SM context through the SEPP", [["it fetches the SM context", "the network of smContextSmfPlmnId is not its own"]]⟩,
  ⟨"fetches the coordination with the AF from the old SMF with oldSmContextRef", [["it is the new SMF", "oldSmContextRef was given for the coordination with the AF"]]⟩,
  ⟨"selects the UPF with targetDnai", [["targetDnai was given", "it selects an I-UPF, a V-UPF or an anchor UPF"]]⟩,
  ⟨"uses samePcfSelectionInd together with the identity of the PCF to select the same PCF", [["samePcfSelectionInd is true", "it selects a PCF", "the AMF gave the identity of a PCF"]]⟩,
  ⟨"gives the network of the SUPI as target-plmn-list in its discovery", [["it is the V-SMF", homeRouted, "it looks for another H-SMF in the NRF"]]⟩]

/-- An SMF turns to the other anchor SMFs of the list when the first one is silent, selects the PCF with the NRF that was named and the UPF with the target DNAI, asks for an access token with the instance identity of the next SMF, goes through the SEPP for an SM context in another network, and fetches the coordination with the AF from the old SMF (`selectionDuties`). -/
abbrev smfFindsNodesWithWhatItReceived : Rule (AmfDeed "smf finds nodes with what it received") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue selectionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the request to create the PDU session to another anchor SMF of the list", told := [(visitedPart, true), ("additionalHsmfUri or additionalSmfUri was given", true), ("no response came from the anchor SMF of hSmfUri or smfUri", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the request to create the PDU session to another anchor SMF of the list", told := [(visitedPart, true), ("additionalHsmfUri or additionalSmfUri was given", true), ("no response came from the anchor SMF of hSmfUri or smfUri", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFindsNodesWithWhatItReceived.watch : Watch smfFindsNodesWithWhatItReceived where read := amfDeeds "smf finds nodes with what it received"

/-- What an SMF may use to find other nodes. -/
def selectionOptions : List CommonDuty := [
  ⟨"sends the request to create the PDU session to another anchor SMF after an error", [[visitedPart, "additionalHsmfUri or additionalSmfUri was given", "the anchor SMF has a server failure"]]⟩,
  ⟨"uses the information on the W-AGF, the TNGF or the TWIF to select the UPF", [["the AMF gave the N3 terminations of the non-3GPP access"]]⟩,
  ⟨"uses smContextSmfPlmnId to find its SEPP", [["it fetches the SM context", "the network of smContextSmfPlmnId is not its own"]]⟩,
  ⟨"leaves the selection of another H-SMF in the set to the SCP", [["it is the V-SMF", homeRouted, establishes, "the identity of the set of the H-SMF was given"]]⟩,
  ⟨"selects an anchor SMF of another set from the list", [[establishes, "the PDU session is a new one"]]⟩,
  ⟨"finds the PDU sessions that a failure or a restart of the other SMF touches with its service instance identity", [["the other SMF gave its service instance identity"]]⟩,
  ⟨"uses the IPv6 index to choose how the prefix of a local anchor is allocated", [["it is the I-SMF", "IPv6 multi-homing applies to the PDU session"]]⟩,
  ⟨"gives the address of the DN-AAA server to the I-SMF", [[anchorPart, "the IPv6 index says that the DN-AAA server allocates the address"]]⟩]

/-- An SMF may turn to another anchor SMF of the list after a server failure, and to one of another set for a new PDU session; may leave the choice of an H-SMF to the SCP; and may use what it received on the access, the networks, the service instances and the IPv6 index (`selectionOptions`). -/
abbrev smfMayFindNodesSo : Rule (AmfDeed "smf may find nodes so") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue selectionOptions
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the request to create the PDU session to another anchor SMF after an error", told := [(visitedPart, true), ("additionalHsmfUri or additionalSmfUri was given", true), ("the anchor SMF has a server failure", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the request to create the PDU session to another anchor SMF after an error", told := [(visitedPart, true), ("additionalHsmfUri or additionalSmfUri was given", true), ("the anchor SMF has a server failure", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayFindNodesSo.watch : Watch smfMayFindNodesSo where read := amfDeeds "smf may find nodes so"

/-- What an SMF should do when it looks for another H-SMF or SMF. -/
def selectionAdvice : List CommonDuty := [
  ⟨"gives the DNN in its discovery", [[visitedPart, "it looks for another anchor SMF in the NRF"]]⟩,
  ⟨"supports 3gpp-Sbi-Response-Info to know whether it may try another H-SMF of the set", [["it is the V-SMF", "it leaves the selection of another H-SMF in the set to the SCP"]]⟩]

/-- A V-SMF or an I-SMF should give the DNN when it looks for another anchor SMF, and a V-SMF that leaves the choice to the SCP should support the header that tells whether it may try again (`selectionAdvice`). -/
abbrev smfShouldFindAnchorsSo : Rule (AmfDeed "smf should find anchors so") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue selectionAdvice
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the DNN in its discovery", told := [(visitedPart, true), ("it looks for another anchor SMF in the NRF", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the DNN in its discovery", told := [(visitedPart, true), ("it looks for another anchor SMF in the NRF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldFindAnchorsSo.watch : Watch smfShouldFindAnchorsSo where read := amfDeeds "smf should find anchors so"

/-- What the request of a V-SMF that leaves the selection of another H-SMF to the SCP has to carry. -/
def delegatedSelection : List CommonDuty := [
  ⟨"sends 3gpp-Sbi-Discovery-target-nf-set-id with the set of the H-SMF, and the other discovery factors", [["it is the V-SMF", "it leaves the selection of another H-SMF in the set to the SCP"]]⟩]

/-- A V-SMF that leaves the selection of another H-SMF in the set to the SCP does it with the header 3gpp-Sbi-Discovery-target-nf-set-id and the other discovery factors that are needed (`delegatedSelection`). -/
abbrev delegatedSelectionNamesTheSet : Rule (AmfDeed "delegated selection names the set") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue delegatedSelection
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends 3gpp-Sbi-Discovery-target-nf-set-id with the set of the H-SMF, and the other discovery factors", told := [("it is the V-SMF", true), ("it leaves the selection of another H-SMF in the set to the SCP", true)], done := true }
  broken := { nfType := "SMF", deed := "sends 3gpp-Sbi-Discovery-target-nf-set-id with the set of the H-SMF, and the other discovery factors", told := [("it is the V-SMF", true), ("it leaves the selection of another H-SMF in the set to the SCP", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedSelectionNamesTheSet.watch : Watch delegatedSelectionNamesTheSet where read := amfDeeds "delegated selection names the set"

/-- What an SMF does not do with what it received for the selection of nodes. -/
def forbiddenSelections : List CommonDuty := [
  ⟨"selects an anchor SMF of another set from the list", [["the creation of the SM context is for an existing PDU session or PDN connection"]]⟩,
  ⟨"uses hNwPubKeyId and routingIndicator", [[roaming, "it is not in the home network"]]⟩]

/-- For an existing PDU session or PDN connection, an SMF does not select an anchor SMF of another set than that of the first one; and in roaming, only the home network uses the identity of its public key (`forbiddenSelections`). -/
abbrev smfDoesNotSelectSo : Rule (AmfDeed "smf does not select so") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue forbiddenSelections
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "selects an anchor SMF of another set from the list", told := [("the creation of the SM context is for an existing PDU session or PDN connection", true)], done := false }
  broken := { nfType := "SMF", deed := "selects an anchor SMF of another set from the list", told := [("the creation of the SM context is for an existing PDU session or PDN connection", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfDoesNotSelectSo.watch : Watch smfDoesNotSelectSo where read := amfDeeds "smf does not select so"

/-- When no H-SMF of the set can serve the creation of a PDU session, the SCP of the home network should tell this to the V-SMF with 3gpp-Sbi-Response-Info in the answer, with `no-retry` set to true. -/
abbrev scpShouldSayThatNoRetryHelps : Rule (AmfDeed "scp should say that no retry helps") where
  sources := [⟨"29.502", "6.1.6.2.8"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "says no-retry in 3gpp-Sbi-Response-Info" && x.holds ["it is in the network of the H-SMF", "no H-SMF of the set can serve the creation of the PDU session"]
  demands x := x.done
  respected := { kind := .scp, deed := "says no-retry in 3gpp-Sbi-Response-Info", told := [("it is in the network of the H-SMF", true), ("no H-SMF of the set can serve the creation of the PDU session", true)], done := true }
  broken := { kind := .scp, deed := "says no-retry in 3gpp-Sbi-Response-Info", told := [("it is in the network of the H-SMF", true), ("no H-SMF of the set can serve the creation of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpShouldSayThatNoRetryHelps.watch : Watch scpShouldSayThatNoRetryHelps where read := amfDeeds "scp should say that no retry helps"

/-! ## What an SMF replaces -/

/-- What an SMF replaces when it receives a new value: the type of the object, the attributes, and what has to hold besides. -/
def replacedValues : List (String × List String × List String) := [
  ("SmContextUpdateData", ["qosMonitoringPdSupported", "qosMonitoringCongestionSupported", "availBitRateMonSupported", "traceData"], []),
  ("SmContextUpdateData", ["ddnFailureSubs"], ["its flag says that the failures are subscribed to"]), ("HsmfUpdateData", ["qosMonitoringCongestionSupported", "availBitRateMonSupported", "ecsAddrConfigInfos"], []),
  ("VsmfUpdateData", ["epsBearerInfo", "hrsboInfo", "localOffloadMgtInfo", "pendingUpdateInfoList"], []),
  ("PduSessionCreatedData", ["every attribute that the SM context of the old SMF gave too"], ["a V-SMF or an I-SMF is inserted"]), ("PduSessionCreatedData", ["sNssai"], ["it is the I-SMF"]),
  ("HsmfUpdatedData", ["upSecurity", "maxIntegrityProtectedDataRateUl", "maxIntegrityProtectedDataRateDl", "qosFlowsSetupList", "sessionAmbr", "epsPdnCnxInfo", "epsBearerInfo"], [accessHandover]),
  ("HrsboInfoFromHplmn", ["vplmnOffloadingInfoList", "offloadIds"], []), ("LocalOffloadingMgtInfoToIsmf", ["localOffloadingInfoList", "offloadIds"], []), ("QosFlowProfile", ["nonDynamic5Qi", "dynamic5Qi"], [])]

/-- An SMF that receives one of these attributes puts the new value in the place of the one that it had (`replacedValues`): the capabilities of the NG-RAN, the trace data, subscriptions to failures, addresses of edge configuration servers, EPS bearers, offloading information and the list of changes that can wait. In a handover between access types, the EPS and integrity information of the new access replaces that of the old one; what the answer to a creation gives replaces what came with the SM context; and the 5QI of a modified QoS flow replaces the old one. `about`: the attribute; `known`: the type of the object. -/
abbrev newValuesReplaceTheOldOnes : Rule (AmfDeed "new values replace the old ones") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.73"⟩,
    ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == "replaces the value that it had" && replacedValues.any fun (t, l, c) => l.contains x.about && (x.knows "object").contains t && x.holds c
  demands x := x.done
  respected := { nfType := "SMF", deed := "replaces the value that it had", about := "ecsAddrConfigInfos", known := [("object", "HsmfUpdateData")], done := true }
  broken := { nfType := "SMF", deed := "replaces the value that it had", about := "ecsAddrConfigInfos", known := [("object", "HsmfUpdateData")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newValuesReplaceTheOldOnes.watch : Watch newValuesReplaceTheOldOnes where read := amfDeeds "new values replace the old ones"

/-! ## What an SMF does with what it received -/

/-- What an SMF does with what an AMF gave it for the PDU session. -/
def receivedDuties : List CommonDuty := [
  ⟨"gives the callback information of the PCF for the UE to the PCF for the PDU session when it establishes the SM policy association", [["smPolicyNotifyInd was received with true", "the SM policy association is being established"]]⟩,
  ⟨"gives the callback information of the PCF for the UE to the PCF for the PDU session by a modification of the SM policy association", [["smPolicyNotifyInd was received with true in an update", "the PDU session has an SM policy association"]]⟩,
  ⟨"moves the PDU session to the slice that was replaced", [["nsReplTerminInd was received"]]⟩, ⟨"uses the extended NAS SM timers", [["extendedNasSmTimerInd is true"]]⟩,
  ⟨"uses the normal NAS SM timers", [["extendedNasSmTimerInd is false"], ["extendedNasSmTimerInd was not given at the creation"]]⟩,
  ⟨"leaves out the N2 message for the release of the resources", [["skipN2PduSessionResRelInd is true", "the PDU session has to be released"]]⟩,
  ⟨"sends the N2 message for the release of the resources", [["skipN2PduSessionResRelInd is false or absent", "the PDU session has to be released", "the user plane connection is active"]]⟩,
  ⟨"has the establishment and the end of the SM policy association told to the PCF for the UE", [["smPolicyNotifyInd was received with true"]]⟩,
  ⟨"finds the QoS constraints of the visited network by the indication of a priority user", [["it is the V-SMF", homeRouted, "the visited network has QoS constraints, and others for PDU sessions of high priority"]]⟩]

/-- An SMF passes the callback information of the PCF for the UE on to the PCF for the PDU session, moves the PDU session back when the replacement of its slice ends, uses the NAS timers that were named, sends or leaves out the N2 message for a release, and, as a V-SMF, finds its QoS constraints by the indication of a priority user (`receivedDuties`). -/
abbrev smfActsOnWhatTheAmfGave : Rule (AmfDeed "smf acts on what the amf gave") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue receivedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the callback information of the PCF for the UE to the PCF for the PDU session when it establishes the SM policy association", told := [("smPolicyNotifyInd was received with true", true), ("the SM policy association is being established", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the callback information of the PCF for the UE to the PCF for the PDU session when it establishes the SM policy association", told := [("smPolicyNotifyInd was received with true", true), ("the SM policy association is being established", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfActsOnWhatTheAmfGave.watch : Watch smfActsOnWhatTheAmfGave where read := amfDeeds "smf acts on what the amf gave"

def betweenPlmnsMove : String := "the UE moves between networks and the SM context was fetched from the old SMF"

/-- What the two SMFs of a PDU session do with what one gave to the other. -/
def sharedSessionDuties : List CommonDuty := [
  ⟨"ignores the QoS rules of the answer to the creation", [[visitedPart, "a V-SMF or an I-SMF is inserted", "no QoS rules can be sent to the UE in the procedure"]]⟩,
  ⟨"starts a modification of the PDU session", [[anchorPart, "a V-SMF or an I-SMF was inserted in a procedure that sends no QoS rules to the UE", "the QoS rules of the PDU session have to change"]]⟩,
  ⟨"puts interPlmnApiRoot in the place of the root of pduSessionRef", [[visitedPart, betweenPlmnsMove, "interPlmnApiRoot is available", "the anchor SMF is not in the target network"]]⟩,
  ⟨"puts intraPlmnApiRoot in the place of the root of pduSessionRef", [[visitedPart, betweenPlmnsMove, "intraPlmnApiRoot is available", "the anchor SMF is in the target network"]]⟩,
  ⟨"reports a change of the location of the UE at once", [[visitedPart, "the anchor SMF gave uliChangeGranularity", "the location of the UE changed at this granularity"]]⟩,
  ⟨"keeps the downlink on the old path", [[anchorPart, "hoPreparationIndication is true"]]⟩,
  ⟨"switches the downlink to the tunnel of vcnTunnelInfo or icnTunnelInfo", [[anchorPart, "hoPreparationIndication is false", "it received a new tunnel of the V-SMF or the I-SMF"]]⟩,
  ⟨"provisions the I-UPF to report the accumulated delay in the uplink packets", [["it is the I-SMF", "qosMonitoringInd is true"]]⟩,
  ⟨"finds out from the answer whether the H-SMF supports SCID, and uses the charging identifiers that it supports", [["it is the V-SMF", "it gave both charging identifiers because it did not know whether the H-SMF supports SCID"]]⟩,
  ⟨"sends the cause of n1smCause to the UE without an interpretation", [[visitedPart, "an update or an error of an update from the anchor SMF gave n1smCause"]]⟩,
  ⟨"passes the reports on a secondary RAT on without a change", [[visitedPart, "its policy lets the reports of secondaryRatUsageDataReportContainer go to the anchor SMF"]]⟩,
  ⟨"gives the stored offload identifiers in its later requests to the source SMF for other PDU sessions", [[visitedPart, "it has stored offload identifiers, and fetches the SM contexts of several PDU sessions"]]⟩,
  ⟨"gives security information of the DNS server that fits the protocols that the UE supports", [[visitedPart, "the UE gave its DNS security protocols in the PCO", "it gives security information of a DNS server to the anchor SMF"]]⟩]

/-- Of the two SMFs of a PDU session, each acts on what the other one gave: QoS rules at an insertion, roots of URIs between networks, reports on the location, the switch of the downlink in a handover, the monitoring of the delay, charging identifiers, causes for the UE, and offload identifiers (`sharedSessionDuties`). -/
abbrev smfsActOnWhatTheyGiveEachOther : Rule (AmfDeed "smfs act on what they give each other") where
  sources := [⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.64"⟩,
    ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.81"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue sharedSessionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "ignores the QoS rules of the answer to the creation", told := [(visitedPart, true), ("a V-SMF or an I-SMF is inserted", true), ("no QoS rules can be sent to the UE in the procedure", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores the QoS rules of the answer to the creation", told := [(visitedPart, true), ("a V-SMF or an I-SMF is inserted", true), ("no QoS rules can be sent to the UE in the procedure", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfsActOnWhatTheyGiveEachOther.watch : Watch smfsActOnWhatTheyGiveEachOther where read := amfDeeds "smfs act on what they give each other"

/-- What an SMF does not do, by what it received. -/
def keptFromDoing : List CommonDuty := [
  ⟨"switches the downlink of the PDU session", [[anchorPart, "hoPreparationIndication is true"]]⟩, ⟨"uses the user plane for the PDU session", [["cpOnlyInd is true"]]⟩,
  ⟨"changes the DNAI", [["it is the I-SMF", "noDnaiChangeInd is true"]]⟩, ⟨"changes the local anchor UPF", [["it is the I-SMF", "noLocalPsaChangeInd is true"]]⟩,
  ⟨"discovers, selects or configures an EASDF or the handling of DNS messages for the traffic that is offloaded locally", [["it is the SMF behind an I-SMF", "localOffloadingMgtAllowedInd was received with true from the I-SMF"]]⟩,
  ⟨"uses the integrity protection rates of the update", [[anchorPart, "n1SmInfoFromUe has the integrity protection maximum data rate"]]⟩,
  ⟨"uses anchorSmfOauth2Required of the SM context", [["it is the new V-SMF or I-SMF", "the AMF gave anchorSmfOauth2Required"]]⟩,
  ⟨"gives a policy that is preconfigured at the I-SMF in localOffloadingInfoList", [["it is the SMF behind an I-SMF", "the PCF gave only the offload identifier, since the I-SMF has the policy by its configuration"]]⟩]

/-- An SMF does not switch the downlink while a handover is prepared, does not leave the control plane when `cpOnlyInd` is true, does not change a DNAI or a local anchor that has to stay, sets up no EASDF for traffic that the I-SMF offloads, and ignores rates and indications that it has from a better source (`keptFromDoing`). -/
abbrev smfKeepsFromThese : Rule (AmfDeed "smf keeps from these") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.42"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue keptFromDoing
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "switches the downlink of the PDU session", told := [(anchorPart, true), ("hoPreparationIndication is true", true)], done := false }
  broken := { nfType := "SMF", deed := "switches the downlink of the PDU session", told := [(anchorPart, true), ("hoPreparationIndication is true", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfKeepsFromThese.watch : Watch smfKeepsFromThese where read := amfDeeds "smf keeps from these"

/-- What an SMF may do, by what it received. -/
def freeToDo : List CommonDuty := [
  ⟨"changes the DNAI", [["it is the I-SMF", "noDnaiChangeInd is false"]]⟩, ⟨"changes the local anchor UPF", [["it is the I-SMF", "noLocalPsaChangeInd is false"]]⟩,
  ⟨"has the UPF mark the packets at the transport level", [[visitedPart, "transpLevelMarkInd was received"]]⟩,
  ⟨"uses the value of backOffTimer in its NAS message to release the PDU session", [[visitedPart, "the anchor SMF gave backOffTimer"]]⟩,
  ⟨"gives a change of the listed information together with a later update that is needed", [[visitedPart, "the information is in pendingUpdateInfoList"]]⟩,
  ⟨"keeps the reports of secondaryRatUsageDataReportContainer from the anchor SMF", [[visitedPart, "its policy says so"]]⟩,
  ⟨"configures the V-EASDF with hPlmnAddr for the DNS queries that are not for session breakout", [["it is the V-SMF", "hPlmnAddr was given"]]⟩,
  ⟨"sends the cause of n1smCause to the UE without an interpretation", [[visitedPart, "an error of a creation from the anchor SMF gave n1smCause"]]⟩,
  ⟨"sets uliChangeGranularity", [[anchorPart, "it needs the changes of the location of the UE at once"]]⟩,
  ⟨"sets disasterRoamingInd", [["it is the V-SMF", "the AMF told it that the UE is registered for disaster roaming", "the PDU session is being established, or the V-SMF is inserted or changed"]]⟩]

/-- An SMF may change a DNAI or a local anchor that need not stay, mark packets, use the back-off timer and the address of the home network that it received, let changes of little urgency wait, keep usage reports to itself, and pass on a cause of a rejected creation (`freeToDo`). -/
abbrev smfIsFreeInThese : Rule (AmfDeed "smf is free in these") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩,
    ⟨"29.502", "6.1.6.2.37"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.42"⟩, ⟨"29.502", "6.1.6.2.73"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue freeToDo
  demands x := x.done
  respected := { nfType := "SMF", deed := "changes the DNAI", told := [("it is the I-SMF", true), ("noDnaiChangeInd is false", true)], done := true }
  broken := { nfType := "SMF", deed := "changes the DNAI", told := [("it is the I-SMF", true), ("noDnaiChangeInd is false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfIsFreeInThese.watch : Watch smfIsFreeInThese where read := amfDeeds "smf is free in these"

/-- What an SMF should do, by what it received. -/
def sessionAdvice : List CommonDuty := [
  ⟨"leaves the QoS flows that the V-SMF rejected out of its N1 message to the UE", [[anchorPart, "the V-SMF said which QoS flows it rejected itself", "other QoS flows were rejected too"]]⟩,
  ⟨"leaves out the N1 message to the UE on the rejected QoS flows", [[anchorPart, "the V-SMF itself rejected all the QoS flows that were rejected"]]⟩,
  ⟨"gives the full list of DNAIs of interest without those that it supports itself", [[anchorPart, "both sides support DTSSA-Ext1", "it gives dnaiList"]]⟩]

/-- An anchor SMF should leave QoS flows that the V-SMF itself rejected out of its N1 message, and the whole message when there are no others; and with DTSSA-Ext1 it should give the full list of the DNAIs of interest, without those that it supports itself (`sessionAdvice`). -/
abbrev smfShouldActSo : Rule (AmfDeed "smf should act so") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue sessionAdvice
  demands x := x.done
  respected := { nfType := "SMF", deed := "leaves the QoS flows that the V-SMF rejected out of its N1 message to the UE", told := [(anchorPart, true), ("the V-SMF said which QoS flows it rejected itself", true), ("other QoS flows were rejected too", true)], done := true }
  broken := { nfType := "SMF", deed := "leaves the QoS flows that the V-SMF rejected out of its N1 message to the UE", told := [(anchorPart, true), ("the V-SMF said which QoS flows it rejected itself", true), ("other QoS flows were rejected too", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldActSo.watch : Watch smfShouldActSo where read := amfDeeds "smf should act so"

/-- What an SMF should not do. -/
def advisedAgainst : List CommonDuty := [
  ⟨"updates the anchor SMF with nothing but changes that can wait", [[visitedPart, "all that changed is in pendingUpdateInfoList"]]⟩,
  ⟨"sends a new update to the V-SMF or the I-SMF", [[anchorPart, "the time of retryAfter in the last error is not over"], [anchorPart, "the time of maxWaitingTime in the last error is not over"]]⟩]

/-- A V-SMF or an I-SMF should not update the anchor SMF with nothing but changes that can wait, and an anchor SMF should not send a new update before the time that the last error gave is over (`advisedAgainst`). -/
abbrev smfShouldNotUpdateSo : Rule (AmfDeed "smf should not update so") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue advisedAgainst
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "updates the anchor SMF with nothing but changes that can wait", told := [(visitedPart, true), ("all that changed is in pendingUpdateInfoList", true)], done := false }
  broken := { nfType := "SMF", deed := "updates the anchor SMF with nothing but changes that can wait", told := [(visitedPart, true), ("all that changed is in pendingUpdateInfoList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfShouldNotUpdateSo.watch : Watch smfShouldNotUpdateSo where read := amfDeeds "smf should not update so"

/-! ## Offloading -/

def notPreconfigured : String := "the identifier is not one that is preconfigured at the I-SMF"

/-- What an SMF does with the offloading policies and the permissions that it received. -/
def offloadingDuties : List CommonDuty := [
  ⟨"takes the policy for a changed one", [[visitedPart, "it knows the offload identifier", notPreconfigured, "the identifier has no version"], [visitedPart, "it knows the offload identifier", notPreconfigured, "the identifier has a higher version than the one that it knows"]]⟩,
  ⟨"applies the policy to the PDU session and to every other one with the same offload identifier", [[visitedPart, "it received a changed policy"]]⟩,
  ⟨"takes the management of local offloading for ended", [["it is the SMF behind an I-SMF", lomApplies, "localOffloadingMgtAllowedInd was received with false in an update"], ["it is the SMF behind an I-SMF", lomApplies, ismfChanged, "localOffloadingMgtAllowedInd is absent from the update"]]⟩,
  ⟨"proceeds as 23.548 6.10.2.4 says", [["it is the SMF behind an I-SMF", lomApplies, "localOffloadingMgtAllowedInd was received with false in an update"], ["it is the SMF behind an I-SMF", lomApplies, ismfChanged, "localOffloadingMgtAllowedInd is absent from the update"]]⟩]

/-- A V-SMF or an I-SMF takes a policy with a known identifier for a changed one when the identifier has no version or a higher one, unless it is preconfigured at the I-SMF, and applies it to every PDU session with this identifier. An SMF takes the management of local offloading for ended when the I-SMF says so, or says nothing during a change of the I-SMF (`offloadingDuties`). -/
abbrev offloadingFollowsThePolicies : Rule (AmfDeed "offloading follows the policies") where
  sources := [⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue offloadingDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the policy for a changed one", told := [(visitedPart, true), ("it knows the offload identifier", true), (notPreconfigured, true), ("the identifier has no version", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the policy for a changed one", told := [(visitedPart, true), ("it knows the offload identifier", true), (notPreconfigured, true), ("the identifier has no version", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingFollowsThePolicies.watch : Watch offloadingFollowsThePolicies where read := amfDeeds "offloading follows the policies"

/-! ## Notifications and answers -/

/-- When an SMF notifies the AMF. -/
def noticeDuties : List CommonDuty := [
  ⟨"sends a notification of the SM context status", [["the consumer gave a callback URI for the SM context status", "the status of the SM context was updated"]]⟩,
  ⟨"tells the AMF of the new anchor SMF", [[visitedPart, "it finds that the H-SMF or the SMF changed within its set"]]⟩]

/-- An SMF notifies the consumer that gave a callback URI when the status of the SM context is updated; and a V-SMF or an I-SMF tells the AMF when the H-SMF or the SMF changed within its set (`noticeDuties`). -/
abbrev smfTellsTheAmfOfChanges : Rule (AmfDeed "smf tells the amf of changes") where
  sources := [⟨"29.502", "6.1.5.2.1"⟩, ⟨"29.502", "6.1.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue noticeDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a notification of the SM context status", told := [("the consumer gave a callback URI for the SM context status", true), ("the status of the SM context was updated", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a notification of the SM context status", told := [("the consumer gave a callback URI for the SM context status", true), ("the status of the SM context was updated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTellsTheAmfOfChanges.watch : Watch smfTellsTheAmfOfChanges where read := amfDeeds "smf tells the amf of changes"

/-- The notification that tells the AMF of another H-SMF or SMF of the same set has the resource status UPDATED, the cause CHANGED_ANCHOR_SMF and the identity of the new one. -/
abbrev changedAnchorIsNamed : Rule (CommonValue "changed anchor is named") where
  sources := [⟨"29.502", "6.1.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContextStatusNotification" && x.holds ["it tells that the H-SMF or the SMF changed within its set"]
  demands x := (valuesAlong ["statusInfo", "resourceStatus"] x.value).any (plainText · == "UPDATED") && (valuesAlong ["statusInfo", "cause"] x.value).any (plainText · == "CHANGED_ANCHOR_SMF") && x.value.has "newSmfId"
  respected := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"UPDATED\",\"cause\":\"CHANGED_ANCHOR_SMF\"},\"newSmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\"}", told := [("it tells that the H-SMF or the SMF changed within its set", true)] }
  broken := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"UPDATED\",\"cause\":\"CHANGED_ANCHOR_SMF\"}}", told := [("it tells that the H-SMF or the SMF changed within its set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAnchorIsNamed.watch : Watch changedAnchorIsNamed where read := sessionValues "changed anchor is named"

/-- When the home network took another H-SMF of the set for the creation of the PDU session, `altAnchorSmfId` is the identity that the SCP gave in 3gpp-Sbi-Producer-Id. `known`: this identity. -/
abbrev otherHsmfIsTheOneThatAnswered : Rule (CommonValue "other hsmf is the one that answered") where
  sources := [⟨"29.502", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContextStatusNotification" && !(x.knows "H-SMF in 3gpp-Sbi-Producer-Id of the answer to the creation").isEmpty
  demands x := (x.knows "H-SMF in 3gpp-Sbi-Producer-Id of the answer to the creation").contains (x.text "altAnchorSmfId")
  respected := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"ALT_ANCHOR_SMF\"},\"altAnchorSmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\"}", known := [("H-SMF in 3gpp-Sbi-Producer-Id of the answer to the creation", "7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03")] }
  broken := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"ALT_ANCHOR_SMF\"}}", known := [("H-SMF in 3gpp-Sbi-Producer-Id of the answer to the creation", "7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherHsmfIsTheOneThatAnswered.watch : Watch otherHsmfIsTheOneThatAnswered where read := sessionValues "other hsmf is the one that answered"

/-- The RSN and the pair identity of a redundant PDU session in this body, when they are there. The value NONE is no RSN. -/
def redundancyOf (j : Json) (field : String) : List String := ((valuesAlong ["redundantPduSessionInfo", field] j).map plainText).filter (· != "NONE")

/-- The anchor SMF gives back, in its answer to the creation of a PDU session with redundant user plane paths, the RSN and the pair identity that the request had from the UE; when one of them was missing, it determines it and gives it too. -/
abbrev redundancyComesBack : Rule (AmfSent "redundancy comes back") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && grants x [.createSession] && x.askedJson.has "redundantPduSessionInfo" && x.is "redundant user plane paths with dual connectivity apply"
  demands x := ["rsn", "pduSessionPairId"].all fun f => !(redundancyOf x.json f).isEmpty && (redundancyOf x.askedJson f).all (redundancyOf x.json f).contains
  respected := { sent := sessionAnswer .createSession 201 "{\"redundantPduSessionInfo\":{\"rsn\":\"V1\",\"pduSessionPairId\":7}}" (asked := "{\"redundantPduSessionInfo\":{\"rsn\":\"V1\",\"pduSessionPairId\":7}}"), told := [("redundant user plane paths with dual connectivity apply", true)] }
  broken := { sent := sessionAnswer .createSession 201 "{\"redundantPduSessionInfo\":{\"rsn\":\"V2\",\"pduSessionPairId\":7}}" (asked := "{\"redundantPduSessionInfo\":{\"rsn\":\"V1\",\"pduSessionPairId\":7}}"), told := [("redundant user plane paths with dual connectivity apply", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyComesBack.watch : Watch redundancyComesBack where read := amfMessages "redundancy comes back"

/-- The identities in `notifyCorrelationIdsForddnFailure` are those that the AMF gave when it subscribed to the failures of downlink data notifications. `known`: these identities, for the subscriptions concerned. -/
abbrev correlationIdentityComesBack : Rule (CommonValue "correlation identity comes back") where
  sources := [⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.60"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContextStatusNotification" && !(x.knows "notifyCorrelationId of a subscription that the failure concerns").isEmpty
  demands x := (x.knows "notifyCorrelationId of a subscription that the failure concerns").all ((valuesAlong ["notifyCorrelationIdsForddnFailure"] x.value).map plainText).contains
  respected := { type := "SmContextStatusNotification", value := readJson "{\"notifyCorrelationIdsForddnFailure\":[\"c1\"]}", known := [("notifyCorrelationId of a subscription that the failure concerns", "c1")] }
  broken := { type := "SmContextStatusNotification", value := readJson "{\"notifyCorrelationIdsForddnFailure\":[\"c2\"]}", known := [("notifyCorrelationId of a subscription that the failure concerns", "c1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIdentityComesBack.watch : Watch correlationIdentityComesBack where read := sessionValues "correlation identity comes back"

end FiveG.Smf
