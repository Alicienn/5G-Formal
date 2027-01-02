import FiveG.SmPolicy.Procedures

/-! How a session policy association is set up: what each operation of the service is for, the request of the SMF, the answer of the PCF, the same PCF for the same user, late requests, and the addresses of the UE (29.512 4.2.1, 4.2.2.1, 4.2.2.2, 4.2.7, 4.2.8).
A feature is in use in the request that creates the association when the SMF supports it; afterwards, when both sides do. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## What the operations are for -/

/-- What a node wants, with the operation of Table 4.2.1-1 that serves it. They are rows of `purposes`. -/
def taskPurposes : List (String × PolicyOp) := [("a policy association is wanted for a PDU session", .create), ("a policy control request trigger is met", .update), ("the PCF has to update the policies at the SMF", .notifyUpdate),
  ("the PCF asks to end the policy association", .notifyTermination), ("the SMF ends the policy association", .delete)]
example : taskPurposes.all purposes.contains = true := by decide +kernel
/-- The side that starts each of these operations. -/
def initiatorOf (o : PolicyOp) : String := if o.isNotification then "PCF" else "SMF"

/-- What each service operation is for (`taskPurposes`). The SMF uses Create to have a policy association for a PDU session, Update when a policy control request trigger is met, and Delete to end the association; the PCF uses UpdateNotify to update or to delete the rules, the policies of the session and the triggers at the SMF, or to ask it to end the association. -/
abbrev servicesAreUsedForTheirTask : Rule (PolicySent "services are used for their task") where
  sources := [⟨"29.512", "4.2.1"⟩, ⟨"29.512", "4.2.2.1"⟩, ⟨"29.512", "4.2.3.1"⟩, ⟨"29.512", "4.2.4.1"⟩, ⟨"29.512", "4.2.5.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isRequest && x.byNf && x.op.isSome && taskPurposes.any fun (c, _) => x.is c
  demands x := taskPurposes.any fun (c, o) => x.is c && x.opIn [o]
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("a policy association is wanted for a PDU session", true)] }
  broken := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("a policy control request trigger is met", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesAreUsedForTheirTask.watch : Watch servicesAreUsedForTheirTask where read := policyMessages "services are used for their task"

/-- The SMF starts Create, Update and Delete; the PCF starts UpdateNotify, in both of its forms (`initiatorOf`). -/
abbrev servicesAreStartedByTheirSide : Rule (PolicySent "services are started by their side") where
  sources := [⟨"29.512", "4.2.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.asksFor [.create, .update, .delete, .notifyUpdate, .notifyTermination] && x.byNf
  demands x := x.op.any fun o => x.sent.sender.nfType == initiatorOf o
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" }
  broken := { sent := { policyAsk .delete with sender := aPcf } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesAreStartedByTheirSide.watch : Watch servicesAreStartedByTheirSide where read := policyMessages "services are started by their side"

/-- The procedures of Npcf_SMPolicyControl_Create. -/
def creationProcedures : List String := [
  "setting up a policy association", "provisioning of PCC rules", "provisioning of policy control request triggers", "charging information for the session", "provisioning of a revalidation
  time", "authorized session AMBR", "authorized default QoS", "PCC rules for application detection and control", "3GPP PS Data Off", "IMS emergency sessions", "usage monitoring control",
  "the access network charging identifier", "confirmation that resources were allocated", "IP index information", "the QoS flow for IMS signalling", "cleanup of resources of the PCF",
  "ATSSS", "the DNN selection mode", "detection of associations for TSC, time synchronization and deterministic networking", "redundant user plane paths with dual connectivity", "remote
  provisioning of SNPN credentials over the user plane", "data rate control of a slice", "reports of presence in areas", "data rate control of a group", "usage control of a slice",
  "offloading policy for a VPLMN", "local offloading policy", "replacement of a slice", "reports on the enforcement of URSP rules", "multiplexed media identification for (S)RTP"]

/-- The SMF and the PCF use the operation Create for each of its procedures (`creationProcedures`), as far as they support the features that the procedure needs. `about`: the procedure. -/
abbrev creationServesItsProcedures : Rule (PolicyDeed "creation serves its procedures") where
  sources := [⟨"29.512", "4.2.2.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports the procedure with Npcf_SMPolicyControl_Create" && creationProcedures.contains x.about && x.holds ["it supports the features that the procedure needs"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the procedure with Npcf_SMPolicyControl_Create", about := "multiplexed media identification for (S)RTP", told := [("it supports the features that the procedure needs", true)], done := true }
  broken := { nfType := "PCF", deed := "supports the procedure with Npcf_SMPolicyControl_Create", about := "setting up a policy association", told := [("it supports the features that the procedure needs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationServesItsProcedures.watch : Watch creationServesItsProcedures where read := policyDeeds "creation serves its procedures"

/-- The burst volume that the PCF gives: in `maxDataBurstVol` up to 4095 bytes; above, in `extMaxDataBurstVol` with the feature EMDBV, otherwise 4095 in `maxDataBurstVol`. -/
def givesBurstFor {a : String} (x : CommonValue a) (n : Nat) : Bool := if n ≤ 4095 then x.text "maxDataBurstVol" == toString n else
  if x.holds [feature "EMDBV"] then x.text "extMaxDataBurstVol" == toString n && !givesAttribute x "maxDataBurstVol" else x.text "maxDataBurstVol" == "4095" && !givesAttribute x "extMaxDataBurstVol"

/-- How the PCF gives a maximum data burst volume (`givesBurstFor`). Up to 4095 bytes, in `maxDataBurstVol`. Above, in `extMaxDataBurstVol` instead when both sides support EMDBV; when the SMF does not support it, as 4095 in `maxDataBurstVol`. -/
abbrev burstVolumeFitsTheFeaturesOfTheSmf : Rule (CommonValue "burst volume fits the features of the smf") where
  sources := [⟨"29.512", "4.2.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := burstTypes.contains x.type && (burstToGive x).any fun n => n ≤ 4095 || x.told.any (·.1 == feature "EMDBV")
  demands x := (burstToGive x).any (givesBurstFor x)
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":4095}", told := [(feature "EMDBV", false)], known := [("the burst volume to give", "5000")] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"maxDataBurstVol\":4095}", told := [(feature "EMDBV", true)], known := [("the burst volume to give", "5000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def burstVolumeFitsTheFeaturesOfTheSmf.watch : Watch burstVolumeFitsTheFeaturesOfTheSmf where read := valuesInMessages policyBook "burst volume fits the features of the smf"

/-! ## The request of the SMF -/

/-- What the SMF does, and when. -/
def associationIsAskedForPerSessionTable : List CommonDuty := [
  ⟨"sends the PCF a POST to create an Individual SM Policy", [["the SMF received an Nsmf_PDUSession_CreateSMContext request", (notSo "the SMF was told not to interact with the PCF for the PDU session")]]⟩]
/-- When the SMF receives the request to create an SM context, it sends the PCF a POST to create an Individual SM Policy, unless it was told not to interact with the PCF. (`associationIsAskedForPerSessionTable`) -/
abbrev associationIsAskedForPerSession : Rule (PolicyDeed "association is asked for per session") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled associationIsAskedForPerSessionTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the PCF a POST to create an Individual SM Policy", told := [("the SMF received an Nsmf_PDUSession_CreateSMContext request", true), ("the SMF was told not to interact with the PCF for the PDU session", false)], done := true }
  broken := { nfType := "SMF", deed := "sends the PCF a POST to create an Individual SM Policy", told := [("the SMF received an Nsmf_PDUSession_CreateSMContext request", true), ("the SMF was told not to interact with the PCF for the PDU session", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationIsAskedForPerSession.watch : Watch associationIsAskedForPerSession where read := policyDeeds "association is asked for per session"

/-- What the SMF does not do, and when. -/
def pcfIsLeftOutWhenAskedTable : List CommonDuty := [
  ⟨"interacts with the PCF for the PDU session", [["the SMF was told not to interact with the PCF for the PDU session"]]⟩,
  ⟨"sends the PCF a POST to create an Individual SM Policy", [["the SMF was told not to interact with the PCF for the PDU session"]]⟩]
/-- When the SMF was told not to interact with the PCF for a PDU session, it does not. (`pcfIsLeftOutWhenAskedTable`) -/
abbrev pcfIsLeftOutWhenAsked : Rule (PolicyDeed "pcf is left out when asked") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled pcfIsLeftOutWhenAskedTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "interacts with the PCF for the PDU session", told := [("the SMF was told not to interact with the PCF for the PDU session", true)], done := false }
  broken := { nfType := "SMF", deed := "sends the PCF a POST to create an Individual SM Policy", told := [("the SMF was told not to interact with the PCF for the PDU session", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfIsLeftOutWhenAsked.watch : Watch pcfIsLeftOutWhenAsked where read := policyDeeds "pcf is left out when asked"

/-- The request to create a policy association is a POST on `sm-policies` of the PCF. -/
abbrev creationIsAPostOnThePolicies : Rule (PolicySent "creation is a post on the policies") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && x.byNf && x.intent == some .create
  demands x := fitsPolicyOp x .create
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", intent := some .create }
  broken := { sent := policyAsk .read, intent := some .create }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationIsAPostOnThePolicies.watch : Watch creationIsAPostOnThePolicies where read := policyMessages "creation is a post on the policies"

/-- The body of the request that creates a policy association is a SmPolicyContextData. -/
abbrev creationCarriesTheSessionContext : Rule (PolicySent "creation carries the session context") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.create] && x.byNf
  demands x := hasItsBody x
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" }
  broken := { sent := policyAsk .create "{\"ueTimeZone\":\"+01:00\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationCarriesTheSessionContext.watch : Watch creationCarriesTheSessionContext where read := policyMessages "creation carries the session context"

/-- What the SMF passes on in the request that creates a policy association. -/
def creationGifts : List PolicyGift := [
  ⟨"SmPolicyContextData", [], "the SUPI of the user", [["supi"]]⟩, ⟨"SmPolicyContextData", [], "the identity of the PDU session", [["pduSessionId"]]⟩,
  ⟨"SmPolicyContextData", [], "the DNN of the PDU session", [["dnn"]]⟩, ⟨"SmPolicyContextData", [], "the URI to which the PCF notifies changes of the policies", [["notificationUri"]]⟩,
  ⟨"SmPolicyContextData", [], "the type of the PDU session", [["pduSessionType"]]⟩, ⟨"SmPolicyContextData", [], "the PEI of the UE", [["pei"]]⟩,
  ⟨"SmPolicyContextData", [], "the internal groups of the user", [["interGrpIds"]]⟩, ⟨"SmPolicyContextData", [], "the access type on which the UE camps", [["accessType"]]⟩,
  ⟨"SmPolicyContextData", [], "the RAT type on which the UE camps", [["ratType"]]⟩, ⟨"SmPolicyContextData", [], "the IPv4 address of the UE", [["ipv4Address"]]⟩,
  ⟨"SmPolicyContextData", [], "the IPv6 prefix of the UE", [["ipv6AddressPrefix"]]⟩, ⟨"SmPolicyContextData", [], "the time zone where the UE camps", [["ueTimeZone"]]⟩,
  ⟨"SmPolicyContextData", [], "the default QoS of the subscription", [["subsDefQos"]]⟩,
  ⟨"SmPolicyContextData", [], "how many packet filters are supported for signalled QoS rules", [["numOfPackFilter"]]⟩,
  ⟨"SmPolicyContextData", [], "whether online charging applies to the PDU session", [["online"]]⟩, ⟨"SmPolicyContextData", [], "whether offline charging applies to the PDU session", [["offline"]]⟩,
  ⟨"SmPolicyContextData", [], "the charging characteristics of the PDU session", [["chargingcharacteristics"]]⟩,
  ⟨"SmPolicyContextData", [], "the address of the node that charges", [["chargEntityAddr"]]⟩, ⟨"SmPolicyContextData", [], "whether the UE supports reflective QoS", [["refQosIndication"]]⟩,
  ⟨"SmPolicyContextData", [], "where the UE camps", [["userLocationInfo"]]⟩, ⟨"SmPolicyContextData", [], "the S-NSSAI of the PDU session", [["sliceInfo"]]⟩,
  ⟨"SmPolicyContextData", [], "what the default QoS flow is used for", [["qosFlowUsage"]]⟩,
  ⟨"SmPolicyContextData", [], "the network that serves the UE, with the NID for an SNPN", [["servingNetwork"]]⟩, ⟨"SmPolicyContextData", [], "the IPv4 framed routes", [["ipv4FrameRouteList"]]⟩,
  ⟨"SmPolicyContextData", [], "the IPv6 framed routes", [["ipv6FrameRouteList"]]⟩, ⟨"SmPolicyContextData", [], "the network function that serves the UE", [["servNfId"]]⟩,
  ⟨"SmPolicyContextData", [], "the trace control and configuration parameters", [["traceReq"]]⟩,
  ⟨"SmPolicyContextData", [(feature "DNNSelectionMode")], "whether the DNN asked for is one to which the user subscribed explicitly", [["dnnSelMode"]]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS")], "the additional access type and RAT type of the MA PDU session", [["addAccessInfo"]]⟩,
  ⟨"SmPolicyContextData", [(feature "VPLMN-QoS-Control")], "the QoS limits of the VPLMN", [["vplmnQos"]]⟩,
  ⟨"SmPolicyContextData", [(feature "DN-Authorization")], "the index of the authorization profile of the DN-AAA server", [["authProfIndex"]]⟩,
  ⟨"SmPolicyContextData", [(feature "3GPP-PS-Data-Off")], "whether the UE activated 3GPP PS Data Off", [["3gppPsDataOffStatus"]]⟩,
  ⟨"SmPolicyContextData", [(feature "NetSliceRepl"), "the alternative S-NSSAI replaces the initial one"], "the alternative S-NSSAI", [["altSliceInfo"]]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS")], "whether the UE asked for an MA PDU session or allows an upgrade to one", [["maPduInd"]]⟩,
  ⟨"SmPolicyContextData", [(feature "ATSSS"), (notSo (feature "EnATSSS_v3"))], "the ATSSS capability of the MA PDU session", [["atsssCapab"]]⟩,
  ⟨"SmPolicyContextData", [(feature "PvsSupport")], "whether the PDU session serves UE onboarding", [["onboardInd"]]⟩,
  ⟨"SmPolicyContextData", [(feature "PvsSupport")], "the provisioning servers of the SNPN", [["pvsInfo"]]⟩,
  ⟨"SmPolicyContextData", [(feature "SatBackhaulCategoryChg")], "the kind of satellite backhaul of the PDU session, or that there is none", [["satBackhaulCategory"]]⟩,
  ⟨"SmPolicyContextData", [(feature "AMInfluence")], "the callback URI, and the binding information, of the PCF for the UE", [["pcfUeInfo"]]⟩,
  ⟨"SmPolicyContextData", [(feature "URSPEnforcement")], "the report of the UE on the enforcement of URSP rules", [["urspEnfInfo"]]⟩,
  ⟨"SmPolicyContextData", [(feature "EneNA")], "the NWDAF instances that the SMF uses, each with its analytics", [["nwdafDatas"]]⟩,
  ⟨"SmPolicyContextData", [(feature "HR-SBO"), "the PDU session is in an HR-SBO scenario"], "whether HR-SBO is supported", [["hrsboInd"]]⟩,
  ⟨"SmPolicyContextData", [(feature "LocalOffloading")], "whether offloading via an I-SMF is allowed", [["locOffloadInd"]]⟩,
  ⟨"SmPolicyContextData", [(feature "DDN_failure_SMPolicy_creation")], "the traffic descriptors", [["trafficDescriptors"]]⟩]
example : giftsExist creationGifts = true := by decide +kernel

/-- The SMF gives in the SmPolicyContextData what it knows of the PDU session, each thing in its attribute, for some of them only with a feature. The names of what is known are those of `requestTypes`. An emergency session is apart, as 4.2.2.9 leaves most attributes open; the session AMBR, the ATSSS capability with EnATSSS_v3 and the charging identifier have rules of their own. (`creationGifts`) -/
abbrev creationGivesWhatTheSmfKnows : Rule (CommonValue "creation gives what the smf knows") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn creationGifts x).isEmpty && !x.holds ["the PDU session is for an IMS emergency"]
  demands x := passesOn creationGifts x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", known := [("the SUPI of the user", "\"imsi-262010000000001\"")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(feature "HR-SBO", true), ("the PDU session is in an HR-SBO scenario", true)], known := [("whether HR-SBO is supported", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationGivesWhatTheSmfKnows.watch : Watch creationGivesWhatTheSmfKnows where read := valuesInMessages policyBook "creation gives what the smf knows"

/-- The session AMBR to give: the one that the DN-AAA server authorized, with DN-Authorization, otherwise the one of the subscription in the UDM. -/
def sessionAmbrToGive {a : String} (x : CommonValue a) : List String := if x.holds [feature "DN-Authorization"] && !(x.knows "the session AMBR that the DN-AAA server authorized").isEmpty
  then x.knows "the session AMBR that the DN-AAA server authorized" else x.knows "the session AMBR of the subscription in the UDM"

/-- The SMF gives in `subsSessAmbr` the session AMBR of the subscription in the UDM or, with DN-Authorization, the one that the DN-AAA server authorized, which goes before the other when both are there (`sessionAmbrToGive`). -/
abbrev sessionAmbrComesFromTheRightSource : Rule (CommonValue "session ambr comes from the right source") where
  sources := [⟨"29.512", "4.2.2.2"⟩, ⟨"29.512", "4.2.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyContextData" && !(sessionAmbrToGive x).isEmpty && !x.holds ["the PDU session is for an IMS emergency"]
  demands x := (x.value.values "subsSessAmbr").any fun v => (sessionAmbrToGive x).any fun t => sameContent 24 v (readJson t)
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"subsSessAmbr\":{\"uplink\":\"1 Gbps\",\"downlink\":\"2 Gbps\"}}", told := [(feature "DN-Authorization", true)], known := [("the session AMBR that the DN-AAA server authorized", "{\"uplink\":\"1 Gbps\",\"downlink\":\"2 Gbps\"}"), ("the session AMBR of the subscription in the UDM", "{\"uplink\":\"3 Gbps\",\"downlink\":\"3 Gbps\"}")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"subsSessAmbr\":{\"uplink\":\"3 Gbps\",\"downlink\":\"3 Gbps\"}}", told := [(feature "DN-Authorization", true)], known := [("the session AMBR that the DN-AAA server authorized", "{\"uplink\":\"1 Gbps\",\"downlink\":\"2 Gbps\"}"), ("the session AMBR of the subscription in the UDM", "{\"uplink\":\"3 Gbps\",\"downlink\":\"3 Gbps\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAmbrComesFromTheRightSource.watch : Watch sessionAmbrComesFromTheRightSource where read := valuesInMessages policyBook "session ambr comes from the right source"

/-- What a value has, and when. -/
def creationContents : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the SMF has the charging identifier of the session", "the charging identifier fits into 32 bits"], [(["accNetChId"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "EnATSSS_v3"), "the SMF has the ATSSS capability of the session"], [(["atsssCapab"], ""), (["atsssCapabs"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "SatBackhaulCategoryChg"), (feature "EnSatBackhaulCatChg"), "the backhaul is a dynamic satellite backhaul"], [(["satBackhaulCategory"], "DYNAMIC_GEO"), (["satBackhaulCategory"], "DYNAMIC_MEO"), (["satBackhaulCategory"], "DYNAMIC_LEO"), (["satBackhaulCategory"], "DYNAMIC_OTHER_SAT")]⟩,
  ⟨"SmPolicyContextData", [(feature "URSPEnforcement"), (has "urspEnfInfo")], [(["sscMode"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "URSPEnforcement"), (has "urspEnfInfo"), "the SMF knows the DNN that the UE asked for, and it is not the selected one"], [(["ueReqDnn"], "")]⟩,
  ⟨"SmPolicyContextData", [(feature "URSPEnforcement"), (has "urspEnfInfo"), "the SMF knows the PDU session type that the UE asked for, and it is not the selected one"], [(["ueReqPduSessionType"], "")]⟩]
example : contentsExist creationContents = true := by decide +kernel

/-- What the request that creates a policy association has in some cases, when the SMF has it: the charging identifier in `accNetChId`, if it may be given; with EnATSSS_v3 the ATSSS capability in `atsssCapab` or in `atsssCapabs`; for a satellite backhaul with EnSatBackhaulCatChg, its dynamic category too; and with URSPEnforcement and what the UE told of URSP rules, the SSC mode, and the DNN and the type of PDU session that the UE asked for, if they are known and not the selected ones. (`creationContents`) -/
abbrev someFactsOfTheSessionAreAlwaysGiven : Rule (CommonValue "some facts of the session are always given") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn creationContents x).isEmpty && !x.holds ["the PDU session is for an IMS emergency"]
  demands x := hasContents creationContents x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"urspEnfInfo\":\"AAA=\",\"sscMode\":\"SSC_MODE_1\"}", told := [(feature "URSPEnforcement", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"urspEnfInfo\":\"AAA=\"}", told := [(feature "URSPEnforcement", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someFactsOfTheSessionAreAlwaysGiven.watch : Watch someFactsOfTheSessionAreAlwaysGiven where read := valuesInMessages policyBook "some facts of the session are always given"

/-- What a value may have, and when. -/
def addressDomainMayBeGivenTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the SMF knows the IPv4 address domain of the UE"], [(["ipDomain"], "")]⟩]
example : contentsExist addressDomainMayBeGivenTable = true := by decide +kernel

/-- The SMF may give the identity of the IPv4 address domain in `ipDomain`. (`addressDomainMayBeGivenTable`) -/
abbrev addressDomainMayBeGiven : Rule (CommonValue "address domain may be given") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn addressDomainMayBeGivenTable x).isEmpty
  demands x := hasContents addressDomainMayBeGivenTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ipDomain\":\"d1\"}", told := [("the SMF knows the IPv4 address domain of the UE", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the SMF knows the IPv4 address domain of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressDomainMayBeGiven.watch : Watch addressDomainMayBeGiven where read := valuesInMessages policyBook "address domain may be given"

/-! ## The answer of the PCF -/

/-- What the PCF does, and when. -/
def policiesAreAuthorizedFromWhatIsKnownTable : List CommonDuty := [
  ⟨"makes a policy authorization", [["the PCF received the request to create a policy association"]]⟩,
  ⟨"bases the policy authorization on what the SMF gave", [["the PCF received the request to create a policy association"]]⟩,
  ⟨"bases the policy authorization on what it has from the AMF", [["the PCF received the request to create a policy association", "the PCF has information from the AMF"]]⟩,
  ⟨"bases the policy authorization on what it has from the CHF", [["the PCF received the request to create a policy association", "the PCF has information from the CHF"]]⟩,
  ⟨"bases the policy authorization on what it has from the AF", [["the PCF received the request to create a policy association", "the PCF has information from the AF"]]⟩,
  ⟨"bases the policy authorization on what it has from the UDR", [["the PCF received the request to create a policy association", "the PCF has information from the UDR"]]⟩,
  ⟨"bases the policy authorization on what it has from the NWDAF", [["the PCF received the request to create a policy association", "the PCF has information from the NWDAF"]]⟩,
  ⟨"bases the policy authorization on what it has in the configured policies of the operator", [["the PCF received the request to create a policy association", "the PCF has information in the configured policies of the operator"]]⟩]
/-- On a request to create a policy association, the PCF makes a policy authorization. It is based on what the SMF gave, and on what is there from the AMF, the CHF, the AF, the UDR and the NWDAF and in the policies of the operator. (`policiesAreAuthorizedFromWhatIsKnownTable`) -/
abbrev policiesAreAuthorizedFromWhatIsKnown : Rule (PolicyDeed "policies are authorized from what is known") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled policiesAreAuthorizedFromWhatIsKnownTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes a policy authorization", told := [("the PCF received the request to create a policy association", true)], done := true }
  broken := { nfType := "PCF", deed := "bases the policy authorization on what it has in the configured policies of the operator", told := [("the PCF received the request to create a policy association", true), ("the PCF has information in the configured policies of the operator", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesAreAuthorizedFromWhatIsKnown.watch : Watch policiesAreAuthorizedFromWhatIsKnown where read := policyDeeds "policies are authorized from what is known"

/-- The Location header has the URI of a policy of this service: `{apiRoot}/npcf-smpolicycontrol/v1/sm-policies/{smPolicyId}`. -/
def locatesAPolicy {a : String} (x : PolicySent a) : Bool := ((x.header "location").bind Http.Uri.read).any fun u => match afterSegment policyApi u.path with | some ["v1", "sm-policies", i] => i != "" | _ => false

/-- When the policy authorization succeeds, the PCF creates an Individual SM Policy with an identity of its own, and answers 201 with its URI in the Location header and the policies in the body, a SmPolicyDecision. -/
abbrev authorizedAssociationIsCreated : Rule (PolicySent "authorized association is created") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && x.is "the policy authorization succeeded"
  demands x := x.status == 201 && locatesAPolicy x && hasItsBody x
  respected := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [("the policy authorization succeeded", true)] }
  broken := { sent := policyAnswer .create 200 "{}", told := [("the policy authorization succeeded", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedAssociationIsCreated.watch : Watch authorizedAssociationIsCreated where read := policyMessages "authorized association is created"

/-- The URI of the policy, as the PCF gave it in the Location header when it created it. -/
def policyUriOf {a : String} (x : PolicySent a) : Option Http.Uri := ((x.follows.bind (·.response)).bind fun r => headerIn r.headers "location").bind Http.Uri.read

/-- The later requests of the SMF on a policy association use the URI that the PCF gave in the Location header: what stands there from the name of the API on begins their path. The part before, which the SMF may change when another instance takes over, is not compared. -/
abbrev laterRequestsUseTheUriOfThePolicy : Rule (PolicySent "later requests use the uri of the policy") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.read, .update, .delete] && x.byNf && ((policyUriOf x).bind fun u => behindApiRoot u.path).isSome
  demands x := ((policyUriOf x).bind fun u => behindApiRoot u.path).any fun l => (behindApiRoot x.request.path).any l.isPrefixOf
  respected := { sent := policyAsk .update "{}", follows := some policyCreation }
  broken := { sent := { policyAsk .update "{}" with request := { policyRequest .update "{}" with path := ["npcf-smpolicycontrol", "v1", "sm-policies", "p8", "update"] } }, follows := some policyCreation }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRequestsUseTheUriOfThePolicy.watch : Watch laterRequestsUseTheUriOfThePolicy where read := policyMessages "later requests use the uri of the policy"

/-- What the PCF may do, and when. -/
def pcfMayUseWhatTheRequestOffersTable : List CommonDuty := [
  ⟨"selects NWDAF instances of the SMF as 29.513 says", [["the request gave NWDAF instances with their analytics in nwdafDatas"]]⟩,
  ⟨"provides an offloading policy for the VPLMN as 29.512 4.2.2.25 says", [["hrsboInd of the request says that HR-SBO is supported"]]⟩,
  ⟨"provides a local offloading policy as 29.512 4.2.2.26 says", [["locOffloadInd of the request says that a local offloading policy is allowed"]]⟩]
/-- What the PCF may do with the request that creates a policy association: select the NWDAF instances that the SMF uses, as 29.513 says; provide an offloading policy for the VPLMN as 4.2.2.25 says when HR-SBO is supported; provide a local offloading policy as 4.2.2.26 says when it is allowed. (`pcfMayUseWhatTheRequestOffersTable`) -/
abbrev pcfMayUseWhatTheRequestOffers : Rule (PolicyDeed "pcf may use what the request offers") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayUseWhatTheRequestOffersTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "selects NWDAF instances of the SMF as 29.513 says", told := [("the request gave NWDAF instances with their analytics in nwdafDatas", true)], done := true }
  broken := { nfType := "PCF", deed := "provides a local offloading policy as 29.512 4.2.2.26 says", told := [("locOffloadInd of the request says that a local offloading policy is allowed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayUseWhatTheRequestOffers.watch : Watch pcfMayUseWhatTheRequestOffers where read := policyDeeds "pcf may use what the request offers"

/-- What the PCF does, and when. -/
def pcfFollowsUpTheCreationTable : List CommonDuty := [
  ⟨"performs the trace procedures of 32.422", [["the request to create a policy association has traceReq"]]⟩,
  ⟨"handles the error as 29.512 5.7 says", [["an error occurs while the PCF processes the request to create a policy association"]]⟩]
/-- The PCF traces as 32.422 says when the request that creates a policy association has `traceReq`, and handles errors of this request as 5.7 says. (`pcfFollowsUpTheCreationTable`) -/
abbrev pcfFollowsUpTheCreation : Rule (PolicyDeed "pcf follows up the creation") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfFollowsUpTheCreationTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "performs the trace procedures of 32.422", told := [("the request to create a policy association has traceReq", true)], done := true }
  broken := { nfType := "PCF", deed := "handles the error as 29.512 5.7 says", told := [("an error occurs while the PCF processes the request to create a policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfFollowsUpTheCreation.watch : Watch pcfFollowsUpTheCreation where read := policyDeeds "pcf follows up the creation"

/-- A request to create a policy association for an unknown SUPI is refused with 400 and the cause USER_UNKNOWN. An IMS emergency session is apart: 4.2.2.9 lets its SUPI be a chosen value. -/
abbrev unknownUserIsRefused : Rule (PolicySent "unknown user is refused") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && !x.is "the PDU session is for an IMS emergency" && failsOnlyFor x ["USER_UNKNOWN"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 400 "{\"cause\":\"USER_UNKNOWN\"}", told := [("the PCF does not know the user", true)] }
  broken := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [("the PCF does not know the user", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownUserIsRefused.watch : Watch unknownUserIsRefused where read := policyMessages "unknown user is refused"

/-- The PCF may refuse to create a policy association: with 400 and ERROR_INITIAL_PARAMETERS when it cannot decide on policies because information is incomplete, wrong or missing; with 403 and POLICY_CONTEXT_DENIED when its configuration or the policies of the operator do not allow it. -/
abbrev creationMayBeRefused : Rule (PolicySent "creation may be refused") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && failsOnlyFor x ["ERROR_INITIAL_PARAMETERS", "POLICY_CONTEXT_DENIED"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 400 "{\"cause\":\"ERROR_INITIAL_PARAMETERS\"}", told := [("the information about the session or the subscriber that the PCF needs is incomplete, wrong or not available", true)] }
  broken := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [("the policies of the operator or the local configuration do not allow the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationMayBeRefused.watch : Watch creationMayBeRefused where read := policyMessages "creation may be refused"

/-- When the PCF does refuse to create a policy association for one of these reasons, the answer has the code and the cause of the reason: 400 with ERROR_INITIAL_PARAMETERS, or 403 with POLICY_CONTEXT_DENIED. -/
abbrev refusedCreationSaysWhy : Rule (PolicySent "refused creation says why") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && 400 ≤ x.status && failsOnlyFor x ["ERROR_INITIAL_PARAMETERS", "POLICY_CONTEXT_DENIED"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 403 "{\"cause\":\"POLICY_CONTEXT_DENIED\"}", told := [("the policies of the operator or the local configuration do not allow the request", true)] }
  broken := { sent := policyAnswer .create 400 "{\"cause\":\"POLICY_CONTEXT_DENIED\"}", told := [("the policies of the operator or the local configuration do not allow the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedCreationSaysWhy.watch : Watch refusedCreationSaysWhy where read := policyMessages "refused creation says why"

/-- What the SMF does, and when. -/
def sessionIsRejectedAfterAnErrorTable : List CommonDuty := [
  ⟨"rejects the establishment of the PDU session", [["the PCF answered the creation with USER_UNKNOWN"], ["the PCF answered the creation with ERROR_INITIAL_PARAMETERS"]]⟩]
/-- When the PCF answers the creation with 400 and USER_UNKNOWN or ERROR_INITIAL_PARAMETERS, the SMF rejects the establishment of the PDU session. (`sessionIsRejectedAfterAnErrorTable`) -/
abbrev sessionIsRejectedAfterAnError : Rule (PolicyDeed "session is rejected after an error") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled sessionIsRejectedAfterAnErrorTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the establishment of the PDU session", told := [("the PCF answered the creation with USER_UNKNOWN", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the establishment of the PDU session", told := [("the PCF answered the creation with ERROR_INITIAL_PARAMETERS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionIsRejectedAfterAnError.watch : Watch sessionIsRejectedAfterAnError where read := policyDeeds "session is rejected after an error"

/-- What the SMF may do, and when. -/
def deniedSessionIsLeftToTheSmfTable : List CommonDuty := [
  ⟨"rejects the establishment of the PDU session", [["the PCF answered the creation with POLICY_CONTEXT_DENIED", "the local policies of the SMF reject the session"]]⟩,
  ⟨"allows the establishment of the PDU session", [["the PCF answered the creation with POLICY_CONTEXT_DENIED", "the local policies of the SMF allow the session"]]⟩]
/-- When the PCF answers the creation with 403 and POLICY_CONTEXT_DENIED, the SMF may reject the PDU session or let it be established, as its configured failure actions and local policies say. (`deniedSessionIsLeftToTheSmfTable`) -/
abbrev deniedSessionIsLeftToTheSmf : Rule (PolicyDeed "denied session is left to the smf") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled deniedSessionIsLeftToTheSmfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the establishment of the PDU session", told := [("the PCF answered the creation with POLICY_CONTEXT_DENIED", true), ("the local policies of the SMF reject the session", true)], done := true }
  broken := { nfType := "SMF", deed := "allows the establishment of the PDU session", told := [("the PCF answered the creation with POLICY_CONTEXT_DENIED", true), ("the local policies of the SMF allow the session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deniedSessionIsLeftToTheSmf.watch : Watch deniedSessionIsLeftToTheSmf where read := policyDeeds "denied session is left to the smf"

/-! ## The same PCF -/

/-- What the PCF does, and when. -/
def bsfIsAskedForAnotherPcfTable : List CommonDuty := [
  ⟨"determines whether the BSF supports SamePcf or ExtendedSamePcf", [[(feature "SamePcf"), "the PCF determined that one PCF has to be selected for the UE, the S-NSSAI and the DNN", "the PDU session is non-roaming or home-routed", (notSo "the PCF has a policy association for the UE, the S-NSSAI and the DNN")]]⟩,
  ⟨"asks the BSF as 29.521 4.2.2.2 says for the binding of another PCF", [[(feature "SamePcf"), "the PCF determined that one PCF has to be selected for the UE, the S-NSSAI and the DNN", "the PDU session is non-roaming or home-routed", (notSo "the PCF has a policy association for the UE, the S-NSSAI and the DNN"), "the PCF determined whether the BSF supports SamePcf or ExtendedSamePcf"]]⟩]
/-- With SamePcf, when one PCF has to serve the UE, the S-NSSAI and the DNN, in the non-roaming or home-routed scenario, and this PCF has no policy association for them yet, it finds out whether the BSF supports SamePcf or ExtendedSamePcf, and then asks the BSF as 29.521 4.2.2.2 says whether another PCF has registered a binding for them. (`bsfIsAskedForAnotherPcfTable`) -/
abbrev bsfIsAskedForAnotherPcf : Rule (PolicyDeed "bsf is asked for another pcf") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled bsfIsAskedForAnotherPcfTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines whether the BSF supports SamePcf or ExtendedSamePcf", told := [(feature "SamePcf", true), ("the PCF determined that one PCF has to be selected for the UE, the S-NSSAI and the DNN", true), ("the PDU session is non-roaming or home-routed", true), ("the PCF has a policy association for the UE, the S-NSSAI and the DNN", false)], done := true }
  broken := { nfType := "PCF", deed := "asks the BSF as 29.521 4.2.2.2 says for the binding of another PCF", told := [(feature "SamePcf", true), ("the PCF determined that one PCF has to be selected for the UE, the S-NSSAI and the DNN", true), ("the PDU session is non-roaming or home-routed", true), ("the PCF has a policy association for the UE, the S-NSSAI and the DNN", false), ("the PCF determined whether the BSF supports SamePcf or ExtendedSamePcf", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsfIsAskedForAnotherPcf.watch : Watch bsfIsAskedForAnotherPcf where read := policyDeeds "bsf is asked for another pcf"

/-- When the BSF answers 403 with EXISTING_BINDING_INFO_FOUND and names the SM policy service of another PCF, the PCF answers the SMF with 308. The Location header has the URI of `sm-policies` at this other PCF, with the name or the address that the BSF gave. -/
abbrev smfIsSentToTheOtherPcf : Rule (PolicySent "smf is sent to the other pcf") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && x.is (feature "SamePcf") && x.is "the BSF answered 403 with EXISTING_BINDING_INFO_FOUND and named the other PCF"
  demands x := x.status == 308 && (x.header "location").any fun l => (Http.Uri.read l).any fun u => behindApiRoot u.path == some ["v1", "sm-policies"] && ((x.known "the PCF that the BSF names").isEmpty || (x.known "the PCF that the BSF names").any (sameText (authorityInUri l)))
  respected := { sent := policyAnswer .create 308 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies")] [.known "the PCF that the BSF names" "pcf2.example.com"], told := [(feature "SamePcf", true), ("the BSF answered 403 with EXISTING_BINDING_INFO_FOUND and named the other PCF", true)] }
  broken := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [(feature "SamePcf", true), ("the BSF answered 403 with EXISTING_BINDING_INFO_FOUND and named the other PCF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfIsSentToTheOtherPcf.watch : Watch smfIsSentToTheOtherPcf where read := policyMessages "smf is sent to the other pcf"

/-- What the SMF does, and when. -/
def smfTurnsToTheOtherPcfTable : List CommonDuty := [
  ⟨"sends a new POST to the URI of the Location header", [["the PCF answered the creation with 308"]]⟩]
/-- When the SMF receives 308 to its request to create a policy association, it sends a new POST to the URI of the answer. (`smfTurnsToTheOtherPcfTable`) -/
abbrev smfTurnsToTheOtherPcf : Rule (PolicyDeed "smf turns to the other pcf") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfTurnsToTheOtherPcfTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a new POST to the URI of the Location header", told := [("the PCF answered the creation with 308", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a new POST to the URI of the Location header", told := [("the PCF answered the creation with 308", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTurnsToTheOtherPcf.watch : Watch smfTurnsToTheOtherPcf where read := policyDeeds "smf turns to the other pcf"

/-! ## Late requests -/

/-- An SMF that supports the detection and handling of late requests (29.502 5.2.3.3), when the operator enabled it, passes the header 3gpp-Sbi-Origination-Timestamp of the request to create an SM context or a PDU session context on to the PCF, unchanged. -/
abbrev originationTimestampIsPassedOn : Rule (PolicySent "origination timestamp is passed on") where
  sources := [⟨"29.512", "4.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.create] && x.byNf && ["the SMF supports the detection and handling of late requests of 29.502 5.2.3.3", "the operator enabled the handling of late requests", "the SMF received the origination timestamp with the request to create a context"].all x.is
  demands x := (x.header "3gpp-sbi-origination-timestamp").any fun v => (x.known "the origination timestamp received").isEmpty || (x.known "the origination timestamp received").contains v
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")] [.known "the origination timestamp received" "Sun, 04 Aug 2019 08:49:37.845 GMT"], told := [("the SMF supports the detection and handling of late requests of 29.502 5.2.3.3", true), ("the operator enabled the handling of late requests", true), ("the SMF received the origination timestamp with the request to create a context", true)] }
  broken := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the SMF supports the detection and handling of late requests of 29.502 5.2.3.3", true), ("the operator enabled the handling of late requests", true), ("the SMF received the origination timestamp with the request to create a context", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originationTimestampIsPassedOn.watch : Watch originationTimestampIsPassedOn where read := policyMessages "origination timestamp is passed on"

/-- A request to create a policy association may have the header 3gpp-Sbi-Origination-Timestamp, which comes from the AMF. -/
abbrev creationMayHaveAnOriginationTimestamp : Rule (PolicySent "creation may have an origination timestamp") where
  sources := [⟨"29.512", "4.2.7"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.asksFor [.create] && x.byNf
  demands x := (x.header "3gpp-sbi-origination-timestamp").isSome
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")] }
  broken := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationMayHaveAnOriginationTimestamp.watch : Watch creationMayHaveAnOriginationTimestamp where read := policyMessages "creation may have an origination timestamp"

/-- What the PCF does not do, and when. -/
def collidingRequestHasToBeNewerTable : List CommonDuty := [
  ⟨"accepts the request to create a policy association", [["the PCF has a policy association for the same SUPI and the same PDU session identity", "the request and the association both have an origination timestamp", (notSo "the timestamp of the request is more recent than that of the association")]]⟩]
/-- A request to create a policy association for a SUPI and a PDU session identity that already have one is not accepted when both have an origination timestamp and that of the request is not the more recent one. (`collidingRequestHasToBeNewerTable`) -/
abbrev collidingRequestHasToBeNewer : Rule (PolicyDeed "colliding request has to be newer") where
  sources := [⟨"29.512", "4.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled collidingRequestHasToBeNewerTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "accepts the request to create a policy association", told := [("the PCF has a policy association for the same SUPI and the same PDU session identity", true), ("the request and the association both have an origination timestamp", true), ("the timestamp of the request is more recent than that of the association", false)], done := false }
  broken := { nfType := "PCF", deed := "accepts the request to create a policy association", told := [("the PCF has a policy association for the same SUPI and the same PDU session identity", true), ("the request and the association both have an origination timestamp", true), ("the timestamp of the request is more recent than that of the association", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidingRequestHasToBeNewer.watch : Watch collidingRequestHasToBeNewer where read := policyDeeds "colliding request has to be newer"

/-- What the PCF does, and when. -/
def requestWithoutTimestampIsTheNewerOneTable : List CommonDuty := [
  ⟨"takes the request as more recent than the association", [["the PCF has a policy association for the same SUPI and the same PDU session identity", (notSo "the request and the association both have an origination timestamp")]]⟩,
  ⟨"accepts the request in spite of the collision", [["the PCF has a policy association for the same SUPI and the same PDU session identity", (notSo "the request and the association both have an origination timestamp")]]⟩]
/-- When the request or the association with which it collides has no origination timestamp, the PCF takes the request as the more recent one, and accepts it as far as the collision goes. (`requestWithoutTimestampIsTheNewerOneTable`) -/
abbrev requestWithoutTimestampIsTheNewerOne : Rule (PolicyDeed "request without timestamp is the newer one") where
  sources := [⟨"29.512", "4.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled requestWithoutTimestampIsTheNewerOneTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the request as more recent than the association", told := [("the PCF has a policy association for the same SUPI and the same PDU session identity", true), ("the request and the association both have an origination timestamp", false)], done := true }
  broken := { nfType := "PCF", deed := "accepts the request in spite of the collision", told := [("the PCF has a policy association for the same SUPI and the same PDU session identity", true), ("the request and the association both have an origination timestamp", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithoutTimestampIsTheNewerOne.watch : Watch requestWithoutTimestampIsTheNewerOne where read := policyDeeds "request without timestamp is the newer one"

/-- A request to create a policy association whose origination timestamp is less recent than that of the association with which it collides is refused with 403 and LATE_OVERLAPPING_REQUEST. -/
abbrev lateRequestIsRefused : Rule (PolicySent "late request is refused") where
  sources := [⟨"29.512", "4.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && failsOnlyFor x ["LATE_OVERLAPPING_REQUEST"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 403 "{\"cause\":\"LATE_OVERLAPPING_REQUEST\"}", told := [("the request collides with a policy association that has a more recent origination timestamp", true)] }
  broken := { sent := policyAnswer .create 400 "{\"cause\":\"LATE_OVERLAPPING_REQUEST\"}", told := [("the request collides with a policy association that has a more recent origination timestamp", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateRequestIsRefused.watch : Watch lateRequestIsRefused where read := policyMessages "late request is refused"

/-! ## Addresses of the UE -/

/-- The places where the SMF gives an IPv6 prefix of the UE. -/
def prefixPlaces : List (List String) := [["ipv6AddressPrefix"], ["multiIpv6Prefixes"], ["addIpv6AddrPrefixes"]]
/-- The lengths of the IPv6 prefixes of the UE in this value. -/
def prefixLengths {a : String} (x : CommonValue a) : List (Option Nat) := (prefixPlaces.flatMap fun p => valuesThrough p x.value).map fun v => decimalNumber (((plainText v).toList.dropWhile (· != '/')).drop 1)
def sessionTypesOfTheSmf : List String := ["SmPolicyContextData", "SmPolicyUpdateContextData"]

/-- An IPv6 prefix of the UE that the PCF receives for a PDU session has 64 bits; it may be shorter only when IPv6 Prefix Delegation applies. -/
abbrev prefixesOfTheUeHaveTheirLength : Rule (CommonValue "prefixes of the ue have their length") where
  sources := [⟨"29.512", "4.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := sessionTypesOfTheSmf.contains x.type && !(prefixLengths x).isEmpty
  demands x := (prefixLengths x).all fun n => n.any fun n => n == 64 || (n < 64 && !x.told.contains ("IPv6 Prefix Delegation applies", false))
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ipv6AddressPrefix\":\"2001:db8:0:1::/64\"}" }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ipv6AddressPrefix\":\"2001:db8::1/128\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixesOfTheUeHaveTheirLength.watch : Watch prefixesOfTheUeHaveTheirLength where read := valuesInMessages policyBook "prefixes of the ue have their length"

/-- What a value may have, and when. -/
def addressesOfTheUeMayBeOfEachKindTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the PDU session has an IPv4 address"], [(["ipv4Address"], "")]⟩, ⟨"SmPolicyContextData", ["the PDU session has an IPv6 prefix"], [(["ipv6AddressPrefix"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["a new IPv4 address has to be reported"], [(["ipv4Address"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["a new IPv6 prefix has to be reported"], [(["ipv6AddressPrefix"], ""), (["multiIpv6Prefixes"], ""), (["addIpv6AddrPrefixes"], "")]⟩]
example : contentsExist addressesOfTheUeMayBeOfEachKindTable = true := by decide +kernel

/-- A PDU session may have an IPv4 address and, or instead, an IPv6 prefix, and the SMF may give them to the PCF. (`addressesOfTheUeMayBeOfEachKindTable`) -/
abbrev addressesOfTheUeMayBeOfEachKind : Rule (CommonValue "addresses of the ue may be of each kind") where
  sources := [⟨"29.512", "4.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn addressesOfTheUeMayBeOfEachKindTable x).isEmpty
  demands x := hasContents addressesOfTheUeMayBeOfEachKindTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"ipv4Address\":\"10.0.0.1\"}", told := [("the PDU session has an IPv4 address", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [("the PDU session has an IPv6 prefix", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesOfTheUeMayBeOfEachKind.watch : Watch addressesOfTheUeMayBeOfEachKind where read := valuesInMessages policyBook "addresses of the ue may be of each kind"

/-- What the SMF may do, and when. -/
def sessionMayHaveSeveralAddressesTable : List CommonDuty := [
  ⟨"assigns several IP addresses of the UE to the PDU session", [[]]⟩]
/-- A PDU session may have several IP addresses of the UE, as 4.2.4.11 says. (`sessionMayHaveSeveralAddressesTable`) -/
abbrev sessionMayHaveSeveralAddresses : Rule (PolicyDeed "session may have several addresses") where
  sources := [⟨"29.512", "4.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled sessionMayHaveSeveralAddressesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "assigns several IP addresses of the UE to the PDU session", done := true }
  broken := { nfType := "SMF", deed := "assigns several IP addresses of the UE to the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayHaveSeveralAddresses.watch : Watch sessionMayHaveSeveralAddresses where read := policyDeeds "session may have several addresses"

end FiveG.SmPolicy
