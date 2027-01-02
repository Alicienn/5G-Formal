import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared
import FiveG.CommonData.Readings

/-! A decision of the PCF and its session rules, beyond the tables of the attributes: what is never taken away, charging of the session, offloading, notifications (29.512 5.6.2.4, 5.6.2.5, 5.6.2.7, 5.6.2.9, 5.6.2.17, 5.6.2.21). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- The attributes of a decision that stay once they were provisioned. -/
def lastingAttributes : List String := ["sessRules", "qosDecs", "traffContDecs", "qosChars", "reflectiveQoSTimer", "redSessIndication"]

/-- The PCF does not take away these attributes of a decision once it provisioned them: it never sends null for them (`lastingAttributes`). -/
abbrev provisionedAttributesStay : Rule (CommonValue "provisioned attributes stay") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && hasOneOf x.value lastingAttributes
  demands x := lastingAttributes.all fun n => x.text n != "null"
  respected := { type := "SmPolicyDecision", value := readJson "{\"reflectiveQoSTimer\":60}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"reflectiveQoSTimer\":null}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisionedAttributesStay.watch : Watch provisionedAttributesStay where read := valuesInMessages policyBook "provisioned attributes stay"

/-- For a PDU session of the type IPv4v6, the PCF may give both `ipv4Index` and `ipv6Index`. -/
abbrev bothIpIndexesMayBeGiven : Rule (CommonValue "both ip indexes may be given") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.holds ["the PDU session has the type IPv4v6", inCreationAnswer]
  demands x := x.value.has "ipv4Index" && x.value.has "ipv6Index"
  respected := { type := "SmPolicyDecision", value := readJson "{\"ipv4Index\":1,\"ipv6Index\":2}", told := [("the PDU session has the type IPv4v6", true), (inCreationAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"ipv4Index\":1}", told := [("the PDU session has the type IPv4v6", true), (inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothIpIndexesMayBeGiven.watch : Watch bothIpIndexesMayBeGiven where read := valuesInMessages policyBook "both ip indexes may be given"

/-- When `sessionRecovStatus` is in a decision, its value is REST_REQUEST. -/
abbrev recoveryStatusAsksToRestore : Rule (CommonValue "recovery status asks to restore") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.value.has "sessionRecovStatus"
  demands x := x.text "sessionRecovStatus" == "REST_REQUEST"
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessionRecovStatus\":\"REST_REQUEST\"}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessionRecovStatus\":\"REST_COMPLETED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveryStatusAsksToRestore.watch : Watch recoveryStatusAsksToRestore where read := valuesInMessages policyBook "recovery status asks to restore"

/-- A `vplmnId` in the offloading policies of a decision is the VPLMN that is now the serving PLMN of the policy association. -/
abbrev offloadingIsForTheServingNetwork : Rule (CommonValue "offloading is for the serving network") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && hasAlong ["vplmnOffloadInfos", "vplmnId"] x.value && !(x.knows "the serving PLMN of the policy association").isEmpty
  demands x := (valuesAlong ["vplmnOffloadInfos", "vplmnId"] x.value).all fun v => (x.knows "the serving PLMN of the policy association").any fun t => sameContent 24 v (readJson t)
  respected := { type := "SmPolicyDecision", value := readJson "{\"vplmnOffloadInfos\":[{\"vplmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}]}", known := [("the serving PLMN of the policy association", "{\"mcc\":\"262\",\"mnc\":\"01\"}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"vplmnOffloadInfos\":[{\"vplmnId\":{\"mcc\":\"208\",\"mnc\":\"01\"}}]}", known := [("the serving PLMN of the policy association", "{\"mcc\":\"262\",\"mnc\":\"01\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingIsForTheServingNetwork.watch : Watch offloadingIsForTheServingNetwork where read := valuesInMessages policyBook "offloading is for the serving network"

/-- When no default charging method applies to the PDU session, the charging decision that the PCF provisions first has `online` or `offline` true. -/
abbrev firstChargingHasAMethod : Rule (CommonValue "first charging has a method") where
  sources := [⟨"29.512", "5.6.2.11"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "ChargingData" && x.holds [firstTime, "no default charging method applies to the PDU session"]
  demands x := x.text "online" == "true" || x.text "offline" == "true"
  respected := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"ratingGroup\":5,\"offline\":true}", told := [(firstTime, true), ("no default charging method applies to the PDU session", true)] }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"ratingGroup\":5,\"offline\":false}", told := [(firstTime, true), ("no default charging method applies to the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstChargingHasAMethod.watch : Watch firstChargingHasAMethod where read := valuesInMessages policyBook "first charging has a method"

/-- An entry of `praInfos`, with which the PCF provisions a presence reporting area, has no `presenceState`. -/
abbrev provisionedAreasHaveNoState : Rule (CommonValue "provisioned areas have no state") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.value.has "praInfos"
  demands x := (x.value.values "praInfos").all fun m => (membersOf m).all fun k => !hasAlong [k, "presenceState"] m
  respected := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"p1\":{\"praId\":\"p1\"}}}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"praInfos\":{\"p1\":{\"praId\":\"p1\",\"presenceState\":\"IN_AREA\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisionedAreasHaveNoState.watch : Watch provisionedAreasHaveNoState where read := valuesInMessages policyBook "provisioned areas have no state"

/-- With EpsUrsp, the answer to a request for a policy association that has `uePolFailReport` has no `uePolCont`. -/
abbrev containerAndFailureReportExcludeEachOther : Rule (PolicySent "container and failure report exclude each other") where
  sources := [⟨"29.512", "5.6.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.grants [.create] && x.byPcf && x.askedJson.has "uePolFailReport" && x.is (feature "EpsUrsp")
  demands x := x.json.has "uePolCont" == false
  respected := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] [] "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"uePolFailReport\":\"CN_ERROR\"}", told := [(feature "EpsUrsp", true)] }
  broken := { sent := policyAnswer .create 201 "{\"uePolCont\":\"AAEC\"}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] [] "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"uePolFailReport\":\"CN_ERROR\"}", told := [(feature "EpsUrsp", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerAndFailureReportExcludeEachOther.watch : Watch containerAndFailureReportExcludeEachOther where read := policyMessages "container and failure report exclude each other"

/-- What the SMF does for charging because of what a decision has or lacks. The charging method of the session: its own default one when the PCF gave none; of two preconfigured ones, that of its local policy. The CHF: its own information when the PCF gave none; a root of URIs for each service of the CHF. A PCC rule: the default method of the session when its charging decision gives neither method, or only one and that false; no charging for a PCC rule without charging decision, none any more when the reference became null. Metering and reporting: what the last message said, otherwise its own configuration. -/
def chargingDuties : List CommonDuty := [
  ⟨"applies its preconfigured default charging method to the PDU session", [["the PCF gave neither online nor offline for the session", "the PCF did not exclude online charging", "the SMF has one default charging method"]]⟩,
  ⟨"chooses by local policy between its two preconfigured charging methods", [["the PCF gave neither online nor offline for the session", "the PCF did not exclude online charging", "the SMF has both charging methods preconfigured"]]⟩,
  ⟨"applies its own charging information to the PDU session", [["the PCF gave no chargingInfo"]]⟩,
  ⟨"uses the root of the CHF URIs for every service of the CHF", [["the PCF gave the address of the CHF"]]⟩,
  ⟨"applies the default charging method of the session to the PCC rule", [["the charging decision has neither online nor offline"], ["the charging decision has only one of online and offline, and it is false"]]⟩,
  ⟨"stops charging the PCC rule", [["refChgData of the PCC rule became null", "the PDU session has no charging decision for non-3GPP access"]]⟩,
  ⟨"stops charging the PCC rule for the access concerned", [["refChgData of the PCC rule became null"], ["refChgN3gData of the PCC rule became null"]]⟩,
  ⟨"meters with the method supplied before", [["meteringMethod is absent", "meteringMethod was supplied before"]]⟩,
  ⟨"meters with its preconfigured method", [["meteringMethod is absent", "meteringMethod was never supplied"], ["meteringMethod became null"]]⟩,
  ⟨"reports usage on the level supplied before", [["reportingLevel is absent", "reportingLevel was supplied before"]]⟩,
  ⟨"reports usage on its preconfigured level", [["reportingLevel is absent", "reportingLevel was never supplied"], ["reportingLevel became null"]]⟩]

/-- The SMF charges the PDU session and its PCC rules with the method, the charging function, the metering method and the reporting level that follow from what the PCF gave and left out (`chargingDuties`). -/
abbrev smfChargesAsDecided : Rule (PolicyDeed "smf charges as decided") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue chargingDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies its preconfigured default charging method to the PDU session", told := [("the PCF gave neither online nor offline for the session", true), ("the PCF did not exclude online charging", true), ("the SMF has one default charging method", true)], done := true }
  broken := { nfType := "SMF", deed := "reports usage on its preconfigured level", told := [("reportingLevel is absent", true), ("reportingLevel was never supplied", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfChargesAsDecided.watch : Watch smfChargesAsDecided where read := policyDeeds "smf charges as decided"

/-- What the SMF does not do for charging. -/
def chargingLimits : List CommonDuty := [
  ⟨"uses online charging for a PCC rule", [["offlineChOnly is true for the PDU session"]]⟩, ⟨"charges the PCC rule", [["the PCC rule has neither refChgData nor refChgN3gData"]]⟩]

/-- The SMF uses online charging for no PCC rule of a PDU session for which `offlineChOnly` is true, as long as the session lives; and it does not charge a PCC rule that has no charging decision (`chargingLimits`). -/
abbrev smfKeepsFromTheseCharges : Rule (PolicyDeed "smf keeps from these charges") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue chargingLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses online charging for a PCC rule", told := [("offlineChOnly is true for the PDU session", true)], done := false }
  broken := { nfType := "SMF", deed := "charges the PCC rule", told := [("the PCC rule has neither refChgData nor refChgN3gData", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfKeepsFromTheseCharges.watch : Watch smfKeepsFromTheseCharges where read := policyDeeds "smf keeps from these charges"

/-- How the SMF may use the addresses of the CHF: the primary and the secondary one as a pair where one replaces the other; or, when the CHF instance and its set are known, any instance available in the set. From the root of the URIs as an FQDN it can find the instance at the NRF, and it chooses the service that it invokes. -/
def chfFreedoms : List CommonDuty := [
  ⟨"uses the secondary CHF address in place of the primary one", [["the primary CHF is not available"]]⟩, ⟨"relies on another CHF instance of the set", [["the CHF instance and its CHF set are known"]]⟩,
  ⟨"finds the CHF instance at the NRF", [["the root of the CHF URIs has an FQDN"]]⟩, ⟨"chooses the service of the CHF", [[]]⟩]

/-- The SMF may take the primary and the secondary CHF address as a pair for redundancy, or rely on the instances of the CHF set when the instance and the set are known. It may look up the instance at the NRF with the FQDN, and it chooses the service of the CHF (`chfFreedoms`). -/
abbrev smfMayChooseTheChf : Rule (PolicyDeed "smf may choose the chf") where
  sources := [⟨"29.512", "5.6.2.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue chfFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the secondary CHF address in place of the primary one", told := [("the primary CHF is not available", true)], done := true }
  broken := { nfType := "SMF", deed := "chooses the service of the CHF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayChooseTheChf.watch : Watch smfMayChooseTheChf where read := policyDeeds "smf may choose the chf"

/-- What the SMF does because of other attributes of a decision. -/
def decisionDuties : List CommonDuty := [
  ⟨"asks for the PCC rules again before the revalidation time", [["the PCF gave revalidationTime"]]⟩]

/-- The SMF asks again for PCC rules before the revalidation time (`decisionDuties`). -/
abbrev smfActsOnTheDecision : Rule (PolicyDeed "smf acts on the decision") where
  sources := [⟨"29.512", "5.6.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue decisionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks for the PCC rules again before the revalidation time", told := [("the PCF gave revalidationTime", true)], done := true }
  broken := { nfType := "SMF", deed := "asks for the PCC rules again before the revalidation time", told := [("the PCF gave revalidationTime", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfActsOnTheDecision.watch : Watch smfActsOnTheDecision where read := policyDeeds "smf acts on the decision"

/-- What the PCF does not do with decisions: give an offload identity twice in one PLMN, give a session rule without the two authorized values when it got the subscribed ones. -/
def decisionLimits : List CommonDuty := [
  ⟨"assigns an offload identity that is already used in the PLMN", [[]]⟩,
  ⟨"leaves a session rule that the SMF enforces without authSessAmbr or authDefQos", [["the SMF gave subsDefQos and subsSessAmbr to the PCF"]]⟩]

/-- Each offload identity that the PCF assigns for local offloading is unique in the PLMN. When the SMF gave `subsDefQos` and `subsSessAmbr`, a session rule that is enforced in the SMF is never without `authSessAmbr` or `authDefQos` (`decisionLimits`). -/
abbrev pcfKeepsDecisionsConsistent : Rule (PolicyDeed "pcf keeps decisions consistent") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue decisionLimits
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "assigns an offload identity that is already used in the PLMN", done := false }
  broken := { nfType := "PCF", deed := "leaves a session rule that the SMF enforces without authSessAmbr or authDefQos", told := [("the SMF gave subsDefQos and subsSessAmbr to the PCF", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfKeepsDecisionsConsistent.watch : Watch pcfKeepsDecisionsConsistent where read := policyDeeds "pcf keeps decisions consistent"

/-- The two ways to find the policy resource of a notification. -/
def notificationFreedoms : List CommonDuty := [
  ⟨"finds the policy resource by the whole resourceUri", [[]]⟩, ⟨"finds the policy resource by the API specific part of resourceUri", [[]]⟩]

/-- To find the policy resource that a notification concerns, the SMF may use the whole `resourceUri` or only its part that is specific to the API (`notificationFreedoms`). -/
abbrev smfMayIdentifyByEitherPart : Rule (PolicyDeed "smf may identify by either part") where
  sources := [⟨"29.512", "5.6.2.5"⟩, ⟨"29.512", "5.6.2.21"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue notificationFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "finds the policy resource by the whole resourceUri", done := true }
  broken := { nfType := "SMF", deed := "finds the policy resource by the API specific part of resourceUri", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayIdentifyByEitherPart.watch : Watch smfMayIdentifyByEitherPart where read := policyDeeds "smf may identify by either part"

/-- When a decision is active, by its condition data. -/
def conditionDuties : List CommonDuty := [
  ⟨"makes the decision active", [["activationTime of its condition data is reached"]]⟩, ⟨"makes the decision inactive", [["deactivationTime of its condition data is reached"]]⟩,
  ⟨"enforces the session AMBR of the conditioned session rule", [["the UE has the access type and the RAT type of the condition data"]]⟩]

/-- The SMF makes the decision active at `activationTime` and stops it at `deactivationTime`; it enforces the session AMBR of a conditioned session rule while the UE has the access type and the RAT type of its condition data (`conditionDuties`). -/
abbrev conditionsAreObserved : Rule (PolicyDeed "conditions are observed") where
  sources := [⟨"29.512", "5.6.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue conditionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "makes the decision active", told := [("activationTime of its condition data is reached", true)], done := true }
  broken := { nfType := "SMF", deed := "enforces the session AMBR of the conditioned session rule", told := [("the UE has the access type and the RAT type of the condition data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsAreObserved.watch : Watch conditionsAreObserved where read := policyDeeds "conditions are observed"

/-- What its condition data exclude. -/
def conditionLimits : List CommonDuty := [
  ⟨"enforces the decision", [["activationTime of its condition data is not reached"]]⟩,
  ⟨"enforces the session AMBR of the conditioned session rule", [["the UE has another access type or RAT type than the condition data"]]⟩]

/-- Before `activationTime` a decision is not active, and the session AMBR of a conditioned session rule is not enforced on another access type or RAT type (`conditionLimits`). -/
abbrev conditionedDecisionsWait : Rule (PolicyDeed "conditioned decisions wait") where
  sources := [⟨"29.512", "5.6.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue conditionLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "enforces the decision", told := [("activationTime of its condition data is not reached", true)], done := false }
  broken := { nfType := "SMF", deed := "enforces the session AMBR of the conditioned session rule", told := [("the UE has another access type or RAT type than the condition data", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionedDecisionsWait.watch : Watch conditionedDecisionsWait where read := policyDeeds "conditioned decisions wait"

end FiveG.SmPolicy
