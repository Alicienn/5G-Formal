import FiveG.Smf.Service
import FiveG.SmPolicy.Shared
import FiveG.Amf.ObjectNotes

/-! What the descriptions and the notes of the data types of the PDU session service ask beyond the presence of the attributes: bonds between attributes, values due in a case, QoS flows, charging identifiers, lists and maps, offloading policies, names of networks, and what a receiver concludes from a value or from its absence (29.502 6.1.6.2). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (bondsFor bondHolds valuesAlong)
open FiveG.Nrf (entriesOf)
open FiveG.Amf (homeRouted nonRoaming)

/-! ## What the attributes of an object ask of each other, and values that a case asks for -/

/-- The attributes of an object keep to what the descriptions and notes of its table ask of them together (`sessionBonds`): one of a group at least, one of a group only, or one only beside another. -/
abbrev attributesOfSessionObjectsKeepTheirBonds : Rule (CommonValue "attributes of session objects keep their bonds") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.24"⟩, ⟨"29.502", "6.1.6.2.28"⟩,
    ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.44"⟩, ⟨"29.502", "6.1.6.2.48"⟩, ⟨"29.502", "6.1.6.2.65"⟩, ⟨"29.502", "6.1.6.2.74"⟩, ⟨"29.502", "6.1.6.2.75"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(bondsFor sessionBonds x).isEmpty
  demands x := (bondsFor sessionBonds x).all (bondHolds x)
  respected := { type := "IpAddress", value := readJson "{\"ipv4Addr\":\"198.51.100.9\"}" }
  broken := { type := "IpAddress", value := readJson "{\"ipv4Addr\":\"198.51.100.9\",\"ipv6Addr\":\"2001:db8::1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionObjectsKeepTheirBonds.watch : Watch attributesOfSessionObjectsKeepTheirBonds where read := sessionValues "attributes of session objects keep their bonds"

/-- The AMF has the callback information of the PCF for the UE, and the DNN and the slice of the PDU session, which is not a home-routed one, are among those for which this PCF wants the events. -/
def pcfWantsEvents : String := "the PCF for the UE wants to be told of the SM policy association of the PDU session, and the PDU session is not a home-routed one"

/-- The values that a case asks for. `null` takes back what was given before. -/
def sessionCases : List CommonCase := [
  ⟨"SmContextUpdateData", "epsBearerSetup", ["it is there, and EPS allocated nothing for any PDU session"], ["[]"]⟩,
  ⟨"HsmfUpdateData", "epsBearerId", ["it is there, and 5GS allocated nothing for any PDU session"], ["[]"]⟩, ⟨"SmContextUpdateData", "traceData", ["the trace has to be deactivated"], ["null"]⟩,
  ⟨"SmContextUpdateData", "backupAmfInfo", ["the backup AMFs have to be deleted"], ["null"]⟩, ⟨"HsmfUpdateData", "dlServingPlmnRateCtl", ["the rate control of the serving network has been disabled"], ["null"]⟩,
  ⟨"HsmfUpdateData", "qosMonitoringPdSupported", [amfWithout "QME"], ["UNKNOWN"]⟩, ⟨"HsmfUpdateData", "qosMonitoringCongestionSupported", [amfWithout "QME"], ["UNKNOWN"]⟩,
  ⟨"HsmfUpdateData", "availBitRateMonSupported", [amfWithout "AVABIT"], ["UNKNOWN"]⟩, ⟨"HsmfUpdateData", "satelliteBackhaulCat", [satelliteSilent, smfHas "5GSAT"], ["NON_SATELLITE"]⟩,
  ⟨"PduSessionCreateData", "hoPreparationIndication", [epsPreparation], ["true"]⟩, ⟨"PduSessionCreateData", "hoPreparationIndication", [n2Preparation, ismfInserted], ["true"]⟩,
  ⟨"HsmfUpdateData", "hoPreparationIndication", [epsPreparation], ["true"]⟩, ⟨"HsmfUpdateData", "hoPreparationIndication", [epsExecution], ["false"]⟩,
  ⟨"HsmfUpdateData", "hoPreparationIndication", [n2Execution, ismfInserted], ["false"]⟩, ⟨"SmContextRetrievedData", "ueEpsPdnConnection", [wholeContextAsked], [""]⟩,
  ⟨"SmContextRetrievedData", "ueEpsPdnConnection", [coordinationAsked], [""]⟩, ⟨"SmContextCreateData", "smPolicyNotifyInd", [pcfWantsEvents], ["true"]⟩,
  ⟨"SmContextUpdateData", "smPolicyNotifyInd", [pcfWantsEvents], ["true"]⟩, ⟨"VsmfUpdateData", "dnaiList", ["no DNAI is of interest for the PDU session any more"], ["[]"]⟩]

/-- In each case of `sessionCases` the attribute has the value that the case asks for: an empty array when nothing was allocated, `null` for what has to be deleted, UNKNOWN when the new AMF does not support the feature, NON_SATELLITE when the satellite backhaul is no longer there, a flag as the step of the handover says, and an empty string where no EPS PDN connection was asked for. -/
abbrev sessionValuesDueInACaseAreGiven : Rule (CommonValue "session values due in acase are given") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(casesFor sessionCases x).isEmpty
  demands x := (casesFor sessionCases x).all fun c => x.value.has c.field && c.values.contains (x.text c.field)
  respected := { type := "HsmfUpdateData", value := readJson "{\"epsBearerId\":[]}", told := [("it is there, and 5GS allocated nothing for any PDU session", true)] }
  broken := { type := "HsmfUpdateData", value := readJson "{\"hoPreparationIndication\":true}", told := [(epsExecution, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionValuesDueInACaseAreGiven.watch : Watch sessionValuesDueInACaseAreGiven where read := sessionValues "session values due in acase are given"

/-- A V-SMF or an I-SMF that could not give the new priorities of `modifiedEbiList` to the AMF should set `modifiedEbiListNotDelivered` to true in its answer. -/
abbrev undeliveredPrioritiesShouldBeTold : Rule (CommonValue "undelivered priorities should be told") where
  sources := [⟨"29.502", "6.1.6.2.16"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.type == "VsmfUpdatedData" && x.holds [askedHas "modifiedEbiList", "the new priorities could not be given to the AMF"]
  demands x := x.text "modifiedEbiListNotDelivered" == "true"
  respected := { type := "VsmfUpdatedData", value := readJson "{\"modifiedEbiListNotDelivered\":true}", told := [((askedHas "modifiedEbiList"), true), ("the new priorities could not be given to the AMF", true)] }
  broken := { type := "VsmfUpdatedData", value := readJson "{}", told := [((askedHas "modifiedEbiList"), true), ("the new priorities could not be given to the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def undeliveredPrioritiesShouldBeTold.watch : Watch undeliveredPrioritiesShouldBeTold where read := sessionValues "undelivered priorities should be told"

/-- The attributes that report the use of a secondary RAT: the type, for those that have both the older attribute and the one that replaces it. -/
def secondaryRatReports : List String := ["HsmfUpdateData", "ReleaseData", "VsmfUpdatedData"]

/-- An SMF should report the use of a secondary RAT with `secondaryRatUsageInfo`, which replaces `secondaryRatUsageReport`. -/
abbrev secondaryRatUsageIsReportedInTheNewAttribute : Rule (CommonValue "secondary rat usage is reported in the new attribute") where
  sources := [⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.16"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := secondaryRatReports.contains x.type && (x.value.has "secondaryRatUsageReport" || x.value.has "secondaryRatUsageInfo")
  demands x := x.value.has "secondaryRatUsageInfo"
  respected := { type := "ReleaseData", value := readJson "{\"secondaryRatUsageInfo\":[{\"secondaryRatType\":\"NR\"}]}" }
  broken := { type := "ReleaseData", value := readJson "{\"secondaryRatUsageReport\":[{\"secondaryRatType\":\"NR\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryRatUsageIsReportedInTheNewAttribute.watch : Watch secondaryRatUsageIsReportedInTheNewAttribute where read := sessionValues "secondary rat usage is reported in the new attribute"

/-- `upSecurity` in the answer to a creation does not say that integrity protection is preferred or required when `maxIntegrityProtectedDataRate` is not there. -/
abbrev protectionIsNotWantedWithoutItsRate : Rule (CommonValue "protection is not wanted without its rate") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreatedData" && x.value.has "upSecurity" && !x.value.has "maxIntegrityProtectedDataRate"
  demands x := (valuesAlong ["upSecurity", "upIntegr"] x.value).any (fun w => ["PREFERRED", "REQUIRED"].contains (plainText w)) == false
  respected := { type := "PduSessionCreatedData", value := readJson "{\"upSecurity\":{\"upIntegr\":\"NOT_NEEDED\",\"upConfid\":\"REQUIRED\"}}" }
  broken := { type := "PduSessionCreatedData", value := readJson "{\"upSecurity\":{\"upIntegr\":\"PREFERRED\",\"upConfid\":\"REQUIRED\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionIsNotWantedWithoutItsRate.watch : Watch protectionIsNotWantedWithoutItsRate where read := sessionValues "protection is not wanted without its rate"

/-! ## QoS flows -/

/-- Each QoS flow in `qosFlowsList` of an SM context has an empty string as its `qosRules`. -/
abbrev transferredFlowsHaveEmptyRules : Rule (CommonValue "transferred flows have empty rules") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContext" && x.value.has "qosFlowsList"
  demands x := (valuesAlong ["qosFlowsList"] x.value).all fun f => f.has "qosRules" && textIn f "qosRules" == ""
  respected := { type := "SmContext", value := readJson "{\"qosFlowsList\":[{\"qfi\":5,\"qosRules\":\"\"}]}" }
  broken := { type := "SmContext", value := readJson "{\"qosFlowsList\":[{\"qfi\":5,\"qosRules\":\"AQAGMQMBAQEF\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferredFlowsHaveEmptyRules.watch : Watch transferredFlowsHaveEmptyRules where read := sessionValues "transferred flows have empty rules"

/-- The lists with all QoS flows of a PDU session: the type and the attribute. -/
def flowLists : List (String × String) := [("SmContext", "qosFlowsList"), ("PduSessionCreatedData", "qosFlowsSetupList")]

/-- The QoS flows of an SM context, and those of the answer to a creation, have the one with the default QoS rule among them. `known`: its QFI. -/
abbrev flowWithTheDefaultRuleIsAmongTheFlows : Rule (CommonValue "flow with the default rule is among the flows") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := (flowLists.any fun (t, f) => t == x.type && x.value.has f) && !(x.knows "QFI of the QoS flow with the default QoS rule").isEmpty
  demands x := flowLists.any fun (t, f) => t == x.type && (x.knows "QFI of the QoS flow with the default QoS rule").all ((valuesAlong [f, "qfi"] x.value).map plainText).contains
  respected := { type := "SmContext", value := readJson "{\"qosFlowsList\":[{\"qfi\":1,\"qosRules\":\"\"}]}", known := [("QFI of the QoS flow with the default QoS rule", "1")] }
  broken := { type := "SmContext", value := readJson "{\"qosFlowsList\":[{\"qfi\":5,\"qosRules\":\"\"}]}", known := [("QFI of the QoS flow with the default QoS rule", "1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowWithTheDefaultRuleIsAmongTheFlows.watch : Watch flowWithTheDefaultRuleIsAmongTheFlows where read := sessionValues "flow with the default rule is among the flows"

def noRulesToUe : String := "no QoS rules can or need be sent to the UE for the QoS flow"

/-- When a V-SMF or an I-SMF is inserted and no QoS rules can or need be sent to the UE for a QoS flow, its `qosRules` in the answer to the creation may be an empty string or the latest rules of the flow. `known`: under the name with the QFI, the latest rules. -/
abbrev flowsOfAnInsertionMayHaveOldRules : Rule (CommonValue "flows of an insertion may have old rules") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreatedData" && (x.holds [vsmfInserted, noRulesToUe] || x.holds [ismfInserted, noRulesToUe]) && x.value.has "qosFlowsSetupList"
  demands x := (valuesAlong ["qosFlowsSetupList"] x.value).any fun f => textIn f "qosRules" == "" || (x.knows ("latest QoS rules of the QoS flow " ++ textIn f "qfi")).contains (textIn f "qosRules")
  respected := { type := "PduSessionCreatedData", value := readJson "{\"qosFlowsSetupList\":[{\"qfi\":1,\"qosRules\":\"\"}]}", told := [(ismfInserted, true), (noRulesToUe, true)] }
  broken := { type := "PduSessionCreatedData", value := readJson "{\"qosFlowsSetupList\":[{\"qfi\":1,\"qosRules\":\"AQAGMQMBAQEF\"}]}", told := [(ismfInserted, true), (noRulesToUe, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsOfAnInsertionMayHaveOldRules.watch : Watch flowsOfAnInsertionMayHaveOldRules where read := sessionValues "flows of an insertion may have old rules"

/-- To stop the measurement of the delay on a QoS flow, `qosMonitoringReq` may be set to NONE. -/
abbrev monitoringStopsWithNone : Rule (CommonValue "monitoring stops with none") where
  sources := [⟨"29.502", "6.1.6.2.22"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "QosFlowProfile" && x.holds ["the measurement of the delay has to stop"]
  demands x := x.text "qosMonitoringReq" == "NONE"
  respected := { type := "QosFlowProfile", value := readJson "{\"5qi\":9,\"qosMonitoringReq\":\"NONE\"}", told := [("the measurement of the delay has to stop", true)] }
  broken := { type := "QosFlowProfile", value := readJson "{\"5qi\":9}", told := [("the measurement of the delay has to stop", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringStopsWithNone.watch : Watch monitoringStopsWithNone where read := sessionValues "monitoring stops with none"

/-- To modify a QoS flow, `qosFlowProfile` has nothing but the attributes of the profile that are modified. `known`: these attributes. -/
abbrev onlyChangedPartsOfAProfileAreGiven : Rule (CommonValue "only changed parts of aprofile are given") where
  sources := [⟨"29.502", "6.1.6.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosFlowAddModifyRequestItem" && x.holds ["a QoS flow is modified"] && x.value.has "qosFlowProfile" && !(x.knows "attribute of the profile that is modified").isEmpty
  demands x := ((valuesAlong ["qosFlowProfile"] x.value).flatMap entriesOf).any (fun e => !(x.knows "attribute of the profile that is modified").contains e.1) == false
  respected := { type := "QosFlowAddModifyRequestItem", value := readJson "{\"qfi\":5,\"qosFlowProfile\":{\"arp\":{\"priorityLevel\":2}}}", told := [("a QoS flow is modified", true)], known := [("attribute of the profile that is modified", "arp")] }
  broken := { type := "QosFlowAddModifyRequestItem", value := readJson "{\"qfi\":5,\"qosFlowProfile\":{\"5qi\":9,\"arp\":{\"priorityLevel\":2}}}", told := [("a QoS flow is modified", true)], known := [("attribute of the profile that is modified", "arp")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyChangedPartsOfAProfileAreGiven.watch : Watch onlyChangedPartsOfAProfileAreGiven where read := sessionValues "only changed parts of aprofile are given"

/-- `epsBearerInfo` in an update from the anchor SMF has only EPS bearers that are new or whose information changed. `known`: their identities. -/
abbrev onlyChangedBearersAreUpdated : Rule (CommonValue "only changed bearers are updated") where
  sources := [⟨"29.502", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "VsmfUpdateData" && x.value.has "epsBearerInfo" && !(x.knows "EPS bearer that is new or changed").isEmpty
  demands x := (valuesAlong ["epsBearerInfo", "ebi"] x.value).any (fun e => !(x.knows "EPS bearer that is new or changed").contains (plainText e)) == false
  respected := { type := "VsmfUpdateData", value := readJson "{\"epsBearerInfo\":[{\"ebi\":6}]}", known := [("EPS bearer that is new or changed", "6")] }
  broken := { type := "VsmfUpdateData", value := readJson "{\"epsBearerInfo\":[{\"ebi\":6},{\"ebi\":5}]}", known := [("EPS bearer that is new or changed", "6")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyChangedBearersAreUpdated.watch : Watch onlyChangedBearersAreUpdated where read := sessionValues "only changed bearers are updated"

/-- Where `epsBearerInfo` has an EPS bearer in an update from the anchor SMF, it has everything that is known of it; in the answer to an update from a V-SMF or an I-SMF it has every EPS bearer, each one complete. `known`: the EPS bearers of the PDU session, and under the name with the identity of a bearer, the attributes of its information. -/
abbrev updatedBearersAreComplete : Rule (CommonValue "updated bearers are complete") where
  sources := [⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["VsmfUpdateData", "HsmfUpdatedData"].contains x.type && x.value.has "epsBearerInfo"
  demands x := (valuesAlong ["epsBearerInfo"] x.value).all (fun b => (x.knows ("information of the EPS bearer " ++ textIn b "ebi")).all b.has) && (x.type != "HsmfUpdatedData" || (x.knows "EPS bearer of the PDU session").all ((valuesAlong ["epsBearerInfo", "ebi"] x.value).map plainText).contains)
  respected := { type := "HsmfUpdatedData", value := readJson "{\"epsBearerInfo\":[{\"ebi\":5},{\"ebi\":6}]}", known := [("EPS bearer of the PDU session", "5"), ("EPS bearer of the PDU session", "6")] }
  broken := { type := "HsmfUpdatedData", value := readJson "{\"epsBearerInfo\":[{\"ebi\":5}]}", known := [("EPS bearer of the PDU session", "5"), ("EPS bearer of the PDU session", "6")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedBearersAreComplete.watch : Watch updatedBearersAreComplete where read := sessionValues "updated bearers are complete"

/-! ## Charging identifiers -/

/-- The charging identifiers that are numbers written as texts: the type and the attribute. -/
def plainChargingIds : List (String × String) := [("PduSessionCreateData", "chargingId"), ("PduSessionCreatedData", "homeProvidedChargingId"), ("HsmfUpdatedData", "homeProvidedChargingId"), ("SmContext", "chargingId")]

/-- A charging identifier written as a text is the decimal number of 32 bits, 4294967295 at most (`plainChargingIds`). -/
abbrev chargingIdentifierIsA32BitNumber : Rule (CommonValue "charging identifier is a32 bit number") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := plainChargingIds.any fun (t, f) => t == x.type && x.value.has f
  demands x := plainChargingIds.all fun (t, f) => t != x.type || !x.value.has f || (isPlainCharging (x.text f) && numberOf (x.text f) ≤ 4294967295)
  respected := { type := "SmContext", value := readJson "{\"chargingId\":\"4294967295\"}" }
  broken := { type := "SmContext", value := readJson "{\"chargingId\":\"4294967296\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierIsA32BitNumber.watch : Watch chargingIdentifierIsA32BitNumber where read := sessionValues "charging identifier is a32 bit number"

/-- When a request to create a PDU session has both `chargingId` and `smfChargingId`, the part of the second one before the dot is the first one. -/
abbrev bothChargingIdentifiersHaveTheSameBase : Rule (CommonValue "both charging identifiers have the same base") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreateData" && x.value.has "chargingId" && x.value.has "smfChargingId"
  demands x := (cut '.' (x.text "smfChargingId")).head? == some (x.text "chargingId")
  respected := { type := "PduSessionCreateData", value := readJson "{\"chargingId\":\"9387\",\"smfChargingId\":\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" }
  broken := { type := "PduSessionCreateData", value := readJson "{\"chargingId\":\"9388\",\"smfChargingId\":\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothChargingIdentifiersHaveTheSameBase.watch : Watch bothChargingIdentifiersHaveTheSameBase where read := sessionValues "both charging identifiers have the same base"

/-- A V-SMF that cannot find out, while a home-routed PDU session is established, whether the H-SMF supports SCID gives `smfChargingId` in its request to create the PDU session. -/
abbrev unsureSmfGivesBothChargingIdentifiers : Rule (CommonValue "unsure smf gives both charging identifiers") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreateData" && x.holds [homeRouted, establishes, "it is not known whether the H-SMF supports SCID"]
  demands x := x.value.has "smfChargingId"
  respected := { type := "PduSessionCreateData", value := readJson "{\"chargingId\":\"9387\",\"smfChargingId\":\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}", told := [(homeRouted, true), (establishes, true), ("it is not known whether the H-SMF supports SCID", true)] }
  broken := { type := "PduSessionCreateData", value := readJson "{\"chargingId\":\"9387\"}", told := [(homeRouted, true), (establishes, true), ("it is not known whether the H-SMF supports SCID", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsureSmfGivesBothChargingIdentifiers.watch : Watch unsureSmfGivesBothChargingIdentifiers where read := sessionValues "unsure smf gives both charging identifiers"

/-- The charging identifiers of an SM context, each with the attribute that gave it. -/
def homeProvided : List (String × String) := [("chargingId", "homeProvidedChargingId"), ("smfChargingId", "homeProvidedSmfChargingId")]

/-- In an SM context, `chargingId` is the `homeProvidedChargingId` that was received in a mobility from EPS to 5GS of a home-routed PDU session, or in a mobility from the home network to a visited one of a PDU session with an I-SMF; `smfChargingId` is the `homeProvidedSmfChargingId` received from the H-SMF. `known`: the values received. -/
abbrev homeProvidedIdentifiersGoOn : Rule (CommonValue "home provided identifiers go on") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContext" && homeProvided.any fun (f, k) => x.value.has f && !(x.knows k).isEmpty
  demands x := homeProvided.all fun (f, k) => !x.value.has f || (x.knows k).isEmpty || (x.knows k).contains (x.text f)
  respected := { type := "SmContext", value := readJson "{\"chargingId\":\"77\"}", known := [("homeProvidedChargingId", "77")] }
  broken := { type := "SmContext", value := readJson "{\"chargingId\":\"78\"}", known := [("homeProvidedChargingId", "77")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeProvidedIdentifiersGoOn.watch : Watch homeProvidedIdentifiersGoOn where read := sessionValues "home provided identifiers go on"

/-! ## Lists and maps -/

/-- The lists of an AMF on the other anchor SMFs, each with the list of URIs whose order it keeps. -/
def listsInStep : List (String × String) := [
  ("additionalHsmfId", "additionalHsmfUri"), ("additionalSmfId", "additionalSmfUri"), ("additionalAnchorSmfFeatures", "additionalHsmfUri"), ("additionalAnchorSmfFeatures", "additionalSmfUri")]
/-- Each element of the list fits the SMF at the same place in the list of URIs, by what the sender knows of it, and the lists have the same length. -/
def isInStep {a : String} (x : CommonValue a) (l u : String) : Bool :=
  let e := (valuesAlong [l] x.value).map plainText
  let w := (valuesAlong [u] x.value).map plainText
  e.length == w.length && (e.zip w).all fun (v, r) => let k := x.knows (l ++ " of " ++ r); k.isEmpty || k.contains v

/-- The identities and the features of the other anchor SMFs are in the same order as their URIs, one for each (`listsInStep`). `known`: under the name of the list and the URI, what belongs to this SMF. -/
abbrev listsOfAnchorsAreInTheSameOrder : Rule (CommonValue "lists of anchors are in the same order") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && listsInStep.any fun (l, u) => x.value.has l && x.value.has u
  demands x := listsInStep.all fun (l, u) => !x.value.has l || !x.value.has u || isInStep x l u
  respected := { type := "SmContextCreateData", value := readJson "{\"additionalSmfUri\":[\"https://a.example.com\",\"https://b.example.com\"],\"additionalAnchorSmfFeatures\":[\"4\",\"6\"]}", known := [("additionalAnchorSmfFeatures of https://b.example.com", "6")] }
  broken := { type := "SmContextCreateData", value := readJson "{\"additionalSmfUri\":[\"https://a.example.com\",\"https://b.example.com\"],\"additionalAnchorSmfFeatures\":[\"6\",\"4\"]}", known := [("additionalAnchorSmfFeatures of https://b.example.com", "6")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsOfAnchorsAreInTheSameOrder.watch : Watch listsOfAnchorsAreInTheSameOrder where read := sessionValues "lists of anchors are in the same order"

/-- The key of an entry is the instance identity of a further H-SMF in `additionalHsmfSetIdList`, the name of an NRF service in `nrfOauth2Required`, and the `tcId` of the entry itself in `traffContDecs`. -/
abbrev sessionMapsHaveTheirKeys : Rule (CommonValue "session maps have their keys") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.79"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["additionalHsmfSetIdList", "nrfOauth2Required", "traffContDecs"].any x.value.has
  demands x := (!x.value.has "additionalHsmfId" || ((x.value.values "additionalHsmfSetIdList").flatMap entriesOf).all fun e => ((valuesAlong ["additionalHsmfId"] x.value).map plainText).contains e.1) && ((x.value.values "nrfOauth2Required").flatMap entriesOf).all (fun e => e.1.startsWith "nnrf-") && ((x.value.values "traffContDecs").flatMap entriesOf).all fun e => textIn e.2 "tcId" == e.1
  respected := { type := "SmContextCreateData", value := readJson "{\"nrfOauth2Required\":{\"nnrf-disc\":true}}" }
  broken := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMapsHaveTheirKeys.watch : Watch sessionMapsHaveTheirKeys where read := sessionValues "session maps have their keys"

/-- What a traffic control decision may have beside its identity, for session breakout of a home-routed PDU session, and for local offloading that an I-SMF manages. -/
def decisionsForBreakout : List String := ["trafficSteeringPolIdDl", "trafficSteeringPolIdUl", "routeToLocs", "maxAllowedUpLat", "easIpReplaceInfos", "simConnInd", "simConnTerm", "upPathChgEvent", "candDnaiInd"]
def decisionsForLocalOffloading : List String := ["maxAllowedUpLat", "n6DelayInd"]
def decisionsIn {a : String} (x : CommonValue a) : List Json := (x.value.values "traffContDecs").flatMap fun m => (entriesOf m).map (·.2)

/-- Over N16a, a traffic control decision has none of the attributes that the table gives for session breakout and not for local offloading managed by an I-SMF. -/
abbrev decisionsForAnIsmfStayWithinTheirList : Rule (CommonValue "decisions for an ismf stay within their list") where
  sources := [⟨"29.502", "6.1.6.2.79"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "TrafficInfluenceInfo" && x.holds [withIsmf] && !(decisionsIn x).isEmpty
  demands x := (decisionsIn x).any (fun d => decisionsForBreakout.any fun f => !decisionsForLocalOffloading.contains f && d.has f) == false
  respected := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\",\"maxAllowedUpLat\":20}}}", told := [(withIsmf, true)] }
  broken := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\",\"simConnInd\":true}}}", told := [(withIsmf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsForAnIsmfStayWithinTheirList.watch : Watch decisionsForAnIsmfStayWithinTheirList where read := sessionValues "decisions for an ismf stay within their list"

/-- A traffic control decision may have the attributes that the table gives for its case beside `tcId`: session breakout of a home-routed PDU session, or local offloading managed by an I-SMF. -/
abbrev decisionsMayHaveTheseAttributes : Rule (CommonValue "decisions may have these attributes") where
  sources := [⟨"29.502", "6.1.6.2.79"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "TrafficInfluenceInfo" && (x.holds [homeRouted] || x.holds [withIsmf]) && !(decisionsIn x).isEmpty
  demands x := (decisionsIn x).any fun d => (if x.holds [withIsmf] then decisionsForLocalOffloading else decisionsForBreakout).any d.has
  respected := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\",\"simConnInd\":true}}}", told := [(homeRouted, true)] }
  broken := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\"}}}", told := [(homeRouted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsMayHaveTheseAttributes.watch : Watch decisionsMayHaveTheseAttributes where read := sessionValues "decisions may have these attributes"

/-- Each traffic control decision has its `tcId`. -/
abbrev decisionsHaveTheirIdentity : Rule (CommonValue "decisions have their identity") where
  sources := [⟨"29.502", "6.1.6.2.79"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "TrafficInfluenceInfo" && !(decisionsIn x).isEmpty
  demands x := (decisionsIn x).all (·.has "tcId")
  respected := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\"}}}" }
  broken := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"maxAllowedUpLat\":20}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsHaveTheirIdentity.watch : Watch decisionsHaveTheirIdentity where read := sessionValues "decisions have their identity"

/-! ## Offloading policies -/

/-- The objects with offloading policies: the type, the list of whole policies, the list of identifiers. -/
def offloadingLists : List (String × String × String) := [("HrsboInfoFromHplmn", "vplmnOffloadingInfoList", "offloadIds"), ("LocalOffloadingMgtInfoToIsmf", "localOffloadingInfoList", "offloadIds"),
  ("SmContext", "vplmnOffloadingInfoList", "offloadIds"), ("SmContext", "localOffloadingInfoList", "offloadIds")]
def offloadingListsOf {a : String} (x : CommonValue a) : List (String × String) := (offloadingLists.filter (·.1 == x.type)).map (·.2)
/-- The identifiers of the policies given whole, and those given alone. -/
def wholePolicies {a : String} (x : CommonValue a) : List String := (offloadingListsOf x).flatMap fun (l, _) => (valuesAlong [l, "offloadId"] x.value).map plainText
def bareIdentifiers {a : String} (x : CommonValue a) : List String := ((offloadingListsOf x).take 1).flatMap fun (_, i) => (valuesAlong [i] x.value).map plainText
def fromTheAnchor : List String := ["HrsboInfoFromHplmn", "LocalOffloadingMgtInfoToIsmf"]

/-- A policy that the V-SMF or the I-SMF already has, as its stored identifiers show, and that did not change is given in the answer by its identifier in `offloadIds`; every other policy is given whole. `known`: the identifiers of both kinds. -/
abbrev knownPoliciesAreGivenByTheirIdentifier : Rule (CommonValue "known policies are given by their identifier") where
  sources := [⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := fromTheAnchor.contains x.type && !(x.knows "policy that the receiver has, unchanged" ++ x.knows "policy that the receiver lacks or that changed").isEmpty
  demands x := (x.knows "policy that the receiver has, unchanged").all (bareIdentifiers x).contains && (x.knows "policy that the receiver lacks or that changed").all (wholePolicies x).contains
  respected := { type := "HrsboInfoFromHplmn", value := readJson "{\"offloadIds\":[\"262-01-00A17C01-v3\"]}", known := [("policy that the receiver has, unchanged", "262-01-00A17C01-v3")] }
  broken := { type := "HrsboInfoFromHplmn", value := readJson "{\"vplmnOffloadingInfoList\":[{\"offloadId\":\"262-01-00A17C01-v3\"}]}", known := [("policy that the receiver has, unchanged", "262-01-00A17C01-v3")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownPoliciesAreGivenByTheirIdentifier.watch : Watch knownPoliciesAreGivenByTheirIdentifier where read := sessionValues "known policies are given by their identifier"

/-- When the anchor SMF gives offloading policies, it gives all that apply to the PDU session, each one whole or by its identifier. `known`: the identifiers of all of them. -/
abbrev offloadingPoliciesAreComplete : Rule (CommonValue "offloading policies are complete") where
  sources := [⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := fromTheAnchor.contains x.type && !(wholePolicies x ++ bareIdentifiers x).isEmpty && !(x.knows "policy of the PDU session").isEmpty
  demands x := (x.knows "policy of the PDU session").all (wholePolicies x ++ bareIdentifiers x).contains
  respected := { type := "LocalOffloadingMgtInfoToIsmf", value := readJson "{\"offloadIds\":[\"262-01-00A17C01\"],\"localOffloadingInfoList\":[{\"offloadId\":\"262-01-00A17C02\"}]}", known := [("policy of the PDU session", "262-01-00A17C01"), ("policy of the PDU session", "262-01-00A17C02")] }
  broken := { type := "LocalOffloadingMgtInfoToIsmf", value := readJson "{\"offloadIds\":[\"262-01-00A17C01\"]}", known := [("policy of the PDU session", "262-01-00A17C01"), ("policy of the PDU session", "262-01-00A17C02")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingPoliciesAreComplete.watch : Watch offloadingPoliciesAreComplete where read := sessionValues "offloading policies are complete"

/-- To remove all offloading policies of a PDU session, the anchor SMF may give an empty list of policies. -/
abbrev allPoliciesMayBeRemoved : Rule (CommonValue "all policies may be removed") where
  sources := [⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := fromTheAnchor.contains x.type && x.holds ["all offloading policies of the PDU session have to be removed"]
  demands x := (offloadingListsOf x).any fun (l, _) => x.text l == "[]"
  respected := { type := "HrsboInfoFromHplmn", value := readJson "{\"vplmnOffloadingInfoList\":[]}", told := [("all offloading policies of the PDU session have to be removed", true)] }
  broken := { type := "HrsboInfoFromHplmn", value := readJson "{}", told := [("all offloading policies of the PDU session have to be removed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allPoliciesMayBeRemoved.watch : Watch allPoliciesMayBeRemoved where read := sessionValues "all policies may be removed"

/-- In an SM context, an offload identifier should not be both in `offloadIds` and in a list of whole policies. -/
abbrev policyIsNotInBothLists : Rule (CommonValue "policy is not in both lists") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.type == "SmContext" && !(bareIdentifiers x).isEmpty && !(wholePolicies x).isEmpty
  demands x := (bareIdentifiers x).any (wholePolicies x).contains == false
  respected := { type := "SmContext", value := readJson "{\"offloadIds\":[\"262-01-00A17C01\"],\"vplmnOffloadingInfoList\":[{\"offloadId\":\"262-01-00A17C02\"}]}" }
  broken := { type := "SmContext", value := readJson "{\"offloadIds\":[\"262-01-00A17C01\"],\"vplmnOffloadingInfoList\":[{\"offloadId\":\"262-01-00A17C01\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyIsNotInBothLists.watch : Watch policyIsNotInBothLists where read := sessionValues "policy is not in both lists"

/-- When the new V-SMF or I-SMF knows some of the offload identifiers of a PDU session and not the others, an SM context may have both `offloadIds` and a list of whole policies. -/
abbrev bothListsMayBeThere : Rule (CommonValue "both lists may be there") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "SmContext" && x.holds ["the new SMF knows some of the offload identifiers and not the others"]
  demands x := !(bareIdentifiers x).isEmpty && !(wholePolicies x).isEmpty
  respected := { type := "SmContext", value := readJson "{\"offloadIds\":[\"262-01-00A17C01\"],\"vplmnOffloadingInfoList\":[{\"offloadId\":\"262-01-00A17C02\"}]}", told := [("the new SMF knows some of the offload identifiers and not the others", true)] }
  broken := { type := "SmContext", value := readJson "{}", told := [("the new SMF knows some of the offload identifiers and not the others", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothListsMayBeThere.watch : Watch bothListsMayBeThere where read := sessionValues "both lists may be there"

/-! ## Names of data networks, networks and URIs -/

/-- The attributes with the name of a data network. -/
def sessionDnns : List (String × String) := [("SmContextCreateData", "dnn"), ("SmContextCreateData", "selectedDnn"), ("PduSessionCreateData", "dnn"), ("PduSessionCreateData", "selectedDnn"), ("SmContext", "dnn"), ("SmContext", "selectedDnn")]
def dnnsOf {a : String} (x : CommonValue a) : List String := (sessionDnns.filter fun (t, f) => t == x.type && x.value.has f).map fun (_, f) => x.text f

/-- For a home-routed PDU session, each name of a data network has the network identifier and the operator identifier. -/
abbrev dnnForTheHomeNetworkIsFull : Rule (CommonValue "dnn for the home network is full") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.holds [homeRouted] && !(dnnsOf x).isEmpty
  demands x := (dnnsOf x).all FiveG.Amf.isFullDnn
  respected := { type := "SmContext", value := readJson "{\"dnn\":\"internet.mnc001.mcc262.gprs\"}", told := [(homeRouted, true)] }
  broken := { type := "SmContext", value := readJson "{\"dnn\":\"internet\"}", told := [(homeRouted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnForTheHomeNetworkIsFull.watch : Watch dnnForTheHomeNetworkIsFull where read := sessionValues "dnn for the home network is full"

/-- For a PDU session without roaming or with local breakout, each name of a data network should have the operator identifier too. -/
abbrev dnnWithinANetworkShouldBeFull : Rule (CommonValue "dnn within anetwork should be full") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := (x.holds [nonRoaming] || x.holds [localBreakout]) && !(dnnsOf x).isEmpty
  demands x := (dnnsOf x).all FiveG.Amf.isFullDnn
  respected := { type := "SmContext", value := readJson "{\"dnn\":\"internet.mnc001.mcc262.gprs\"}", told := [(localBreakout, true)] }
  broken := { type := "SmContext", value := readJson "{\"dnn\":\"internet\"}", told := [(localBreakout, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnWithinANetworkShouldBeFull.watch : Watch dnnWithinANetworkShouldBeFull where read := sessionValues "dnn within anetwork should be full"

/-- A name of a data network without an operator identifier is taken for one of the operator of the serving core network. -/
abbrev dnnWithoutOperatorIsOfTheServingNetwork : Rule (CommonConclusion "dnn without operator is of the serving network") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := sessionDnns.contains (x.type, x.field) && x.value.has x.field && !FiveG.Amf.isFullDnn (textIn x.value x.field)
  demands x := x.result == "a data network of the operator of the serving core network"
  respected := { type := "SmContext", value := readJson "{\"dnn\":\"internet\"}", field := "dnn", result := "a data network of the operator of the serving core network" }
  broken := { type := "SmContext", value := readJson "{\"dnn\":\"internet\"}", field := "dnn", result := "a data network of the home network" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnWithoutOperatorIsOfTheServingNetwork.watch : Watch dnnWithoutOperatorIsOfTheServingNetwork where read := commonConclusions "dnn without operator is of the serving network"

/-- The network in the operator identifier of a DNN: the mobile country code, a dash and the three digits for the network. -/
def networkOfDnn (s : String) : Option String := match (cut '.' s).reverse with
  | "gprs" :: c :: n :: _ => some (String.ofList (c.toList.drop 3) ++ "-" ++ String.ofList (n.toList.drop 3))
  | _ => none

/-- An AMF that supports the routing to a target core network by subscription, and that received `targetPlmnId` with the selection data of the SMF, has this network as the operator identifier of the DNN. `known`: the network. -/
abbrev dnnNamesTheTargetNetwork : Rule (CommonValue "dnn names the target network") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && x.holds ["the AMF supports the routing to a target core network by subscription"] && !(x.knows "targetPlmnId").isEmpty && !(dnnsOf x).isEmpty
  demands x := (dnnsOf x).any fun d => (x.knows "targetPlmnId").any fun p => networkOfDnn d == some p
  respected := { type := "SmContextCreateData", value := readJson "{\"dnn\":\"internet.mnc001.mcc262.gprs\"}", told := [("the AMF supports the routing to a target core network by subscription", true)], known := [("targetPlmnId", "262-001")] }
  broken := { type := "SmContextCreateData", value := readJson "{\"dnn\":\"internet.mnc002.mcc262.gprs\"}", told := [("the AMF supports the routing to a target core network by subscription", true)], known := [("targetPlmnId", "262-001")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnNamesTheTargetNetwork.watch : Watch dnnNamesTheTargetNetwork where read := sessionValues "dnn names the target network"

/-- The V-SMF or the I-SMF gives the DNN that the AMF gave it to the H-SMF or the SMF. `known`: the DNN from the AMF. -/
abbrev dnnGoesOnToTheAnchor : Rule (CommonValue "dnn goes on to the anchor") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreateData" && !(x.knows "DNN from the AMF").isEmpty
  demands x := (x.knows "DNN from the AMF").all (dnnsOf x).contains
  respected := { type := "PduSessionCreateData", value := readJson "{\"dnn\":\"internet.mnc001.mcc262.gprs\"}", known := [("DNN from the AMF", "internet.mnc001.mcc262.gprs")] }
  broken := { type := "PduSessionCreateData", value := readJson "{\"dnn\":\"internet\"}", known := [("DNN from the AMF", "internet.mnc001.mcc262.gprs")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnGoesOnToTheAnchor.watch : Watch dnnGoesOnToTheAnchor where read := sessionValues "dnn goes on to the anchor"

/-- The networks in the locations of a value: in the tracking areas, and in the identities of the cells. -/
def networkIn (j : Json) : List String := (valuesAlong ["plmnId"] j).map fun p => textIn p "mcc" ++ "-" ++ textIn p "mnc"
def locationsOf {a : String} (x : CommonValue a) : List Json := ["ueLocation", "addUeLocation"].flatMap fun l => ["eutraLocation", "nrLocation"].flatMap fun k => valuesAlong [l, k] x.value
def areaNetworks {a : String} (x : CommonValue a) : List String := (locationsOf x).flatMap fun l => (valuesAlong ["tai"] l).flatMap networkIn
def cellNetworks {a : String} (x : CommonValue a) : List String := (locationsOf x).flatMap fun l => (valuesAlong ["ecgi"] l ++ valuesAlong ["ncgi"] l).flatMap networkIn
/-- The messages from an AMF, and those from a V-SMF or an I-SMF. -/
def locatedByAmf : List String := ["SmContextCreateData", "SmContextUpdateData", "SmContextReleaseData"]
def locatedBySmf : List String := ["PduSessionCreateData", "HsmfUpdateData"]
def sharedNetwork : String := "the network is shared by several core network operators"

/-- In a shared network, a location of the UE that goes from the visited network to the home network, or from a V-SMF or an I-SMF to the anchor SMF, has the PLMN of the selected core network operator. `known`: this PLMN. -/
abbrev sharedNetworkTellsTheSelectedOperator : Rule (CommonValue "shared network tells the selected operator") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (locatedBySmf.contains x.type && x.holds [sharedNetwork] || locatedByAmf.contains x.type && x.holds [sharedNetwork, "it goes from the visited network to the home network"]) && !(x.knows "PLMN of the selected core network operator").isEmpty && !(locationsOf x).isEmpty
  demands x := (areaNetworks x ++ cellNetworks x).all (x.knows "PLMN of the selected core network operator").contains
  respected := { type := "HsmfUpdateData", value := readJson "{\"ueLocation\":{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"02\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"02\"},\"nrCellId\":\"000000001\"}}}}", told := [(sharedNetwork, true)], known := [("PLMN of the selected core network operator", "262-02"), ("primary PLMN", "262-01")] }
  broken := { type := "HsmfUpdateData", value := readJson "{\"ueLocation\":{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"02\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"000000001\"}}}}", told := [(sharedNetwork, true)], known := [("PLMN of the selected core network operator", "262-02"), ("primary PLMN", "262-01")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedNetworkTellsTheSelectedOperator.watch : Watch sharedNetworkTellsTheSelectedOperator where read := sessionValues "shared network tells the selected operator"

/-- In a shared network, when the AMF and the SMF are in the same PLMN, a location has the primary PLMN in the identity of the cell, and the PLMN of the core network operator in the tracking area; `servingNetwork` has this second one too. `known`: the two PLMNs. -/
abbrev sharedNetworkTellsBothPlmnsWithinIt : Rule (CommonValue "shared network tells both plmns within it") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := locatedByAmf.contains x.type && x.holds [sharedNetwork, "the AMF and the SMF are in the same network"] && !(x.knows "PLMN of the selected core network operator").isEmpty && !(x.knows "primary PLMN").isEmpty && (x.value.has "servingNetwork" || !(locationsOf x).isEmpty)
  demands x := (cellNetworks x).all (x.knows "primary PLMN").contains && (areaNetworks x ++ (valuesAlong ["servingNetwork"] x.value).map fun p => textIn p "mcc" ++ "-" ++ textIn p "mnc").all (x.knows "PLMN of the selected core network operator").contains
  respected := { type := "SmContextUpdateData", value := readJson "{\"ueLocation\":{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"02\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"000000001\"}}}}", told := [(sharedNetwork, true), ("the AMF and the SMF are in the same network", true)], known := [("PLMN of the selected core network operator", "262-02"), ("primary PLMN", "262-01")] }
  broken := { type := "SmContextUpdateData", value := readJson "{\"ueLocation\":{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"000000001\"}}}}", told := [(sharedNetwork, true), ("the AMF and the SMF are in the same network", true)], known := [("PLMN of the selected core network operator", "262-02"), ("primary PLMN", "262-01")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedNetworkTellsBothPlmnsWithinIt.watch : Watch sharedNetworkTellsBothPlmnsWithinIt where read := sessionValues "shared network tells both plmns within it"

/-- For an SNPN, the identity of a network has the NID beside the PLMN: in `servingNetwork`, and in `smContextSmfPlmnId`. -/
abbrev networksOfAnSnpnHaveTheirNid : Rule (CommonValue "networks of an snpn have their nid") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["servingNetwork", "smContextSmfPlmnId"].any (fun f => x.value.has f && x.holds [f ++ " is an SNPN"]) && (locatedByAmf ++ locatedBySmf).contains x.type
  demands x := ["servingNetwork", "smContextSmfPlmnId"].all fun f => !x.holds [f ++ " is an SNPN"] || (valuesAlong [f] x.value).all (·.has "nid")
  respected := { type := "SmContextCreateData", value := readJson "{\"servingNetwork\":{\"mcc\":\"262\",\"mnc\":\"01\",\"nid\":\"000007ED9D5\"}}", told := [("servingNetwork is an SNPN", true)] }
  broken := { type := "SmContextCreateData", value := readJson "{\"servingNetwork\":{\"mcc\":\"262\",\"mnc\":\"01\"}}", told := [("servingNetwork is an SNPN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networksOfAnSnpnHaveTheirNid.watch : Watch networksOfAnSnpnHaveTheirNid where read := sessionValues "networks of an snpn have their nid"

/-- The attributes with the absolute URI of an SM context or of a PDU session, `{apiRoot}` included. -/
def absoluteRefs : List (String × String) := [
  ("SmContextCreateData", "smContextRef"), ("SmContextCreateData", "oldPduSessionRef"), ("SmContextStatusNotification", "oldPduSessionRef"), ("PduSessionCreateData", "oldPduSessionRef"),
  ("StatusNotification", "oldPduSessionRef")]
/-- The attributes with the URI of the API of an anchor SMF. -/
def apiUris : List (String × String) := [
  ("SmContextCreateData", "hSmfUri"), ("SmContextCreateData", "smfUri"), ("SmContextCreateData", "additionalHsmfUri"), ("SmContextCreateData", "additionalSmfUri"), ("SmContextCreatedData", "hSmfUri"),
  ("SmContextCreatedData", "smfUri"), ("SmContext", "hSmfUri"), ("SmContext", "smfUri")]
/-- The URI of the API: a scheme, an authority, perhaps a prefix, and then the name of the API and its version. -/
def isApiUri (s : String) : Bool := (Http.Uri.read s).any fun u => u.authority != "" && match u.path.reverse with | "v1" :: "nsmf-pdusession" :: _ => true | _ => false

/-- A reference to the SM context or to the PDU session in another SMF is an absolute URI, with its root (`absoluteRefs`). -/
abbrev referencesAreAbsoluteUris : Rule (CommonValue "references are absolute uris") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.17"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := absoluteRefs.any fun (t, f) => t == x.type && x.value.has f
  demands x := absoluteRefs.all fun (t, f) => t != x.type || !x.value.has f || (Http.Uri.read (x.text f)).any (·.authority != "")
  respected := { type := "SmContextCreateData", value := readJson "{\"smContextRef\":\"https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7\"}" }
  broken := { type := "SmContextCreateData", value := readJson "{\"smContextRef\":\"/sm-contexts/r7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referencesAreAbsoluteUris.watch : Watch referencesAreAbsoluteUris where read := sessionValues "references are absolute uris"

/-- The URI of the API of an anchor SMF is `{apiRoot}/nsmf-pdusession/v1` (`apiUris`). -/
abbrev apiUrisHaveTheirForm : Rule (CommonValue "api uris have their form") where
  sources := [⟨"29.502", "6.1.1"⟩, ⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := apiUris.any fun (t, f) => t == x.type && x.value.has f
  demands x := apiUris.all fun (t, f) => t != x.type || (valuesAlong [f] x.value).all fun u => isApiUri (plainText u)
  respected := { type := "SmContext", value := readJson "{\"hSmfUri\":\"https://smf2.example.com/nsmf-pdusession/v1\"}" }
  broken := { type := "SmContext", value := readJson "{\"hSmfUri\":\"https://smf2.example.com\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apiUrisHaveTheirForm.watch : Watch apiUrisHaveTheirForm where read := sessionValues "api uris have their form"

/-- The URIs of services of an NRF, each with the name of what it has to be. -/
def nrfServices : List (String × String) := [("nrfManagementUri", "API URI of NFManagement"), ("nrfDiscoveryUri", "API URI of NFDiscovery"), ("nrfAccessTokenUri", "API URI of the Access Token service")]

/-- `nrfManagementUri`, `nrfDiscoveryUri` and `nrfAccessTokenUri` have the API URI of the service of their name in the NRF. `known`: these URIs. -/
abbrev urisOfTheNrfAreThoseOfItsServices : Rule (CommonValue "uris of the nrf are those of its services") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && nrfServices.any fun (f, k) => x.value.has f && !(x.knows k).isEmpty
  demands x := nrfServices.all fun (f, k) => !x.value.has f || (x.knows k).isEmpty || (x.knows k).contains (x.text f)
  respected := { type := "SmContextCreateData", value := readJson "{\"nrfDiscoveryUri\":\"https://nrf.example.com/nnrf-disc/v1\"}", known := [("API URI of NFDiscovery", "https://nrf.example.com/nnrf-disc/v1")] }
  broken := { type := "SmContextCreateData", value := readJson "{\"nrfDiscoveryUri\":\"https://nrf.example.com/nnrf-nfm/v1\"}", known := [("API URI of NFDiscovery", "https://nrf.example.com/nnrf-disc/v1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urisOfTheNrfAreThoseOfItsServices.watch : Watch urisOfTheNrfAreThoseOfItsServices where read := sessionValues "uris of the nrf are those of its services"

/-- When `nsReplTerminInd` says that the replacement of the slice ends, `sNssai` in the update of an SM context is the slice that was replaced. `known`: this slice, as its SST and its SD. -/
abbrev sliceIsTheReplacedOneAtTheEnd : Rule (CommonValue "slice is the replaced one at the end") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmContextUpdateData" && x.text "nsReplTerminInd" == "true" && x.value.has "sNssai" && !(x.knows "slice that was replaced").isEmpty
  demands x := (valuesAlong ["sNssai"] x.value).all fun s => (x.knows "slice that was replaced").contains (textIn s "sst" ++ (if s.has "sd" then "-" ++ textIn s "sd" else ""))
  respected := { type := "SmContextUpdateData", value := readJson "{\"nsReplTerminInd\":true,\"sNssai\":{\"sst\":1,\"sd\":\"0A0B0C\"}}", known := [("slice that was replaced", "1-0A0B0C")] }
  broken := { type := "SmContextUpdateData", value := readJson "{\"nsReplTerminInd\":true,\"sNssai\":{\"sst\":1}}", known := [("slice that was replaced", "1-0A0B0C")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceIsTheReplacedOneAtTheEnd.watch : Watch sliceIsTheReplacedOneAtTheEnd where read := sessionValues "slice is the replaced one at the end"

/-! ## What a receiver concludes -/

/-- What an absent attribute means beside another one, or in a certain procedure: the type, the attribute, the attributes of which one is there, what is going on, and the conclusion. -/
def silences : List (String × String × List String × String × String) := [
  ("SmContextUpdateData", "supportedFeatures", ["servingNfId", "targetServingNfId"], "", "the new or target AMF supports no feature"), ("HsmfUpdateData", "supportedFeatures", ["vsmfId", "ismfId"], "", "the new V-SMF or I-SMF supports no feature"),
  ("HsmfUpdateData", "disasterRoamingInd", [], vsmfChanged, "the UE is not registered for disaster roaming"), ("HsmfUpdateData", "pduSetSupportInd", [], vsmfChanged, "the access network does not handle PDU sets as such"),
  ("HsmfUpdatedData", "hrsboInfo", [], sboAsked, "session breakout is not allowed for the home-routed PDU session"), ("IndirectDataForwardingTunnelInfo", "drbId", [], "additionalTnlNb is absent too", "the tunnel is the one of the whole PDU session")]
def silencesIn {a : String} (x : CommonConclusion a) : List String := (silences.filter fun (t, f, l, c, _) => t == x.type && f == x.field && (l.isEmpty || l.any x.value.has) &&
  (c == "" || (if c == "additionalTnlNb is absent too" then !x.value.has "additionalTnlNb" else x.beside.contains (c, "true")))).map (·.2.2.2.2)

/-- The receiver takes from an absent attribute what the table says for the case (`silences`): without `supportedFeatures` beside the identity of a new consumer, this one supports no feature; during a change of the V-SMF there is no disaster roaming and no handling of PDU sets; session breakout that was asked for is not allowed; and a tunnel for indirect forwarding with neither `drbId` nor `additionalTnlNb` belongs to the whole PDU session. -/
abbrev silenceMeansThisInItsCase : Rule (CommonConclusion "silence means this in its case") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.44"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.value.has x.field && !(silencesIn x).isEmpty
  demands x := (silencesIn x).contains x.result
  respected := { type := "HsmfUpdateData", value := readJson "{\"ismfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", field := "supportedFeatures", result := "the new V-SMF or I-SMF supports no feature" }
  broken := { type := "HsmfUpdateData", value := readJson "{\"ismfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", field := "supportedFeatures", result := "the features of the new V-SMF or I-SMF are those of the old one" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceMeansThisInItsCase.watch : Watch silenceMeansThisInItsCase where read := commonConclusions "silence means this in its case"

/-- When the PDU session is being established and the AMF gives no `epsInterworkingInd`, the SMF takes the value NONE, or decides by the subscription. -/
abbrev silenceOnEpsMeansNone : Rule (CommonConclusion "silence on eps means none") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContextCreateData" && x.field == "epsInterworkingInd" && !x.value.has "epsInterworkingInd" && x.beside.contains (establishes, "true")
  demands x := ["NONE", "what the subscription says"].contains x.result
  respected := { type := "SmContextCreateData", value := readJson "{}", field := "epsInterworkingInd", beside := [("the PDU session is being established", "true")], result := "NONE" }
  broken := { type := "SmContextCreateData", value := readJson "{}", field := "epsInterworkingInd", beside := [("the PDU session is being established", "true")], result := "WITH_N26" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceOnEpsMeansNone.watch : Watch silenceOnEpsMeansNone where read := commonConclusions "silence on eps means none"

/-- When both `dnn` and `selectedDnn` are there, `selMode` is about the selected DNN. -/
abbrev selectionModeIsAboutTheSelectedDnn : Rule (CommonConclusion "selection mode is about the selected dnn") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["SmContextCreateData", "PduSessionCreateData", "SmContext"].contains x.type && x.field == "selMode" && x.value.has "selMode" && x.value.has "dnn" && x.value.has "selectedDnn"
  demands x := x.result == "it is about selectedDnn"
  respected := { type := "SmContext", value := readJson "{\"dnn\":\"a\",\"selectedDnn\":\"b\",\"selMode\":\"VERIFIED\"}", field := "selMode", result := "it is about selectedDnn" }
  broken := { type := "SmContext", value := readJson "{\"dnn\":\"a\",\"selectedDnn\":\"b\",\"selMode\":\"VERIFIED\"}", field := "selMode", result := "it is about dnn" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionModeIsAboutTheSelectedDnn.watch : Watch selectionModeIsAboutTheSelectedDnn where read := commonConclusions "selection mode is about the selected dnn"

/-- When a tunnel has an IPv4 and an IPv6 address, its TEID is the one of both addresses. -/
abbrev tunnelIdentifierIsForBothAddresses : Rule (CommonConclusion "tunnel identifier is for both addresses") where
  sources := [⟨"29.502", "6.1.6.2.28"⟩, ⟨"29.502", "6.1.6.2.44"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["TunnelInfo", "IndirectDataForwardingTunnelInfo"].contains x.type && x.field == "gtpTeid" && x.value.has "ipv4Addr" && x.value.has "ipv6Addr"
  demands x := x.result == "it is the TEID of both addresses"
  respected := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"ipv6Addr\":\"2001:db8::1\",\"gtpTeid\":\"5BD60076\"}", field := "gtpTeid", result := "it is the TEID of both addresses" }
  broken := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"ipv6Addr\":\"2001:db8::1\",\"gtpTeid\":\"5BD60076\"}", field := "gtpTeid", result := "it is the TEID of the IPv4 address" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelIdentifierIsForBothAddresses.watch : Watch tunnelIdentifierIsForBothAddresses where read := commonConclusions "tunnel identifier is for both addresses"

/-- The burst volume for an alternative profile without one: that of `dynamic5Qi`, or of `nonDynamic5Qi`, and else the default of the 5QI. -/
def burstVolume (beside : List (String × String)) : String := match givenFor beside "maxDataBurstVol of dynamic5Qi or nonDynamic5Qi" with | v :: _ => v | [] => "the default value"

/-- When an alternative QoS profile of a delay critical GBR QoS flow has no `maxDataBurstVol`, the volume of `dynamic5Qi` or `nonDynamic5Qi` applies, and the default one when this is absent too. -/
abbrev silentBurstVolumeIsThatOfTheProfile : Rule (CommonConclusion "silent burst volume is that of the profile") where
  sources := [⟨"29.502", "6.1.6.2.61"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "AlternativeQosProfile" && x.field == "maxDataBurstVol" && !x.value.has "maxDataBurstVol" && x.beside.contains (delayCritical, "true")
  demands x := x.result == burstVolume x.beside
  respected := { type := "AlternativeQosProfile", value := readJson "{\"index\":1}", field := "maxDataBurstVol", beside := [("the QoS flow is a delay critical GBR one", "true"), ("maxDataBurstVol of dynamic5Qi or nonDynamic5Qi", "500")], result := "500" }
  broken := { type := "AlternativeQosProfile", value := readJson "{\"index\":1}", field := "maxDataBurstVol", beside := [("the QoS flow is a delay critical GBR one", "true"), ("maxDataBurstVol of dynamic5Qi or nonDynamic5Qi", "500")], result := "the default value" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentBurstVolumeIsThatOfTheProfile.watch : Watch silentBurstVolumeIsThatOfTheProfile where read := commonConclusions "silent burst volume is that of the profile"

/-- Of two alternative QoS profiles, the one with the lower index has the higher priority. `beside`: the index of the other one. -/
abbrev lowerIndexIsPreferred : Rule (CommonConclusion "lower index is preferred") where
  sources := [⟨"29.502", "6.1.6.2.61"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.type == "AlternativeQosProfile" && x.field == "index" && !(givenFor x.beside "index of the other").isEmpty && !(givenFor x.beside "index of the other").contains (textIn x.value "index")
  demands x := (givenFor x.beside "index of the other").all fun o => (x.result == "it goes first") == (numberOf (textIn x.value "index") < numberOf o)
  respected := { type := "AlternativeQosProfile", value := readJson "{\"index\":1}", field := "index", beside := [("index of the other", "2")], result := "it goes first" }
  broken := { type := "AlternativeQosProfile", value := readJson "{\"index\":3}", field := "index", beside := [("index of the other", "2")], result := "it goes first" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerIndexIsPreferred.watch : Watch lowerIndexIsPreferred where read := commonConclusions "lower index is preferred"

/-- `rqa` in the profile of a GBR QoS flow is ignored. -/
abbrev reflectiveQosIsIgnoredForGbr : Rule (CommonConclusion "reflective qos is ignored for gbr") where
  sources := [⟨"29.502", "6.1.6.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosFlowProfile" && x.field == "rqa" && x.value.has "rqa" && x.beside.contains (gbrFlow, "true")
  demands x := x.result == "ignored"
  respected := { type := "QosFlowProfile", value := readJson "{\"5qi\":1,\"rqa\":\"RQOS\"}", field := "rqa", beside := [("the QoS flow is a GBR one", "true")], result := "ignored" }
  broken := { type := "QosFlowProfile", value := readJson "{\"5qi\":1,\"rqa\":\"RQOS\"}", field := "rqa", beside := [("the QoS flow is a GBR one", "true")], result := "reflective QoS may be used" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosIsIgnoredForGbr.watch : Watch reflectiveQosIsIgnoredForGbr where read := commonConclusions "reflective qos is ignored for gbr"

/-- When `maxIntegrityProtectedDataRate` is there without `maxIntegrityProtectedDataRateDl`, it is the rate for both directions. -/
abbrev uplinkRateCountsForBothDirections : Rule (CommonConclusion "uplink rate counts for both directions") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["PduSessionCreatedData", "SmContext"].contains x.type && x.field == "maxIntegrityProtectedDataRate" && x.value.has "maxIntegrityProtectedDataRate" && !x.value.has "maxIntegrityProtectedDataRateDl"
  demands x := x.result == "the rate for the uplink and the downlink"
  respected := { type := "SmContext", value := readJson "{\"maxIntegrityProtectedDataRate\":\"MAX_UE_RATE\"}", field := "maxIntegrityProtectedDataRate", result := "the rate for the uplink and the downlink" }
  broken := { type := "SmContext", value := readJson "{\"maxIntegrityProtectedDataRate\":\"MAX_UE_RATE\"}", field := "maxIntegrityProtectedDataRate", result := "the rate for the uplink only" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkRateCountsForBothDirections.watch : Watch uplinkRateCountsForBothDirections where read := commonConclusions "uplink rate counts for both directions"

end FiveG.Smf
