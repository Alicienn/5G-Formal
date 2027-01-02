import FiveG.SmPolicy.Procedures

/-! What the request of the SMF and the answer of the PCF hold, when a session policy association is set up, for the DNN selection mode, time sensitive communication, redundant paths, onboarding, slices, offloading and multiplexed media (29.512 4.2.2.18 to 4.2.2.27). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## DNN selection, time sensitive communication and redundant paths -/

/-- What the sender passes on when it knows it, and where. -/
def dnnSelectionModeIsPassedOnTable : List PolicyGift := [
  ⟨"SmPolicyContextData", [(feature "DNNSelectionMode")], "the DNN selection mode that the AMF gave", [["dnnSelMode"]]⟩]
example : giftsExist dnnSelectionModeIsPassedOnTable = true := by decide +kernel

/-- With DNNSelectionMode, the SMF gives in `dnnSelMode` the DNN selection mode that it received from the AMF. (`dnnSelectionModeIsPassedOnTable`) -/
abbrev dnnSelectionModeIsPassedOn : Rule (CommonValue "dnn selection mode is passed on") where
  sources := [⟨"29.512", "4.2.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn dnnSelectionModeIsPassedOnTable x).isEmpty
  demands x := passesOn dnnSelectionModeIsPassedOnTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"dnnSelMode\":\"VERIFIED\"}", told := [(feature "DNNSelectionMode", true)], known := [("the DNN selection mode that the AMF gave", "\"VERIFIED\"")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"dnnSelMode\":\"VERIFIED\"}", told := [(feature "DNNSelectionMode", true)], known := [("the DNN selection mode that the AMF gave", "\"UE_DNN_NOT_VERIFIED\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnSelectionModeIsPassedOn.watch : Watch dnnSelectionModeIsPassedOn where read := valuesInMessages policyBook "dnn selection mode is passed on"

/-- What a value has, and when. -/
def dnnSelectionModeSaysWhoVerifiedTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [(has "dnnSelMode"), "the DNN is subscribed explicitly"], [(["dnnSelMode"], "VERIFIED")]⟩,
  ⟨"SmPolicyContextData", [(has "dnnSelMode"), (notSo "the DNN is subscribed explicitly"), "the UE provided the DNN"], [(["dnnSelMode"], "UE_DNN_NOT_VERIFIED")]⟩,
  ⟨"SmPolicyContextData", [(has "dnnSelMode"), (notSo "the DNN is subscribed explicitly"), "the network provided the DNN"], [(["dnnSelMode"], "NW_DNN_NOT_VERIFIED")]⟩]
example : contentsExist dnnSelectionModeSaysWhoVerifiedTable = true := by decide +kernel

/-- `dnnSelMode` has VERIFIED when the user subscribed explicitly to the DNN and the network verified this at the UDM, whoever chose the DNN; otherwise UE_DNN_NOT_VERIFIED for a DNN from the UE, and NW_DNN_NOT_VERIFIED for one from the network. (`dnnSelectionModeSaysWhoVerifiedTable`) -/
abbrev dnnSelectionModeSaysWhoVerified : Rule (CommonValue "dnn selection mode says who verified") where
  sources := [⟨"29.512", "4.2.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn dnnSelectionModeSaysWhoVerifiedTable x).isEmpty
  demands x := hasContents dnnSelectionModeSaysWhoVerifiedTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"dnnSelMode\":\"VERIFIED\"}", told := [("the DNN is subscribed explicitly", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"dnnSelMode\":\"VERIFIED\"}", told := [("the DNN is subscribed explicitly", false), ("the UE provided the DNN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnSelectionModeSaysWhoVerified.watch : Watch dnnSelectionModeSaysWhoVerified where read := valuesInMessages policyBook "dnn selection mode says who verified"

/-- What the PCF may do, and when. -/
def unsubscribedDnnMayHaveLocalPoliciesTable : List CommonDuty := [
  ⟨"provisions PCC rules according to its configuration for DNNs that are not subscribed", [[(feature "DNNSelectionMode"), "dnnSelMode says that the DNN is not subscribed explicitly"]]⟩,
  ⟨"provisions session rules according to its configuration for DNNs that are not subscribed", [[(feature "DNNSelectionMode"), "dnnSelMode says that the DNN is not subscribed explicitly"]]⟩]
/-- With DNNSelectionMode, when the DNN is not subscribed explicitly, the PCF may give PCC rules and session rules that its local configuration has for such a DNN. (`unsubscribedDnnMayHaveLocalPoliciesTable`) -/
abbrev unsubscribedDnnMayHaveLocalPolicies : Rule (PolicyDeed "unsubscribed dnn may have local policies") where
  sources := [⟨"29.512", "4.2.2.18"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled unsubscribedDnnMayHaveLocalPoliciesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions PCC rules according to its configuration for DNNs that are not subscribed", told := [(feature "DNNSelectionMode", true), ("dnnSelMode says that the DNN is not subscribed explicitly", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions session rules according to its configuration for DNNs that are not subscribed", told := [(feature "DNNSelectionMode", true), ("dnnSelMode says that the DNN is not subscribed explicitly", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsubscribedDnnMayHaveLocalPolicies.watch : Watch unsubscribedDnnMayHaveLocalPolicies where read := policyDeeds "unsubscribed dnn may have local policies"

/-- What the PCF does, and when. -/
def subscribedDnnHasTheUsualProceduresTable : List CommonDuty := [
  ⟨"proceeds with the usual procedures", [[(feature "DNNSelectionMode"), "dnnSelMode says that the DNN is subscribed explicitly"]]⟩]
/-- With DNNSelectionMode, when the DNN is subscribed explicitly and verified, the PCF goes on with the usual procedures. (`subscribedDnnHasTheUsualProceduresTable`) -/
abbrev subscribedDnnHasTheUsualProcedures : Rule (PolicyDeed "subscribed dnn has the usual procedures") where
  sources := [⟨"29.512", "4.2.2.18"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled subscribedDnnHasTheUsualProceduresTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "proceeds with the usual procedures", told := [(feature "DNNSelectionMode", true), ("dnnSelMode says that the DNN is subscribed explicitly", true)], done := true }
  broken := { nfType := "PCF", deed := "proceeds with the usual procedures", told := [(feature "DNNSelectionMode", true), ("dnnSelMode says that the DNN is subscribed explicitly", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscribedDnnHasTheUsualProcedures.watch : Watch subscribedDnnHasTheUsualProcedures where read := policyDeeds "subscribed dnn has the usual procedures"

/-- What the PCF does, and when. -/
def tscAssociationIsDetectedTable : List CommonDuty := [
  ⟨"detects from the DNN and the S-NSSAI whether the association serves TSC, time synchronization or deterministic networking", [[(feature "TimeSensitiveNetworking"), "the PCF received the request to create a policy association"]]⟩]
/-- With TimeSensitiveNetworking, the PCF finds out from the DNN and the S-NSSAI of the request whether the association is for time sensitive communication, time synchronization or deterministic networking. (`tscAssociationIsDetectedTable`) -/
abbrev tscAssociationIsDetected : Rule (PolicyDeed "tsc association is detected") where
  sources := [⟨"29.512", "4.2.2.19"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled tscAssociationIsDetectedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "detects from the DNN and the S-NSSAI whether the association serves TSC, time synchronization or deterministic networking", told := [(feature "TimeSensitiveNetworking", true), ("the PCF received the request to create a policy association", true)], done := true }
  broken := { nfType := "PCF", deed := "detects from the DNN and the S-NSSAI whether the association serves TSC, time synchronization or deterministic networking", told := [(feature "TimeSensitiveNetworking", true), ("the PCF received the request to create a policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscAssociationIsDetected.watch : Watch tscAssociationIsDetected where read := policyDeeds "tsc association is detected"

/-- What a value may have, and when. -/
def tscInformationMayBeAskedForTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (feature "TimeSensitiveNetworking"), "the request concerns TSC, time synchronization or deterministic networking"], [(["policyCtrlReqTriggers"], "TSN_BRIDGE_INFO")]⟩]
example : contentsExist tscInformationMayBeAskedForTable = true := by decide +kernel

/-- For such an association, the PCF may give the trigger TSN_BRIDGE_INFO in `policyCtrlReqTriggers`, to hear of new information on the TSC user plane node. (`tscInformationMayBeAskedForTable`) -/
abbrev tscInformationMayBeAskedFor : Rule (CommonValue "tsc information may be asked for") where
  sources := [⟨"29.512", "4.2.2.19"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn tscInformationMayBeAskedForTable x).isEmpty
  demands x := hasContents tscInformationMayBeAskedForTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"TSN_BRIDGE_INFO\"]}", told := [(inCreationAnswer, true), (feature "TimeSensitiveNetworking", true), ("the request concerns TSC, time synchronization or deterministic networking", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "TimeSensitiveNetworking", true), ("the request concerns TSC, time synchronization or deterministic networking", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tscInformationMayBeAskedFor.watch : Watch tscInformationMayBeAskedFor where read := valuesInMessages policyBook "tsc information may be asked for"

/-- What the PCF does, and when. -/
def redundancyIsDeterminedTable : List CommonDuty := [
  ⟨"determines from the policy of the operator whether the PDU session is redundant", [[(feature "Dual-Connectivity-redundant-UP-paths"), "the PCF received the request to create a policy association"]]⟩]
/-- With the feature for redundant user plane paths, the PCF determines from the policy of the operator, at the first interaction, whether the PDU session is a redundant one. (`redundancyIsDeterminedTable`) -/
abbrev redundancyIsDetermined : Rule (PolicyDeed "redundancy is determined") where
  sources := [⟨"29.512", "4.2.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled redundancyIsDeterminedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "determines from the policy of the operator whether the PDU session is redundant", told := [(feature "Dual-Connectivity-redundant-UP-paths", true), ("the PCF received the request to create a policy association", true)], done := true }
  broken := { nfType := "PCF", deed := "determines from the policy of the operator whether the PDU session is redundant", told := [(feature "Dual-Connectivity-redundant-UP-paths", true), ("the PCF received the request to create a policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyIsDetermined.watch : Watch redundancyIsDetermined where read := policyDeeds "redundancy is determined"

/-- What a value has, and when. -/
def redundantSessionIsIndicatedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (feature "Dual-Connectivity-redundant-UP-paths"), "the PCF determined that the PDU session is redundant"], [(["redSessIndication"], "true")]⟩]
example : contentsExist redundantSessionIsIndicatedTable = true := by decide +kernel

/-- When the PCF determined that the PDU session is redundant, its answer to the creation has `redSessIndication` with true. (`redundantSessionIsIndicatedTable`) -/
abbrev redundantSessionIsIndicated : Rule (CommonValue "redundant session is indicated") where
  sources := [⟨"29.512", "4.2.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn redundantSessionIsIndicatedTable x).isEmpty
  demands x := hasContents redundantSessionIsIndicatedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"redSessIndication\":true}", told := [(inCreationAnswer, true), (feature "Dual-Connectivity-redundant-UP-paths", true), ("the PCF determined that the PDU session is redundant", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "Dual-Connectivity-redundant-UP-paths", true), ("the PCF determined that the PDU session is redundant", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundantSessionIsIndicated.watch : Watch redundantSessionIsIndicated where read := valuesInMessages policyBook "redundant session is indicated"

/-- What is not in a value, and when. -/
def ordinarySessionIsNotRedundantTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the PCF determined that the PDU session is redundant")], [(["redSessIndication"], "true")]⟩]
example : contentsExist ordinarySessionIsNotRedundantTable = true := by decide +kernel

/-- The PCF does not give `redSessIndication` with true for a session that it did not find to be redundant. (`ordinarySessionIsNotRedundantTable`) -/
abbrev ordinarySessionIsNotRedundant : Rule (CommonValue "ordinary session is not redundant") where
  sources := [⟨"29.512", "4.2.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn ordinarySessionIsNotRedundantTable x).isEmpty
  demands x := lacksContents ordinarySessionIsNotRedundantTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the PCF determined that the PDU session is redundant", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"redSessIndication\":true}", told := [(inCreationAnswer, true), ("the PCF determined that the PDU session is redundant", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ordinarySessionIsNotRedundant.watch : Watch ordinarySessionIsNotRedundant where read := valuesInMessages policyBook "ordinary session is not redundant"

/-- What the SMF does, and when. -/
def redundantPathsAreSetUpTable : List CommonDuty := [
  ⟨"applies the procedures of 23.501 5.33.2.1 for redundant user plane paths towards the access network", [["the PCF gave redSessIndication with the value true"]]⟩,
  ⟨"applies the procedures of 23.501 5.33.2.1 for redundant user plane paths towards the UPF", [["the PCF gave redSessIndication with the value true"]]⟩]
/-- When the PCF says that the PDU session is redundant, the SMF applies towards the access network and the UPF the procedures of 23.501 5.33.2.1 that set up the redundant user plane paths. (`redundantPathsAreSetUpTable`) -/
abbrev redundantPathsAreSetUp : Rule (PolicyDeed "redundant paths are set up") where
  sources := [⟨"29.512", "4.2.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled redundantPathsAreSetUpTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the procedures of 23.501 5.33.2.1 for redundant user plane paths towards the access network", told := [("the PCF gave redSessIndication with the value true", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the procedures of 23.501 5.33.2.1 for redundant user plane paths towards the UPF", told := [("the PCF gave redSessIndication with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundantPathsAreSetUp.watch : Watch redundantPathsAreSetUp where read := policyDeeds "redundant paths are set up"

/-- What the PCF does not do, and when. -/
def redundancyIsNotModifiedTable : List CommonDuty := [
  ⟨"modifies the indication of redundant user plane paths during the life of the PDU session", [[]]⟩]
/-- During the life of the PDU session, the PCF does not modify what it said of the redundant user plane paths. (`redundancyIsNotModifiedTable`) -/
abbrev redundancyIsNotModified : Rule (PolicyDeed "redundancy is not modified") where
  sources := [⟨"29.512", "4.2.2.20"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled redundancyIsNotModifiedTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "modifies the indication of redundant user plane paths during the life of the PDU session", done := false }
  broken := { nfType := "PCF", deed := "modifies the indication of redundant user plane paths during the life of the PDU session", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyIsNotModified.watch : Watch redundancyIsNotModified where read := policyDeeds "redundancy is not modified"

/-! ## Onboarding -/

/-- What a value has, and when. -/
def onboardingIsIndicatedTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["the onboarding network is an ON-SNPN", (feature "PvsSupport"), "the PDU session is for remote provisioning over the user plane"], [(["onboardInd"], "true")]⟩,
  ⟨"SmPolicyContextData", ["the onboarding network is an ON-SNPN", (feature "PvsSupport"), "the PDU session is for remote provisioning over the user plane", "the SMF has information on the provisioning servers"], [(["pvsInfo"], "")]⟩]
example : contentsExist onboardingIsIndicatedTable = true := by decide +kernel

/-- In an ON-SNPN, with PvsSupport, the request for a session used for remote provisioning has `onboardInd` with true and, if the SMF has it, the information on the provisioning servers in `pvsInfo`. (`onboardingIsIndicatedTable`) -/
abbrev onboardingIsIndicated : Rule (CommonValue "onboarding is indicated") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn onboardingIsIndicatedTable x).isEmpty
  demands x := hasContents onboardingIsIndicatedTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"onboardInd\":true}", told := [("the onboarding network is an ON-SNPN", true), (feature "PvsSupport", true), ("the PDU session is for remote provisioning over the user plane", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"onboardInd\":true}", told := [("the onboarding network is an ON-SNPN", true), (feature "PvsSupport", true), ("the PDU session is for remote provisioning over the user plane", true), ("the SMF has information on the provisioning servers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingIsIndicated.watch : Watch onboardingIsIndicated where read := valuesInMessages policyBook "onboarding is indicated"

/-- What a value may have, and when. -/
def provisioningServersMayHaveAddressesOrNamesTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [(has "pvsInfo"), "the SMF has IP addresses of the provisioning servers"], [(["pvsInfo", "ipv4Addresses"], ""), (["pvsInfo", "ipv6Addresses"], "")]⟩,
  ⟨"SmPolicyContextData", [(has "pvsInfo"), "the SMF has names of the provisioning servers"], [(["pvsInfo", "fqdnList"], "")]⟩]
example : contentsExist provisioningServersMayHaveAddressesOrNamesTable = true := by decide +kernel

/-- For each provisioning server, `pvsInfo` may have IP addresses, names, or both. (`provisioningServersMayHaveAddressesOrNamesTable`) -/
abbrev provisioningServersMayHaveAddressesOrNames : Rule (CommonValue "provisioning servers may have addresses or names") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(contentsIn provisioningServersMayHaveAddressesOrNamesTable x).isEmpty
  demands x := hasContents provisioningServersMayHaveAddressesOrNamesTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"onboardInd\":true,\"pvsInfo\":[{\"fqdnList\":[\"pvs.example.com\"]}]}", told := [("the SMF has names of the provisioning servers", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"onboardInd\":true,\"pvsInfo\":[{\"ipv4Addresses\":[\"10.0.0.1\"]}]}", told := [("the SMF has names of the provisioning servers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisioningServersMayHaveAddressesOrNames.watch : Watch provisioningServersMayHaveAddressesOrNames where read := valuesInMessages policyBook "provisioning servers may have addresses or names"

/-- What the PCF does, and when. -/
def onboardingDuties : List CommonDuty := [
  ⟨"takes the DNN and the S-NSSAI as those of a session for remote provisioning over the user plane", [["the SMF gave onboardInd with the value true"]]⟩,
  ⟨"uses the local Onboarding Configuration Data of the DNN and the S-NSSAI for the authorization and the policy decisions", [["the SMF gave onboardInd with the value true"]]⟩,
  ⟨"makes the service data flow templates of the provisioning servers from pvsInfo", [["the SMF gave onboardInd with the value true", "the SMF gave pvsInfo"]]⟩,
  ⟨"makes the service data flow templates of the provisioning servers from the Onboarding Configuration Data", [["the SMF gave onboardInd with the value true", (notSo "the SMF gave pvsInfo")]]⟩,
  ⟨"selects the QoS of the PCC rules for remote provisioning from the policies in the Onboarding Configuration Data", [["the SMF gave onboardInd with the value true"]]⟩,
  ⟨"installs the derived PCC rules in its answer", [["the SMF gave onboardInd with the value true"]]⟩]
/-- When the request has `onboardInd` with true, the PCF takes the session with its DNN and S-NSSAI as one for remote provisioning, and decides from the Onboarding Configuration Data that it has for them. It makes the service data flow templates of the provisioning servers from `pvsInfo`, or without it from this configuration, selects the QoS of the PCC rules from it, and installs the PCC rules in its answer. (`onboardingDuties`) -/
abbrev pcfDecidesForOnboarding : Rule (PolicyDeed "pcf decides for onboarding") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled onboardingDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the DNN and the S-NSSAI as those of a session for remote provisioning over the user plane", told := [("the SMF gave onboardInd with the value true", true)], done := true }
  broken := { nfType := "PCF", deed := "installs the derived PCC rules in its answer", told := [("the SMF gave onboardInd with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfDecidesForOnboarding.watch : Watch pcfDecidesForOnboarding where read := policyDeeds "pcf decides for onboarding"

/-- What the PCF does not do, and when. -/
def onboardingSkipsTheSubscriptionTable : List CommonDuty := [
  ⟨"checks the subscription data at the UDR", [["the SMF gave onboardInd with the value true"]]⟩]
/-- When the request has `onboardInd` with true, the PCF does not check the subscription data at the UDR. (`onboardingSkipsTheSubscriptionTable`) -/
abbrev onboardingSkipsTheSubscription : Rule (PolicyDeed "onboarding skips the subscription") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled onboardingSkipsTheSubscriptionTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "checks the subscription data at the UDR", told := [("the SMF gave onboardInd with the value true", true)], done := false }
  broken := { nfType := "PCF", deed := "checks the subscription data at the UDR", told := [("the SMF gave onboardInd with the value true", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingSkipsTheSubscription.watch : Watch onboardingSkipsTheSubscription where read := policyDeeds "onboarding skips the subscription"

/-- What the PCF may do, and when. -/
def onboardingMayBeRestrictedTable : List CommonDuty := [
  ⟨"restricts the use of the PDU session", [["the PDU session is for the DNN and the S-NSSAI of onboarding"]]⟩,
  ⟨"creates service data flow templates for the DNS servers of the Onboarding Configuration Data", [["the SMF gave onboardInd with the value true", "the Onboarding Configuration Data have addresses of DNS servers"]]⟩]
/-- The PCF may restrict what the session for the onboarding DNN and S-NSSAI is used for, such as to traffic with provisioning servers and DNS servers, and may make service data flow templates for the DNS servers of its Onboarding Configuration Data. (`onboardingMayBeRestrictedTable`) -/
abbrev onboardingMayBeRestricted : Rule (PolicyDeed "onboarding may be restricted") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled onboardingMayBeRestrictedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "restricts the use of the PDU session", told := [("the PDU session is for the DNN and the S-NSSAI of onboarding", true)], done := true }
  broken := { nfType := "PCF", deed := "creates service data flow templates for the DNS servers of the Onboarding Configuration Data", told := [("the SMF gave onboardInd with the value true", true), ("the Onboarding Configuration Data have addresses of DNS servers", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingMayBeRestricted.watch : Watch onboardingMayBeRestricted where read := policyDeeds "onboarding may be restricted"

/-- What the SMF does, and when. -/
def onboardingRulesComeFirstTable : List CommonDuty := [
  ⟨"applies the installed PCC rules before the locally stored ones", [["the PCF installed PCC rules for remote provisioning over the user plane"]]⟩]
/-- The PCC rules that the PCF installs for remote provisioning go before those stored at the SMF. (`onboardingRulesComeFirstTable`) -/
abbrev onboardingRulesComeFirst : Rule (PolicyDeed "onboarding rules come first") where
  sources := [⟨"29.512", "4.2.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled onboardingRulesComeFirstTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the installed PCC rules before the locally stored ones", told := [("the PCF installed PCC rules for remote provisioning over the user plane", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the installed PCC rules before the locally stored ones", told := [("the PCF installed PCC rules for remote provisioning over the user plane", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingRulesComeFirst.watch : Watch onboardingRulesComeFirst where read := policyDeeds "onboarding rules come first"

/-! ## Slices -/

/-- What the PCF may do, and when. -/
def sliceControlMayBeCheckedTable : List CommonDuty := [
  ⟨"checks whether the S-NSSAI is subject to data rate control of the slice", [["the PCF received the request to create a policy association"]]⟩,
  ⟨"checks whether the S-NSSAI is subject to usage control of the slice", [["the PCF received the request to create a policy association", (feature "NetSliceUsageCtrl")]]⟩]
/-- On a request to create a policy association, the PCF may check whether data rate control of the slice applies to the S-NSSAI and, with NetSliceUsageCtrl, whether usage control of the slice does. (`sliceControlMayBeCheckedTable`) -/
abbrev sliceControlMayBeChecked : Rule (PolicyDeed "slice control may be checked") where
  sources := [⟨"29.512", "4.2.2.22"⟩, ⟨"29.512", "4.2.2.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sliceControlMayBeCheckedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether the S-NSSAI is subject to data rate control of the slice", told := [("the PCF received the request to create a policy association", true)], done := true }
  broken := { nfType := "PCF", deed := "checks whether the S-NSSAI is subject to usage control of the slice", told := [("the PCF received the request to create a policy association", true), (feature "NetSliceUsageCtrl", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceControlMayBeChecked.watch : Watch sliceControlMayBeChecked where read := policyDeeds "slice control may be checked"

/-- What the PCF does, and when. -/
def sliceDataRateIsControlledTable : List CommonDuty := [
  ⟨"applies data rate control of the slice as 29.512 4.2.6.8 says", [["the S-NSSAI of the request is subject to data rate control of the slice"]]⟩]
/-- When the S-NSSAI of the request is subject to data rate control of the slice, the PCF applies it as 4.2.6.8 says. (`sliceDataRateIsControlledTable`) -/
abbrev sliceDataRateIsControlled : Rule (PolicyDeed "slice data rate is controlled") where
  sources := [⟨"29.512", "4.2.2.22"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sliceDataRateIsControlledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "applies data rate control of the slice as 29.512 4.2.6.8 says", told := [("the S-NSSAI of the request is subject to data rate control of the slice", true)], done := true }
  broken := { nfType := "PCF", deed := "applies data rate control of the slice as 29.512 4.2.6.8 says", told := [("the S-NSSAI of the request is subject to data rate control of the slice", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceDataRateIsControlled.watch : Watch sliceDataRateIsControlled where read := policyDeeds "slice data rate is controlled"

/-- What a value may have, and when. -/
def sliceUsageControlMayBeProvidedTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (feature "NetSliceUsageCtrl"), "the S-NSSAI of the request is subject to usage control of the slice"], [(["sliceUsgCtrlInfo"], "")]⟩]
example : contentsExist sliceUsageControlMayBeProvidedTable = true := by decide +kernel

/-- With NetSliceUsageCtrl, when the S-NSSAI of the request is subject to usage control of the slice, the answer of the PCF may have the information for it, such as the inactivity timer of the session, in `sliceUsgCtrlInfo`. (`sliceUsageControlMayBeProvidedTable`) -/
abbrev sliceUsageControlMayBeProvided : Rule (CommonValue "slice usage control may be provided") where
  sources := [⟨"29.512", "4.2.2.24"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn sliceUsageControlMayBeProvidedTable x).isEmpty
  demands x := hasContents sliceUsageControlMayBeProvidedTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"sliceUsgCtrlInfo\":{\"pduSessInactivTimer\":600}}", told := [(inCreationAnswer, true), (feature "NetSliceUsageCtrl", true), ("the S-NSSAI of the request is subject to usage control of the slice", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "NetSliceUsageCtrl", true), ("the S-NSSAI of the request is subject to usage control of the slice", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceUsageControlMayBeProvided.watch : Watch sliceUsageControlMayBeProvided where read := valuesInMessages policyBook "slice usage control may be provided"

/-- What is not in a value, and when. -/
def sliceUsageControlStaysInItsCaseTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo (feature "NetSliceUsageCtrl"))], [(["sliceUsgCtrlInfo"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the S-NSSAI of the request is subject to usage control of the slice")], [(["sliceUsgCtrlInfo"], "")]⟩]
example : contentsExist sliceUsageControlStaysInItsCaseTable = true := by decide +kernel

/-- The answer to the creation has no `sliceUsgCtrlInfo` without NetSliceUsageCtrl, nor for an S-NSSAI that is not subject to usage control of the slice. (`sliceUsageControlStaysInItsCaseTable`) -/
abbrev sliceUsageControlStaysInItsCase : Rule (CommonValue "slice usage control stays in its case") where
  sources := [⟨"29.512", "4.2.2.24"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn sliceUsageControlStaysInItsCaseTable x).isEmpty
  demands x := lacksContents sliceUsageControlStaysInItsCaseTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), (feature "NetSliceUsageCtrl", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sliceUsgCtrlInfo\":{\"pduSessInactivTimer\":600}}", told := [(inCreationAnswer, true), ("the S-NSSAI of the request is subject to usage control of the slice", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceUsageControlStaysInItsCase.watch : Watch sliceUsageControlStaysInItsCase where read := valuesInMessages policyBook "slice usage control stays in its case"

/-! ## Offloading and multiplexed media -/

/-- What the PCF may do, and when. -/
def offloadingPoliciesMayBeProvisionedTable : List CommonDuty := [
  ⟨"provisions the offloading policy for the VPLMN that serves the UE", [["the PDU session is in an HR-SBO scenario", (feature "HR-SBO"), "the SMF gave hrsboInd with the value true"]]⟩,
  ⟨"provisions the Local Offloading Management Policy", [["the PDU session is non-roaming", (feature "LocalOffloading"), "the SMF gave locOffloadInd with the value true"]]⟩]
/-- The PCF may give an offloading policy in its answer to the creation: for HR-SBO, with this feature and `hrsboInd` true, the H-PCF one for the VPLMN that now serves the UE; for a non-roaming session, with LocalOffloading and `locOffloadInd` true, a Local Offloading Management Policy. (`offloadingPoliciesMayBeProvisionedTable`) -/
abbrev offloadingPoliciesMayBeProvisioned : Rule (PolicyDeed "offloading policies may be provisioned") where
  sources := [⟨"29.512", "4.2.2.25"⟩, ⟨"29.512", "4.2.2.26"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled offloadingPoliciesMayBeProvisionedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the offloading policy for the VPLMN that serves the UE", told := [("the PDU session is in an HR-SBO scenario", true), (feature "HR-SBO", true), ("the SMF gave hrsboInd with the value true", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the Local Offloading Management Policy", told := [("the PDU session is non-roaming", true), (feature "LocalOffloading", true), ("the SMF gave locOffloadInd with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingPoliciesMayBeProvisioned.watch : Watch offloadingPoliciesMayBeProvisioned where read := policyDeeds "offloading policies may be provisioned"

/-- What a value has, and when. -/
def offloadingPolicyHasItsAttributesTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PDU session is in an HR-SBO scenario", (feature "HR-SBO"), "the SMF gave hrsboInd with the value true", "the PCF provisions an offloading policy for the VPLMN"], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PDU session is in an HR-SBO scenario", (feature "HR-SBO"), "the SMF gave hrsboInd with the value true", "the PCF provisions an offloading policy for the VPLMN"], [(["policyCtrlReqTriggers"], "PLMN_CH")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, "the PDU session is non-roaming", (feature "LocalOffloading"), "the SMF gave locOffloadInd with the value true", "the PCF provisions a local offloading policy"], [(["locOffloadInfos"], "")]⟩]
example : contentsExist offloadingPolicyHasItsAttributesTable = true := by decide +kernel

/-- How the answer to the creation gives an offloading policy: the one for a VPLMN in `vplmnOffloadInfos`, `vplmnDlAmbr` or both, with the trigger PLMN_CH; the local one in `locOffloadInfos`. (`offloadingPolicyHasItsAttributesTable`) -/
abbrev offloadingPolicyHasItsAttributes : Rule (CommonValue "offloading policy has its attributes") where
  sources := [⟨"29.512", "4.2.2.25"⟩, ⟨"29.512", "4.2.2.26"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn offloadingPolicyHasItsAttributesTable x).isEmpty
  demands x := hasContents offloadingPolicyHasItsAttributesTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"vplmnDlAmbr\":{\"vplmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"sessionDlAmbr\":\"1 Gbps\"},\"policyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [(inCreationAnswer, true), ("the PDU session is in an HR-SBO scenario", true), (feature "HR-SBO", true), ("the SMF gave hrsboInd with the value true", true), ("the PCF provisions an offloading policy for the VPLMN", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the PDU session is non-roaming", true), (feature "LocalOffloading", true), ("the SMF gave locOffloadInd with the value true", true), ("the PCF provisions a local offloading policy", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingPolicyHasItsAttributes.watch : Watch offloadingPolicyHasItsAttributes where read := valuesInMessages policyBook "offloading policy has its attributes"

/-- What is not in a value, and when. -/
def offloadingPolicyStaysInItsCaseTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the PDU session is in an HR-SBO scenario")], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo (feature "HR-SBO"))], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the SMF gave hrsboInd with the value true")], [(["vplmnOffloadInfos"], ""), (["vplmnDlAmbr"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the PDU session is non-roaming")], [(["locOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo (feature "LocalOffloading"))], [(["locOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", [inCreationAnswer, (notSo "the SMF gave locOffloadInd with the value true")], [(["locOffloadInfos"], "")]⟩]
example : contentsExist offloadingPolicyStaysInItsCaseTable = true := by decide +kernel

/-- The answer to the creation has no offloading policy for a VPLMN outside HR-SBO, without the feature HR-SBO or when `hrsboInd` was not true, and no local one for a roaming session, without LocalOffloading or when `locOffloadInd` was not true. (`offloadingPolicyStaysInItsCaseTable`) -/
abbrev offloadingPolicyStaysInItsCase : Rule (CommonValue "offloading policy stays in its case") where
  sources := [⟨"29.512", "4.2.2.25"⟩, ⟨"29.512", "4.2.2.26"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn offloadingPolicyStaysInItsCaseTable x).isEmpty
  demands x := lacksContents offloadingPolicyStaysInItsCaseTable x
  respected := { type := "SmPolicyDecision", value := readJson "{}", told := [(inCreationAnswer, true), ("the PDU session is in an HR-SBO scenario", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"locOffloadInfos\":[{\"offloadIdentifier\":\"o1\"}]}", told := [(inCreationAnswer, true), ("the SMF gave locOffloadInd with the value true", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadingPolicyStaysInItsCase.watch : Watch offloadingPolicyStaysInItsCase where read := valuesInMessages policyBook "offloading policy stays in its case"

/-- The value has `offloadIdentifier` and nothing else. -/
def onlyNamesTheOffloading (j : Json) : Bool := j.has "offloadIdentifier" && match j with | .object l => l.all (·.1 == "offloadIdentifier") | _ => false

/-- When the PCF knows from its configuration that the I-SMF already has a Local Offloading Management Policy, the entry for it in `locOffloadInfos` of the answer to the creation has only `offloadIdentifier`. Known: the identifiers of the policies that the I-SMF has. -/
abbrev knownOffloadingPolicyIsOnlyNamed : Rule (CommonValue "known offloading policy is only named") where
  sources := [⟨"29.512", "4.2.2.26"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.holds [inCreationAnswer] && (valuesThrough ["locOffloadInfos"] x.value).any fun j => (x.knows "a local offloading policy that the I-SMF has").contains (textIn j "offloadIdentifier")
  demands x := (valuesThrough ["locOffloadInfos"] x.value).all fun j => !(x.knows "a local offloading policy that the I-SMF has").contains (textIn j "offloadIdentifier") || onlyNamesTheOffloading j
  respected := { type := "SmPolicyDecision", value := readJson "{\"locOffloadInfos\":[{\"offloadIdentifier\":\"o1\"}]}", told := [(inCreationAnswer, true)], known := [("a local offloading policy that the I-SMF has", "o1")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"locOffloadInfos\":[{\"offloadIdentifier\":\"o1\",\"allowedTraffic\":true}]}", told := [(inCreationAnswer, true)], known := [("a local offloading policy that the I-SMF has", "o1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownOffloadingPolicyIsOnlyNamed.watch : Watch knownOffloadingPolicyIsOnlyNamed where read := valuesInMessages policyBook "known offloading policy is only named"

/-- What the PCF does, and when. -/
def multiplexedMediaAreControlledTable : List CommonDuty := [
  ⟨"applies the control of multiplexed media information as 29.512 4.2.6.10.5 says", [[(feature "MpxMedia"), "the SMF gave mpxMediaInd with the value true"]]⟩]
/-- With MpxMedia, when the request that creates the association has `mpxMediaInd` with true, the PCF applies the control of multiplexed media as 4.2.6.10.5 says. (`multiplexedMediaAreControlledTable`) -/
abbrev multiplexedMediaAreControlled : Rule (PolicyDeed "multiplexed media are controlled") where
  sources := [⟨"29.512", "4.2.2.27"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multiplexedMediaAreControlledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "applies the control of multiplexed media information as 29.512 4.2.6.10.5 says", told := [(feature "MpxMedia", true), ("the SMF gave mpxMediaInd with the value true", true)], done := true }
  broken := { nfType := "PCF", deed := "applies the control of multiplexed media information as 29.512 4.2.6.10.5 says", told := [(feature "MpxMedia", true), ("the SMF gave mpxMediaInd with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexedMediaAreControlled.watch : Watch multiplexedMediaAreControlled where read := policyDeeds "multiplexed media are controlled"

end FiveG.SmPolicy
