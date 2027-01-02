import FiveG.SmPolicy.EnforcementWords

/-! How the PCF has the traffic of a multi-access PDU session steered, switched and split between its two accesses, and what the SMF, the UPF and the UE do with it (29.512 4.2.6.2.17). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## What the PCF provides -/

/-- What the PCF may do, and when. -/
def accessesMayBeControlledTable : List CommonDuty := [
  ⟨"puts control information for the two accesses in a PCC rule", [[(feature "ATSSS")]]⟩,
  ⟨"takes the operating systems of the UE from the UDR for the application descriptor", [[(feature "ATSSS")]]⟩,
  ⟨"takes the operating system of the UE from the PEI for the application descriptor", [[(feature "ATSSS"), (notSo "the UDR has an operating system identity of the UE")]]⟩,
  ⟨"gives the PCC rule a reference to other traffic control data for a new steering", [[(feature "ATSSS")]]⟩,
  ⟨"updates the steering in the traffic control data of the PCC rule", [[(feature "ATSSS")]]⟩]

/-- When the SMF and the PCF both have the feature ATSSS, the PCF may control the steering, switching and splitting of a service data flow in its PCC rule. For the operating systems of the UE it may ask the UDR, in the UEPolicySet, and may use the PEI when the UDR has none. It may later change the steering, by a new reference to traffic control data or by an update of the data. (`accessesMayBeControlledTable`) -/
abbrev accessesMayBeControlled : Rule (PolicyDeed "accesses may be controlled") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled accessesMayBeControlledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "puts control information for the two accesses in a PCC rule", told := [(feature "ATSSS", true)], done := true }
  broken := { nfType := "PCF", deed := "updates the steering in the traffic control data of the PCC rule", told := [(feature "ATSSS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessesMayBeControlled.watch : Watch accessesMayBeControlled where read := policyDeeds "accesses may be controlled"

/-- What the PCF does not do, and when. -/
def controlOfAccessesNeedsItsFeatureTable : List CommonDuty := [
  ⟨"puts control information for the two accesses in a PCC rule", [[(notSo (feature "ATSSS"))]]⟩]

/-- The PCF puts control information for the two accesses in a PCC rule only when both sides have the feature ATSSS. (`controlOfAccessesNeedsItsFeatureTable`) -/
abbrev controlOfAccessesNeedsItsFeature : Rule (PolicyDeed "control of accesses needs its feature") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled controlOfAccessesNeedsItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "puts control information for the two accesses in a PCC rule", told := [(feature "ATSSS", false)], done := false }
  broken := { nfType := "PCF", deed := "puts control information for the two accesses in a PCC rule", told := [(feature "ATSSS", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlOfAccessesNeedsItsFeature.watch : Watch controlOfAccessesNeedsItsFeature where read := policyDeeds "control of accesses needs its feature"

/-- What a value may have, and when. -/
def nonThreeGppTrafficMayBeApartTable : List PolicyContent := [
  ⟨"PccRule", [(feature "ATSSS"), "packets over non-3GPP access have charging parameters of their own"], [(["refChgN3gData"], "")]⟩,
  ⟨"PccRule", [(feature "ATSSS"), "packets over non-3GPP access have usage monitoring parameters of their own"], [(["refUmN3gData"], "")]⟩,
  ⟨"PccRule", [(feature "ATSSS"), (has "appId"), "the PCF provides the descriptor of the application"], [(["appDescriptor"], "")]⟩]
example : contentsExist nonThreeGppTrafficMayBeApartTable = true := by decide +kernel

/-- A PCC rule may refer in `refChgN3gData` to charging data and in `refUmN3gData` to usage monitoring data that are for the packets over non-3GPP access, if the PCF determines that they differ there. With an application identity in `appId`, it may have the descriptor of the application in `appDescriptor`. (`nonThreeGppTrafficMayBeApartTable`) -/
abbrev nonThreeGppTrafficMayBeApart : Rule (CommonValue "non three gpp traffic may be apart") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn nonThreeGppTrafficMayBeApartTable x).isEmpty
  demands x := hasContents nonThreeGppTrafficMayBeApartTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refChgN3gData\":[\"c2\"]}", told := [(feature "ATSSS", true), ("packets over non-3GPP access have charging parameters of their own", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"x\"}", told := [(feature "ATSSS", true), ("the PCF provides the descriptor of the application", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonThreeGppTrafficMayBeApart.watch : Watch nonThreeGppTrafficMayBeApart where read := valuesInMessages policyBook "non three gpp traffic may be apart"

/-- `refChgN3gData` and `refUmN3gData` have one reference each. -/
abbrev nonThreeGppReferencesAreSingle : Rule (CommonValue "non three gpp references are single") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && (x.value.has "refChgN3gData" || x.value.has "refUmN3gData")
  demands x := countIn x.value "refChgN3gData" ≤ 1 && countIn x.value "refUmN3gData" ≤ 1
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refChgN3gData\":[\"c2\"]}", told := [] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refUmN3gData\":[\"u2\",\"u3\"]}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonThreeGppReferencesAreSingle.watch : Watch nonThreeGppReferencesAreSingle where read := valuesInMessages policyBook "non three gpp references are single"

/-- What a value has, and when. -/
def steeringHasItsPartsTable : List PolicyContent := [
  ⟨"TrafficControlData", [(feature "ATSSS"), "the PCF controls the accesses of the service data flow", (notSo "the attributes were supplied before")], [(["steerFun"], "")]⟩,
  ⟨"TrafficControlData", [(feature "ATSSS"), "the PCF controls the accesses of the service data flow", (notSo "the attributes were supplied before")], [(["steerModeDl", "steerModeValue"], "")]⟩,
  ⟨"TrafficControlData", [(feature "ATSSS"), "the PCF controls the accesses of the service data flow", (notSo "the attributes were supplied before")], [(["steerModeUl", "steerModeValue"], "")]⟩,
  ⟨"TrafficControlData", [(feature "ATSSS"), "the PCF controls the accesses of the service data flow", (feature "EnATSSS_v2"), (gives "MPQUIC" "steerFun"), (notSo "the attributes were supplied before")], [(["transMode"], "")]⟩]
example : contentsExist steeringHasItsPartsTable = true := by decide +kernel

/-- When the PCF gives the steering of a flow in the traffic control data of the PCC rule, this data has the steering functionality in `steerFun` and the steering mode of each direction in `steerModeDl` and `steerModeUl`; with the feature EnATSSS_v2 and the functionality MPQUIC it has the transport mode in `transMode`. (`steeringHasItsPartsTable`) -/
abbrev steeringHasItsParts : Rule (CommonValue "steering has its parts") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn steeringHasItsPartsTable x).isEmpty
  demands x := hasContents steeringHasItsPartsTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"x\",\"steerModeDl\":{\"steerModeValue\":\"x\"},\"steerModeUl\":{\"steerModeValue\":\"x\"}}", told := [(feature "ATSSS", true), ("the PCF controls the accesses of the service data flow", true), ("the attributes were supplied before", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPQUIC\"}", told := [(feature "ATSSS", true), ("the PCF controls the accesses of the service data flow", true), (feature "EnATSSS_v2", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringHasItsParts.watch : Watch steeringHasItsParts where read := valuesInMessages policyBook "steering has its parts"

/-- What is not in a value, and when. -/
def transportModeStaysWithMpquicTable : List PolicyContent := [
  ⟨"TrafficControlData", [(gives "ATSSS_LL" "steerFun")], [(["transMode"], "")]⟩,
  ⟨"TrafficControlData", [(gives "MPTCP" "steerFun")], [(["transMode"], "")]⟩]
example : contentsExist transportModeStaysWithMpquicTable = true := by decide +kernel

/-- `transMode` is not there when the steering functionality is neither MPQUIC nor, with the feature EnATSSS_v3, MPQUIC_IP or MPQUIC_E. (`transportModeStaysWithMpquicTable`) -/
abbrev transportModeStaysWithMpquic : Rule (CommonValue "transport mode stays with mpquic") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn transportModeStaysWithMpquicTable x).isEmpty
  demands x := lacksContents transportModeStaysWithMpquicTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"ATSSS_LL\"}", told := [] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPTCP\",\"transMode\":\"x\"}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportModeStaysWithMpquic.watch : Watch transportModeStaysWithMpquic where read := valuesInMessages policyBook "transport mode stays with mpquic"

/-- The steering functionalities that each ATSSS capability of a session allows, by the beginning of its value. Those of EnATSSS_v3 are told apart. -/
def functionsOf (capability : String) : List String :=
  if (after "MPTCP_MPQUIC_" capability).isSome then ["MPTCP", "MPQUIC", "ATSSS_LL"] else if (after "MPTCP_" capability).isSome then ["MPTCP", "ATSSS_LL"] else if (after "MPQUIC_" capability).isSome then ["MPQUIC", "ATSSS_LL"] else ["ATSSS_LL"]
example : ["ATSSS_LL", "MPTCP_ATSSS_LL", "MPQUIC_ATSSS_LL_WITH_ASMODE_UL", "MPTCP_MPQUIC_ATSSS_LL"].map functionsOf = [["ATSSS_LL"], ["MPTCP", "ATSSS_LL"], ["MPQUIC", "ATSSS_LL"], ["MPTCP", "MPQUIC", "ATSSS_LL"]] := by decide +kernel

/-- The steering functionality is one that the ATSSS capability of the multi-access session has: ATSSS_LL, MPTCP, and MPQUIC only with the feature EnATSSS_v2. MPQUIC_IP and MPQUIC_E need the feature EnATSSS_v3, and are not judged by `atsssCapab`. `atsssCapab`: what the SMF gave. -/
abbrev steeringFitsTheCapability : Rule (CommonValue "steering fits the capability") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && ["ATSSS_LL", "MPTCP", "MPQUIC"].contains (x.text "steerFun") && !(x.knows "atsssCapab").isEmpty
  demands x := (x.knows "atsssCapab").all (fun c => (functionsOf (plainText (readJson c))).contains (x.text "steerFun")) && (x.text "steerFun" != "MPQUIC" || !x.told.contains (feature "EnATSSS_v2", false))
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPTCP\"}", told := [], known := [("atsssCapab", "\"MPTCP_ATSSS_LL\"")] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPTCP\"}", told := [], known := [("atsssCapab", "\"MPQUIC_ATSSS_LL\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringFitsTheCapability.watch : Watch steeringFitsTheCapability where read := valuesInMessages policyBook "steering fits the capability"

/-- What is not in a value, and when. -/
def newerFunctionsNeedTheirFeatureTable : List PolicyContent := [
  ⟨"TrafficControlData", [(notSo (feature "EnATSSS_v2"))], [(["steerFun"], "MPQUIC")]⟩,
  ⟨"TrafficControlData", [(notSo (feature "EnATSSS_v3"))], [(["steerFun"], "MPQUIC_IP"), (["steerFun"], "MPQUIC_E")]⟩]
example : contentsExist newerFunctionsNeedTheirFeatureTable = true := by decide +kernel

/-- `steerFun` is MPQUIC only with the feature EnATSSS_v2, and MPQUIC_IP or MPQUIC_E only with EnATSSS_v3. (`newerFunctionsNeedTheirFeatureTable`) -/
abbrev newerFunctionsNeedTheirFeature : Rule (CommonValue "newer functions need their feature") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn newerFunctionsNeedTheirFeatureTable x).isEmpty
  demands x := lacksContents newerFunctionsNeedTheirFeatureTable x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", told := [(feature "EnATSSS_v2", false)] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPQUIC_IP\"}", told := [(feature "EnATSSS_v3", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newerFunctionsNeedTheirFeature.watch : Watch newerFunctionsNeedTheirFeature where read := valuesInMessages policyBook "newer functions need their feature"

/-! ## Steering modes -/

/-- What a value has, and when. -/
def modesHaveTheirAttributesTable : List PolicyContent := [
  ⟨"SteeringMode", [], [(["steerModeValue"], "")]⟩,
  ⟨"SteeringMode", [(gives "ACTIVE_STANDBY" "steerModeValue")], [(["active"], "")]⟩,
  ⟨"SteeringMode", [(gives "ACTIVE_STANDBY" "steerModeValue"), "a standby access is defined"], [(["standby"], "")]⟩,
  ⟨"SteeringMode", [(gives "LOAD_BALANCING" "steerModeValue")], [(["3gLoad"], "")]⟩,
  ⟨"SteeringMode", [(gives "PRIORITY_BASED" "steerModeValue")], [(["prioAcc"], "")]⟩]
example : contentsExist modesHaveTheirAttributesTable = true := by decide +kernel

/-- A SteeringMode has its mode in `steerModeValue`, and with it: for ACTIVE_STANDBY the active access, and the standby access if one is defined; for LOAD_BALANCING the percentage of the 3GPP access in `3gLoad`, the non-3GPP access having the rest to 100; for PRIORITY_BASED the access of high priority in `prioAcc`. (`modesHaveTheirAttributesTable`) -/
abbrev modesHaveTheirAttributes : Rule (CommonValue "modes have their attributes") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn modesHaveTheirAttributesTable x).isEmpty
  demands x := hasContents modesHaveTheirAttributesTable x
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":50}", told := [] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"PRIORITY_BASED\"}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesHaveTheirAttributes.watch : Watch modesHaveTheirAttributes where read := valuesInMessages policyBook "modes have their attributes"

/-- `3gLoad` is a percentage, so that it makes 100 together with the share of the non-3GPP access. -/
abbrev loadIsAPercentage : Rule (CommonValue "load is apercentage") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SteeringMode" && x.value.has "3gLoad"
  demands x := (numberOf (x.text "3gLoad")).any (· ≤ 100)
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":70}", told := [] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":110}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadIsAPercentage.watch : Watch loadIsAPercentage where read := valuesInMessages policyBook "load is apercentage"

/-- What a value may have, and when. -/
def redundancyMayNameItsPrimaryTable : List PolicyContent := [
  ⟨"SteeringMode", [(feature "EnATSSS_v2"), (gives "REDUNDANT" "steerModeValue"), "the PCF chooses a primary access"], [(["primary"], "")]⟩]
example : contentsExist redundancyMayNameItsPrimaryTable = true := by decide +kernel

/-- With the feature EnATSSS_v2, a SteeringMode with the mode REDUNDANT may have the primary access. (`redundancyMayNameItsPrimaryTable`) -/
abbrev redundancyMayNameItsPrimary : Rule (CommonValue "redundancy may name its primary") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn redundancyMayNameItsPrimaryTable x).isEmpty
  demands x := hasContents redundancyMayNameItsPrimaryTable x
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\",\"primary\":\"3GPP_ACCESS\"}", told := [(feature "EnATSSS_v2", true), ("the PCF chooses a primary access", true)] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\"}", told := [(feature "EnATSSS_v2", true), ("the PCF chooses a primary access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundancyMayNameItsPrimary.watch : Watch redundancyMayNameItsPrimary where read := valuesInMessages policyBook "redundancy may name its primary"

/-- What a value may have, and when. -/
def modesMayHaveMoreTable : List PolicyContent := [
  ⟨"SteeringMode", [(feature "EnATSSS"), (gives "LOAD_BALANCING" "steerModeValue"), "the PCF provides thresholds", (notSo (has "steerModeInd"))], [(["thresValue", "rttThres"], ""), (["thresValue", "plrThres"], "")]⟩,
  ⟨"SteeringMode", [(feature "EnATSSS"), (gives "PRIORITY_BASED" "steerModeValue"), "the PCF provides thresholds"], [(["thresValue", "rttThres"], ""), (["thresValue", "plrThres"], "")]⟩,
  ⟨"SteeringMode", [(feature "EnATSSS"), (gives "REDUNDANT" "steerModeValue"), "the PCF provides thresholds", (feature "EnATSSS_v2")], [(["thresValue", "rttThres"], ""), (["thresValue", "plrThres"], "")]⟩,
  ⟨"SteeringMode", [(feature "EnATSSS"), (gives "LOAD_BALANCING" "steerModeValue"), "the UE and the UPF may determine the split on their own"], [(["steerModeInd"], "AUTO_LOAD_BALANCE")]⟩,
  ⟨"SteeringMode", [(feature "EnATSSS"), (gives "LOAD_BALANCING" "steerModeValue"), "the UE may decide the split of the uplink traffic"], [(["steerModeInd"], "UE_ASSISTANCE")]⟩]
example : contentsExist modesMayHaveMoreTable = true := by decide +kernel

/-- With the feature EnATSSS, a SteeringMode may have thresholds of round trip time or packet loss rate in `thresValue`: for LOAD_BALANCING with a fixed split, for PRIORITY_BASED and, with EnATSSS_v2, for REDUNDANT. For LOAD_BALANCING it may instead have `steerModeInd`: AUTO_LOAD_BALANCE, when the UE and the UPF may find the split on their own, or UE_ASSISTANCE, when the UE may decide how to split the uplink. (`modesMayHaveMoreTable`) -/
abbrev modesMayHaveMore : Rule (CommonValue "modes may have more") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn modesMayHaveMoreTable x).isEmpty
  demands x := hasContents modesMayHaveMoreTable x
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":50,\"thresValue\":{\"rttThres\":50}}", told := [(feature "EnATSSS", true), ("the PCF provides thresholds", true)] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\"}", told := [(feature "EnATSSS", true), ("the UE may decide the split of the uplink traffic", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesMayHaveMore.watch : Watch modesMayHaveMore where read := valuesInMessages policyBook "modes may have more"

/-- What is not in a value, and when. -/
def modesHaveNoMoreThanTheyMayTable : List PolicyContent := [
  ⟨"SteeringMode", [(has "steerModeInd")], [(["thresValue"], "")]⟩,
  ⟨"SteeringMode", [(notSo (feature "EnATSSS"))], [(["thresValue"], ""), (["steerModeInd"], "")]⟩,
  ⟨"SteeringMode", [(gives "ACTIVE_STANDBY" "steerModeValue")], [(["thresValue"], "")]⟩,
  ⟨"SteeringMode", [(gives "SMALLEST_DELAY" "steerModeValue")], [(["thresValue"], "")]⟩,
  ⟨"SteeringMode", [(gives "ACTIVE_STANDBY" "steerModeValue")], [(["steerModeInd"], "")]⟩,
  ⟨"SteeringMode", [(gives "SMALLEST_DELAY" "steerModeValue")], [(["steerModeInd"], "")]⟩,
  ⟨"SteeringMode", [(gives "PRIORITY_BASED" "steerModeValue")], [(["steerModeInd"], "")]⟩,
  ⟨"SteeringMode", [(gives "REDUNDANT" "steerModeValue")], [(["steerModeInd"], "")]⟩,
  ⟨"SteeringMode", [(notSo (feature "EnATSSS_v2"))], [(["steerModeValue"], "REDUNDANT")]⟩]
example : contentsExist modesHaveNoMoreThanTheyMayTable = true := by decide +kernel

/-- A SteeringMode has either the indicator or thresholds, not both. Neither comes without the feature EnATSSS. Thresholds do not come with ACTIVE_STANDBY or SMALLEST_DELAY, and the indicator comes only with LOAD_BALANCING. The mode REDUNDANT needs the feature EnATSSS_v2. (`modesHaveNoMoreThanTheyMayTable`) -/
abbrev modesHaveNoMoreThanTheyMay : Rule (CommonValue "modes have no more than they may") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn modesHaveNoMoreThanTheyMayTable x).isEmpty
  demands x := lacksContents modesHaveNoMoreThanTheyMayTable x
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":50,\"steerModeInd\":\"UE_ASSISTANCE\"}", told := [] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\"}", told := [(feature "EnATSSS_v2", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesHaveNoMoreThanTheyMay.watch : Watch modesHaveNoMoreThanTheyMay where read := valuesInMessages policyBook "modes have no more than they may"

/-- What is not in a value, and when. -/
def guaranteedFlowsHaveNoThresholdRedundancyTable : List PolicyContent := [
  ⟨"SteeringMode", [(gives "REDUNDANT" "steerModeValue"), "the service data flow has a guaranteed bit rate"], [(["thresValue"], "")]⟩]
example : contentsExist guaranteedFlowsHaveNoThresholdRedundancyTable = true := by decide +kernel

/-- With thresholds, the steering mode REDUNDANT is only used for flows without a guaranteed bit rate. (`guaranteedFlowsHaveNoThresholdRedundancyTable`) -/
abbrev guaranteedFlowsHaveNoThresholdRedundancy : Rule (CommonValue "guaranteed flows have no threshold redundancy") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn guaranteedFlowsHaveNoThresholdRedundancyTable x).isEmpty
  demands x := lacksContents guaranteedFlowsHaveNoThresholdRedundancyTable x
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\"}", told := [("the service data flow has a guaranteed bit rate", true)] }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"REDUNDANT\",\"thresValue\":{\"rttThres\":50}}", told := [("the service data flow has a guaranteed bit rate", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedFlowsHaveNoThresholdRedundancy.watch : Watch guaranteedFlowsHaveNoThresholdRedundancy where read := valuesInMessages policyBook "guaranteed flows have no threshold redundancy"

/-! ## Traffic without MPTCP and MPQUIC -/

/-- The ATSSS capabilities for which a PCC rule for the traffic without MPTCP and MPQUIC is needed, and what ATSSS-LL can do there: the end of the value, whether the uplink has to be active-standby, whether the downlink has to be, whether the downlink cannot have the smallest delay, and whether the text asks for the content of the rule or only allows it. -/
def lowLayerLimits : List (String × Bool × Bool × Bool × Bool) := [("_WITH_EXSDMODE_DL_ASMODE_UL", true, false, true, true), ("_WITH_ASMODE_UL", true, false, false, true), ("_WITH_ASMODE_DLUL", true, true, false, true), ("", false, false, false, false)]
def multipathKinds : List String := ["MPTCP_ATSSS_LL", "MPQUIC_ATSSS_LL", "MPTCP_MPQUIC_ATSSS_LL"]
/-- The limits for this capability. -/
def limitsOf (capability : String) : Option (Bool × Bool × Bool × Bool) := (lowLayerLimits.find? fun l => multipathKinds.any fun k => k ++ l.1 == capability).map (·.2)
example : ["MPTCP_ATSSS_LL_WITH_ASMODE_UL", "MPQUIC_ATSSS_LL", "ATSSS_LL"].map limitsOf = [some (true, false, false, true), some (false, false, false, false), none] := by decide +kernel
/-- The PCC rule of the decision under this key is for the traffic without MPTCP and MPQUIC: it has the packet filter that matches everything, no other rule of the decision has a greater precedence value or the same, and its traffic control data has ATSSS_LL with modes that the limits allow. REDUNDANT is not one of them. -/
def catchesTheRest (j : Json) (key filter : String) (limits : Bool × Bool × Bool × Bool) : Bool := (entryOf j "pccRules" key).any fun r =>
  let (upStandby, downStandby, noSmallest, _) := limits
  (valuesThrough ["flowInfos", "flowDescription"] r).any (plainText · == filter) &&
  (numberOf (textIn r "precedence")).any (fun p => ((j.values "pccRules").flatMap entriesOf).all fun (k, o) => k == key || (numberOf (textIn o "precedence")).all (· < p)) &&
  (valuesThrough ["refTcData"] r).any fun t => (entryOf j "traffContDecs" (plainText t)).any fun c =>
    let mode (n : String) : String := ((valuesThrough [n, "steerModeValue"] c).head?.map plainText).getD ""
    textIn c "steerFun" == "ATSSS_LL" && (if upStandby then mode "steerModeUl" == "ACTIVE_STANDBY" else !["", "REDUNDANT"].contains (mode "steerModeUl")) &&
      (if downStandby then mode "steerModeDl" == "ACTIVE_STANDBY" else !(["", "REDUNDANT"] ++ if noSmallest then ["SMALLEST_DELAY"] else []).contains (mode "steerModeDl"))

/-- For a multi-access session with MPTCP or MPQUIC beside ATSSS-LL in its capability, whatever modes ATSSS-LL allows, the PCF provides a PCC rule for the traffic without MPTCP and MPQUIC. `atsssCapab`: what the SMF gave. -/
abbrev otherTrafficHasARule : Rule (PolicyDeed "other traffic has arule") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "provides a PCC rule for the traffic without MPTCP and MPQUIC" && (x.knows "atsssCapab").any fun c => (limitsOf c).isSome
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides a PCC rule for the traffic without MPTCP and MPQUIC", told := [], known := [("atsssCapab", "MPTCP_ATSSS_LL")], done := true }
  broken := { nfType := "PCF", deed := "provides a PCC rule for the traffic without MPTCP and MPQUIC", told := [], known := [("atsssCapab", "MPQUIC_ATSSS_LL_WITH_ASMODE_DLUL")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTrafficHasARule.watch : Watch otherTrafficHasARule where read := policyDeeds "other traffic has arule"

/-- The PCC rule for the traffic without MPTCP and MPQUIC has a packet filter that matches everything, the highest value of precedence, and traffic control data with ATSSS_LL (`lowLayerLimits`). When the capability ends with EXSDMODE_DL_ASMODE_UL, the uplink is ACTIVE_STANDBY and the downlink any supported mode but SMALLEST_DELAY; with ASMODE_UL, the uplink is ACTIVE_STANDBY and the downlink any supported mode; with ASMODE_DLUL, both are ACTIVE_STANDBY. REDUNDANT is never among these modes. `known`: the key of the rule, the packet filter that matches everything and what the SMF gave in `atsssCapab`. -/
abbrev otherTrafficUsesLowLayer : Rule (CommonValue "other traffic uses low layer") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "PCC rule for the traffic without MPTCP and MPQUIC").isEmpty && (x.knows "atsssCapab").any fun c => (limitsOf (plainText (readJson c))).any (·.2.2.2 == true)
  demands x := (x.knows "atsssCapab").all fun c => (limitsOf (plainText (readJson c))).all fun l => (x.knows "PCC rule for the traffic without MPTCP and MPQUIC").all fun r => (x.knows "packet filter that matches everything").any fun f => catchesTheRest x.value (plainText (readJson r)) (plainText (readJson f)) l
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"appId\":\"video\"},\"r9\":{\"pccRuleId\":\"r9\",\"precedence\":200,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to any\"}],\"refTcData\":[\"t9\"]}},\"traffContDecs\":{\"t9\":{\"tcId\":\"t9\",\"steerFun\":\"ATSSS_LL\",\"steerModeUl\":{\"steerModeValue\":\"ACTIVE_STANDBY\",\"active\":\"3GPP_ACCESS\"},\"steerModeDl\":{\"steerModeValue\":\"LOAD_BALANCING\"}}}}", told := [(inNotice, true)], known := [("PCC rule for the traffic without MPTCP and MPQUIC", "\"r9\""), ("packet filter that matches everything", "\"permit out ip from any to any\""), ("atsssCapab", "\"MPTCP_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"appId\":\"video\"},\"r9\":{\"pccRuleId\":\"r9\",\"precedence\":200,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to any\"}],\"refTcData\":[\"t9\"]}},\"traffContDecs\":{\"t9\":{\"tcId\":\"t9\",\"steerFun\":\"ATSSS_LL\",\"steerModeUl\":{\"steerModeValue\":\"ACTIVE_STANDBY\",\"active\":\"3GPP_ACCESS\"},\"steerModeDl\":{\"steerModeValue\":\"SMALLEST_DELAY\"}}}}", told := [(inNotice, true)], known := [("PCC rule for the traffic without MPTCP and MPQUIC", "\"r9\""), ("packet filter that matches everything", "\"permit out ip from any to any\""), ("atsssCapab", "\"MPTCP_ATSSS_LL_WITH_EXSDMODE_DL_ASMODE_UL\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTrafficUsesLowLayer.watch : Watch otherTrafficUsesLowLayer where read := valuesInMessages policyBook "other traffic uses low layer"

/-- When the capability has ATSSS-LL with any mode, the PCC rule for the traffic without MPTCP and MPQUIC may have a packet filter that matches everything, the highest value of precedence, and traffic control data with ATSSS_LL and any supported mode but REDUNDANT for each direction. `known`: the key of the rule, the packet filter that matches everything and what the SMF gave in `atsssCapab`. -/
abbrev otherTrafficMayUseLowLayer : Rule (CommonValue "other traffic may use low layer") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "PCC rule for the traffic without MPTCP and MPQUIC").isEmpty && (x.knows "atsssCapab").any fun c => (limitsOf (plainText (readJson c))).any (·.2.2.2 == false)
  demands x := (x.knows "atsssCapab").all fun c => (limitsOf (plainText (readJson c))).all fun l => (x.knows "PCC rule for the traffic without MPTCP and MPQUIC").all fun r => (x.knows "packet filter that matches everything").any fun f => catchesTheRest x.value (plainText (readJson r)) (plainText (readJson f)) l
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"appId\":\"video\"},\"r9\":{\"pccRuleId\":\"r9\",\"precedence\":200,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to any\"}],\"refTcData\":[\"t9\"]}},\"traffContDecs\":{\"t9\":{\"tcId\":\"t9\",\"steerFun\":\"ATSSS_LL\",\"steerModeUl\":{\"steerModeValue\":\"SMALLEST_DELAY\"},\"steerModeDl\":{\"steerModeValue\":\"SMALLEST_DELAY\"}}}}", told := [(inNotice, true)], known := [("PCC rule for the traffic without MPTCP and MPQUIC", "\"r9\""), ("packet filter that matches everything", "\"permit out ip from any to any\""), ("atsssCapab", "\"MPTCP_ATSSS_LL\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"appId\":\"video\"},\"r9\":{\"pccRuleId\":\"r9\",\"precedence\":5,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to any\"}],\"refTcData\":[\"t9\"]}},\"traffContDecs\":{\"t9\":{\"tcId\":\"t9\",\"steerFun\":\"ATSSS_LL\",\"steerModeUl\":{\"steerModeValue\":\"SMALLEST_DELAY\"},\"steerModeDl\":{\"steerModeValue\":\"SMALLEST_DELAY\"}}}}", told := [(inNotice, true)], known := [("PCC rule for the traffic without MPTCP and MPQUIC", "\"r9\""), ("packet filter that matches everything", "\"permit out ip from any to any\""), ("atsssCapab", "\"MPTCP_ATSSS_LL\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherTrafficMayUseLowLayer.watch : Watch otherTrafficMayUseLowLayer where read := valuesInMessages policyBook "other traffic may use low layer"

/-! ## What the SMF does -/

/-- What the SMF does, and when. -/
def controlOfAccessesIsEnforcedTable : List CommonDuty := [
  ⟨"derives the ATSSS rules for the UE for the uplink as 29.502 says", [["the PCC rule has control information for the two accesses"]]⟩,
  ⟨"orders the UPF to steer the downlink between the accesses as 29.244 says", [["the PCC rule has control information for the two accesses"]]⟩,
  ⟨"includes the steering mode indicator or the thresholds in the ATSSS rule for the UE", [["the PCC rule has control information for the two accesses", (feature "EnATSSS"), "the uplink steering mode has steerModeInd or thresValue"]]⟩,
  ⟨"includes the primary access or the transport mode in the ATSSS rule for the UE", [["the PCC rule has control information for the two accesses", (feature "EnATSSS_v2"), "the PCF gave the primary access or the transport mode for the uplink"]]⟩,
  ⟨"includes the steering mode indicator or the thresholds in the multi-access rule for the UPF", [["the PCC rule has control information for the two accesses", (feature "EnATSSS"), "the downlink steering mode has steerModeInd or thresValue"]]⟩,
  ⟨"includes the primary access or the transport mode in the multi-access rule for the UPF", [["the PCC rule has control information for the two accesses", (feature "EnATSSS_v2"), "the PCF gave the primary access or the transport mode for the downlink"]]⟩,
  ⟨"derives the QoS profile for the access networks", [["the PCC rule has control information for the two accesses"]]⟩,
  ⟨"applies the charging information of the access in use", [["the PCC rule has control information for the two accesses", "the PCC rule has charging information for the access type"]]⟩,
  ⟨"applies the usage monitoring of the access in use", [["the PCC rule has control information for the two accesses", "the PCC rule has usage monitoring for the access type"]]⟩]

/-- From a PCC rule with control information for the two accesses the SMF derives the ATSSS rules for the UE, as 29.502 says, and orders the UPF to steer the downlink, as 29.244 says. Both get the steering mode indicator or the thresholds, with the feature EnATSSS, and the primary access and the transport mode, with EnATSSS_v2, when the PCF gave them for their direction. The SMF derives the QoS profile for the access networks, and applies the charging and the usage monitoring of the access in use if the rule has them. (`controlOfAccessesIsEnforcedTable`) -/
abbrev controlOfAccessesIsEnforced : Rule (PolicyDeed "control of accesses is enforced") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled controlOfAccessesIsEnforcedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the ATSSS rules for the UE for the uplink as 29.502 says", told := [("the PCC rule has control information for the two accesses", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the usage monitoring of the access in use", told := [("the PCC rule has control information for the two accesses", true), ("the PCC rule has usage monitoring for the access type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlOfAccessesIsEnforced.watch : Watch controlOfAccessesIsEnforced where read := policyDeeds "control of accesses is enforced"

/-- What the SMF does, and when. -/
def profilesGoToTheirAccessTable : List CommonDuty := [
  ⟨"provides the QoS profile to both access networks", [["the QoS flow has no guaranteed bit rate", "the multi-access PDU session is being established", "the UE is registered over both accesses"]]⟩,
  ⟨"provides the QoS profile to the access networks with active user plane resources", [["the QoS flow has no guaranteed bit rate", "the multi-access PDU session is being modified"]]⟩,
  ⟨"provides the QoS profile to the access network that the PCC rule indicates", [["the QoS flow has a guaranteed bit rate", "the PCC rule allows the flow on one access only"]]⟩,
  ⟨"decides by local policy which access network gets the QoS profile", [["the QoS flow has a guaranteed bit rate", "the PCC rule allows the flow on both accesses"]]⟩]

/-- For a flow without guaranteed bit rate, the SMF gives the QoS profile to both access networks during the establishment of the session if the UE is registered over both, and during a modification to the access networks with active user plane resources. For a flow with a guaranteed bit rate, it gives it to the access network that the PCC rule indicates when the rule allows one access only; when the rule allows both, it decides by local policy to which one. (`profilesGoToTheirAccessTable`) -/
abbrev profilesGoToTheirAccess : Rule (PolicyDeed "profiles go to their access") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled profilesGoToTheirAccessTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provides the QoS profile to both access networks", told := [("the QoS flow has no guaranteed bit rate", true), ("the multi-access PDU session is being established", true), ("the UE is registered over both accesses", true)], done := true }
  broken := { nfType := "SMF", deed := "decides by local policy which access network gets the QoS profile", told := [("the QoS flow has a guaranteed bit rate", true), ("the PCC rule allows the flow on both accesses", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesGoToTheirAccess.watch : Watch profilesGoToTheirAccess where read := policyDeeds "profiles go to their access"

/-- What the SMF does not do, and when. -/
def guaranteedFlowsAreNotSplitTable : List CommonDuty := [
  ⟨"has the QoS profile with both access networks at the same time", [["the QoS flow has a guaranteed bit rate"]]⟩,
  ⟨"splits the traffic between the accesses", [["the QoS flow has a guaranteed bit rate"]]⟩]

/-- A QoS flow with a guaranteed bit rate is not split: its QoS profile is with one access network at a time. (`guaranteedFlowsAreNotSplitTable`) -/
abbrev guaranteedFlowsAreNotSplit : Rule (PolicyDeed "guaranteed flows are not split") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled guaranteedFlowsAreNotSplitTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "has the QoS profile with both access networks at the same time", told := [("the QoS flow has a guaranteed bit rate", true)], done := false }
  broken := { nfType := "SMF", deed := "splits the traffic between the accesses", told := [("the QoS flow has a guaranteed bit rate", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedFlowsAreNotSplit.watch : Watch guaranteedFlowsAreNotSplit where read := policyDeeds "guaranteed flows are not split"

/-- What the SMF does, and when. -/
def guaranteedFlowsMoveTable : List CommonDuty := [
  ⟨"tries to move the QoS flow to the other access", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available"]]⟩,
  ⟨"releases the resources of the QoS flow", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on one access only"], ["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", (notSo "the other access is available")], ["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available", "the other access does not accept the QoS profile"]]⟩,
  ⟨"reports the removal of the PCC rule as 29.512 4.2.4.15 says", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on one access only"], ["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", (notSo "the other access is available")], ["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available", "the other access does not accept the QoS profile"]]⟩,
  ⟨"reports in qncReports that the QoS targets are not guaranteed", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available", "QoS notification control is enabled for the PCC rule"]]⟩,
  ⟨"reports in qncReports that the QoS targets are guaranteed again", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available", "QoS notification control is enabled for the PCC rule", "the other access accepted the QoS profile"]]⟩]

/-- When the UPF reports that the active access of a flow with a guaranteed bit rate is not available, the SMF tries to move the flow to the other access, if the PCC rule allows both and the other is available. Otherwise, or when the other access does not accept the QoS profile, it releases the resources of the flow and reports the removal of the PCC rule as 4.2.4.15 says. With QoS notification control, it reports in `qncReports` that the targets are not guaranteed, and that they are again once the other access accepted. (`guaranteedFlowsMoveTable`) -/
abbrev guaranteedFlowsMove : Rule (PolicyDeed "guaranteed flows move") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled guaranteedFlowsMoveTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "tries to move the QoS flow to the other access", told := [("the QoS flow has a guaranteed bit rate", true), ("the UPF reported that the active access of the flow is not available", true), ("the PCC rule allows the flow on both accesses", true), ("the other access is available", true)], done := true }
  broken := { nfType := "SMF", deed := "reports in qncReports that the QoS targets are guaranteed again", told := [("the QoS flow has a guaranteed bit rate", true), ("the UPF reported that the active access of the flow is not available", true), ("the PCC rule allows the flow on both accesses", true), ("the other access is available", true), ("QoS notification control is enabled for the PCC rule", true), ("the other access accepted the QoS profile", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedFlowsMove.watch : Watch guaranteedFlowsMove where read := policyDeeds "guaranteed flows move"

/-- What the SMF may do, and when. -/
def guaranteedFlowsMayBeMovedByModificationTable : List CommonDuty := [
  ⟨"triggers a modification of the PDU session to move the QoS flow", [["the QoS flow has a guaranteed bit rate", "the UPF reported that the active access of the flow is not available", "the PCC rule allows the flow on both accesses", "the other access is available"]]⟩]

/-- To move a flow with a guaranteed bit rate, the SMF may start a modification of the PDU session that gives the QoS profile to the other access and releases the resources in the former one. (`guaranteedFlowsMayBeMovedByModificationTable`) -/
abbrev guaranteedFlowsMayBeMovedByModification : Rule (PolicyDeed "guaranteed flows may be moved by modification") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled guaranteedFlowsMayBeMovedByModificationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "triggers a modification of the PDU session to move the QoS flow", told := [("the QoS flow has a guaranteed bit rate", true), ("the UPF reported that the active access of the flow is not available", true), ("the PCC rule allows the flow on both accesses", true), ("the other access is available", true)], done := true }
  broken := { nfType := "SMF", deed := "triggers a modification of the PDU session to move the QoS flow", told := [("the QoS flow has a guaranteed bit rate", true), ("the UPF reported that the active access of the flow is not available", true), ("the PCC rule allows the flow on both accesses", true), ("the other access is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedFlowsMayBeMovedByModification.watch : Watch guaranteedFlowsMayBeMovedByModification where read := policyDeeds "guaranteed flows may be moved by modification"

/-- What the SMF or the PCF may do, and when. -/
def halfRedundancyMayBeKeptTable : List CommonDuty := [
  ⟨"keeps the PCC rule and reports the failure over one access to the PCF", [[(feature "EnATSSS_v2"), "the dedicated QoS flow of a PCC rule with the mode REDUNDANT could not be activated or was ended over one access"]]⟩,
  ⟨"decides on its own course of action for the flow without redundancy", [[(feature "EnATSSS_v2"), "the SMF reported the failure of one access for a PCC rule with the mode REDUNDANT", "the QoS flow has a guaranteed bit rate"]]⟩]

/-- With the feature EnATSSS_v2, when the dedicated QoS flow of a PCC rule with the mode REDUNDANT fails or ends over one access, the SMF may by local policy keep the rule and tell the PCF. The PCF may then act in its own way for a flow with a guaranteed bit rate. (`halfRedundancyMayBeKeptTable`) -/
abbrev halfRedundancyMayBeKept : Rule (PolicyDeed "half redundancy may be kept") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled halfRedundancyMayBeKeptTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the PCC rule and reports the failure over one access to the PCF", told := [(feature "EnATSSS_v2", true), ("the dedicated QoS flow of a PCC rule with the mode REDUNDANT could not be activated or was ended over one access", true)], done := true }
  broken := { nfType := "SMF", deed := "decides on its own course of action for the flow without redundancy", told := [(feature "EnATSSS_v2", true), ("the SMF reported the failure of one access for a PCC rule with the mode REDUNDANT", true), ("the QoS flow has a guaranteed bit rate", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def halfRedundancyMayBeKept.watch : Watch halfRedundancyMayBeKept where read := policyDeeds "half redundancy may be kept"

/-- The report of the SMF that it keeps a PCC rule with the mode REDUNDANT after the failure over one access has the rule in `pccRuleIds` of a RuleReport with the status ACTIVE and the failure code RES_ALLO_FAIL, and the access type that failed in `relAccessInfo`. `affected PCC rule`, `access that failed`. -/
abbrev halfRedundancyIsReported : Rule (CommonValue "half redundancy is reported") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && holdsIn x [feature "EnATSSS_v2", "it reports that a PCC rule with the mode REDUNDANT is kept after the failure of one access"]
  demands x := (x.knows "affected PCC rule").all (fun r => (valuesThrough ["ruleReports"] x.value).any fun p => (valuesThrough ["pccRuleIds"] p).any (plainText · == plainText (readJson r)) && textIn p "ruleStatus" == "ACTIVE" && textIn p "failureCode" == "RES_ALLO_FAIL") && (valuesThrough ["relAccessInfo", "accessType"] x.value).any fun t => (x.knows "access that failed").all fun k => plainText t == plainText (readJson k)
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}],\"relAccessInfo\":{\"accessType\":\"NON_3GPP_ACCESS\"}}", told := [(feature "EnATSSS_v2", true), ("it reports that a PCC rule with the mode REDUNDANT is kept after the failure of one access", true)], known := [("affected PCC rule", "\"r1\""), ("access that failed", "\"NON_3GPP_ACCESS\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"ruleReports\":[{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"RES_ALLO_FAIL\"}]}", told := [(feature "EnATSSS_v2", true), ("it reports that a PCC rule with the mode REDUNDANT is kept after the failure of one access", true)], known := [("affected PCC rule", "\"r1\""), ("access that failed", "\"NON_3GPP_ACCESS\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def halfRedundancyIsReported.watch : Watch halfRedundancyIsReported where read := valuesInMessages policyBook "half redundancy is reported"

/-! ## What the UE and the UPF do with the traffic -/

/-- What the UPF or the UE does, and when. -/
def modesSteerTheTrafficTable : List CommonDuty := [
  ⟨"sends the traffic on the active access", [["the steering mode is ACTIVE_STANDBY", "the active access is available"]]⟩,
  ⟨"sends the traffic on the standby access", [["the steering mode is ACTIVE_STANDBY", (notSo "the active access is available"), "a standby access is defined"]]⟩,
  ⟨"splits the traffic between the accesses by the percentages", [["the steering mode is LOAD_BALANCING", "the split is fixed", "no threshold is provided"]]⟩,
  ⟨"sends the traffic on the access with the smallest delay", [["the steering mode is SMALLEST_DELAY"]]⟩,
  ⟨"sends the traffic on the access of high priority", [["the steering mode is PRIORITY_BASED", "the access of high priority is available"]]⟩,
  ⟨"sends traffic also on the access of low priority", [["the steering mode is PRIORITY_BASED", "the access of high priority is congested"]]⟩,
  ⟨"sends all the traffic on the access of low priority", [["the steering mode is PRIORITY_BASED", (notSo "the access of high priority is available")]]⟩,
  ⟨"sends all the packets on the primary access", [["the steering mode is REDUNDANT", "no threshold is provided", "a primary access is provided"], ["the steering mode is REDUNDANT", (notSo "no threshold is provided"), "the measured round trip time or packet loss rate exceeds its threshold on no access"]]⟩,
  ⟨"sends all the packets on both accesses", [["the steering mode is REDUNDANT", "no threshold is provided", (notSo "a primary access is provided"), "both accesses are available"], ["the steering mode is REDUNDANT", (notSo "no threshold is provided"), "the measured round trip time or packet loss rate exceeds its threshold on both accesses"]]⟩,
  ⟨"sends the traffic only on the access where the threshold is not exceeded", [["the steering mode is REDUNDANT", (notSo "no threshold is provided"), "the measured round trip time or packet loss rate exceeds its threshold on one access only"]]⟩,
  ⟨"sends the amount of reduced traffic on the other access", [["the steering mode is LOAD_BALANCING", "the split is fixed", "it reduces the traffic on an access that exceeds a threshold"]]⟩,
  ⟨"applies the steering mode provided by the network", [["the steering mode has the indicator UE_ASSISTANCE", "the case is normal"]]⟩,
  ⟨"takes the threshold as not exceeded on the access", [["no measurement is available for the access"]]⟩]

/-- The UE for the uplink and the UPF for the downlink follow the steering mode. ACTIVE_STANDBY: on the active access while it is available, then on the standby access if there is one, and back when the active one returns. LOAD_BALANCING: split by percentages. SMALLEST_DELAY: on the access with the smallest delay. PRIORITY_BASED: on the access of high priority, also on the other when it is congested, and on the other alone when it is not available. REDUNDANT without thresholds: on the primary access, or on both accesses when there is none. REDUNDANT with a threshold: on both when it is exceeded on both, on the other when it is exceeded on one, and on the primary access alone when it is exceeded on none. (`modesSteerTheTrafficTable`) -/
abbrev modesSteerTheTraffic : Rule (PolicyDeed "modes steer the traffic") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["UPF", "UE"]
  applies x := x.isNf ["UPF", "UE"] && x.isCalled modesSteerTheTrafficTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "sends the traffic on the active access", told := [("the steering mode is ACTIVE_STANDBY", true), ("the active access is available", true)], done := true }
  broken := { nfType := "UPF", deed := "takes the threshold as not exceeded on the access", told := [("no measurement is available for the access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesSteerTheTraffic.watch : Watch modesSteerTheTraffic where read := policyDeeds "modes steer the traffic"

/-- What the UPF or the UE does not do, and when. -/
def modesLeaveTheOtherAccessAloneTable : List CommonDuty := [
  ⟨"sends the traffic on an access other than the active one", [["the steering mode is ACTIVE_STANDBY", (notSo "a standby access is defined")]]⟩,
  ⟨"splits the traffic between the accesses by the percentages", [["the steering mode is LOAD_BALANCING", "the split is fixed", (notSo "no threshold is provided"), "the measured round trip time or packet loss rate exceeds its threshold on one access only"], ["the steering mode is LOAD_BALANCING", "the split is fixed", (notSo "no threshold is provided"), "the measured round trip time or packet loss rate exceeds its threshold on both accesses"]]⟩,
  ⟨"sends all the packets on both accesses", [["the steering mode is REDUNDANT", (notSo "no threshold is provided"), (notSo "the measured round trip time or packet loss rate exceeds its threshold on both accesses")]]⟩]

/-- Under ACTIVE_STANDBY without a standby access, the traffic goes on no other access than the active one. The fixed split of LOAD_BALANCING with thresholds applies only while neither access exceeds them. REDUNDANT with a threshold duplicates the traffic only when the threshold is exceeded on both accesses. (`modesLeaveTheOtherAccessAloneTable`) -/
abbrev modesLeaveTheOtherAccessAlone : Rule (PolicyDeed "modes leave the other access alone") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .must
  actors := ["UPF", "UE"]
  applies x := x.isNf ["UPF", "UE"] && x.isCalled modesLeaveTheOtherAccessAloneTable
  demands x := x.done == false
  respected := { nfType := "UPF", deed := "sends the traffic on an access other than the active one", told := [("the steering mode is ACTIVE_STANDBY", true), ("a standby access is defined", false)], done := false }
  broken := { nfType := "UPF", deed := "sends all the packets on both accesses", told := [("the steering mode is REDUNDANT", true), ("no threshold is provided", false), ("the measured round trip time or packet loss rate exceeds its threshold on both accesses", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesLeaveTheOtherAccessAlone.watch : Watch modesLeaveTheOtherAccessAlone where read := policyDeeds "modes leave the other access alone"

/-- What the UPF or the UE may do, and when. -/
def modesLeaveSomeChoiceTable : List CommonDuty := [
  ⟨"stops sending the traffic on the access that exceeds a threshold", [["the steering mode is LOAD_BALANCING", "the split is fixed", (notSo "no threshold is provided")]]⟩,
  ⟨"continues to send traffic on the access that exceeds a threshold", [["the steering mode is LOAD_BALANCING", "the split is fixed", (notSo "no threshold is provided")]]⟩,
  ⟨"takes the access of high priority as congested", [["the steering mode is PRIORITY_BASED", "the measured round trip time or packet loss rate exceeds its threshold on the access of high priority"]]⟩,
  ⟨"duplicates packets on the access that is not the primary one", [["the steering mode is REDUNDANT", "no threshold is provided", "a primary access is provided"]]⟩,
  ⟨"ignores the percentages of 3gLoad", [["the steering mode is LOAD_BALANCING", "the steering mode has an indicator"]]⟩,
  ⟨"informs the UPF how the UE splits the uplink traffic", [["the steering mode has the indicator UE_ASSISTANCE"]]⟩,
  ⟨"selects a primary access of its own choice", [["the steering mode is REDUNDANT", (notSo "no threshold is provided"), (notSo "a primary access is provided")]]⟩]

/-- The UE and the UPF may stop sending on an access that exceeds a threshold under LOAD_BALANCING, or go on; they may take the access of high priority as congested when it exceeds a threshold; under REDUNDANT without thresholds they may duplicate packets on the access that is not the primary one; they may ignore `3gLoad` when the steering mode has an indicator. With UE_ASSISTANCE the UE may tell the UPF how it splits the uplink. (`modesLeaveSomeChoiceTable`) -/
abbrev modesLeaveSomeChoice : Rule (PolicyDeed "modes leave some choice") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .may
  actors := ["UPF", "UE"]
  applies x := x.isNf ["UPF", "UE"] && x.isCalled modesLeaveSomeChoiceTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "stops sending the traffic on the access that exceeds a threshold", told := [("the steering mode is LOAD_BALANCING", true), ("the split is fixed", true), ("no threshold is provided", false)], done := true }
  broken := { nfType := "UPF", deed := "selects a primary access of its own choice", told := [("the steering mode is REDUNDANT", true), ("no threshold is provided", false), ("a primary access is provided", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modesLeaveSomeChoice.watch : Watch modesLeaveSomeChoice where read := policyDeeds "modes leave some choice"

/-- What the UPF or the UE should do, and when. -/
def loadedAccessIsRelievedTable : List CommonDuty := [
  ⟨"reduces the traffic on the access that exceeds a threshold", [["the steering mode is LOAD_BALANCING", "the split is fixed", "it continues to send traffic on the access that exceeds a threshold"]]⟩]

/-- Under LOAD_BALANCING with a fixed split, a UE or UPF that continues to send on an access that exceeds a threshold should reduce the traffic there. (`loadedAccessIsRelievedTable`) -/
abbrev loadedAccessIsRelieved : Rule (PolicyDeed "loaded access is relieved") where
  sources := [⟨"29.512", "4.2.6.2.17"⟩]
  strength := .should
  actors := ["UPF", "UE"]
  applies x := x.isNf ["UPF", "UE"] && x.isCalled loadedAccessIsRelievedTable
  demands x := x.done
  respected := { nfType := "UPF", deed := "reduces the traffic on the access that exceeds a threshold", told := [("the steering mode is LOAD_BALANCING", true), ("the split is fixed", true), ("it continues to send traffic on the access that exceeds a threshold", true)], done := true }
  broken := { nfType := "UPF", deed := "reduces the traffic on the access that exceeds a threshold", told := [("the steering mode is LOAD_BALANCING", true), ("the split is fixed", true), ("it continues to send traffic on the access that exceeds a threshold", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadedAccessIsRelieved.watch : Watch loadedAccessIsRelieved where read := policyDeeds "loaded access is relieved"

end FiveG.SmPolicy
