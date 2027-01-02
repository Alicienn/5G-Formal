import FiveG.Amf.Communication

/-! The structured data types of the communication service of the AMF, by groups: the requests on the context of a UE, and the context itself (29.518 6.1.6.2). For each group: the attributes with their types and numbers, those that a condition asks for, recommends or shuts out, those that are left to the sender, and what they say. The rows are in the tables of each type; the sender tells the circumstances that the value itself does not show. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute feature)

/-! ## The types for the requests on the context of a UE -/

/-- Every object of the types for the requests on the context of a UE is as its table says (`contextTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfContextRequestsHaveTheirAttributes : Rule (CommonValue "objects of context requests have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.5"⟩, ⟨"29.518", "6.1.6.2.6"⟩, ⟨"29.518", "6.1.6.2.7"⟩, ⟨"29.518", "6.1.6.2.8"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.23"⟩, ⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.39"⟩,
    ⟨"29.518", "6.1.6.2.40"⟩, ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.6.2.42"⟩, ⟨"29.518", "6.1.6.2.43"⟩, ⟨"29.518", "6.1.6.2.44"⟩, ⟨"29.518", "6.1.6.2.52"⟩, ⟨"29.518", "6.1.6.2.56"⟩, ⟨"29.518", "6.1.6.2.61"⟩,
    ⟨"29.518", "6.1.6.2.62"⟩, ⟨"29.518", "6.1.6.2.67"⟩, ⟨"29.518", "6.1.6.2.69"⟩, ⟨"29.518", "6.1.6.2.70"⟩, ⟨"29.518", "6.1.6.2.71"⟩, ⟨"29.518", "6.1.6.2.77"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "UeRegStatusUpdateReqData", value := readJson "{\"transferStatus\":\"TRANSFERRED\"}" }
  broken := { type := "UeRegStatusUpdateReqData", value := readJson "{\"transferStatus\":\"TRANSFERRED\",\"pcfReselectedInd\":false}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfContextRequestsHaveTheirAttributes.watch : Watch objectsOfContextRequestsHaveTheirAttributes where read := commValues "objects of context requests have their attributes"

/-- In the types for the requests on the context of a UE, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `contextTypes`). -/
abbrev neededAttributesOfContextRequestsAreGiven : Rule (CommonValue "needed attributes of context requests are given") where
  sources := [⟨"29.518", "6.1.6.2.5"⟩, ⟨"29.518", "6.1.6.2.6"⟩, ⟨"29.518", "6.1.6.2.7"⟩, ⟨"29.518", "6.1.6.2.8"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.23"⟩, ⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.39"⟩,
    ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.6.2.42"⟩, ⟨"29.518", "6.1.6.2.43"⟩, ⟨"29.518", "6.1.6.2.61"⟩, ⟨"29.518", "6.1.6.2.67"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextTypes && !(neededIn contextTypes x).isEmpty
  demands x := (neededIn contextTypes x).all fun r => x.value.has r.name
  respected := { type := "UeRegStatusUpdateReqData", value := readJson "{\"transferStatus\":\"TRANSFERRED\",\"toReleaseSessionList\":[5]}", told := [(slicesAreLost, true)] }
  broken := { type := "UeRegStatusUpdateReqData", value := readJson "{\"transferStatus\":\"TRANSFERRED\"}", told := [(slicesAreLost, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfContextRequestsAreGiven.watch : Watch neededAttributesOfContextRequestsAreGiven where read := commValues "needed attributes of context requests are given"

/-- In the types for the requests on the context of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `contextTypes`). -/
abbrev attributesOfContextRequestsStayInTheirCase : Rule (CommonValue "attributes of context requests stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.20"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextTypes && !(shutOutIn contextTypes x).isEmpty
  demands x := (shutOutIn contextTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "RegistrationContextContainer", value := readJson "{\"ueContext\":{},\"anType\":\"3GPP_ACCESS\",\"anN2ApId\":7,\"ranNodeId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"initialAmfName\":\"amf1.cluster1.net2.amf.5gc.mnc045.mcc123.3gppnetwork.org\",\"userLocation\":{},\"mbsrNodeInd\":true}" }
  broken := { type := "RegistrationContextContainer", value := readJson "{\"ueContext\":{},\"anType\":\"3GPP_ACCESS\",\"anN2ApId\":7,\"ranNodeId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}},\"initialAmfName\":\"amf1.cluster1.net2.amf.5gc.mnc045.mcc123.3gppnetwork.org\",\"userLocation\":{},\"mbsrNodeInd\":true,\"iabNodeInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfContextRequestsStayInTheirCase.watch : Watch attributesOfContextRequestsStayInTheirCase where read := commValues "attributes of context requests stay in their case"

/-- In the types for the requests on the context of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfContextRequestsMayBeGiven : Rule (CommonValue "optional attributes of context requests may be given") where
  sources := [⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.23"⟩, ⟨"29.518", "6.1.6.2.71"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextTypes && !(openIn contextTypes x).isEmpty
  demands x := (openIn contextTypes x).any fun r => x.value.has r.name
  respected := { type := "NpnAccessInfo", value := readJson "{\"cellCagInfo\":[\"0000000A\"]}" }
  broken := { type := "NpnAccessInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfContextRequestsMayBeGiven.watch : Watch optionalAttributesOfContextRequestsMayBeGiven where read := commValues "optional attributes of context requests may be given"

/-- In the types for the requests on the context of a UE, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `contextTypes`). -/
abbrev attributesOfContextRequestsSayWhatIsKnown : Rule (CommonValue "attributes of context requests say what is known") where
  sources := [⟨"29.518", "6.1.6.2.5"⟩, ⟨"29.518", "6.1.6.2.6"⟩, ⟨"29.518", "6.1.6.2.7"⟩, ⟨"29.518", "6.1.6.2.8"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.23"⟩, ⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.39"⟩,
    ⟨"29.518", "6.1.6.2.40"⟩, ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.6.2.42"⟩, ⟨"29.518", "6.1.6.2.43"⟩, ⟨"29.518", "6.1.6.2.44"⟩, ⟨"29.518", "6.1.6.2.52"⟩, ⟨"29.518", "6.1.6.2.56"⟩, ⟨"29.518", "6.1.6.2.61"⟩,
    ⟨"29.518", "6.1.6.2.62"⟩, ⟨"29.518", "6.1.6.2.67"⟩, ⟨"29.518", "6.1.6.2.69"⟩, ⟨"29.518", "6.1.6.2.70"⟩, ⟨"29.518", "6.1.6.2.71"⟩, ⟨"29.518", "6.1.6.2.77"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextTypes && !(knownIn contextTypes x).isEmpty
  demands x := (knownIn contextTypes x).all (givesWhatIsKnown x)
  respected := { type := "ReleaseSessionInfo", value := readJson "{\"releaseSessionList\":[5],\"releaseCause\":\"NO_HR_AGREEMENT\"}", known := [("why the PDU sessions are released", "\"NO_HR_AGREEMENT\"")] }
  broken := { type := "ReleaseSessionInfo", value := readJson "{\"releaseSessionList\":[5],\"releaseCause\":\"UNSPECIFIED\"}", known := [("why the PDU sessions are released", "\"NO_HR_AGREEMENT\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfContextRequestsSayWhatIsKnown.watch : Watch attributesOfContextRequestsSayWhatIsKnown where read := commValues "attributes of context requests say what is known"

/-! ## The types for the context of a UE and what it holds on services -/

/-- Every object of the types for the context of a UE and what it holds on services is as its table says (`ueContextTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. An event subscription in the context of a UE has the mandatory attributes of an event subscription and the additional ones. -/
abbrev objectsOfUeContextsHaveTheirAttributes : Rule (CommonValue "objects of ue contexts have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.55"⟩, ⟨"29.518", "6.1.6.2.57"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.64"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩, ⟨"29.518", "6.1.6.2.72"⟩,
    ⟨"29.518", "6.1.6.2.73"⟩, ⟨"29.518", "6.1.6.2.74"⟩, ⟨"29.518", "6.1.6.2.75"⟩, ⟨"29.518", "6.1.6.2.78"⟩, ⟨"29.518", "6.1.6.2.80"⟩, ⟨"29.518", "6.1.6.2.82"⟩, ⟨"29.518", "6.1.6.2.84"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeBRestricted\":true}" }
  broken := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeARestricted\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfUeContextsHaveTheirAttributes.watch : Watch objectsOfUeContextsHaveTheirAttributes where read := commValues "objects of ue contexts have their attributes"

/-- In the types for the context of a UE and what it holds on services, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `ueContextTypes`). -/
abbrev neededAttributesOfUeContextsAreGiven : Rule (CommonValue "needed attributes of ue contexts are given") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.57"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩, ⟨"29.518", "6.1.6.2.72"⟩, ⟨"29.518", "6.1.6.2.73"⟩, ⟨"29.518", "6.1.6.2.75"⟩,
    ⟨"29.518", "6.1.6.2.78"⟩, ⟨"29.518", "6.1.6.2.80"⟩, ⟨"29.518", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(neededIn ueContextTypes x).isEmpty
  demands x := (neededIn ueContextTypes x).all fun r => x.value.has r.name
  respected := { type := "UeContext", value := readJson "{\"supi\":\"imsi-123450000000001\",\"supiUnauthInd\":false}" }
  broken := { type := "UeContext", value := readJson "{\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfUeContextsAreGiven.watch : Watch neededAttributesOfUeContextsAreGiven where read := commValues "needed attributes of ue contexts are given"

/-- In the types for the context of a UE and what it holds on services, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `ueContextTypes`). -/
abbrev attributesOfUeContextsStayInTheirCase : Rule (CommonValue "attributes of ue contexts stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(shutOutIn ueContextTypes x).isEmpty
  demands x := (shutOutIn ueContextTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "UeContext", value := readJson "{}", told := [("the UE supports several LCS user plane connections", false)] }
  broken := { type := "UeContext", value := readJson "{\"lcsUpContext\":{},\"lcsUpContextList\":[{}]}", told := [("the UE supports several LCS user plane connections", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUeContextsStayInTheirCase.watch : Watch attributesOfUeContextsStayInTheirCase where read := commValues "attributes of ue contexts stay in their case"

/-- In the types for the context of a UE and what it holds on services, an attribute with a case of its own may be given in this case (`offered` in `ueContextTypes`). -/
abbrev attributesOfUeContextsMayBeGivenInTheirCase : Rule (CommonValue "attributes of ue contexts may be given in their case") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(offeredIn ueContextTypes x).isEmpty
  demands x := (offeredIn ueContextTypes x).any fun r => x.value.has r.name
  respected := { type := "ImmediateMdtConf", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"positioningMethod\":\"GNSS\",\"addPositioningMethodList\":[\"E_CELL_ID\"]}" }
  broken := { type := "ImmediateMdtConf", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"positioningMethod\":\"GNSS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUeContextsMayBeGivenInTheirCase.watch : Watch attributesOfUeContextsMayBeGivenInTheirCase where read := commValues "attributes of ue contexts may be given in their case"

/-- In the types for the context of a UE and what it holds on services, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfUeContextsMayBeGiven : Rule (CommonValue "optional attributes of ue contexts may be given") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.64"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩, ⟨"29.518", "6.1.6.2.84"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(openIn ueContextTypes x).isEmpty
  demands x := (openIn ueContextTypes x).any fun r => x.value.has r.name
  respected := { type := "LcsUpContext", value := readJson "{\"upConnectionStatus\":\"ESTABLISHED\"}" }
  broken := { type := "LcsUpContext", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfUeContextsMayBeGiven.watch : Watch optionalAttributesOfUeContextsMayBeGiven where read := commValues "optional attributes of ue contexts may be given"

/-- In the types for the context of a UE and what it holds on services, an attribute should be there in each case for which its row recommends it (`wanted` in `ueContextTypes`). -/
abbrev recommendedAttributesOfUeContextsAreGiven : Rule (CommonValue "recommended attributes of ue contexts are given") where
  sources := [⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(wantedIn ueContextTypes x).isEmpty
  demands x := (wantedIn ueContextTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfEventSubscriptionAddInfo", value := readJson "{\"subscribingNfType\":\"UDM\"}", told := [("the NF type that created the subscription is known", true)] }
  broken := { type := "AmfEventSubscriptionAddInfo", value := readJson "{}", told := [("the NF type that created the subscription is known", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfUeContextsAreGiven.watch : Watch recommendedAttributesOfUeContextsAreGiven where read := commValues "recommended attributes of ue contexts are given"

/-- In the types for the context of a UE and what it holds on services, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `ueContextTypes`). -/
abbrev attributesOfUeContextsSayWhatIsKnown : Rule (CommonValue "attributes of ue contexts say what is known") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.55"⟩, ⟨"29.518", "6.1.6.2.57"⟩, ⟨"29.518", "6.1.6.2.58"⟩, ⟨"29.518", "6.1.6.2.64"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩, ⟨"29.518", "6.1.6.2.72"⟩,
    ⟨"29.518", "6.1.6.2.73"⟩, ⟨"29.518", "6.1.6.2.74"⟩, ⟨"29.518", "6.1.6.2.75"⟩, ⟨"29.518", "6.1.6.2.78"⟩, ⟨"29.518", "6.1.6.2.80"⟩, ⟨"29.518", "6.1.6.2.82"⟩, ⟨"29.518", "6.1.6.2.84"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf ueContextTypes && !(knownIn ueContextTypes x).isEmpty
  demands x := (knownIn ueContextTypes x).all (givesWhatIsKnown x)
  respected := { type := "UeContext", value := readJson "{\"routingIndicator\":\"0012\"}", known := [("the routing indicator of the UE", "\"0012\"")] }
  broken := { type := "UeContext", value := readJson "{\"routingIndicator\":\"0013\"}", known := [("the routing indicator of the UE", "\"0012\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfUeContextsSayWhatIsKnown.watch : Watch attributesOfUeContextsSayWhatIsKnown where read := commValues "attributes of ue contexts say what is known"

/-! ## The types for the mobility management, the security and the PDU sessions in the context of a UE -/

/-- Every object of the types for the mobility management, the security and the PDU sessions in the context of a UE is as its table says (`sessionContextTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfSessionsHaveTheirAttributes : Rule (CommonValue "objects of sessions have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.35"⟩, ⟨"29.518", "6.1.6.2.36"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.38"⟩, ⟨"29.518", "6.1.6.2.49"⟩, ⟨"29.518", "6.1.6.2.50"⟩, ⟨"29.518", "6.1.6.2.51"⟩,
    ⟨"29.518", "6.1.6.2.60"⟩, ⟨"29.518", "6.1.6.2.68"⟩, ⟨"29.518", "6.1.6.2.85"⟩, ⟨"29.518", "6.1.6.2.87"⟩, ⟨"29.518", "6.1.6.2.88"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "NgKsi", value := readJson "{\"tsc\":\"NATIVE\",\"ksi\":6}" }
  broken := { type := "NgKsi", value := readJson "{\"tsc\":\"NATIVE\",\"ksi\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfSessionsHaveTheirAttributes.watch : Watch objectsOfSessionsHaveTheirAttributes where read := commValues "objects of sessions have their attributes"

/-- In the types for the mobility management, the security and the PDU sessions in the context of a UE, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `sessionContextTypes`). -/
abbrev neededAttributesOfSessionsAreGiven : Rule (CommonValue "needed attributes of sessions are given") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.35"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.88"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes && !(neededIn sessionContextTypes x).isEmpty
  demands x := (neededIn sessionContextTypes x).all fun r => x.value.has r.name
  respected := { type := "MmContext", value := readJson "{\"accessType\":\"3GPP_ACCESS\",\"nasUplinkCount\":7}", told := [(isAvailable "nasUplinkCount", true)] }
  broken := { type := "MmContext", value := readJson "{\"accessType\":\"3GPP_ACCESS\"}", told := [(isAvailable "nasUplinkCount", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSessionsAreGiven.watch : Watch neededAttributesOfSessionsAreGiven where read := commValues "needed attributes of sessions are given"

/-- In the types for the mobility management, the security and the PDU sessions in the context of a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `sessionContextTypes`). -/
abbrev attributesOfSessionsStayInTheirCase : Rule (CommonValue "attributes of sessions stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes && !(shutOutIn sessionContextTypes x).isEmpty
  demands x := (shutOutIn sessionContextTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5,\"smContextRef\":\"https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/c5\",\"sNssai\":{\"sst\":1},\"dnn\":\"internet\",\"accessType\":\"3GPP_ACCESS\"}", told := [("the new and the old AMF are in the same PLMN", false)] }
  broken := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5,\"smContextRef\":\"https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/c5\",\"sNssai\":{\"sst\":1},\"dnn\":\"internet\",\"accessType\":\"3GPP_ACCESS\",\"anchorSmfOauth2Required\":true}", told := [("the new and the old AMF are in the same PLMN", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionsStayInTheirCase.watch : Watch attributesOfSessionsStayInTheirCase where read := commValues "attributes of sessions stay in their case"

/-- In the types for the mobility management, the security and the PDU sessions in the context of a UE, an attribute with a case of its own may be given in this case (`offered` in `sessionContextTypes`). -/
abbrev attributesOfSessionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of sessions may be given in their case") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes && !(offeredIn sessionContextTypes x).isEmpty
  demands x := (offeredIn sessionContextTypes x).any fun r => x.value.has r.name
  respected := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5,\"smContextRef\":\"https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/c5\",\"sNssai\":{\"sst\":1},\"dnn\":\"internet\",\"accessType\":\"3GPP_ACCESS\",\"anchorSmfOauth2Required\":true}", told := [("the new and the old AMF are in the same PLMN", true)] }
  broken := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5,\"smContextRef\":\"https://smf1.example.com/nsmf-pdusession/v1/sm-contexts/c5\",\"sNssai\":{\"sst\":1},\"dnn\":\"internet\",\"accessType\":\"3GPP_ACCESS\"}", told := [("the new and the old AMF are in the same PLMN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionsMayBeGivenInTheirCase.watch : Watch attributesOfSessionsMayBeGivenInTheirCase where read := commValues "attributes of sessions may be given in their case"

/-- In the types for the mobility management, the security and the PDU sessions in the context of a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSessionsMayBeGiven : Rule (CommonValue "optional attributes of sessions may be given") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.68"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes && !(openIn sessionContextTypes x).isEmpty
  demands x := (openIn sessionContextTypes x).any fun r => x.value.has r.name
  respected := { type := "UeDifferentiationInfo", value := readJson "{\"periodicTime\":600}" }
  broken := { type := "UeDifferentiationInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSessionsMayBeGiven.watch : Watch optionalAttributesOfSessionsMayBeGiven where read := commValues "optional attributes of sessions may be given"

/-- In the types for the mobility management, the security and the PDU sessions in the context of a UE, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `sessionContextTypes`). -/
abbrev attributesOfSessionsSayWhatIsKnown : Rule (CommonValue "attributes of sessions say what is known") where
  sources := [⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.35"⟩, ⟨"29.518", "6.1.6.2.36"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.38"⟩, ⟨"29.518", "6.1.6.2.49"⟩, ⟨"29.518", "6.1.6.2.50"⟩, ⟨"29.518", "6.1.6.2.51"⟩,
    ⟨"29.518", "6.1.6.2.60"⟩, ⟨"29.518", "6.1.6.2.68"⟩, ⟨"29.518", "6.1.6.2.85"⟩, ⟨"29.518", "6.1.6.2.87"⟩, ⟨"29.518", "6.1.6.2.88"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf sessionContextTypes && !(knownIn sessionContextTypes x).isEmpty
  demands x := (knownIn sessionContextTypes x).all (givesWhatIsKnown x)
  respected := { type := "KeyAmf", value := readJson "{\"keyType\":\"KAMF\",\"keyVal\":\"0A0B\"}", known := [("the value of the key", "\"0A0B\"")] }
  broken := { type := "KeyAmf", value := readJson "{\"keyType\":\"KAMF\",\"keyVal\":\"0A0C\"}", known := [("the value of the key", "\"0A0B\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSessionsSayWhatIsKnown.watch : Watch attributesOfSessionsSayWhatIsKnown where read := commValues "attributes of sessions say what is known"

end FiveG.Amf
