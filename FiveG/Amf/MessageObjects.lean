import FiveG.Amf.Communication

/-! The structured data types of the communication service of the AMF, by groups: subscriptions and notifications, transfers, N2 information (29.518 6.1.6.2). For each group: the attributes with their types and numbers, those that a condition asks for, recommends or shuts out, those that are left to the sender, and what they say. The rows are in the tables of each type; the sender tells the circumstances that the value itself does not show. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute feature)

/-! ## The types for subscriptions and notifications -/

/-- Every object of the types for subscriptions and notifications is as its table says (`noticeTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfNoticesHaveTheirAttributes : Rule (CommonValue "objects of notices have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.3"⟩, ⟨"29.518", "6.1.6.2.4"⟩, ⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.11"⟩, ⟨"29.518", "6.1.6.2.12"⟩, ⟨"29.518", "6.1.6.2.13"⟩, ⟨"29.518", "6.1.6.2.14"⟩,
    ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.30"⟩, ⟨"29.518", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "SubscriptionData", value := readJson "{\"amfStatusUri\":\"https://smf1.example.com/n\"}" }
  broken := { type := "SubscriptionData", value := readJson "{\"guamiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0A0B0C\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfNoticesHaveTheirAttributes.watch : Watch objectsOfNoticesHaveTheirAttributes where read := commValues "objects of notices have their attributes"

/-- In the types for subscriptions and notifications, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `noticeTypes`). -/
abbrev neededAttributesOfNoticesAreGiven : Rule (CommonValue "needed attributes of notices are given") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.4"⟩, ⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.11"⟩, ⟨"29.518", "6.1.6.2.12"⟩, ⟨"29.518", "6.1.6.2.13"⟩, ⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.16"⟩,
    ⟨"29.518", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(neededIn noticeTypes x).isEmpty
  demands x := (neededIn noticeTypes x).all fun r => x.value.has r.name
  respected := { type := "UeN1N2InfoSubscriptionCreateData", value := readJson "{\"n1MessageClass\":\"LPP\",\"n1NotifyCallbackUri\":\"https://smf1.example.com/n\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}", told := [(subscribesToN1, true)] }
  broken := { type := "UeN1N2InfoSubscriptionCreateData", value := readJson "{\"n1MessageClass\":\"LPP\",\"n1NotifyCallbackUri\":\"https://smf1.example.com/n\"}", told := [(subscribesToN1, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfNoticesAreGiven.watch : Watch neededAttributesOfNoticesAreGiven where read := commValues "needed attributes of notices are given"

/-- In the types for subscriptions and notifications, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `noticeTypes`). -/
abbrev attributesOfNoticesStayInTheirCase : Rule (CommonValue "attributes of notices stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.30"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(shutOutIn noticeTypes x).isEmpty
  demands x := (shutOutIn noticeTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SubscriptionData", value := readJson "{\"amfStatusUri\":\"https://smf1.example.com/n\"}", told := [("the subscription is for every GUAMI of the AMF", true)] }
  broken := { type := "SubscriptionData", value := readJson "{\"amfStatusUri\":\"https://smf1.example.com/n\",\"guamiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0A0B0C\"}]}", told := [("the subscription is for every GUAMI of the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfNoticesStayInTheirCase.watch : Watch attributesOfNoticesStayInTheirCase where read := commValues "attributes of notices stay in their case"

/-- In the types for subscriptions and notifications, an attribute with a case of its own may be given in this case (`offered` in `noticeTypes`). -/
abbrev attributesOfNoticesMayBeGivenInTheirCase : Rule (CommonValue "attributes of notices may be given in their case") where
  sources := [⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.30"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(offeredIn noticeTypes x).isEmpty
  demands x := (offeredIn noticeTypes x).any fun r => x.value.has r.name
  respected := { type := "N1N2MsgTxfrFailureNotification", value := readJson "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\",\"retryAfter\":60}", told := [(asksToWait, true)] }
  broken := { type := "N1N2MsgTxfrFailureNotification", value := readJson "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}", told := [(asksToWait, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfNoticesMayBeGivenInTheirCase.watch : Watch attributesOfNoticesMayBeGivenInTheirCase where read := commValues "attributes of notices may be given in their case"

/-- In the types for subscriptions and notifications, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfNoticesMayBeGiven : Rule (CommonValue "optional attributes of notices may be given") where
  sources := [⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.11"⟩, ⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.16"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(openIn noticeTypes x).isEmpty
  demands x := (openIn noticeTypes x).any fun r => x.value.has r.name
  respected := { type := "NonUeN2InfoSubscriptionCreatedData", value := readJson "{\"n2NotifySubscriptionId\":\"s7\",\"n2InformationClass\":\"PWS\"}" }
  broken := { type := "NonUeN2InfoSubscriptionCreatedData", value := readJson "{\"n2NotifySubscriptionId\":\"s7\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfNoticesMayBeGiven.watch : Watch optionalAttributesOfNoticesMayBeGiven where read := commValues "optional attributes of notices may be given"

/-- In the types for subscriptions and notifications, an attribute should be there in each case for which its row recommends it (`wanted` in `noticeTypes`). -/
abbrev recommendedAttributesOfNoticesAreGiven : Rule (CommonValue "recommended attributes of notices are given") where
  sources := [⟨"29.518", "6.1.6.2.10"⟩]
  strength := .should
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(wantedIn noticeTypes x).isEmpty
  demands x := (wantedIn noticeTypes x).all fun r => x.value.has r.name
  respected := { type := "NonUeN2InfoSubscriptionCreateData", value := readJson "{\"n2InformationClass\":\"PWS\",\"n2NotifyCallbackUri\":\"https://smf1.example.com/n\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}", told := [(severalBroadcastCentres, true)] }
  broken := { type := "NonUeN2InfoSubscriptionCreateData", value := readJson "{\"n2InformationClass\":\"PWS\",\"n2NotifyCallbackUri\":\"https://smf1.example.com/n\"}", told := [(severalBroadcastCentres, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfNoticesAreGiven.watch : Watch recommendedAttributesOfNoticesAreGiven where read := commValues "recommended attributes of notices are given"

/-- In the types for subscriptions and notifications, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `noticeTypes`). -/
abbrev attributesOfNoticesSayWhatIsKnown : Rule (CommonValue "attributes of notices say what is known") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.3"⟩, ⟨"29.518", "6.1.6.2.4"⟩, ⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.11"⟩, ⟨"29.518", "6.1.6.2.12"⟩, ⟨"29.518", "6.1.6.2.13"⟩, ⟨"29.518", "6.1.6.2.14"⟩,
    ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.30"⟩, ⟨"29.518", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf noticeTypes && !(knownIn noticeTypes x).isEmpty
  demands x := (knownIn noticeTypes x).all (givesWhatIsKnown x)
  respected := { type := "AmfStatusInfo", value := readJson "{\"guamiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0A0B0C\"}],\"statusChange\":\"AMF_UNAVAILABLE\"}", known := [("the new status of these GUAMIs", "\"AMF_UNAVAILABLE\"")] }
  broken := { type := "AmfStatusInfo", value := readJson "{\"guamiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0A0B0C\"}],\"statusChange\":\"AMF_AVAILABLE\"}", known := [("the new status of these GUAMIs", "\"AMF_UNAVAILABLE\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfNoticesSayWhatIsKnown.watch : Watch attributesOfNoticesSayWhatIsKnown where read := commValues "attributes of notices say what is known"

/-! ## The types for the transfer of messages to a UE or to the RAN -/

/-- Every object of the types for the transfer of messages to a UE or to the RAN is as its table says (`transferTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfTransfersHaveTheirAttributes : Rule (CommonValue "objects of transfers have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.9"⟩, ⟨"29.518", "6.1.6.2.17"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.19"⟩, ⟨"29.518", "6.1.6.2.21"⟩, ⟨"29.518", "6.1.6.2.31"⟩, ⟨"29.518", "6.1.6.2.32"⟩, ⟨"29.518", "6.1.6.2.33"⟩,
    ⟨"29.518", "6.1.6.2.45"⟩, ⟨"29.518", "6.1.6.2.46"⟩, ⟨"29.518", "6.1.6.2.47"⟩, ⟨"29.518", "6.1.6.2.86"⟩, ⟨"29.518", "6.1.6.2.89"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "N1N2MessageTransferRspData", value := readJson "{\"cause\":\"ATTEMPTING_TO_REACH_UE\"}" }
  broken := { type := "N1N2MessageTransferRspData", value := readJson "{\"cause\":\"UE_IS_ASLEEP\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfTransfersHaveTheirAttributes.watch : Watch objectsOfTransfersHaveTheirAttributes where read := commValues "objects of transfers have their attributes"

/-- In the types for the transfer of messages to a UE or to the RAN, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `transferTypes`). -/
abbrev neededAttributesOfTransfersAreGiven : Rule (CommonValue "needed attributes of transfers are given") where
  sources := [⟨"29.518", "6.1.6.2.9"⟩, ⟨"29.518", "6.1.6.2.17"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.19"⟩, ⟨"29.518", "6.1.6.2.32"⟩, ⟨"29.518", "6.1.6.2.33"⟩, ⟨"29.518", "6.1.6.2.45"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(neededIn transferTypes x).isEmpty
  demands x := (neededIn transferTypes x).all fun r => x.value.has r.name
  respected := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"LPP\",\"n1MessageContent\":{\"contentId\":\"n1\"},\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}" }
  broken := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"LPP\",\"n1MessageContent\":{\"contentId\":\"n1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfTransfersAreGiven.watch : Watch neededAttributesOfTransfersAreGiven where read := commValues "needed attributes of transfers are given"

/-- In the types for the transfer of messages to a UE or to the RAN, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `transferTypes`). -/
abbrev attributesOfTransfersStayInTheirCase : Rule (CommonValue "attributes of transfers stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.32"⟩, ⟨"29.518", "6.1.6.2.33"⟩, ⟨"29.518", "6.1.6.2.45"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(shutOutIn transferTypes x).isEmpty
  demands x := (shutOutIn transferTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"ppi\":1}", told := [(ofClassSm, false)] }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{\"5qi\":9}", told := [(ofClassSm, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransfersStayInTheirCase.watch : Watch attributesOfTransfersStayInTheirCase where read := commValues "attributes of transfers stay in their case"

/-- In the types for the transfer of messages to a UE or to the RAN, an attribute with a case of its own may be given in this case (`offered` in `transferTypes`). -/
abbrev attributesOfTransfersMayBeGivenInTheirCase : Rule (CommonValue "attributes of transfers may be given in their case") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.32"⟩, ⟨"29.518", "6.1.6.2.33"⟩, ⟨"29.518", "6.1.6.2.45"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(offeredIn transferTypes x).isEmpty
  demands x := (offeredIn transferTypes x).any fun r => x.value.has r.name
  respected := { type := "N2InformationTransferRspData", value := readJson "{\"result\":\"PARTIAL_N2_INFO_TRANSFER\",\"nrppaRspPerNgranList\":[{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}}]}", told := [(askedClass "NRPPa", true)] }
  broken := { type := "N2InformationTransferRspData", value := readJson "{\"result\":\"PARTIAL_N2_INFO_TRANSFER\"}", told := [(askedClass "NRPPa", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransfersMayBeGivenInTheirCase.watch : Watch attributesOfTransfersMayBeGivenInTheirCase where read := commValues "attributes of transfers may be given in their case"

/-- In the types for the transfer of messages to a UE or to the RAN, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfTransfersMayBeGiven : Rule (CommonValue "optional attributes of transfers may be given") where
  sources := [⟨"29.518", "6.1.6.2.17"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.21"⟩, ⟨"29.518", "6.1.6.2.31"⟩, ⟨"29.518", "6.1.6.2.46"⟩, ⟨"29.518", "6.1.6.2.86"⟩, ⟨"29.518", "6.1.6.2.89"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(openIn transferTypes x).isEmpty
  demands x := (openIn transferTypes x).any fun r => x.value.has r.name
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"ppi\":1}" }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfTransfersMayBeGiven.watch : Watch optionalAttributesOfTransfersMayBeGiven where read := commValues "optional attributes of transfers may be given"

/-- In the types for the transfer of messages to a UE or to the RAN, an attribute should be there in each case for which its row recommends it (`wanted` in `transferTypes`). -/
abbrev recommendedAttributesOfTransfersAreGiven : Rule (CommonValue "recommended attributes of transfers are given") where
  sources := [⟨"29.518", "6.1.6.2.17"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.46"⟩]
  strength := .should
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(wantedIn transferTypes x).isEmpty
  demands x := (wantedIn transferTypes x).all fun r => x.value.has r.name
  respected := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"},\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}" }
  broken := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfTransfersAreGiven.watch : Watch recommendedAttributesOfTransfersAreGiven where read := commValues "recommended attributes of transfers are given"

/-- In the types for the transfer of messages to a UE or to the RAN, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `transferTypes`). -/
abbrev attributesOfTransfersSayWhatIsKnown : Rule (CommonValue "attributes of transfers say what is known") where
  sources := [⟨"29.518", "6.1.6.2.9"⟩, ⟨"29.518", "6.1.6.2.17"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.19"⟩, ⟨"29.518", "6.1.6.2.21"⟩, ⟨"29.518", "6.1.6.2.31"⟩, ⟨"29.518", "6.1.6.2.32"⟩, ⟨"29.518", "6.1.6.2.33"⟩,
    ⟨"29.518", "6.1.6.2.45"⟩, ⟨"29.518", "6.1.6.2.46"⟩, ⟨"29.518", "6.1.6.2.47"⟩, ⟨"29.518", "6.1.6.2.86"⟩, ⟨"29.518", "6.1.6.2.89"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf transferTypes && !(knownIn transferTypes x).isEmpty
  demands x := (knownIn transferTypes x).all (givesWhatIsKnown x)
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"pduSessionId\":5}", known := [("the PDU session of the message", "5")] }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{\"pduSessionId\":6}", known := [("the PDU session of the message", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransfersSayWhatIsKnown.watch : Watch attributesOfTransfersSayWhatIsKnown where read := commValues "attributes of transfers say what is known"

/-! ## The types for N2 information -/

/-- Every object of the types for N2 information is as its table says (`informationTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfInformationHaveTheirAttributes : Rule (CommonValue "objects of information have their attributes") where
  sources := [⟨"29.518", "6.1.6.2.15"⟩, ⟨"29.518", "6.1.6.2.26"⟩, ⟨"29.518", "6.1.6.2.27"⟩, ⟨"29.518", "6.1.6.2.28"⟩, ⟨"29.518", "6.1.6.2.29"⟩, ⟨"29.518", "6.1.6.2.53"⟩, ⟨"29.518", "6.1.6.2.59"⟩, ⟨"29.518", "6.1.6.2.76"⟩,
    ⟨"29.518", "6.1.6.2.79"⟩, ⟨"29.518", "6.1.6.2.81"⟩, ⟨"29.518", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes
  demands x := commBook.fitsType x.type x.value
  respected := { type := "N2SmInformation", value := readJson "{\"pduSessionId\":5,\"n2InfoContent\":{\"ngapIeType\":\"PDU_RES_SETUP_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  broken := { type := "N2SmInformation", value := readJson "{\"n2InfoContent\":{\"ngapIeType\":\"PDU_RES_SETUP_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfInformationHaveTheirAttributes.watch : Watch objectsOfInformationHaveTheirAttributes where read := commValues "objects of information have their attributes"

/-- In the types for N2 information, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `informationTypes`). -/
abbrev neededAttributesOfInformationAreGiven : Rule (CommonValue "needed attributes of information are given") where
  sources := [⟨"29.518", "6.1.6.2.15"⟩, ⟨"29.518", "6.1.6.2.26"⟩, ⟨"29.518", "6.1.6.2.27"⟩, ⟨"29.518", "6.1.6.2.29"⟩, ⟨"29.518", "6.1.6.2.59"⟩, ⟨"29.518", "6.1.6.2.79"⟩, ⟨"29.518", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(neededIn informationTypes x).isEmpty
  demands x := (neededIn informationTypes x).all fun r => x.value.has r.name
  respected := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\",\"smInfo\":{\"pduSessionId\":5}}" }
  broken := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfInformationAreGiven.watch : Watch neededAttributesOfInformationAreGiven where read := commValues "needed attributes of information are given"

/-- In the types for N2 information, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `informationTypes`). -/
abbrev attributesOfInformationStayInTheirCase : Rule (CommonValue "attributes of information stay in their case") where
  sources := [⟨"29.518", "6.1.6.2.79"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(shutOutIn informationTypes x).isEmpty
  demands x := (shutOutIn informationTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "TssInformation", value := readJson "{}", told := [("the N2 information goes from NG-RAN nodes to the TSCTSF", false)] }
  broken := { type := "TssInformation", value := readJson "{\"tssRspPerNgranList\":[{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}}]}", told := [("the N2 information goes from NG-RAN nodes to the TSCTSF", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfInformationStayInTheirCase.watch : Watch attributesOfInformationStayInTheirCase where read := commValues "attributes of information stay in their case"

/-- In the types for N2 information, an attribute with a case of its own may be given in this case (`offered` in `informationTypes`). -/
abbrev attributesOfInformationMayBeGivenInTheirCase : Rule (CommonValue "attributes of information may be given in their case") where
  sources := [⟨"29.518", "6.1.6.2.79"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(offeredIn informationTypes x).isEmpty
  demands x := (offeredIn informationTypes x).any fun r => x.value.has r.name
  respected := { type := "TssInformation", value := readJson "{\"tssRspPerNgranList\":[{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}}]}", told := [("the N2 information goes from NG-RAN nodes to the TSCTSF", true)] }
  broken := { type := "TssInformation", value := readJson "{}", told := [("the N2 information goes from NG-RAN nodes to the TSCTSF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfInformationMayBeGivenInTheirCase.watch : Watch attributesOfInformationMayBeGivenInTheirCase where read := commValues "attributes of information may be given in their case"

/-- In the types for N2 information, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfInformationMayBeGiven : Rule (CommonValue "optional attributes of information may be given") where
  sources := [⟨"29.518", "6.1.6.2.28"⟩, ⟨"29.518", "6.1.6.2.29"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(openIn informationTypes x).isEmpty
  demands x := (openIn informationTypes x).any fun r => x.value.has r.name
  respected := { type := "NrppaInformation", value := readJson "{\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"nrppaPdu\":{\"ngapIeType\":\"NRPPA_PDU\",\"ngapData\":{\"contentId\":\"n2\"}},\"serviceInstanceId\":\"lmf-1\"}" }
  broken := { type := "NrppaInformation", value := readJson "{\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"nrppaPdu\":{\"ngapIeType\":\"NRPPA_PDU\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfInformationMayBeGiven.watch : Watch optionalAttributesOfInformationMayBeGiven where read := commValues "optional attributes of information may be given"

/-- In the types for N2 information, an attribute should be there in each case for which its row recommends it (`wanted` in `informationTypes`). -/
abbrev recommendedAttributesOfInformationAreGiven : Rule (CommonValue "recommended attributes of information are given") where
  sources := [⟨"29.518", "6.1.6.2.29"⟩]
  strength := .should
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(wantedIn informationTypes x).isEmpty
  demands x := (wantedIn informationTypes x).all fun r => x.value.has r.name
  respected := { type := "PwsInformation", value := readJson "{\"messageIdentifier\":1,\"serialNumber\":2,\"pwsContainer\":{\"ngapMessageType\":51,\"ngapData\":{\"contentId\":\"n2\"}},\"sendRanResponse\":true,\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}", told := [(severalBroadcastCentres, true)] }
  broken := { type := "PwsInformation", value := readJson "{\"messageIdentifier\":1,\"serialNumber\":2,\"pwsContainer\":{\"ngapMessageType\":51,\"ngapData\":{\"contentId\":\"n2\"}},\"sendRanResponse\":true}", told := [(severalBroadcastCentres, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfInformationAreGiven.watch : Watch recommendedAttributesOfInformationAreGiven where read := commValues "recommended attributes of information are given"

/-- In the types for N2 information, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `informationTypes`). -/
abbrev attributesOfInformationSayWhatIsKnown : Rule (CommonValue "attributes of information say what is known") where
  sources := [⟨"29.518", "6.1.6.2.15"⟩, ⟨"29.518", "6.1.6.2.26"⟩, ⟨"29.518", "6.1.6.2.27"⟩, ⟨"29.518", "6.1.6.2.28"⟩, ⟨"29.518", "6.1.6.2.29"⟩, ⟨"29.518", "6.1.6.2.53"⟩, ⟨"29.518", "6.1.6.2.59"⟩, ⟨"29.518", "6.1.6.2.76"⟩,
    ⟨"29.518", "6.1.6.2.79"⟩, ⟨"29.518", "6.1.6.2.81"⟩, ⟨"29.518", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf informationTypes && !(knownIn informationTypes x).isEmpty
  demands x := (knownIn informationTypes x).all (givesWhatIsKnown x)
  respected := { type := "N2SmInformation", value := readJson "{\"pduSessionId\":5}", known := [("the PDU session", "5")] }
  broken := { type := "N2SmInformation", value := readJson "{\"pduSessionId\":6}", known := [("the PDU session", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfInformationSayWhatIsKnown.watch : Watch attributesOfInformationSayWhatIsKnown where read := commValues "attributes of information say what is known"

end FiveG.Amf
