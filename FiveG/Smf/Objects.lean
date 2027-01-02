import FiveG.Smf.Service

/-! The structured data types of the PDU session service of the SMF, by groups: messages on SM contexts, messages on PDU sessions at the anchor SMF, QoS flows, and what one SMF gives to another (29.502 6.1.6.2). For each group: the attributes with their types and numbers, those that a condition asks for, recommends or shuts out, those that are left to the sender, and what they say. The rows are in the tables of each type; the sender tells the circumstances that the value itself does not show. -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (shutOutIn wantedIn openIn)
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute)

/-! ## The types for the messages on an SM context, with the two errors that add to Problem Details -/

/-- Every object of the types for the messages on an SM context, with the two errors that add to Problem Details is as its table says (`contextObjects`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfSmContextMessagesHaveTheirAttributes : Rule (CommonValue "objects of sm context messages have their attributes") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩,
    ⟨"29.502", "6.1.6.2.27"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.35"⟩, ⟨"29.502", "6.1.6.2.36"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.45"⟩,
    ⟨"29.502", "6.1.6.2.47"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.60"⟩, ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩, ⟨"29.502", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"RELEASED\",\"cause\":\"REL_DUE_TO_HO\"}" }
  broken := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"GONE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfSmContextMessagesHaveTheirAttributes.watch : Watch objectsOfSmContextMessagesHaveTheirAttributes where read := sessionValues "objects of sm context messages have their attributes"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `contextObjects`). -/
abbrev neededAttributesOfSmContextMessagesAreGiven : Rule (CommonValue "needed attributes of sm context messages are given") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩,
    ⟨"29.502", "6.1.6.2.27"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.35"⟩, ⟨"29.502", "6.1.6.2.36"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.45"⟩,
    ⟨"29.502", "6.1.6.2.47"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.60"⟩, ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩, ⟨"29.502", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(neededIn contextObjects x).isEmpty
  demands x := (neededIn contextObjects x).all fun r => x.value.has r.name
  respected := { type := "DdnFailureSubs", value := readJson "{\"ddnFailureSubsInd\":true,\"ddnFailureSubsInfoList\":[{\"notifyCorrelationId\":\"c1\"}]}" }
  broken := { type := "DdnFailureSubs", value := readJson "{\"ddnFailureSubsInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSmContextMessagesAreGiven.watch : Watch neededAttributesOfSmContextMessagesAreGiven where read := sessionValues "needed attributes of sm context messages are given"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `contextObjects`). -/
abbrev attributesOfSmContextMessagesStayInTheirCase : Rule (CommonValue "attributes of sm context messages stay in their case") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(shutOutIn contextObjects x).isEmpty
  demands x := (shutOutIn contextObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "TargetDnaiInfo", value := readJson "{\"smfSelectionType\":\"CURRENT_PDU_SESSION\"}", told := [(dnaiNoLongerUsed, true)] }
  broken := { type := "TargetDnaiInfo", value := readJson "{\"smfSelectionType\":\"CURRENT_PDU_SESSION\",\"targetDnai\":\"dnai1\"}", told := [(dnaiNoLongerUsed, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmContextMessagesStayInTheirCase.watch : Watch attributesOfSmContextMessagesStayInTheirCase where read := sessionValues "attributes of sm context messages stay in their case"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, an attribute with a case of its own may be given in this case (`offered` in `contextObjects`). -/
abbrev attributesOfSmContextMessagesMayBeGivenInTheirCase : Rule (CommonValue "attributes of sm context messages may be given in their case") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.29"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(offeredIn contextObjects x).isEmpty
  demands x := (offeredIn contextObjects x).any fun r => x.value.has r.name
  respected := { type := "SmContextCreatedData", value := readJson "{\"pduSessionId\":5,\"sNssai\":{\"sst\":1},\"udmGroupId\":\"g1\"}", told := [(epsHandover, true)] }
  broken := { type := "SmContextCreatedData", value := readJson "{\"pduSessionId\":5,\"sNssai\":{\"sst\":1}}", told := [(epsHandover, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmContextMessagesMayBeGivenInTheirCase.watch : Watch attributesOfSmContextMessagesMayBeGivenInTheirCase where read := sessionValues "attributes of sm context messages may be given in their case"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSmContextMessagesMayBeGiven : Rule (CommonValue "optional attributes of sm context messages may be given") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.35"⟩,
    ⟨"29.502", "6.1.6.2.36"⟩, ⟨"29.502", "6.1.6.2.47"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.62"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(openIn contextObjects x).isEmpty
  demands x := (openIn contextObjects x).any fun r => x.value.has r.name
  respected := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"RELEASED\",\"cause\":\"REL_DUE_TO_HO\"}" }
  broken := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"RELEASED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSmContextMessagesMayBeGiven.watch : Watch optionalAttributesOfSmContextMessagesMayBeGiven where read := sessionValues "optional attributes of sm context messages may be given"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, an attribute should be there in each case for which its row recommends it (`wanted` in `contextObjects`). -/
abbrev recommendedAttributesOfSmContextMessagesAreGiven : Rule (CommonValue "recommended attributes of sm context messages are given") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.8"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(wantedIn contextObjects x).isEmpty
  demands x := (wantedIn contextObjects x).all fun r => x.value.has r.name
  respected := { type := "SmContextCreatedData", value := readJson "{\"interPlmnApiRoot\":\"https://smf1.example.com\"}", told := [(interPlmnUri, true)] }
  broken := { type := "SmContextCreatedData", value := readJson "{}", told := [(interPlmnUri, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfSmContextMessagesAreGiven.watch : Watch recommendedAttributesOfSmContextMessagesAreGiven where read := sessionValues "recommended attributes of sm context messages are given"

/-- In the types for the messages on an SM context, with the two errors that add to Problem Details, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `contextObjects`). -/
abbrev attributesOfSmContextMessagesSayWhatIsKnown : Rule (CommonValue "attributes of sm context messages say what is known") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩,
    ⟨"29.502", "6.1.6.2.27"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.35"⟩, ⟨"29.502", "6.1.6.2.36"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.45"⟩,
    ⟨"29.502", "6.1.6.2.47"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.60"⟩, ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩, ⟨"29.502", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf contextObjects && !(knownIn contextObjects x).isEmpty
  demands x := (knownIn contextObjects x).all (givesWhatIsKnown x)
  respected := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"RELEASED\"}", known := [("the status of the resource", "\"RELEASED\"")] }
  broken := { type := "StatusInfo", value := readJson "{\"resourceStatus\":\"UPDATED\"}", known := [("the status of the resource", "\"RELEASED\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSmContextMessagesSayWhatIsKnown.watch : Watch attributesOfSmContextMessagesSayWhatIsKnown where read := sessionValues "attributes of sm context messages say what is known"

/-! ## The types for the messages on a PDU session at the H-SMF or the SMF -/

/-- Every object of the types for the messages on a PDU session at the H-SMF or the SMF is as its table says (`sessionMessageTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfAnchorMessagesHaveTheirAttributes : Rule (CommonValue "objects of anchor messages have their attributes") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩,
    ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.31"⟩, ⟨"29.502", "6.1.6.2.32"⟩, ⟨"29.502", "6.1.6.2.33"⟩, ⟨"29.502", "6.1.6.2.34"⟩,
    ⟨"29.502", "6.1.6.2.37"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.50"⟩, ⟨"29.502", "6.1.6.2.51"⟩, ⟨"29.502", "6.1.6.2.53"⟩, ⟨"29.502", "6.1.6.2.54"⟩, ⟨"29.502", "6.1.6.2.56"⟩,
    ⟨"29.502", "6.1.6.2.57"⟩, ⟨"29.502", "6.1.6.2.58"⟩, ⟨"29.502", "6.1.6.2.59"⟩, ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.66"⟩, ⟨"29.502", "6.1.6.2.71"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "RedundantPduSessionInformation", value := readJson "{\"rsn\":\"V1\",\"pduSessionPairId\":7}" }
  broken := { type := "RedundantPduSessionInformation", value := readJson "{\"rsn\":\"V1\",\"pduSessionPairId\":256}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfAnchorMessagesHaveTheirAttributes.watch : Watch objectsOfAnchorMessagesHaveTheirAttributes where read := sessionValues "objects of anchor messages have their attributes"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `sessionMessageTypes`). -/
abbrev neededAttributesOfAnchorMessagesAreGiven : Rule (CommonValue "needed attributes of anchor messages are given") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩,
    ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.31"⟩, ⟨"29.502", "6.1.6.2.37"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.50"⟩,
    ⟨"29.502", "6.1.6.2.53"⟩, ⟨"29.502", "6.1.6.2.56"⟩, ⟨"29.502", "6.1.6.2.57"⟩, ⟨"29.502", "6.1.6.2.58"⟩, ⟨"29.502", "6.1.6.2.59"⟩, ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.71"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(neededIn sessionMessageTypes x).isEmpty
  demands x := (neededIn sessionMessageTypes x).all fun r => x.value.has r.name
  respected := { type := "SecurityResult", value := readJson "{\"integrityProtectionResult\":\"PERFORMED\"}", told := [(isAvailable "integrityProtectionResult", true)] }
  broken := { type := "SecurityResult", value := readJson "{}", told := [(isAvailable "integrityProtectionResult", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfAnchorMessagesAreGiven.watch : Watch neededAttributesOfAnchorMessagesAreGiven where read := sessionValues "needed attributes of anchor messages are given"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `sessionMessageTypes`). -/
abbrev attributesOfAnchorMessagesStayInTheirCase : Rule (CommonValue "attributes of anchor messages stay in their case") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩,
    ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(shutOutIn sessionMessageTypes x).isEmpty
  demands x := (shutOutIn sessionMessageTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "ReleasedData", value := readJson "{}", told := [(n4ToSend, false)] }
  broken := { type := "ReleasedData", value := readJson "{\"n4Info\":{\"n4MessageType\":\"PFCP_SES_MOD_REQ\",\"n4MessagePayload\":{\"contentId\":\"n4\"}}}", told := [(n4ToSend, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAnchorMessagesStayInTheirCase.watch : Watch attributesOfAnchorMessagesStayInTheirCase where read := sessionValues "attributes of anchor messages stay in their case"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, an attribute with a case of its own may be given in this case (`offered` in `sessionMessageTypes`). -/
abbrev attributesOfAnchorMessagesMayBeGivenInTheirCase : Rule (CommonValue "attributes of anchor messages may be given in their case") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩,
    ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.54"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(offeredIn sessionMessageTypes x).isEmpty
  demands x := (offeredIn sessionMessageTypes x).any fun r => x.value.has r.name
  respected := { type := "ReleasedData", value := readJson "{\"n4Info\":{\"n4MessageType\":\"PFCP_SES_MOD_REQ\",\"n4MessagePayload\":{\"contentId\":\"n4\"}}}", told := [(n4ToSend, true)] }
  broken := { type := "ReleasedData", value := readJson "{}", told := [(n4ToSend, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAnchorMessagesMayBeGivenInTheirCase.watch : Watch attributesOfAnchorMessagesMayBeGivenInTheirCase where read := sessionValues "attributes of anchor messages may be given in their case"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfAnchorMessagesMayBeGiven : Rule (CommonValue "optional attributes of anchor messages may be given") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩,
    ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.31"⟩, ⟨"29.502", "6.1.6.2.37"⟩, ⟨"29.502", "6.1.6.2.50"⟩, ⟨"29.502", "6.1.6.2.54"⟩,
    ⟨"29.502", "6.1.6.2.66"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(openIn sessionMessageTypes x).isEmpty
  demands x := (openIn sessionMessageTypes x).any fun r => x.value.has r.name
  respected := { type := "RedundantPduSessionInformation", value := readJson "{\"rsn\":\"V1\",\"pduSessionPairId\":7}" }
  broken := { type := "RedundantPduSessionInformation", value := readJson "{\"rsn\":\"V1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfAnchorMessagesMayBeGiven.watch : Watch optionalAttributesOfAnchorMessagesMayBeGiven where read := sessionValues "optional attributes of anchor messages may be given"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, an attribute should be there in each case for which its row recommends it (`wanted` in `sessionMessageTypes`). -/
abbrev recommendedAttributesOfAnchorMessagesAreGiven : Rule (CommonValue "recommended attributes of anchor messages are given") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.17"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(wantedIn sessionMessageTypes x).isEmpty
  demands x := (wantedIn sessionMessageTypes x).all fun r => x.value.has r.name
  respected := { type := "HsmfUpdatedData", value := readJson "{\"interPlmnApiRoot\":\"https://smf2.example.com\",\"intraPlmnApiRoot\":\"https://smf2.example.com\"}", told := [(rootChanged, true)] }
  broken := { type := "HsmfUpdatedData", value := readJson "{}", told := [(rootChanged, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfAnchorMessagesAreGiven.watch : Watch recommendedAttributesOfAnchorMessagesAreGiven where read := sessionValues "recommended attributes of anchor messages are given"

/-- In the types for the messages on a PDU session at the H-SMF or the SMF, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `sessionMessageTypes`). -/
abbrev attributesOfAnchorMessagesSayWhatIsKnown : Rule (CommonValue "attributes of anchor messages say what is known") where
  sources := [⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.15"⟩,
    ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.31"⟩, ⟨"29.502", "6.1.6.2.32"⟩, ⟨"29.502", "6.1.6.2.33"⟩, ⟨"29.502", "6.1.6.2.34"⟩,
    ⟨"29.502", "6.1.6.2.37"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.50"⟩, ⟨"29.502", "6.1.6.2.51"⟩, ⟨"29.502", "6.1.6.2.53"⟩, ⟨"29.502", "6.1.6.2.54"⟩, ⟨"29.502", "6.1.6.2.56"⟩,
    ⟨"29.502", "6.1.6.2.57"⟩, ⟨"29.502", "6.1.6.2.58"⟩, ⟨"29.502", "6.1.6.2.59"⟩, ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.66"⟩, ⟨"29.502", "6.1.6.2.71"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionMessageTypes && !(knownIn sessionMessageTypes x).isEmpty
  demands x := (knownIn sessionMessageTypes x).all (givesWhatIsKnown x)
  respected := { type := "EbiArpMapping", value := readJson "{\"epsBearerId\":5,\"arp\":{\"priorityLevel\":1,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}}", known := [("the EPS bearer identity", "5")] }
  broken := { type := "EbiArpMapping", value := readJson "{\"epsBearerId\":6,\"arp\":{\"priorityLevel\":1,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}}", known := [("the EPS bearer identity", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAnchorMessagesSayWhatIsKnown.watch : Watch attributesOfAnchorMessagesSayWhatIsKnown where read := sessionValues "attributes of anchor messages say what is known"

/-! ## The types for the QoS flows -/

/-- Every object of the types for the QoS flows is as its table says (`flowItemTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfFlowItemsHaveTheirAttributes : Rule (CommonValue "objects of flow items have their attributes") where
  sources := [⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.21"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.24"⟩,
    ⟨"29.502", "6.1.6.2.61"⟩, ⟨"29.502", "6.1.6.2.67"⟩, ⟨"29.502", "6.1.6.2.75"⟩, ⟨"29.502", "6.1.6.2.76"⟩, ⟨"29.502", "6.1.6.2.77"⟩, ⟨"29.502", "6.1.6.2.78"⟩, ⟨"29.502", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "EcnMarkingCongestionInfoStatus", value := readJson "{\"qfi\":5,\"activationStatus\":\"ACTIVE\"}" }
  broken := { type := "EcnMarkingCongestionInfoStatus", value := readJson "{\"qfi\":64,\"activationStatus\":\"ACTIVE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfFlowItemsHaveTheirAttributes.watch : Watch objectsOfFlowItemsHaveTheirAttributes where read := sessionValues "objects of flow items have their attributes"

/-- In the types for the QoS flows, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `flowItemTypes`). -/
abbrev neededAttributesOfFlowItemsAreGiven : Rule (CommonValue "needed attributes of flow items are given") where
  sources := [⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.24"⟩, ⟨"29.502", "6.1.6.2.61"⟩, ⟨"29.502", "6.1.6.2.75"⟩,
    ⟨"29.502", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(neededIn flowItemTypes x).isEmpty
  demands x := (neededIn flowItemTypes x).all fun r => x.value.has r.name
  respected := { type := "AvailableBitrateMonitoringRequest", value := readJson "{\"availBitrateReq\":\"UL\",\"availBitrateUlThrs\":[\"10 Mbps\"]}" }
  broken := { type := "AvailableBitrateMonitoringRequest", value := readJson "{\"availBitrateReq\":\"UL\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfFlowItemsAreGiven.watch : Watch neededAttributesOfFlowItemsAreGiven where read := sessionValues "needed attributes of flow items are given"

/-- In the types for the QoS flows, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `flowItemTypes`). -/
abbrev attributesOfFlowItemsStayInTheirCase : Rule (CommonValue "attributes of flow items stay in their case") where
  sources := [⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.24"⟩, ⟨"29.502", "6.1.6.2.61"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(shutOutIn flowItemTypes x).isEmpty
  demands x := (shutOutIn flowItemTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "QosFlowItem", value := readJson "{\"qfi\":5,\"nullQoSProfileIndex\":true}" }
  broken := { type := "QosFlowItem", value := readJson "{\"qfi\":5,\"nullQoSProfileIndex\":true,\"currentQosProfileIndex\":2}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfFlowItemsStayInTheirCase.watch : Watch attributesOfFlowItemsStayInTheirCase where read := sessionValues "attributes of flow items stay in their case"

/-- In the types for the QoS flows, an attribute with a case of its own may be given in this case (`offered` in `flowItemTypes`). -/
abbrev attributesOfFlowItemsMayBeGivenInTheirCase : Rule (CommonValue "attributes of flow items may be given in their case") where
  sources := [⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.61"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(offeredIn flowItemTypes x).isEmpty
  demands x := (offeredIn flowItemTypes x).any fun r => x.value.has r.name
  respected := { type := "QosFlowSetupItem", value := readJson "{\"qfi\":5,\"qosRules\":\"\",\"associatedAnType\":\"3GPP\"}", told := [(maSession, true)] }
  broken := { type := "QosFlowSetupItem", value := readJson "{\"qfi\":5,\"qosRules\":\"\"}", told := [(maSession, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfFlowItemsMayBeGivenInTheirCase.watch : Watch attributesOfFlowItemsMayBeGivenInTheirCase where read := sessionValues "attributes of flow items may be given in their case"

/-- In the types for the QoS flows, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfFlowItemsMayBeGiven : Rule (CommonValue "optional attributes of flow items may be given") where
  sources := [⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.21"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.24"⟩,
    ⟨"29.502", "6.1.6.2.61"⟩, ⟨"29.502", "6.1.6.2.77"⟩, ⟨"29.502", "6.1.6.2.78"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(openIn flowItemTypes x).isEmpty
  demands x := (openIn flowItemTypes x).any fun r => x.value.has r.name
  respected := { type := "QosFlowItem", value := readJson "{\"qfi\":5,\"cause\":\"5G_AN_NOT_RESPONDING\"}" }
  broken := { type := "QosFlowItem", value := readJson "{\"qfi\":5}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfFlowItemsMayBeGiven.watch : Watch optionalAttributesOfFlowItemsMayBeGiven where read := sessionValues "optional attributes of flow items may be given"

/-- In the types for the QoS flows, an attribute should be there in each case for which its row recommends it (`wanted` in `flowItemTypes`). -/
abbrev recommendedAttributesOfFlowItemsAreGiven : Rule (CommonValue "recommended attributes of flow items are given") where
  sources := [⟨"29.502", "6.1.6.2.22"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(wantedIn flowItemTypes x).isEmpty
  demands x := (wantedIn flowItemTypes x).all fun r => x.value.has r.name
  respected := { type := "QosFlowProfile", value := readJson "{\"5qi\":9,\"qosRepPeriod\":30}", told := [("the monitoring of the QoS is required", true)] }
  broken := { type := "QosFlowProfile", value := readJson "{\"5qi\":9}", told := [("the monitoring of the QoS is required", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfFlowItemsAreGiven.watch : Watch recommendedAttributesOfFlowItemsAreGiven where read := sessionValues "recommended attributes of flow items are given"

/-- In the types for the QoS flows, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `flowItemTypes`). -/
abbrev attributesOfFlowItemsSayWhatIsKnown : Rule (CommonValue "attributes of flow items say what is known") where
  sources := [⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.21"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.24"⟩,
    ⟨"29.502", "6.1.6.2.61"⟩, ⟨"29.502", "6.1.6.2.67"⟩, ⟨"29.502", "6.1.6.2.75"⟩, ⟨"29.502", "6.1.6.2.76"⟩, ⟨"29.502", "6.1.6.2.77"⟩, ⟨"29.502", "6.1.6.2.78"⟩, ⟨"29.502", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf flowItemTypes && !(knownIn flowItemTypes x).isEmpty
  demands x := (knownIn flowItemTypes x).all (givesWhatIsKnown x)
  respected := { type := "QosFlowItem", value := readJson "{\"qfi\":5}", known := [("the QoS flow", "5")] }
  broken := { type := "QosFlowItem", value := readJson "{\"qfi\":6}", known := [("the QoS flow", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfFlowItemsSayWhatIsKnown.watch : Watch attributesOfFlowItemsSayWhatIsKnown where read := sessionValues "attributes of flow items say what is known"

/-! ## The types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge -/

/-- Every object of the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge is as its table says (`smfContextTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfTransferredContextsHaveTheirAttributes : Rule (CommonValue "objects of transferred contexts have their attributes") where
  sources := [⟨"29.502", "6.1.6.2.28"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.41"⟩, ⟨"29.502", "6.1.6.2.42"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.44"⟩, ⟨"29.502", "6.1.6.2.48"⟩,
    ⟨"29.502", "6.1.6.2.49"⟩, ⟨"29.502", "6.1.6.2.65"⟩, ⟨"29.502", "6.1.6.2.69"⟩, ⟨"29.502", "6.1.6.2.70"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.74"⟩,
    ⟨"29.502", "6.1.6.2.79"⟩, ⟨"29.502", "6.1.6.2.80"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD60076\"}" }
  broken := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD6007\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfTransferredContextsHaveTheirAttributes.watch : Watch objectsOfTransferredContextsHaveTheirAttributes where read := sessionValues "objects of transferred contexts have their attributes"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `smfContextTypes`). -/
abbrev neededAttributesOfTransferredContextsAreGiven : Rule (CommonValue "needed attributes of transferred contexts are given") where
  sources := [⟨"29.502", "6.1.6.2.28"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.41"⟩, ⟨"29.502", "6.1.6.2.42"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.44"⟩, ⟨"29.502", "6.1.6.2.49"⟩,
    ⟨"29.502", "6.1.6.2.69"⟩, ⟨"29.502", "6.1.6.2.70"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.74"⟩, ⟨"29.502", "6.1.6.2.79"⟩, ⟨"29.502", "6.1.6.2.80"⟩,
    ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(neededIn smfContextTypes x).isEmpty
  demands x := (neededIn smfContextTypes x).all fun r => x.value.has r.name
  respected := { type := "EasInfoToRefresh", value := readJson "{\"fqdnList\":[\"edge.example.com\"]}", told := [(isAvailable "fqdnList", true)] }
  broken := { type := "EasInfoToRefresh", value := readJson "{}", told := [(isAvailable "fqdnList", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfTransferredContextsAreGiven.watch : Watch neededAttributesOfTransferredContextsAreGiven where read := sessionValues "needed attributes of transferred contexts are given"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `smfContextTypes`). -/
abbrev attributesOfTransferredContextsStayInTheirCase : Rule (CommonValue "attributes of transferred contexts stay in their case") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.44"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.80"⟩, ⟨"29.502", "6.1.6.2.81"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(shutOutIn smfContextTypes x).isEmpty
  demands x := (shutOutIn smfContextTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "IndirectDataForwardingTunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD60076\",\"drbId\":4}" }
  broken := { type := "IndirectDataForwardingTunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD60076\",\"drbId\":4,\"additionalTnlNb\":1}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransferredContextsStayInTheirCase.watch : Watch attributesOfTransferredContextsStayInTheirCase where read := sessionValues "attributes of transferred contexts stay in their case"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, an attribute with a case of its own may be given in this case (`offered` in `smfContextTypes`). -/
abbrev attributesOfTransferredContextsMayBeGivenInTheirCase : Rule (CommonValue "attributes of transferred contexts may be given in their case") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.80"⟩, ⟨"29.502", "6.1.6.2.81"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(offeredIn smfContextTypes x).isEmpty
  demands x := (offeredIn smfContextTypes x).any fun r => x.value.has r.name
  respected := { type := "HrsboInfoFromVplmn", value := readJson "{\"localDnsAddr\":{\"ipv4Addr\":\"198.51.100.9\"}}", told := [(viaLocalDns, true)] }
  broken := { type := "HrsboInfoFromVplmn", value := readJson "{}", told := [(viaLocalDns, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransferredContextsMayBeGivenInTheirCase.watch : Watch attributesOfTransferredContextsMayBeGivenInTheirCase where read := sessionValues "attributes of transferred contexts may be given in their case"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfTransferredContextsMayBeGiven : Rule (CommonValue "optional attributes of transferred contexts may be given") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.41"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.48"⟩, ⟨"29.502", "6.1.6.2.49"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩,
    ⟨"29.502", "6.1.6.2.80"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(openIn smfContextTypes x).isEmpty
  demands x := (openIn smfContextTypes x).any fun r => x.value.has r.name
  respected := { type := "UlclBpInformation", value := readJson "{\"upfEvents\":[\"QOS_MONITORING\"]}" }
  broken := { type := "UlclBpInformation", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfTransferredContextsMayBeGiven.watch : Watch optionalAttributesOfTransferredContextsMayBeGiven where read := sessionValues "optional attributes of transferred contexts may be given"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, an attribute should be there in each case for which its row recommends it (`wanted` in `smfContextTypes`). -/
abbrev recommendedAttributesOfTransferredContextsAreGiven : Rule (CommonValue "recommended attributes of transferred contexts are given") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩]
  strength := .should
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(wantedIn smfContextTypes x).isEmpty
  demands x := (wantedIn smfContextTypes x).all fun r => x.value.has r.name
  respected := { type := "SmContext", value := readJson "{\"pduSessionId\":5,\"dnn\":\"internet\",\"sNssai\":{\"sst\":1},\"pduSessionType\":\"IPV4\",\"sessionAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"20 Mbps\"},\"qosFlowsList\":[{\"qfi\":1,\"qosRules\":\"\"}],\"pendingUpdateInfoList\":[\"UE_LOCATION\"]}", told := [("the anchor SMF had sent the changes that need not be told at once", true)] }
  broken := { type := "SmContext", value := readJson "{\"pduSessionId\":5,\"dnn\":\"internet\",\"sNssai\":{\"sst\":1},\"pduSessionType\":\"IPV4\",\"sessionAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"20 Mbps\"},\"qosFlowsList\":[{\"qfi\":1,\"qosRules\":\"\"}]}", told := [("the anchor SMF had sent the changes that need not be told at once", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfTransferredContextsAreGiven.watch : Watch recommendedAttributesOfTransferredContextsAreGiven where read := sessionValues "recommended attributes of transferred contexts are given"

/-- In the types for the SM context that goes from one SMF to another, the tunnels, the N4 information and the edge, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `smfContextTypes`). -/
abbrev attributesOfTransferredContextsSayWhatIsKnown : Rule (CommonValue "attributes of transferred contexts say what is known") where
  sources := [⟨"29.502", "6.1.6.2.28"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.41"⟩, ⟨"29.502", "6.1.6.2.42"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.44"⟩, ⟨"29.502", "6.1.6.2.48"⟩,
    ⟨"29.502", "6.1.6.2.49"⟩, ⟨"29.502", "6.1.6.2.65"⟩, ⟨"29.502", "6.1.6.2.69"⟩, ⟨"29.502", "6.1.6.2.70"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.74"⟩,
    ⟨"29.502", "6.1.6.2.79"⟩, ⟨"29.502", "6.1.6.2.80"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf smfContextTypes && !(knownIn smfContextTypes x).isEmpty
  demands x := (knownIn smfContextTypes x).all (givesWhatIsKnown x)
  respected := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD60076\"}", known := [("the TEID of the tunnel", "\"5BD60076\"")] }
  broken := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"00000001\"}", known := [("the TEID of the tunnel", "\"5BD60076\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfTransferredContextsSayWhatIsKnown.watch : Watch attributesOfTransferredContextsSayWhatIsKnown where read := sessionValues "attributes of transferred contexts say what is known"

/-! ## Flags that are true when they are called for -/

/-- The flags that are not only there but true in each case for which their rows call for them: the types, and the flag. -/
def trueWhenNeeded : List (String × String) := [
    ("SmContextReleaseData", "vsmfReleaseOnly"), ("SmContextReleaseData", "ismfReleaseOnly"), ("StatusInfo", "remoteError"), ("ExemptionInd", "dnnCongestion"), ("ExemptionInd", "snssaiOnlyCongestion"),
    ("ExemptionInd", "snssaiDnnCongestion"), ("ProblemDetailsAddInfo", "remoteError"), ("SmContextUpdateData", "anTypeCanBeChanged"), ("PduSessionCreateData", "alwaysOnRequested"),
    ("PduSessionCreatedData", "smallDataRateControlEnabled"), ("PduSessionCreatedData", "nspuSupportInd"), ("HsmfUpdateData", "alwaysOnRequested"), ("HsmfUpdateData", "anTypeCanBeChanged"),
    ("RetrieveData", "smallDataRateStatusReq"), ("QosMonitoringInfo", "qosMonitoringInd"), ("AnchorSmfFeatures", "psetrSupportInd"), ("QosFlowItem", "nullQoSProfileIndex"), ("QosFlowNotifyItem", "nullQoSProfileIndex"),
    ("SmContext", "nspuSupportInd"), ("SmContext", "dlsetSupportInd"), ("SmContext", "n9fscSupportInd"), ("SmContextUpdateData", "failedToBeSwitched")]

/-- A flag of this list is true, and not only there, in each case for which its row calls for it (`needed` of the row, `trueWhenNeeded`). -/
abbrev neededFlagsSayTrue : Rule (CommonValue "needed flags say true") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.18"⟩, ⟨"29.502", "6.1.6.2.24"⟩,
    ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.56"⟩, ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩,
    ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.71"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (neededIn sessionObjects x).any fun r => trueWhenNeeded.contains (x.type, r.name)
  demands x := (neededIn sessionObjects x).all fun r => !trueWhenNeeded.contains (x.type, r.name) || x.text r.name == "true"
  respected := { type := "QosMonitoringInfo", value := readJson "{\"qosMonitoringInd\":true}", told := [(accumulated, true)] }
  broken := { type := "QosMonitoringInfo", value := readJson "{\"qosMonitoringInd\":false}", told := [(accumulated, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededFlagsSayTrue.watch : Watch neededFlagsSayTrue where read := sessionValues "needed flags say true"

end FiveG.Smf
