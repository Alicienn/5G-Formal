import FiveG.CommonData.Readings

/-! The structured types about the IMS, its data channels, its events and its callers (29.571 5.11.4), and what their receivers do. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the types about IMS media and data channels is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`channelTypes`). An object may have more attributes than these. -/
abbrev channelObjectsHaveTheirAttributes : Rule (CommonValue "channel objects have their attributes") where
  sources := [⟨"29.571", "5.11.4.1"⟩, ⟨"29.571", "5.11.4.2"⟩, ⟨"29.571", "5.11.4.3"⟩, ⟨"29.571", "5.11.4.4"⟩, ⟨"29.571", "5.11.4.5"⟩, ⟨"29.571", "5.11.4.6"⟩, ⟨"29.571", "5.11.4.7"⟩, ⟨"29.571", "5.11.4.24"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes
  demands x := fitsType x.type x.value
  respected := { type := "DcStream", value := readJson "{\"streamId\":1000}" }
  broken := { type := "DcStream", value := readJson "{\"streamId\":65536}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelObjectsHaveTheirAttributes.watch : Watch channelObjectsHaveTheirAttributes where read := commonValues "channel objects have their attributes"

/-- The object with an event of the table in place of its event, if this is a text that is not empty: the events of the IMS are open, so an event that the table does not have is no fault of form. -/
def withListedEvent : Json → Json
  | .object l => .object (l.map fun (n, v) => (n, match v with
    | .string s => if (n == "imsEvent" || n == "imsevent") && s != "" then .string "ADC_RELEASE" else v
    | _ => v))
  | j => j

/-- Every object of the types about IMS events is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`imsEventTypes`). An object may have more attributes than these, and its event may be one that the table of events does not have (`withListedEvent`). -/
abbrev imsEventObjectsHaveTheirAttributes : Rule (CommonValue "ims event objects have their attributes") where
  sources := [⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩, ⟨"29.571", "5.11.4.10"⟩, ⟨"29.571", "5.11.4.11"⟩, ⟨"29.571", "5.11.4.12"⟩, ⟨"29.571", "5.11.4.13"⟩, ⟨"29.571", "5.11.4.14"⟩, ⟨"29.571", "5.11.4.15"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes
  demands x := fitsType x.type (withListedEvent x.value)
  respected := { type := "ImsEventFilter", value := readJson "{\"callingId\":\"sip:bob@ims.a1.org\"}" }
  broken := { type := "ImsEventFilter", value := readJson "{\"callingId\":\"tel:0123456\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsEventObjectsHaveTheirAttributes.watch : Watch imsEventObjectsHaveTheirAttributes where read := commonValues "ims event objects have their attributes"

/-- Every object of the types that describe a caller is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`callerTypes`). An object may have more attributes than these. -/
abbrev callerObjectsHaveTheirAttributes : Rule (CommonValue "caller objects have their attributes") where
  sources := [⟨"29.571", "5.11.4.16"⟩, ⟨"29.571", "5.11.4.17"⟩, ⟨"29.571", "5.11.4.18"⟩, ⟨"29.571", "5.11.4.19"⟩, ⟨"29.571", "5.11.4.20"⟩, ⟨"29.571", "5.11.4.21"⟩, ⟨"29.571", "5.11.4.22"⟩, ⟨"29.571", "5.11.4.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf callerTypes
  demands x := fitsType x.type x.value
  respected := { type := "IdentificationProperties", value := readJson "{\"fns\":[\"Bob\"]}" }
  broken := { type := "IdentificationProperties", value := readJson "{\"fns\":[]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callerObjectsHaveTheirAttributes.watch : Watch callerObjectsHaveTheirAttributes where read := commonValues "caller objects have their attributes"

/-- In the types about IMS media and data channels, a conditional attribute is there in each case where its row calls for it (`needed` in `channelTypes`). -/
abbrev secureChannelAttributesAreGiven : Rule (CommonValue "secure channel attributes are given") where
  sources := [⟨"29.571", "5.11.4.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9,\"fingerprint\":\"SHA-256 0A:1B:2C:3D\",\"fingerprints\":[\"SHA-256 0A:1B:2C:3D\"]}", told := [("the connection uses DTLS", true)] }
  broken := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9,\"fingerprint\":\"SHA-256 0A:1B:2C:3D\"}", told := [("the connection uses DTLS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secureChannelAttributesAreGiven.watch : Watch secureChannelAttributesAreGiven where read := commonValues "secure channel attributes are given"

/-- In the types about IMS events, a conditional attribute is there in each case where its row calls for it (`needed` in `imsEventTypes`). -/
abbrev expiryIsGivenWhenThePolicyAsks : Rule (CommonValue "expiry is given when the policy asks") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "ImsReportingOptions", value := readJson "{\"expiry\":\"2027-01-02T00:00:00Z\"}", told := [("the value stands in a response to a subscription", true), ("the policy of the operator makes the IMS AS give an expiry time", true)] }
  broken := { type := "ImsReportingOptions", value := readJson "{}", told := [("the value stands in a response to a subscription", true), ("the policy of the operator makes the IMS AS give an expiry time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryIsGivenWhenThePolicyAsks.watch : Watch expiryIsGivenWhenThePolicyAsks where read := commonValues "expiry is given when the policy asks"

/-- In the types about IMS media and data channels, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `channelTypes`). -/
abbrev securitySetupIsForDtls : Rule (CommonValue "security setup is for dtls") where
  sources := [⟨"29.571", "5.11.4.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9}", told := [("the connection uses DTLS", false)] }
  broken := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9,\"securitySetup\":\"ACTIVE\"}", told := [("the connection uses DTLS", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securitySetupIsForDtls.watch : Watch securitySetupIsForDtls where read := commonValues "security setup is for dtls"

/-- In the types about IMS events, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `imsEventTypes`). -/
abbrev oneTimeReportIsAnImmediateOne : Rule (CommonValue "one time report is an immediate one") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "ImsReportingOptions", value := readJson "{}", told := [("an immediate report is requested", false)] }
  broken := { type := "ImsReportingOptions", value := readJson "{\"oneTimeReport\":true}", told := [("an immediate report is requested", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTimeReportIsAnImmediateOne.watch : Watch oneTimeReportIsAnImmediateOne where read := commonValues "one time report is an immediate one"

/-- In the types about IMS media and data channels, an attribute with a case of its own may be given in this case (`offered` in `channelTypes`). -/
abbrev securitySetupMayBeGivenForDtls : Rule (CommonValue "security setup may be given for dtls") where
  sources := [⟨"29.571", "5.11.4.7"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9,\"fingerprint\":\"SHA-256 0A:1B:2C:3D\",\"fingerprints\":[\"SHA-256 0A:1B:2C:3D\"],\"securitySetup\":\"ACTIVE\"}", told := [("the connection uses DTLS", true)] }
  broken := { type := "MdcEndpoint", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"portNumber\":9,\"fingerprint\":\"SHA-256 0A:1B:2C:3D\",\"fingerprints\":[\"SHA-256 0A:1B:2C:3D\"]}", told := [("the connection uses DTLS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securitySetupMayBeGivenForDtls.watch : Watch securitySetupMayBeGivenForDtls where read := commonValues "security setup may be given for dtls"

/-- In the types about IMS events, an attribute with a case of its own may be given in this case (`offered` in `imsEventTypes`). -/
abbrev oneReportMayBeAskedFor : Rule (CommonValue "one report may be asked for") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "ImsReportingOptions", value := readJson "{\"oneTimeReport\":true}", told := [("an immediate report is requested", true)] }
  broken := { type := "ImsReportingOptions", value := readJson "{}", told := [("an immediate report is requested", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneReportMayBeAskedFor.watch : Watch oneReportMayBeAskedFor where read := commonValues "one report may be asked for"

/-- In the types about IMS media and data channels, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalChannelAttributesMayBeGiven : Rule (CommonValue "optional channel attributes may be given") where
  sources := [⟨"29.571", "5.11.4.1"⟩, ⟨"29.571", "5.11.4.2"⟩, ⟨"29.571", "5.11.4.5"⟩, ⟨"29.571", "5.11.4.6"⟩, ⟨"29.571", "5.11.4.24"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "DcEndpoint", value := readJson "{\"sctpPort\":5000}" }
  broken := { type := "DcEndpoint", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalChannelAttributesMayBeGiven.watch : Watch optionalChannelAttributesMayBeGiven where read := commonValues "optional channel attributes may be given"

/-- In the types about IMS events, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalImsEventAttributesMayBeGiven : Rule (CommonValue "optional ims event attributes may be given") where
  sources := [⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩, ⟨"29.571", "5.11.4.10"⟩, ⟨"29.571", "5.11.4.11"⟩, ⟨"29.571", "5.11.4.12"⟩, ⟨"29.571", "5.11.4.13"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "ImsEventFilter", value := readJson "{\"sessionId\":\"a\"}" }
  broken := { type := "ImsEventFilter", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalImsEventAttributesMayBeGiven.watch : Watch optionalImsEventAttributesMayBeGiven where read := commonValues "optional ims event attributes may be given"

/-- In the types that describe a caller, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalCallerAttributesMayBeGiven : Rule (CommonValue "optional caller attributes may be given") where
  sources := [⟨"29.571", "5.11.4.16"⟩, ⟨"29.571", "5.11.4.17"⟩, ⟨"29.571", "5.11.4.18"⟩, ⟨"29.571", "5.11.4.19"⟩, ⟨"29.571", "5.11.4.20"⟩, ⟨"29.571", "5.11.4.21"⟩, ⟨"29.571", "5.11.4.22"⟩, ⟨"29.571", "5.11.4.23"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf callerTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "GeographicalProperties", value := readJson "{\"tzs\":[\"Europe/Rome\"]}" }
  broken := { type := "GeographicalProperties", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalCallerAttributesMayBeGiven.watch : Watch optionalCallerAttributesMayBeGiven where read := commonValues "optional caller attributes may be given"

/-- In the types about IMS media and data channels, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, one with another, or one according to the value of another (the bonds of `channelTypes`). -/
abbrev oneLimitOfTransmissionAtMost : Rule (CommonValue "one limit of transmission at most") where
  sources := [⟨"29.571", "5.11.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "DcStream", value := readJson "{\"streamId\":1000,\"maxRetry\":3}" }
  broken := { type := "DcStream", value := readJson "{\"streamId\":1000,\"maxRetry\":3,\"maxTime\":100}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneLimitOfTransmissionAtMost.watch : Watch oneLimitOfTransmissionAtMost where read := commonValues "one limit of transmission at most"

/-- In the types about IMS events, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, one with another, or one according to the value of another (the bonds of `imsEventTypes`). An ImsEventReport always has its event, under the name imsEvent: the OpenAPI annex requires it, and wins over the table, which writes imsevent. -/
abbrev imsEventAttributesAgree : Rule (CommonValue "ims event attributes agree") where
  sources := [⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.12"⟩, ⟨"29.571", "5.11.4.14"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(bondsOf x.type).isEmpty
  demands x := if x.type == "ImsEventReport" then textIn x.value "imsEvent" != "" else (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "ImsReportingOptions", value := readJson "{\"reportMode\":\"PERIODIC\",\"reportPeriod\":60,\"maxNumOfReports\":5}" }
  broken := { type := "ImsReportingOptions", value := readJson "{\"reportMode\":\"PERIODIC\",\"reportPeriod\":60}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsEventAttributesAgree.watch : Watch imsEventAttributesAgree where read := commonValues "ims event attributes agree"

/-- In the types about IMS media and data channels, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `channelTypes`). -/
abbrev channelAttributesSayWhatIsKnown : Rule (CommonValue "channel attributes say what is known") where
  sources := [⟨"29.571", "5.11.4.1"⟩, ⟨"29.571", "5.11.4.2"⟩, ⟨"29.571", "5.11.4.3"⟩, ⟨"29.571", "5.11.4.4"⟩, ⟨"29.571", "5.11.4.5"⟩, ⟨"29.571", "5.11.4.6"⟩, ⟨"29.571", "5.11.4.7"⟩, ⟨"29.571", "5.11.4.24"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf channelTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "AudioVideoMedia", value := readJson "{\"transportProto\":\"RTP/AVP\",\"fmt\":96}", known := [("format in the m line of the SDP", "96")] }
  broken := { type := "AudioVideoMedia", value := readJson "{\"transportProto\":\"RTP/AVP\",\"fmt\":97}", known := [("format in the m line of the SDP", "96")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelAttributesSayWhatIsKnown.watch : Watch channelAttributesSayWhatIsKnown where read := commonValues "channel attributes say what is known"

/-- In the types about IMS events, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `imsEventTypes`). -/
abbrev imsEventAttributesSayWhatIsKnown : Rule (CommonValue "ims event attributes say what is known") where
  sources := [⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩, ⟨"29.571", "5.11.4.10"⟩, ⟨"29.571", "5.11.4.11"⟩, ⟨"29.571", "5.11.4.12"⟩, ⟨"29.571", "5.11.4.13"⟩, ⟨"29.571", "5.11.4.14"⟩, ⟨"29.571", "5.11.4.15"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf imsEventTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "ImsEventFilter", value := readJson "{\"sessionId\":\"a\"}", known := [("the IMS session", "\"a\"")] }
  broken := { type := "ImsEventFilter", value := readJson "{\"sessionId\":\"b\"}", known := [("the IMS session", "\"a\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsEventAttributesSayWhatIsKnown.watch : Watch imsEventAttributesSayWhatIsKnown where read := commonValues "ims event attributes say what is known"

/-- In the types that describe a caller, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `callerTypes`). -/
abbrev callerAttributesSayWhatIsKnown : Rule (CommonValue "caller attributes say what is known") where
  sources := [⟨"29.571", "5.11.4.16"⟩, ⟨"29.571", "5.11.4.17"⟩, ⟨"29.571", "5.11.4.18"⟩, ⟨"29.571", "5.11.4.19"⟩, ⟨"29.571", "5.11.4.20"⟩, ⟨"29.571", "5.11.4.21"⟩, ⟨"29.571", "5.11.4.22"⟩, ⟨"29.571", "5.11.4.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf callerTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "IdentificationProperties", value := readJson "{\"fns\":[\"Bob\"]}", known := [("property fn", "[\"Bob\"]")] }
  broken := { type := "IdentificationProperties", value := readJson "{\"fns\":[\"Bo\"]}", known := [("property fn", "[\"Bob\"]")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callerAttributesSayWhatIsKnown.watch : Watch callerAttributesSayWhatIsKnown where read := commonValues "caller attributes say what is known"

/-- The kinds of data channel, with the first and the last stream of each. -/
def channelStreams : List (String × Nat × Nat) := [("bootstrap data channel", 0, 999), ("application data channel", 1000, 65535)]
def streamIs (kind : String) : String := "the stream is that of a " ++ kind

/-- The stream of a bootstrap data channel has a number from 0 to 999, and that of an application data channel from 1000 to 65535 (`channelStreams`). -/
abbrev streamsAreNumberedByKind : Rule (CommonValue "streams are numbered by kind") where
  sources := [⟨"29.571", "5.11.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "DcStream" && channelStreams.any fun (k, _) => x.holds [streamIs k]
  demands x := channelStreams.all fun (k, a, b) => !x.holds [streamIs k] || (a ≤ numberOf (x.text "streamId") && numberOf (x.text "streamId") ≤ b)
  respected := { type := "DcStream", value := readJson "{\"streamId\":100}", told := [("the stream is that of a bootstrap data channel", true)] }
  broken := { type := "DcStream", value := readJson "{\"streamId\":1000}", told := [("the stream is that of a bootstrap data channel", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamsAreNumberedByKind.watch : Watch streamsAreNumberedByKind where read := commonValues "streams are numbered by kind"

/-- The receiver takes a stream from 0 to 999 for that of a bootstrap data channel, and one from 1000 for that of an application data channel (`channelStreams`). -/
abbrev kindOfAStreamIsReadInItsNumber : Rule (CommonConclusion "kind of a stream is read in its number") where
  sources := [⟨"29.571", "5.11.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "DcStream" ∧ x.field = "kind of channel"
  demands x := channelStreams.any fun (k, a, b) => k == x.result && a ≤ numberOf (textIn x.value "streamId") && numberOf (textIn x.value "streamId") ≤ b
  respected := { type := "DcStream", value := readJson "{\"streamId\":1000}", field := "kind of channel", result := "application data channel" }
  broken := { type := "DcStream", value := readJson "{\"streamId\":1000}", field := "kind of channel", result := "bootstrap data channel" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kindOfAStreamIsReadInItsNumber.watch : Watch kindOfAStreamIsReadInItsNumber where read := commonConclusions "kind of a stream is read in its number"

/-- When a stream of a bootstrap data channel has no subprotocol, the receiver takes http. -/
abbrev bootstrapChannelSpeaksHttp : Rule (CommonConclusion "bootstrap channel speaks http") where
  sources := [⟨"29.571", "5.11.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "DcStream" && x.field == "subprotocol" && !x.value.has "subprotocol" && numberOf (textIn x.value "streamId") ≤ 999
  demands x := x.result = "http"
  respected := { type := "DcStream", value := readJson "{\"streamId\":0}", field := "subprotocol", result := "http" }
  broken := { type := "DcStream", value := readJson "{\"streamId\":0}", field := "subprotocol", result := "unknown" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapChannelSpeaksHttp.watch : Watch bootstrapChannelSpeaksHttp where read := commonConclusions "bootstrap channel speaks http"

/-- Once the media is established, the subprotocol, the order, the limits of transmission and the priority of a stream stay as they were: a later value of the stream has each of them as before, or leaves it out. `known`: the stream as it was. -/
abbrev streamKeepsItsPropertiesOnceEstablished : Rule (CommonValue "stream keeps its properties once established") where
  sources := [⟨"29.571", "5.11.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "DcStream" && x.holds ["the media is established"] && !(x.knows "stream before").isEmpty
  demands x := (x.knows "stream before").all fun b => ["subprotocol", "order", "maxRetry", "maxTime", "priority"].all fun n => !x.value.has n || x.text n == textIn (readJson b) n || ((readJson b).has n == false && channelMeanings.any fun m => m.type == "DcStream" && m.field == n && m.written == "" && m.says == x.text n)
  respected := { type := "DcStream", value := readJson "{\"streamId\":1000,\"priority\":256}", told := [("the media is established", true)], known := [("stream before", "{\"streamId\":1000}")] }
  broken := { type := "DcStream", value := readJson "{\"streamId\":1000,\"priority\":512}", told := [("the media is established", true)], known := [("stream before", "{\"streamId\":1000}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamKeepsItsPropertiesOnceEstablished.watch : Watch streamKeepsItsPropertiesOnceEstablished where read := commonValues "stream keeps its properties once established"

/-- Whether messages come in order, the limits and the priority of a stream, when and how often an IMS event is reported, and whether its present status is asked for: the sender gives the value that means what it wants to say, or leaves the attribute out where its absence means it (`channelMeanings`). -/
abbrev channelAndReportSettingsSayWhatIsMeant : Rule (CommonValue "channel and report settings say what is meant") where
  sources := [⟨"29.571", "5.11.4.2"⟩, ⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (channelMeanings) x).isEmpty
  demands x := saysWhatIsMeant (channelMeanings) x
  respected := { type := "ImsEventConfiguration", value := readJson "{\"imsEvent\":\"BDC_RELEASE\",\"reqCurrentStatus\":true}", known := [("meaning of reqCurrentStatus", "the present status is asked for in the response")] }
  broken := { type := "ImsEventConfiguration", value := readJson "{\"imsEvent\":\"BDC_RELEASE\"}", known := [("meaning of reqCurrentStatus", "the present status is asked for in the response")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelAndReportSettingsSayWhatIsMeant.watch : Watch channelAndReportSettingsSayWhatIsMeant where read := commonValues "channel and report settings say what is meant"

/-- Whether messages come in order, the limits and the priority of a stream, when and how often an IMS event is reported, and whether its present status is asked for: the receiver takes the value, or the absence of the attribute, for what it means (`channelMeanings`). -/
abbrev channelAndReportSettingsAreUnderstood : Rule (CommonConclusion "channel and report settings are understood") where
  sources := [⟨"29.571", "5.11.4.2"⟩, ⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (channelMeanings) x).isEmpty
  demands x := (readRows (channelMeanings) x).all fun m => m.says = x.result
  respected := { type := "DcStream", value := readJson "{\"streamId\":1000}", field := "priority", result := "256" }
  broken := { type := "DcStream", value := readJson "{\"streamId\":1000}", field := "priority", result := "0" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def channelAndReportSettingsAreUnderstood.watch : Watch channelAndReportSettingsAreUnderstood where read := commonConclusions "channel and report settings are understood"

/-- The other ends of the application data channels should be given in `appDcInfoList` rather than in the deprecated `appDcInfo`. -/
abbrev dataChannelEndsShouldBeListed : Rule (CommonValue "data channel ends should be listed") where
  sources := [⟨"29.571", "5.11.4.5"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "AppBindingInfo" ∧ hasOneOf x.value ["appDcInfo", "appDcInfoList"] = true
  demands x := x.value.has "appDcInfoList" = true
  respected := { type := "AppBindingInfo", value := readJson "{\"applicationId\":\"a\",\"appDcInfoList\":[{\"streamId\":1000,\"adcEndpointType\":\"UE\"}]}" }
  broken := { type := "AppBindingInfo", value := readJson "{\"applicationId\":\"a\",\"appDcInfo\":{\"streamId\":1000,\"adcEndpointType\":\"UE\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataChannelEndsShouldBeListed.watch : Watch dataChannelEndsShouldBeListed where read := commonValues "data channel ends should be listed"

/-- A filter with the binding of a data channel application goes only with an event about application data channels: set up, set up with interworking, or released (`adcEvents`). -/
abbrev applicationFilterIsForItsEvents : Rule (CommonValue "application filter is for its events") where
  sources := [⟨"29.571", "5.11.4.11"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ImsEventConfiguration" && !adcEvents.contains (x.text "imsEvent") && x.value.has "imsEventFilters"
  demands x := (placesIn ["imsEventFilters", "*", "appBindingInfo"] x.value).isEmpty = true
  respected := { type := "ImsEventConfiguration", value := readJson "{\"imsEvent\":\"BDC_RELEASE\",\"imsEventFilters\":[{\"sessionId\":\"a\"}]}" }
  broken := { type := "ImsEventConfiguration", value := readJson "{\"imsEvent\":\"BDC_RELEASE\",\"imsEventFilters\":[{\"appBindingInfo\":{\"applicationId\":\"a\"}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationFilterIsForItsEvents.watch : Watch applicationFilterIsForItsEvents where read := commonValues "application filter is for its events"

/-- A request for a subscription to an IMS event may have an expiry time. -/
abbrev expiryMayBeAskedFor : Rule (CommonValue "expiry may be asked for") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ImsReportingOptions" ∧ x.holds ["the value stands in a request for a subscription"] = true
  demands x := x.value.has "expiry" = true
  respected := { type := "ImsReportingOptions", value := readJson "{\"expiry\":\"2027-01-02T00:00:00Z\"}", told := [("the value stands in a request for a subscription", true)] }
  broken := { type := "ImsReportingOptions", value := readJson "{}", told := [("the value stands in a request for a subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryMayBeAskedFor.watch : Watch expiryMayBeAskedFor where read := commonValues "expiry may be asked for"

/-- When the response to a subscription allows one report in all and already has a report of the event, the expiry time in it is the present moment. `known`: the times that the sender takes for the present moment. -/
abbrev subscriptionWithItsOnlyReportExpiresAtOnce : Rule (CommonValue "subscription with its only report expires at once") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ImsReportingOptions" && x.holds ["the value stands in a response to a subscription", "the response has a report of the event"] && x.text "maxNumOfReports" == "1" && x.value.has "expiry" && !(x.knows "present moment").isEmpty
  demands x := (x.knows "present moment").contains (x.text "expiry") = true
  respected := { type := "ImsReportingOptions", value := readJson "{\"maxNumOfReports\":1,\"expiry\":\"2027-01-01T10:00:00Z\"}", told := [("the value stands in a response to a subscription", true), ("the response has a report of the event", true)], known := [("present moment", "2027-01-01T10:00:00Z")] }
  broken := { type := "ImsReportingOptions", value := readJson "{\"maxNumOfReports\":1,\"expiry\":\"2027-01-02T10:00:00Z\"}", told := [("the value stands in a response to a subscription", true), ("the response has a report of the event", true)], known := [("present moment", "2027-01-01T10:00:00Z")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionWithItsOnlyReportExpiresAtOnce.watch : Watch subscriptionWithItsOnlyReportExpiresAtOnce where read := commonValues "subscription with its only report expires at once"

/-- What the producer of IMS events does with the options of a subscription. -/
def reportingDuties : List CommonDuty := [⟨"counts the reports of each UE of the group apart against maxNumOfReports", [["the subscription is for a group of UEs", "maxNumOfReports is there"]]⟩,
  ⟨"ends the subscription to an IMS event", [["as many reports as maxNumOfReports were sent"], ["the expiry time is reached"]]⟩, ⟨"leaves the time of reportPeriod between two reports", [["reportMode is PERIODIC"]]⟩]
def reportingLimits : List CommonDuty := [⟨"counts the present status that it returned as a report of the event", [["the present status was returned because the subscription asked for it"]]⟩,
  ⟨"goes on watching for an IMS event", [["the expiry time is reached"]]⟩]

/-- The highest number of reports holds for each UE of a group; the subscription ends with the last report allowed or at the expiry time, whichever comes first; periodic reports come at the interval given (`reportingDuties`). -/
abbrev reportingFollowsItsOptions : Rule (DataDeed "reporting follows its options") where
  sources := [⟨"29.571", "5.11.4.8"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isCalledFor reportingDuties x
  demands x := x.done = true
  respected := { deed := "ends the subscription to an IMS event", told := [("the expiry time is reached", true)], done := true }
  broken := { deed := "ends the subscription to an IMS event", told := [("the expiry time is reached", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingFollowsItsOptions.watch : Watch reportingFollowsItsOptions where read := commonDeeds "reporting follows its options"

/-- The present status returned at once does not count as a report of the event, for instance against the highest number of reports; monitoring does not go on after the expiry time (`reportingLimits`). -/
abbrev presentStatusIsNoReport : Rule (DataDeed "present status is no report") where
  sources := [⟨"29.571", "5.11.4.8"⟩, ⟨"29.571", "5.11.4.9"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isCalledFor reportingLimits x
  demands x := x.done = false
  respected := { deed := "counts the present status that it returned as a report of the event", told := [("the present status was returned because the subscription asked for it", true)], done := false }
  broken := { deed := "counts the present status that it returned as a report of the event", told := [("the present status was returned because the subscription asked for it", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presentStatusIsNoReport.watch : Watch presentStatusIsNoReport where read := commonDeeds "present status is no report"

/-- The unique identifier of a jCard may be a free text in place of a URI. -/
abbrev uidMayBeAFreeText : Rule (CommonValue "uid may be a free text") where
  sources := [⟨"29.571", "5.11.4.23"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ExplanatoryProperties" ∧ x.value.has "uid" = true
  demands x := (x.value.values "uid").any fun u => !fitsType "Uri" u
  respected := { type := "ExplanatoryProperties", value := readJson "{\"version\":\"4.0\",\"uid\":\"card 7 of Bob\"}" }
  broken := { type := "ExplanatoryProperties", value := readJson "{\"version\":\"4.0\",\"uid\":\"urn:uuid:4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uidMayBeAFreeText.watch : Watch uidMayBeAFreeText where read := commonValues "uid may be a free text"

/-- The properties of a jCard whose text has parts. Components have a semicolon between them, and the values of a component a comma. -/
def structuredProperties : List (String × String × String) := [("IdentificationProperties", "nProp", "components of n"), ("IdentificationProperties", "nickNames", "values of nickname"), ("DeliveringAddrProperties", "adrs", "components of adr"),
  ("OrganizationalProperties", "orgs", "components of org"), ("ExplanatoryProperties", "categories", "values of categories")]
def joinedWith (c : String) (l : List String) : String := match l with | [] => "" | a :: r => r.foldl (fun s t => s ++ c ++ t) a
/-- The text for these parts: an array of components, each an array of values. -/
def structuredText (parts : Json) : String := joinedWith ";" (parts.items.map fun c => joinedWith "," (textsIn c))

/-- The components of a name, of an address or of an organization are separated by semicolons, and several values of a component, several nicknames or several categories by commas (`structuredProperties`). `known`: the components, as an array of arrays of values. -/
abbrev jcardTextsAreSeparated : Rule (CommonValue "jcard texts are separated") where
  sources := [⟨"29.571", "5.11.4.18"⟩, ⟨"29.571", "5.11.4.19"⟩, ⟨"29.571", "5.11.4.22"⟩, ⟨"29.571", "5.11.4.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := structuredProperties.any fun (t, n, k) => t == x.type && x.value.has n && !(x.knows k).isEmpty
  demands x := structuredProperties.all fun (t, n, k) => t != x.type || !x.value.has n || (x.knows k).all fun p => (x.value.values n).any fun v => (v :: v.items).any fun s => plainText s == structuredText (readJson p)
  respected := { type := "IdentificationProperties", value := readJson "{\"fns\":[\"Bob\"],\"nProp\":\"Public;John;Quinlan,Paul;Mr.;\"}", known := [("components of n", "[[\"Public\"],[\"John\"],[\"Quinlan\",\"Paul\"],[\"Mr.\"],[]]")] }
  broken := { type := "IdentificationProperties", value := readJson "{\"fns\":[\"Bob\"],\"nProp\":\"Public,John,Quinlan,Paul,Mr.\"}", known := [("components of n", "[[\"Public\"],[\"John\"],[\"Quinlan\",\"Paul\"],[\"Mr.\"],[]]")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jcardTextsAreSeparated.watch : Watch jcardTextsAreSeparated where read := commonValues "jcard texts are separated"

end FiveG.CommonData
