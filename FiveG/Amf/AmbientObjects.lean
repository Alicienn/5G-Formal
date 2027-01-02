import FiveG.Amf.AmbientApi

/-! The data types of Namf_AIoT: what their objects have, what the values of AiotMessageType mean and where each may stand, and how the types of a message agree (29.518 6.7.6). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn knownIn givesAttribute meantIn saysWhatIsWanted meaningsRead meaningsIn)

/-- Every object of the types of this service is as its table says (`aiotObjects`): each mandatory attribute is there once, each other one at most once, and each has the type of its row. An object may have more attributes than these. -/
abbrev aiotObjectsHaveTheirAttributes : Rule (CommonValue "aiot objects have their attributes") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩, ⟨"29.518", "6.7.6.2.3"⟩, ⟨"29.518", "6.7.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf aiotObjects
  demands x := aiotBook.fitsType x.type x.value
  respected := { type := "AiotMessageReq", value := readJson aDelivery }
  broken := { type := "AiotMessageReq", value := readJson aReport }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotObjectsHaveTheirAttributes.watch : Watch aiotObjectsHaveTheirAttributes where read := aiotValues "aiot objects have their attributes"

/-- A request for a delivery has `suppFeat` when feature negotiation is required. -/
abbrev aiotFeaturesAreToldWhenNegotiated : Rule (CommonValue "aiot features are told when negotiated") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isOf aiotObjects && !(neededIn aiotObjects x).isEmpty
  demands x := (neededIn aiotObjects x).all fun r => x.value.has r.name
  respected := { type := "AiotMessageReq", value := readJson (aDelivery (more := ",\"suppFeat\":\"0\"")), told := [(negotiationNeeded, true)] }
  broken := { type := "AiotMessageReq", value := readJson aDelivery, told := [(negotiationNeeded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotFeaturesAreToldWhenNegotiated.watch : Watch aiotFeaturesAreToldWhenNegotiated where read := aiotValues "aiot features are told when negotiated"

/-- It has no `suppFeat` when no feature negotiation is required. -/
abbrev aiotFeaturesAreNotToldOtherwise : Rule (CommonValue "aiot features are not told otherwise") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isOf aiotObjects && !(shutOutIn aiotObjects x).isEmpty
  demands x := (shutOutIn aiotObjects x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AiotMessageReq", value := readJson aDelivery, told := [(negotiationNeeded, false)] }
  broken := { type := "AiotMessageReq", value := readJson (aDelivery (more := ",\"suppFeat\":\"0\"")), told := [(negotiationNeeded, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotFeaturesAreNotToldOtherwise.watch : Watch aiotFeaturesAreNotToldOtherwise where read := aiotValues "aiot features are not told otherwise"

/-- A request for a delivery may have `ranAiotDeviceNgapId`. -/
abbrev aiotDeviceIdentityMayBeGiven : Rule (CommonValue "aiot device identity may be given") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isOf aiotObjects && !(openIn aiotObjects x).isEmpty
  demands x := (openIn aiotObjects x).any fun r => x.value.has r.name
  respected := { type := "AiotMessageReq", value := readJson (aDelivery (more := ",\"ranAiotDeviceNgapId\":5")) }
  broken := { type := "AiotMessageReq", value := readJson aDelivery }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotDeviceIdentityMayBeGiven.watch : Watch aiotDeviceIdentityMayBeGiven where read := aiotValues "aiot device identity may be given"

/-- Each attribute of these types that is there holds what its row says it holds: what the sender knows under this name (`says` in `aiotObjects`). -/
abbrev aiotAttributesSayWhatIsKnown : Rule (CommonValue "aiot attributes say what is known") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩, ⟨"29.518", "6.7.6.2.3"⟩, ⟨"29.518", "6.7.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf aiotObjects && !(knownIn aiotObjects x).isEmpty
  demands x := (knownIn aiotObjects x).all (givesWhatIsKnown x)
  respected := { type := "AiotMessageReq", value := readJson aDelivery, known := [("the Correlation Identifier that the AIOTF generated", "7")] }
  broken := { type := "AiotMessageReq", value := readJson aDelivery, known := [("the Correlation Identifier that the AIOTF generated", "8")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotAttributesSayWhatIsKnown.watch : Watch aiotAttributesSayWhatIsKnown where read := aiotValues "aiot attributes say what is known"

/-- What an AIOTF does with a Correlation Identifier. -/
def correlationOwed : List CommonDuty := [⟨"generates the Correlation Identifier of the delivery", [["the delivery serves a service operation request of an AF"]]⟩]
def correlationReused : List CommonDuty := [⟨"gives the service operation request of an AF this Correlation Identifier", [["another request of this AIOTF has this Correlation Identifier"]]⟩]

/-- The AIOTF itself generates the `correlationId` of a delivery for the service operation request of an AF. -/
abbrev aiotfGeneratesTheCorrelation : Rule (AmfDeed "aiotf generates the correlation") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["AIOTF"]
  applies x := x.isNf && x.nfType == "AIOTF" && x.isDue correlationOwed
  demands x := x.done
  respected := { nfType := "AIOTF", deed := "generates the Correlation Identifier of the delivery", told := [("the delivery serves a service operation request of an AF", true)], done := true }
  broken := { nfType := "AIOTF", deed := "generates the Correlation Identifier of the delivery", told := [("the delivery serves a service operation request of an AF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotfGeneratesTheCorrelation.watch : Watch aiotfGeneratesTheCorrelation where read := amfDeeds "aiotf generates the correlation"

/-- Within an AIOTF, the Correlation Identifier of a request is that of no other one. -/
abbrev aiotCorrelationIsUnique : Rule (AmfDeed "aiot correlation is unique") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩]
  strength := .must
  actors := ["AIOTF"]
  applies x := x.isNf && x.nfType == "AIOTF" && x.isDue correlationReused
  demands x := x.done == false
  respected := { nfType := "AIOTF", deed := "gives the service operation request of an AF this Correlation Identifier", told := [("another request of this AIOTF has this Correlation Identifier", true)], done := false }
  broken := { nfType := "AIOTF", deed := "gives the service operation request of an AF this Correlation Identifier", told := [("another request of this AIOTF has this Correlation Identifier", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotCorrelationIsUnique.watch : Watch aiotCorrelationIsUnique where read := amfDeeds "aiot correlation is unique"

/-! ## The kinds of AIoT messages -/

/-- The sender writes, for the kind of its AIoT message, the value of AiotMessageType that means it (`aiotMessageKinds`). -/
abbrev aiotMessageTypeIsWrittenWithItsMeaning : Rule (CommonValue "aiot message type is written with its meaning") where
  sources := [⟨"29.518", "6.7.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn aiotEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn aiotEnumerations) x
  respected := { type := "AiotMessageType", value := readJson "\"INVENTORY_REPORT\"", known := [("meaning", "the message reports on an inventory")] }
  broken := { type := "AiotMessageType", value := readJson "\"INVENTORY_FAILURE\"", known := [("meaning", "the message reports on an inventory")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotMessageTypeIsWrittenWithItsMeaning.watch : Watch aiotMessageTypeIsWrittenWithItsMeaning where read := aiotValues "aiot message type is written with its meaning"

/-- The receiver takes from a value of AiotMessageType the kind of message that the table gives (`aiotMessageKinds`). -/
abbrev aiotMessageTypeIsReadWithItsMeaning : Rule (CommonConclusion "aiot message type is read with its meaning") where
  sources := [⟨"29.518", "6.7.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn aiotEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn aiotEnumerations) x).any fun m => x.result == m.says
  respected := { type := "AiotMessageType", value := readJson "\"COMMAND_FAILURE\"", field := "", result := "the message says that a command failed" }
  broken := { type := "AiotMessageType", value := readJson "\"COMMAND_FAILURE\"", field := "", result := "the message answers the request for a command" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotMessageTypeIsReadWithItsMeaning.watch : Watch aiotMessageTypeIsReadWithItsMeaning where read := commonConclusions "aiot message type is read with its meaning"

/-- A value of AiotMessageType is one of its table. The OpenAPI file and the table both spell the one for the answer to an inventory `INVENTORY_REPONSE`. -/
abbrev aiotMessageTypeIsInItsTable : Rule (CommonValue "aiot message type is in its table") where
  sources := [⟨"29.518", "6.7.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "AiotMessageType"
  demands x := aiotBook.fitsType x.type x.value
  respected := { type := "AiotMessageType", value := readJson "\"INVENTORY_REPONSE\"" }
  broken := { type := "AiotMessageType", value := readJson "\"INVENTORY\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotMessageTypeIsInItsTable.watch : Watch aiotMessageTypeIsInItsTable where read := aiotValues "aiot message type is in its table"

/-- A delivery may have each kind of message that the AIOTF sends: a request for an inventory, a request for a command, the order to release a session. A notification may have each of the seven others (`fromAiotf` in `aiotMessageKinds`). -/
abbrev aiotKindMayStandInItsMessage : Rule (AmfSent "aiot kind may stand in its message") where
  sources := [⟨"29.518", "6.7.6.3.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.aiotOp.isSome && aiotMessageKinds.any fun k => x.is k.says && k.fromAiotf == x.ofAiot deliveryOfAiot
  demands x := aiotMessageKinds.any fun k => x.is k.says && k.fromAiotf == x.ofAiot deliveryOfAiot && x.aiotKind == some k
  respected := { sent := aiotAsk deliveryOfAiot (inTwoParts (aDelivery "COMMAND_REQUEST" 84)), told := [("the message asks for a command", true)] }
  broken := { sent := aiotAsk deliveryOfAiot (inTwoParts aDelivery), told := [("the message asks for a command", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotKindMayStandInItsMessage.watch : Watch aiotKindMayStandInItsMessage where read := amfMessages "aiot kind may stand in its message"

/-- A delivery does not have a kind of message that the NG-RAN sends, and a notification none that the AIOTF sends. -/
abbrev aiotKindStandsOnlyInItsMessage : Rule (AmfSent "aiot kind stands only in its message") where
  sources := [⟨"29.518", "6.7.6.2.2"⟩, ⟨"29.518", "6.7.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.aiotOp.isSome && x.aiotKind.isSome
  demands x := x.aiotKind.any fun k => k.fromAiotf == x.ofAiot deliveryOfAiot
  respected := { sent := aiotAsk notificationOfAiot (inTwoParts aReport) }
  broken := { sent := aiotAsk notificationOfAiot (inTwoParts (aReport "INVENTORY_REQUEST" 82)) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotKindStandsOnlyInItsMessage.watch : Watch aiotKindStandsOnlyInItsMessage where read := amfMessages "aiot kind stands only in its message"

/-- The number of the NGAP procedure that the message gives. -/
def aiotProcedureCode {a : String} (x : AmfSent a) : String := (placesIn ["aiotMessage", "ngapMessageType"] x.json).head?.elim "" plainText

/-- `ngapMessageType` is the procedure code that the ASN.1 of 38.413 9.4.7 has for the NGAP message in the binary part, whose kind `aiotMessageType` tells: 82 for a request for an inventory, its response and its failure, 83 for a report, 84 for a command, its response and its failure, 85 for the release of a session and its completion, 86 for the request of a release. -/
abbrev aiotProcedureCodeIsThatOfTheMessage : Rule (AmfSent "aiot procedure code is that of the message") where
  sources := [⟨"29.518", "6.7.6.2.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isRequest && x.byNf && x.aiotOp.isSome && x.aiotKind.isSome
  demands x := x.aiotKind.any fun k => aiotProcedureCode x == toString k.procedureCode
  respected := { sent := aiotAsk notificationOfAiot (inTwoParts aReport) }
  broken := { sent := aiotAsk notificationOfAiot (inTwoParts (aReport "INVENTORY_REPORT" 82)) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aiotProcedureCodeIsThatOfTheMessage.watch : Watch aiotProcedureCodeIsThatOfTheMessage where read := amfMessages "aiot procedure code is that of the message"

end FiveG.Amf
