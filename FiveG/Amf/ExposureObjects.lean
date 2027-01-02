import FiveG.Amf.ExposureServices

/-! The structured data types of the event exposure service of the AMF, by groups: subscriptions, the messages that create or change them, reports, and the statistics in reports (29.518 6.2.6.2). For each group: the attributes with their types and numbers, those that a condition asks for, recommends or shuts out, those that are left to the sender, what they say, and what they ask of each other. The rows are in the tables of each type; the sender tells the circumstances that the value itself does not show. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)

/-! ## The types of a subscription and of what it is about -/

/-- Every object of the types for event subscriptions is as its table says (`eventSubscriptionTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfEventSubscriptionsHaveTheirAttributes : Rule (CommonValue "objects of event subscriptions have their attributes") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.16"⟩, ⟨"29.518", "6.2.6.2.17"⟩, ⟨"29.518", "6.2.6.2.20"⟩, ⟨"29.518", "6.2.6.2.24"⟩,
    ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.2.6.2.31"⟩, ⟨"29.518", "6.2.6.2.34"⟩, ⟨"29.518", "6.2.6.2.35"⟩, ⟨"29.518", "6.2.6.2.36"⟩, ⟨"29.518", "6.2.6.2.37"⟩, ⟨"29.518", "6.2.6.2.38"⟩,
    ⟨"29.518", "6.2.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"supi\":\"imsi-123450000000001\"}" }
  broken := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfEventSubscriptionsHaveTheirAttributes.watch : Watch objectsOfEventSubscriptionsHaveTheirAttributes where read := exposureValues "objects of event subscriptions have their attributes"

/-- In the types for event subscriptions, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `eventSubscriptionTypes`). -/
abbrev neededAttributesOfEventSubscriptionsAreGiven : Rule (CommonValue "needed attributes of event subscriptions are given") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.16"⟩, ⟨"29.518", "6.2.6.2.17"⟩, ⟨"29.518", "6.2.6.2.20"⟩, ⟨"29.518", "6.2.6.2.24"⟩,
    ⟨"29.518", "6.2.6.2.34"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(neededIn eventSubscriptionTypes x).isEmpty
  demands x := (neededIn eventSubscriptionTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"TRAJECTORY_TRACKING_REPORT\",\"assignTrajectory\":{\"scheduledAreaList\":[{\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}]}}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"TRAJECTORY_TRACKING_REPORT\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfEventSubscriptionsAreGiven.watch : Watch neededAttributesOfEventSubscriptionsAreGiven where read := exposureValues "needed attributes of event subscriptions are given"

/-- In the types for event subscriptions, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `eventSubscriptionTypes`). -/
abbrev attributesOfEventSubscriptionsStayInTheirCase : Rule (CommonValue "attributes of event subscriptions stay in their case") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.27"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(shutOutIn eventSubscriptionTypes x).isEmpty
  demands x := (shutOutIn eventSubscriptionTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"supi\":\"imsi-123450000000001\"}" }
  broken := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"supi\":\"imsi-123450000000001\",\"excludeSupiList\":[\"imsi-123450000000002\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventSubscriptionsStayInTheirCase.watch : Watch attributesOfEventSubscriptionsStayInTheirCase where read := exposureValues "attributes of event subscriptions stay in their case"

/-- In the types for event subscriptions, an attribute with a case of its own may be given in this case (`offered` in `eventSubscriptionTypes`). -/
abbrev attributesOfEventSubscriptionsMayBeGivenInTheirCase : Rule (CommonValue "attributes of event subscriptions may be given in their case") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.27"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(offeredIn eventSubscriptionTypes x).isEmpty
  demands x := (offeredIn eventSubscriptionTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfEventMode", value := readJson "{\"trigger\":\"PERIODIC\",\"repPeriod\":60,\"maxReports\":5}" }
  broken := { type := "AmfEventMode", value := readJson "{\"trigger\":\"PERIODIC\",\"repPeriod\":60}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventSubscriptionsMayBeGivenInTheirCase.watch : Watch attributesOfEventSubscriptionsMayBeGivenInTheirCase where read := exposureValues "attributes of event subscriptions may be given in their case"

/-- In the types for event subscriptions, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfEventSubscriptionsMayBeGiven : Rule (CommonValue "optional attributes of event subscriptions may be given") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.16"⟩, ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.2.6.2.35"⟩, ⟨"29.518", "6.2.6.2.37"⟩,
    ⟨"29.518", "6.2.6.2.39"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(openIn eventSubscriptionTypes x).isEmpty
  demands x := (openIn eventSubscriptionTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\",\"immediateFlag\":true}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfEventSubscriptionsMayBeGiven.watch : Watch optionalAttributesOfEventSubscriptionsMayBeGiven where read := exposureValues "optional attributes of event subscriptions may be given"

/-- In the types for event subscriptions, an attribute should be there in each case for which its row recommends it (`wanted` in `eventSubscriptionTypes`). -/
abbrev recommendedAttributesOfEventSubscriptionsAreGiven : Rule (CommonValue "recommended attributes of event subscriptions are given") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩]
  strength := .should
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(wantedIn eventSubscriptionTypes x).isEmpty
  demands x := (wantedIn eventSubscriptionTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"sourceNfType\":\"NEF\",\"supi\":\"imsi-123450000000001\",\"subsChangeNotifyUri\":\"https://smf1.example.com/n\",\"subsChangeNotifyCorrelationId\":\"c2\"}", told := [(onBehalf, true)] }
  broken := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}", told := [(onBehalf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfEventSubscriptionsAreGiven.watch : Watch recommendedAttributesOfEventSubscriptionsAreGiven where read := exposureValues "recommended attributes of event subscriptions are given"

/-- In the types for event subscriptions, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `eventSubscriptionTypes`). -/
abbrev attributesOfEventSubscriptionsSayWhatIsKnown : Rule (CommonValue "attributes of event subscriptions say what is known") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.16"⟩, ⟨"29.518", "6.2.6.2.17"⟩, ⟨"29.518", "6.2.6.2.20"⟩, ⟨"29.518", "6.2.6.2.24"⟩,
    ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.2.6.2.31"⟩, ⟨"29.518", "6.2.6.2.34"⟩, ⟨"29.518", "6.2.6.2.35"⟩, ⟨"29.518", "6.2.6.2.36"⟩, ⟨"29.518", "6.2.6.2.37"⟩, ⟨"29.518", "6.2.6.2.38"⟩,
    ⟨"29.518", "6.2.6.2.39"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf eventSubscriptionTypes && !(knownIn eventSubscriptionTypes x).isEmpty
  demands x := (knownIn eventSubscriptionTypes x).all (givesWhatIsKnown x)
  respected := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"supi\":\"imsi-123450000000001\"}", known := [("the SUPI of the UE subscribed to", "\"imsi-123450000000001\"")] }
  broken := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"supi\":\"imsi-123450000000002\"}", known := [("the SUPI of the UE subscribed to", "\"imsi-123450000000001\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventSubscriptionsSayWhatIsKnown.watch : Watch attributesOfEventSubscriptionsSayWhatIsKnown where read := exposureValues "attributes of event subscriptions say what is known"

/-- In the types for event subscriptions, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, never two together, or one for a value of another (`bonds` in `eventSubscriptionTypes`). -/
abbrev attributesOfEventSubscriptionsKeepTheirBonds : Rule (CommonValue "attributes of event subscriptions keep their bonds") where
  sources := [⟨"29.518", "6.2.6.2.6"⟩, ⟨"29.518", "6.2.6.2.27"⟩, ⟨"29.518", "6.2.6.2.31"⟩, ⟨"29.518", "6.2.6.2.35"⟩, ⟨"29.518", "6.2.6.2.37"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(bondsFor (bondsOfTypes eventSubscriptionTypes) x).isEmpty
  demands x := (bondsFor (bondsOfTypes eventSubscriptionTypes) x).all (bondHolds x)
  respected := { type := "AmfEventMode", value := readJson "{\"trigger\":\"CONTINUOUS\",\"maxReports\":5}" }
  broken := { type := "AmfEventMode", value := readJson "{\"trigger\":\"CONTINUOUS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventSubscriptionsKeepTheirBonds.watch : Watch attributesOfEventSubscriptionsKeepTheirBonds where read := exposureValues "attributes of event subscriptions keep their bonds"

/-! ## The types of the messages that create or change a subscription -/

/-- Every object of the types for the messages that create or change a subscription is as its table says (`subscriptionMessageTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfSubscriptionMessagesHaveTheirAttributes : Rule (CommonValue "objects of subscription messages have their attributes") where
  sources := [⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.13"⟩, ⟨"29.518", "6.2.6.2.14"⟩, ⟨"29.518", "6.2.6.2.15"⟩, ⟨"29.518", "6.2.6.2.18"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf subscriptionMessageTypes
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "AmfUpdateEventOptionItem", value := readJson "{\"op\":\"replace\",\"path\":\"/options/expiry\",\"value\":\"2027-02-02T00:00:00Z\"}" }
  broken := { type := "AmfUpdateEventOptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/options/expiry\",\"value\":\"2027-02-02T00:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfSubscriptionMessagesHaveTheirAttributes.watch : Watch objectsOfSubscriptionMessagesHaveTheirAttributes where read := exposureValues "objects of subscription messages have their attributes"

/-- In the types for the messages that create or change a subscription, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `subscriptionMessageTypes`). -/
abbrev neededAttributesOfSubscriptionMessagesAreGiven : Rule (CommonValue "needed attributes of subscription messages are given") where
  sources := [⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.13"⟩, ⟨"29.518", "6.2.6.2.14"⟩, ⟨"29.518", "6.2.6.2.15"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf subscriptionMessageTypes && !(neededIn subscriptionMessageTypes x).isEmpty
  demands x := (neededIn subscriptionMessageTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/eventList/-\",\"value\":{\"type\":\"LOCATION_REPORT\"}}" }
  broken := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/eventList/-\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSubscriptionMessagesAreGiven.watch : Watch neededAttributesOfSubscriptionMessagesAreGiven where read := exposureValues "needed attributes of subscription messages are given"

/-- In the types for the messages that create or change a subscription, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `subscriptionMessageTypes`). -/
abbrev attributesOfSubscriptionMessagesStayInTheirCase : Rule (CommonValue "attributes of subscription messages stay in their case") where
  sources := [⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.13"⟩, ⟨"29.518", "6.2.6.2.15"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf subscriptionMessageTypes && !(shutOutIn subscriptionMessageTypes x).isEmpty
  demands x := (shutOutIn subscriptionMessageTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AmfCreatedEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\"}", told := [(reportsGoElsewhere, true)] }
  broken := { type := "AmfCreatedEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"reportList\":[{\"type\":\"LOCATION_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\"}]}", told := [(reportsGoElsewhere, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionMessagesStayInTheirCase.watch : Watch attributesOfSubscriptionMessagesStayInTheirCase where read := exposureValues "attributes of subscription messages stay in their case"

/-- In the types for the messages that create or change a subscription, an attribute with a case of its own may be given in this case (`offered` in `subscriptionMessageTypes`). -/
abbrev attributesOfSubscriptionMessagesMayBeGivenInTheirCase : Rule (CommonValue "attributes of subscription messages may be given in their case") where
  sources := [⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.13"⟩, ⟨"29.518", "6.2.6.2.15"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf subscriptionMessageTypes && !(offeredIn subscriptionMessageTypes x).isEmpty
  demands x := (offeredIn subscriptionMessageTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfCreatedEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"reportList\":[{\"type\":\"LOCATION_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\"}]}", told := [(immediateReportsThere, true)] }
  broken := { type := "AmfCreatedEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\"}", told := [(immediateReportsThere, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionMessagesMayBeGivenInTheirCase.watch : Watch attributesOfSubscriptionMessagesMayBeGivenInTheirCase where read := exposureValues "attributes of subscription messages may be given in their case"

/-- In the types for the messages that create or change a subscription, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `subscriptionMessageTypes`). -/
abbrev attributesOfSubscriptionMessagesSayWhatIsKnown : Rule (CommonValue "attributes of subscription messages say what is known") where
  sources := [⟨"29.518", "6.2.6.2.12"⟩, ⟨"29.518", "6.2.6.2.13"⟩, ⟨"29.518", "6.2.6.2.14"⟩, ⟨"29.518", "6.2.6.2.15"⟩, ⟨"29.518", "6.2.6.2.18"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf subscriptionMessageTypes && !(knownIn subscriptionMessageTypes x).isEmpty
  demands x := (knownIn subscriptionMessageTypes x).all (givesWhatIsKnown x)
  respected := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"udrRestartInd\":true}", known := [("whether the UDM subscribes again because the data of the UDR were restored", "true")] }
  broken := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"notifyCorrelationId\":\"c1\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"},\"udrRestartInd\":false}", known := [("whether the UDM subscribes again because the data of the UDR were restored", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSubscriptionMessagesSayWhatIsKnown.watch : Watch attributesOfSubscriptionMessagesSayWhatIsKnown where read := exposureValues "attributes of subscription messages say what is known"

/-! ## The types of a notification and of what it reports -/

/-- Every object of the types for event reports is as its table says (`eventReportTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfEventReportsHaveTheirAttributes : Rule (CommonValue "objects of event reports have their attributes") where
  sources := [⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.7"⟩, ⟨"29.518", "6.2.6.2.8"⟩, ⟨"29.518", "6.2.6.2.9"⟩, ⟨"29.518", "6.2.6.2.11"⟩, ⟨"29.518", "6.2.6.2.19"⟩,
    ⟨"29.518", "6.2.6.2.21"⟩, ⟨"29.518", "6.2.6.2.22"⟩, ⟨"29.518", "6.2.6.2.23"⟩, ⟨"29.518", "6.2.6.2.25"⟩, ⟨"29.518", "6.2.6.2.26"⟩, ⟨"29.518", "6.2.6.2.28"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "RmInfo", value := readJson "{\"rmState\":\"REGISTERED\",\"accessType\":\"3GPP_ACCESS\"}" }
  broken := { type := "RmInfo", value := readJson "{\"rmState\":\"REGISTERED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfEventReportsHaveTheirAttributes.watch : Watch objectsOfEventReportsHaveTheirAttributes where read := exposureValues "objects of event reports have their attributes"

/-- In the types for event reports, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `eventReportTypes`). -/
abbrev neededAttributesOfEventReportsAreGiven : Rule (CommonValue "needed attributes of event reports are given") where
  sources := [⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.21"⟩, ⟨"29.518", "6.2.6.2.23"⟩, ⟨"29.518", "6.2.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(neededIn eventReportTypes x).isEmpty
  demands x := (neededIn eventReportTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"TYPE_ALLOCATION_CODE_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\",\"typeCode\":\"imeitac-12345678\"}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"TYPE_ALLOCATION_CODE_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfEventReportsAreGiven.watch : Watch neededAttributesOfEventReportsAreGiven where read := exposureValues "needed attributes of event reports are given"

/-- In the types for event reports, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `eventReportTypes`). -/
abbrev attributesOfEventReportsStayInTheirCase : Rule (CommonValue "attributes of event reports stay in their case") where
  sources := [⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(shutOutIn eventReportTypes x).isEmpty
  demands x := (shutOutIn eventReportTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"UES_IN_AREA_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\",\"numberOfUes\":12}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"UES_IN_AREA_REPORT\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\",\"numberOfUes\":1,\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventReportsStayInTheirCase.watch : Watch attributesOfEventReportsStayInTheirCase where read := exposureValues "attributes of event reports stay in their case"

/-- In the types for event reports, an attribute with a case of its own may be given in this case (`offered` in `eventReportTypes`). -/
abbrev attributesOfEventReportsMayBeGivenInTheirCase : Rule (CommonValue "attributes of event reports may be given in their case") where
  sources := [⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(offeredIn eventReportTypes x).isEmpty
  demands x := (offeredIn eventReportTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_TERMINATION\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\",\"termReason\":\"CONFLICT_SUBSCRIPTION\"}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_TERMINATION\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventReportsMayBeGivenInTheirCase.watch : Watch attributesOfEventReportsMayBeGivenInTheirCase where read := exposureValues "attributes of event reports may be given in their case"

/-- In the types for event reports, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfEventReportsMayBeGiven : Rule (CommonValue "optional attributes of event reports may be given") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.7"⟩, ⟨"29.518", "6.2.6.2.11"⟩, ⟨"29.518", "6.2.6.2.25"⟩, ⟨"29.518", "6.2.6.2.26"⟩, ⟨"29.518", "6.2.6.2.28"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(openIn eventReportTypes x).isEmpty
  demands x := (openIn eventReportTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfEventState", value := readJson "{\"active\":true,\"remainReports\":3}" }
  broken := { type := "AmfEventState", value := readJson "{\"active\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfEventReportsMayBeGiven.watch : Watch optionalAttributesOfEventReportsMayBeGiven where read := exposureValues "optional attributes of event reports may be given"

/-- In the types for event reports, an attribute should be there in each case for which its row recommends it (`wanted` in `eventReportTypes`). -/
abbrev recommendedAttributesOfEventReportsAreGiven : Rule (CommonValue "recommended attributes of event reports are given") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(wantedIn eventReportTypes x).isEmpty
  demands x := (wantedIn eventReportTypes x).all fun r => x.value.has r.name
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"LOSS_OF_CONNECTIVITY\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\",\"lossOfConnectReason\":\"PURGED\"}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"LOSS_OF_CONNECTIVITY\",\"state\":{\"active\":true},\"timeStamp\":\"2027-01-02T00:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfEventReportsAreGiven.watch : Watch recommendedAttributesOfEventReportsAreGiven where read := exposureValues "recommended attributes of event reports are given"

/-- In the types for event reports, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `eventReportTypes`). -/
abbrev attributesOfEventReportsSayWhatIsKnown : Rule (CommonValue "attributes of event reports say what is known") where
  sources := [⟨"29.518", "6.2.6.2.4"⟩, ⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.7"⟩, ⟨"29.518", "6.2.6.2.8"⟩, ⟨"29.518", "6.2.6.2.9"⟩, ⟨"29.518", "6.2.6.2.11"⟩, ⟨"29.518", "6.2.6.2.19"⟩,
    ⟨"29.518", "6.2.6.2.21"⟩, ⟨"29.518", "6.2.6.2.22"⟩, ⟨"29.518", "6.2.6.2.23"⟩, ⟨"29.518", "6.2.6.2.25"⟩, ⟨"29.518", "6.2.6.2.26"⟩, ⟨"29.518", "6.2.6.2.28"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventReportTypes && !(knownIn eventReportTypes x).isEmpty
  demands x := (knownIn eventReportTypes x).all (givesWhatIsKnown x)
  respected := { type := "CmInfo", value := readJson "{\"cmState\":\"IDLE\",\"accessType\":\"3GPP_ACCESS\"}", known := [("the connection management state", "\"IDLE\"")] }
  broken := { type := "CmInfo", value := readJson "{\"cmState\":\"CONNECTED\",\"accessType\":\"3GPP_ACCESS\"}", known := [("the connection management state", "\"IDLE\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventReportsSayWhatIsKnown.watch : Watch attributesOfEventReportsSayWhatIsKnown where read := exposureValues "attributes of event reports say what is known"

/-! ## The types of statistics in a report -/

/-- Every object of the types for statistics in reports is as its table says (`eventStatisticsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev objectsOfEventStatisticsHaveTheirAttributes : Rule (CommonValue "objects of event statistics have their attributes") where
  sources := [⟨"29.518", "6.2.6.2.29"⟩, ⟨"29.518", "6.2.6.2.30"⟩, ⟨"29.518", "6.2.6.2.32"⟩, ⟨"29.518", "6.2.6.2.33"⟩, ⟨"29.518", "6.2.6.2.39"⟩, ⟨"29.518", "6.2.6.2.41"⟩, ⟨"29.518", "6.2.6.2.42"⟩,
    ⟨"29.518", "6.2.6.2.43"⟩, ⟨"29.518", "6.2.6.2.44"⟩, ⟨"29.518", "6.2.6.2.45"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes
  demands x := exposureBook.fitsType x.type x.value
  respected := { type := "UeStateInfo", value := readJson "{\"stateChangeType\":\"HANDOVER\",\"count\":4}" }
  broken := { type := "UeStateInfo", value := readJson "{\"stateChangeType\":\"HANDOVER\",\"count\":-4}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsOfEventStatisticsHaveTheirAttributes.watch : Watch objectsOfEventStatisticsHaveTheirAttributes where read := exposureValues "objects of event statistics have their attributes"

/-- In the types for statistics in reports, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `eventStatisticsTypes`). -/
abbrev neededAttributesOfEventStatisticsAreGiven : Rule (CommonValue "needed attributes of event statistics are given") where
  sources := [⟨"29.518", "6.2.6.2.29"⟩, ⟨"29.518", "6.2.6.2.30"⟩, ⟨"29.518", "6.2.6.2.45"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes && !(neededIn eventStatisticsTypes x).isEmpty
  demands x := (neededIn eventStatisticsTypes x).all fun r => x.value.has r.name
  respected := { type := "UeAccessBehaviorReportItem", value := readJson "{\"stateTransitionType\":\"ACCESS_TYPE_CHANGE_3GPP\",\"spacing\":60,\"duration\":90,\"spacingVar\":1.5,\"durationVar\":2.5,\"timestamp\":\"2027-01-02T00:00:00Z\"}", told := [(thisRelease, true)] }
  broken := { type := "UeAccessBehaviorReportItem", value := readJson "{\"stateTransitionType\":\"ACCESS_TYPE_CHANGE_3GPP\",\"spacing\":60,\"duration\":90,\"spacingVar\":1.5}", told := [(thisRelease, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfEventStatisticsAreGiven.watch : Watch neededAttributesOfEventStatisticsAreGiven where read := exposureValues "needed attributes of event statistics are given"

/-- In the types for statistics in reports, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `eventStatisticsTypes`). -/
abbrev attributesOfEventStatisticsStayInTheirCase : Rule (CommonValue "attributes of event statistics stay in their case") where
  sources := [⟨"29.518", "6.2.6.2.43"⟩, ⟨"29.518", "6.2.6.2.45"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes && !(shutOutIn eventStatisticsTypes x).isEmpty
  demands x := (shutOutIn eventStatisticsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AmfTimerInfo", value := readJson "{\"amfTimerType\":\"T3512\",\"timerDuration\":60}", told := [("the timer is a back-off timer", false)] }
  broken := { type := "AmfTimerInfo", value := readJson "{\"amfTimerType\":\"T3512\",\"timerDuration\":60,\"dnn\":\"internet\"}", told := [("the timer is a back-off timer", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventStatisticsStayInTheirCase.watch : Watch attributesOfEventStatisticsStayInTheirCase where read := exposureValues "attributes of event statistics stay in their case"

/-- In the types for statistics in reports, an attribute with a case of its own may be given in this case (`offered` in `eventStatisticsTypes`). -/
abbrev attributesOfEventStatisticsMayBeGivenInTheirCase : Rule (CommonValue "attributes of event statistics may be given in their case") where
  sources := [⟨"29.518", "6.2.6.2.45"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes && !(offeredIn eventStatisticsTypes x).isEmpty
  demands x := (offeredIn eventStatisticsTypes x).any fun r => x.value.has r.name
  respected := { type := "AmfTimerInfo", value := readJson "{\"amfTimerType\":\"back-off\",\"timerDuration\":60,\"dnn\":\"internet\"}", told := [("the timer is a back-off timer", true)] }
  broken := { type := "AmfTimerInfo", value := readJson "{\"amfTimerType\":\"back-off\",\"timerDuration\":60}", told := [("the timer is a back-off timer", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventStatisticsMayBeGivenInTheirCase.watch : Watch attributesOfEventStatisticsMayBeGivenInTheirCase where read := exposureValues "attributes of event statistics may be given in their case"

/-- In the types for statistics in reports, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfEventStatisticsMayBeGiven : Rule (CommonValue "optional attributes of event statistics may be given") where
  sources := [⟨"29.518", "6.2.6.2.39"⟩, ⟨"29.518", "6.2.6.2.41"⟩, ⟨"29.518", "6.2.6.2.42"⟩, ⟨"29.518", "6.2.6.2.43"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes && !(openIn eventStatisticsTypes x).isEmpty
  demands x := (openIn eventStatisticsTypes x).any fun r => x.value.has r.name
  respected := { type := "UeSignallingInfo", value := readJson "{\"ueSignallingType\":\"SERVICE_REQUEST\",\"numOfReq\":9,\"avgRespTime\":2}" }
  broken := { type := "UeSignallingInfo", value := readJson "{\"ueSignallingType\":\"SERVICE_REQUEST\",\"numOfReq\":9}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfEventStatisticsMayBeGiven.watch : Watch optionalAttributesOfEventStatisticsMayBeGiven where read := exposureValues "optional attributes of event statistics may be given"

/-- In the types for statistics in reports, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `eventStatisticsTypes`). -/
abbrev attributesOfEventStatisticsSayWhatIsKnown : Rule (CommonValue "attributes of event statistics say what is known") where
  sources := [⟨"29.518", "6.2.6.2.29"⟩, ⟨"29.518", "6.2.6.2.30"⟩, ⟨"29.518", "6.2.6.2.32"⟩, ⟨"29.518", "6.2.6.2.33"⟩, ⟨"29.518", "6.2.6.2.39"⟩, ⟨"29.518", "6.2.6.2.41"⟩, ⟨"29.518", "6.2.6.2.42"⟩,
    ⟨"29.518", "6.2.6.2.43"⟩, ⟨"29.518", "6.2.6.2.44"⟩, ⟨"29.518", "6.2.6.2.45"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf eventStatisticsTypes && !(knownIn eventStatisticsTypes x).isEmpty
  demands x := (knownIn eventStatisticsTypes x).all (givesWhatIsKnown x)
  respected := { type := "UeStateInfo", value := readJson "{\"stateChangeType\":\"HANDOVER\",\"count\":4}", known := [("how often the change happened", "4")] }
  broken := { type := "UeStateInfo", value := readJson "{\"stateChangeType\":\"HANDOVER\",\"count\":5}", known := [("how often the change happened", "4")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventStatisticsSayWhatIsKnown.watch : Watch attributesOfEventStatisticsSayWhatIsKnown where read := exposureValues "attributes of event statistics say what is known"

/-- In the types for statistics in reports, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, never two together, or one for a value of another (`bonds` in `eventStatisticsTypes`). -/
abbrev attributesOfEventStatisticsKeepTheirBonds : Rule (CommonValue "attributes of event statistics keep their bonds") where
  sources := [⟨"29.518", "6.2.6.2.30"⟩, ⟨"29.518", "6.2.6.2.32"⟩, ⟨"29.518", "6.2.6.2.42"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(bondsFor (bondsOfTypes eventStatisticsTypes) x).isEmpty
  demands x := (bondsFor (bondsOfTypes eventStatisticsTypes) x).all (bondHolds x)
  respected := { type := "UeRelatedInfo", value := readJson "{\"gpsi\":\"msisdn-123456\"}" }
  broken := { type := "UeRelatedInfo", value := readJson "{\"dnns\":[\"internet\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfEventStatisticsKeepTheirBonds.watch : Watch attributesOfEventStatisticsKeepTheirBonds where read := exposureValues "attributes of event statistics keep their bonds"

end FiveG.Amf
