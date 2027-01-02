import FiveG.Udm.Service

/-! The structured data types for the notifications of changes (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the notifications of changes: the attributes of each, with their presence and the circumstances that the text gives. -/
def changeNoticesTypes : List CommonType := [
  ⟨"ModificationNotification", "6.1.6.2.21", [
    need "notifyItems" (many "NotifyItem") "what changed", cond "subscriptionId" words "the subscription that the notification answers to" [[]],
    { name := "oldGuami", form := (one "Guami"), says := "the GUAMI of the AMF that subscribed", optional := true, wanted := [["the AMF that subscribed is being removed as planned, it is not available, it gave its GUAMI, and the notification goes to another AMF of its set"]] }], []⟩]

/-- What the network functions should do with the notifications of changes. -/
def changeNoticesAdvice : List UdmDuty := [
  ⟨[], "uses another callback URI for each subscription", [["it makes several subscriptions"]]⟩]

/-- What the network functions may do with the notifications of changes. -/
def changeNoticesOptions : List UdmDuty := [
  ⟨[], "matches the notification to its subscription by subscriptionId", [["the notification has subscriptionId"]]⟩,
  ⟨["UDM"], "writes an empty path in a change to remove or replace the session management data of a DNN and a slice", [["the session management data of a DNN and a slice changed"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the notifications of changes is as its table says (`changeNoticesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfChangeNoticesHaveTheirAttributes : Rule (CommonValue "types of change notices have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf changeNoticesTypes
  demands x := hasItsAttributes changeNoticesTypes x
  respected := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\"}" }
  broken := { type := "ModificationNotification", value := readJson "{\"subscriptionId\":\"abc\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfChangeNoticesHaveTheirAttributes.watch : Watch typesOfChangeNoticesHaveTheirAttributes where read := sdmValues "types of change notices have their attributes"

/-- In the types for the notifications of changes, an attribute is there in each case for which its row calls for it (`needed` in `changeNoticesTypes`). -/
abbrev neededAttributesOfChangeNoticesAreGiven : Rule (CommonValue "needed attributes of change notices are given") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf changeNoticesTypes && !(neededIn changeNoticesTypes x).isEmpty
  demands x := (neededIn changeNoticesTypes x).all fun r => x.value.has r.name
  respected := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\"}" }
  broken := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfChangeNoticesAreGiven.watch : Watch neededAttributesOfChangeNoticesAreGiven where read := sdmValues "needed attributes of change notices are given"

/-- In the types for the notifications of changes, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfChangeNoticesMayBeGiven : Rule (CommonValue "optional attributes of change notices may be given") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf changeNoticesTypes && !(openIn changeNoticesTypes x).isEmpty
  demands x := (openIn changeNoticesTypes x).any fun r => x.value.has r.name
  respected := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"oldGuami\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0a1b2c\"},\"subscriptionId\":\"abc\"}" }
  broken := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfChangeNoticesMayBeGiven.watch : Watch optionalAttributesOfChangeNoticesMayBeGiven where read := sdmValues "optional attributes of change notices may be given"

/-- In the types for the notifications of changes, an attribute should be there in each case for which its row recommends it (`wanted` in `changeNoticesTypes`). -/
abbrev recommendedAttributesOfChangeNoticesAreGiven : Rule (CommonValue "recommended attributes of change notices are given") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := x.isOf changeNoticesTypes && !(wantedIn changeNoticesTypes x).isEmpty
  demands x := (wantedIn changeNoticesTypes x).all fun r => x.value.has r.name
  respected := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\",\"oldGuami\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"amfId\":\"0a1b2c\"}}", told := [("the AMF that subscribed is being removed as planned, it is not available, it gave its GUAMI, and the notification goes to another AMF of its set", true)] }
  broken := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\"}", told := [("the AMF that subscribed is being removed as planned, it is not available, it gave its GUAMI, and the notification goes to another AMF of its set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfChangeNoticesAreGiven.watch : Watch recommendedAttributesOfChangeNoticesAreGiven where read := sdmValues "recommended attributes of change notices are given"

/-- In the types for the notifications of changes, an attribute that is there gives what its row names, as the sender knows it (`says` in `changeNoticesTypes`). -/
abbrev attributesOfChangeNoticesSayWhatIsKnown : Rule (CommonValue "attributes of change notices say what is known") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf changeNoticesTypes && !(knownIn changeNoticesTypes x).isEmpty
  demands x := (knownIn changeNoticesTypes x).all (givesWhatIsKnown x)
  respected := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\"}", known := [("what changed", "[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}]")] }
  broken := { type := "ModificationNotification", value := readJson "{\"notifyItems\":[{\"resourceId\":\"https://udm1.example.com/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":1}]}],\"subscriptionId\":\"abc\"}", known := [("what changed", "[\"other\"]")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfChangeNoticesSayWhatIsKnown.watch : Watch attributesOfChangeNoticesSayWhatIsKnown where read := sdmValues "attributes of change notices say what is known"

/-- Each deed of `changeNoticesAdvice` should be done in its case: an NF uses another callback URI for each subscription. -/
abbrev adviceOnChangeNoticesIsFollowed : Rule (AmfDeed "advice on change notices is followed") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .should
  actors := ["NF"]
  applies x := dueIn changeNoticesAdvice x
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses another callback URI for each subscription", told := [("it makes several subscriptions", true)], done := true }
  broken := { nfType := "AMF", deed := "uses another callback URI for each subscription", told := [("it makes several subscriptions", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnChangeNoticesIsFollowed.watch : Watch adviceOnChangeNoticesIsFollowed where read := amfDeeds "advice on change notices is followed"

/-- Each deed of `changeNoticesOptions` may be done in its case: an NF matches the notification to its subscription by subscriptionId; UDM writes an empty path in a change to remove or replace the session management data of a DNN and a slice. -/
abbrev optionsOnChangeNoticesMayBeUsed : Rule (AmfDeed "options on change notices may be used") where
  sources := [⟨"29.503", "6.1.6.2.21"⟩]
  strength := .may
  actors := ["UDM", "NF"]
  applies x := dueIn changeNoticesOptions x
  demands x := x.done
  respected := { nfType := "AMF", deed := "matches the notification to its subscription by subscriptionId", told := [("the notification has subscriptionId", true)], done := true }
  broken := { nfType := "AMF", deed := "matches the notification to its subscription by subscriptionId", told := [("the notification has subscriptionId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnChangeNoticesMayBeUsed.watch : Watch optionsOnChangeNoticesMayBeUsed where read := amfDeeds "options on change notices may be used"

/-! ## The subject -/

def changeNoticesSubject : Subject where
  title := "5G UDM subscriber data: the notifications of changes"
  members := [⟨typesOfChangeNoticesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfChangeNoticesAreGiven.watch⟩, ⟨optionalAttributesOfChangeNoticesMayBeGiven.watch⟩,
    ⟨recommendedAttributesOfChangeNoticesAreGiven.watch⟩, ⟨attributesOfChangeNoticesSayWhatIsKnown.watch⟩, ⟨adviceOnChangeNoticesIsFollowed.watch⟩, ⟨optionsOnChangeNoticesMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfChangeNoticesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfChangeNoticesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 optionalAttributesOfChangeNoticesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 4 recommendedAttributesOfChangeNoticesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfChangeNoticesSayWhatIsKnown.respected ++ courseOfAmfDeed 6 adviceOnChangeNoticesIsFollowed.respected ++
    courseOfAmfDeed 7 optionsOnChangeNoticesMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
