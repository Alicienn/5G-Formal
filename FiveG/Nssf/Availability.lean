import FiveG.Nssf.SelectionRequests

/-! What a consumer tells the NSSF of the slices that it supports, the subscriptions that it creates and modifies, and what the NSSF answers (29.531 5.3.2.2, 5.3.2.3, 6.2.6.2). -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue objectsIn)

/-! ## Reading subscriptions and patches -/

/-- The feature is not known to be missing at either side. -/
def bothMaySupport {a : String} (x : NssfSent a) (feature : String) : Bool := !(x.known "feature that the peer lacks").contains feature && !(x.known "feature that the sender lacks").contains feature
def statusEvent : String := "SNSSAI_STATUS_CHANGE_REPORT"
def replacementEvent : String := "SNSSAI_REPLACEMENT_REPORT"
def instanceEvent : String := "NSI_UNAVAILABILITY_REPORT"
def validityEvent : String := "SNSSAI_VALIDITY_TIME_REPORT"
/-- The value of an attribute that is an object, `null` if it is not there. -/
def within (j : Json) (name : String) : Json := (j.values name).headD .null
/-- The instructions of a patch that change what they name, with their paths and new values. -/
def patchChanges (j : Json) : List (String × Json) := j.items.flatMap fun i => match textAt i "op", textAt i "path" with
  | some o, some p => if o == "test" then [] else (p, within i "value") :: if o == "move" then ((textAt i "from").toList.map (·, Json.null)) else []
  | _, _ => []

/-! ## Subscriptions -/

/-- The attributes that the creation of a subscription has to have for its events, with the value that holds them. -/
def dueInSubscription {a : String} (x : NssfSent a) : List (Json × String) :=
  let j := x.json; let events := eventsOf j
  (if events.contains statusEvent then [(j, "taiList")] else []) ++ (if events.contains replacementEvent then [(j, "nsrpSubscribeInfo")] ++ (if x.is .homeSnssaiMeant && x.is .roaming then [(within j "nsrpSubscribeInfo", "plmnId")] else []) else []) ++
  (if events.contains instanceEvent then [(j, "nsiunSubscribeInfo")] else []) ++ if events.contains validityEvent then [(j, "validityTimeSubList")] else []

/-- The creation of a subscription has the attribute that each of its events needs (`dueInSubscription`): the list of TAIs for changes in the status of S-NSSAIs; what to replace for the replacement of slices, with the PLMN if the S-NSSAIs are of the HPLMN of a roaming UE; what to watch for the replacement of slice instances; the S-NSSAIs for changes of the validity time. -/
abbrev subscriptionHasWhatItsEventsNeed : Rule (NssfSent "attributes of a subscription") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.11"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ dueInSubscription x ≠ []
  demands x := ∀ p ∈ dueInSubscription x, p.1.has p.2 = true
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"additionalEvents\":[\"SNSSAI_REPLACEMENT_REPORT\"],\"nsrpSubscribeInfo\":{\"snssaiToSubscribe\":[{\"sst\":1}],\"nfType\":\"AMF\",\"nfId\":\"54804518-4191-46b3-955c-ac631f953ed8\"}}" }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_REPLACEMENT_REPORT\",\"nsrpSubscribeInfo\":{\"snssaiToSubscribe\":[{\"sst\":2}],\"nfType\":\"AMF\",\"nfId\":\"54804518-4191-46b3-955c-ac631f953ed8\"}}", told := [(.homeSnssaiMeant, true), (.roaming, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionHasWhatItsEventsNeed.watch : Watch subscriptionHasWhatItsEventsNeed where read := nssfMessages "attributes of a subscription"

/-- A subscription to the replacement of slice instances gives at least one of the lists `nsiToSubscribe` and `snssaiToSubscribe`. -/
abbrev instanceSubscriptionSaysWhatToWatch : Rule (NssfSent "slice instances of a subscription") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.12"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ x.json.has "nsiunSubscribeInfo" = true
  demands x := (within x.json "nsiunSubscribeInfo").has "nsiToSubscribe" = true ∨ (within x.json "nsiunSubscribeInfo").has "snssaiToSubscribe" = true
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"NSI_UNAVAILABILITY_REPORT\",\"nsiunSubscribeInfo\":{\"nsiToSubscribe\":[\"nsi-3\"]}}" }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"NSI_UNAVAILABILITY_REPORT\",\"nsiunSubscribeInfo\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceSubscriptionSaysWhatToWatch.watch : Watch instanceSubscriptionSaysWhatToWatch where read := nssfMessages "slice instances of a subscription"

/-- A subscription names each event that the consumer wants and no other one: the first in `event`, further ones in `additionalEvents`. -/
abbrev subscriptionNamesTheEventsWanted : Rule (NssfSent "events of a subscription") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.3.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ x.known "event wanted" ≠ []
  demands x := sameSet (eventsOf x.json) (x.known "event wanted") = true
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"NSI_UNAVAILABILITY_REPORT\",\"nsiunSubscribeInfo\":{\"nsiToSubscribe\":[\"nsi-3\"]}}" (facts := [.known "event wanted" "NSI_UNAVAILABILITY_REPORT"]) }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}" (facts := [.known "event wanted" "SNSSAI_STATUS_CHANGE_REPORT", .known "event wanted" "SNSSAI_VALIDITY_TIME_REPORT"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionNamesTheEventsWanted.watch : Watch subscriptionNamesTheEventsWanted where read := nssfMessages "events of a subscription"

/-- A subscription to changes in the status of S-NSSAIs has an empty list of TAIs only in one of two cases: it has a list of TAI ranges, and the NSSF supports "ONSSAI"; or it is for all the tracking areas of the AMF set, with `allAmfSetTaiInd` true, and the NSSF supports "SATAS". -/
abbrev emptyTaiListNeedsAnotherWay : Rule (NssfSent "empty list of TAIs") where
  sources := [⟨"29.531", "6.2.6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ (eventsOf x.json).contains statusEvent = true ∧ isEmptyList x.json "taiList" = true
  demands x := (x.json.has "taiRangeList" = true ∧ "ONSSAI" ∉ x.known "feature that the peer lacks") ∨ (isTrue x.json "allAmfSetTaiInd" = true ∧ "SATAS" ∉ x.known "feature that the peer lacks")
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[],\"amfSetId\":\"123-45-0a-001\",\"allAmfSetTaiInd\":true}" }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[],\"amfSetId\":\"123-45-0a-001\",\"allAmfSetTaiInd\":true}" (facts := [.known "feature that the peer lacks" "SATAS"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyTaiListNeedsAnotherWay.watch : Watch emptyTaiListNeedsAnotherWay where read := nssfMessages "empty list of TAIs"

/-- The lists of what to watch in a subscription, whether each is empty, and whether the consumer wants all of the kind. -/
def watchLists {a : String} (x : NssfSent a) : List (Bool × Bool) :=
  let row (o : Json) (n : String) (c : NssfCondition) : List (Bool × Bool) := if o.has n then (nssfSays x.told c).toList.map (isEmptyList o n, ·) else []
  row (within x.json "nsrpSubscribeInfo") "snssaiToSubscribe" .forAllSnssais ++ row (within x.json "nsiunSubscribeInfo") "nsiToSubscribe" .forAllNsis ++ row (within x.json "nsiunSubscribeInfo") "snssaiToSubscribe" .forAllSnssais

/-- In a subscription to replacements, an empty list says that it applies to all: `snssaiToSubscribe` is empty if the subscription is for all S-NSSAIs, `nsiToSubscribe` if it is for all slice instances, and they are not empty otherwise. -/
abbrev emptyListMeansAll : Rule (NssfSent "subscription to all") where
  sources := [⟨"29.531", "6.2.6.2.11"⟩, ⟨"29.531", "6.2.6.2.12"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ watchLists x ≠ []
  demands x := ∀ p ∈ watchLists x, p.1 = p.2
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_REPLACEMENT_REPORT\",\"nsrpSubscribeInfo\":{\"snssaiToSubscribe\":[],\"nfType\":\"AMF\",\"nfId\":\"54804518-4191-46b3-955c-ac631f953ed8\"}}", told := [(.forAllSnssais, true)] }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"NSI_UNAVAILABILITY_REPORT\",\"nsiunSubscribeInfo\":{\"nsiToSubscribe\":[\"nsi-3\"]}}", told := [(.forAllNsis, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyListMeansAll.watch : Watch emptyListMeansAll where read := nssfMessages "subscription to all"

/-- `allAmfSetTaiInd` in a subscription is true if the subscription is for all the tracking areas of the AMF set, and false if it is for those that it lists. -/
abbrev wholeAmfSetIsIndicated : Rule (NssfSent "subscription for an AMF set") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.subscribeToEvents] = true ∧ x.json.has "allAmfSetTaiInd" = true ∧ nssfSays x.told .forAllTaisOfTheSet ≠ none
  demands x := some (isTrue x.json "allAmfSetTaiInd") = nssfSays x.told .forAllTaisOfTheSet
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"amfSetId\":\"123-45-0a-001\",\"allAmfSetTaiInd\":false}", told := [(.forAllTaisOfTheSet, false)] }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"amfSetId\":\"123-45-0a-001\",\"allAmfSetTaiInd\":false}", told := [(.forAllTaisOfTheSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeAmfSetIsIndicated.watch : Watch wholeAmfSetIsIndicated where read := nssfMessages "subscription for an AMF set"

/-- A PATCH of a subscription does not change its attribute `event`. -/
abbrev patchKeepsTheEvent : Rule (NssfSent "event of a modified subscription") where
  sources := [⟨"29.531", "5.3.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.patchSubscription] = true
  demands x := ∀ p ∈ patchChanges x.json, p.1 ≠ "/event" ∧ p.1 ≠ ""
  respected := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/expiry\",\"value\":\"2027-01-01T00:00:00Z\"}]" }
  broken := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/event\",\"value\":\"SNSSAI_VALIDITY_TIME_REPORT\"}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchKeepsTheEvent.watch : Watch patchKeepsTheEvent where read := nssfMessages "event of a modified subscription"

/-- A patch that makes the list of TAIs empty. -/
def emptiesTaiList {a : String} (x : NssfSent a) : Bool := (patchChanges x.json).any fun (p, v) => p == "/taiList" && match v with | .array [] => true | _ => false

/-- If the consumer and the NSSF support the feature "ONSSAI", a PATCH of a subscription to changes in the status of S-NSSAIs may set the list of TAIs to an empty array. -/
abbrev patchMayEmptyTheTaiList : Rule (NssfSent "list of TAIs emptied by a patch") where
  sources := [⟨"29.531", "5.3.2.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.patchSubscription] = true ∧ bothMaySupport x "ONSSAI" = true
  demands x := emptiesTaiList x = true
  respected := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/taiList\",\"value\":[]}]" }
  broken := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/expiry\",\"value\":\"2027-01-01T00:00:00Z\"}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchMayEmptyTheTaiList.watch : Watch patchMayEmptyTheTaiList where read := nssfMessages "list of TAIs emptied by a patch"

/-- A PATCH of a subscription does not set the list of TAIs to an empty array if the consumer or the NSSF does not support the feature "ONSSAI". -/
abbrev emptyTaiListPatchNeedsTheFeature : Rule (NssfSent "list of TAIs emptied without the feature") where
  sources := [⟨"29.531", "5.3.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.patchSubscription] = true ∧ bothMaySupport x "ONSSAI" = false
  demands x := emptiesTaiList x = false
  respected := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/expiry\",\"value\":\"2027-01-01T00:00:00Z\"}]" (facts := [.known "feature that the peer lacks" "ONSSAI"]) }
  broken := { sent := nssfAsk .patchSubscription "[{\"op\":\"replace\",\"path\":\"/taiList\",\"value\":[]}]" (facts := [.known "feature that the sender lacks" "ONSSAI"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyTaiListPatchNeedsTheFeature.watch : Watch emptyTaiListPatchNeedsTheFeature where read := nssfMessages "list of TAIs emptied without the feature"

/-! ## Optional attributes -/

/-- An optional attribute of a request on availability information: whether it is there, and whether its condition holds, `none` if this is not known. -/
def optionalInAvailability {a : String} (x : NssfSent a) : List (Bool × Option Bool) :=
  let j := x.json; let events := eventsOf j; let status := some (events.contains statusEvent); let entries := elementsAt j "supportedNssaiAvailabilityData"
  match x.op with
  | some .putAvailability => [(j.has "amfSetId", some true), (entries.any (·.has "nsagInfos"), some true), (entries.any (·.has "taiList"), some (bothMaySupport x "ONSSAI")), (entries.any (·.has "taiRangeList"), some (bothMaySupport x "ONSSAI"))]
  | some .patchAvailability => [((patchChanges j).any (fun (p, v) => mentions p "nsagInfos" || (objectsIn 16 v).any (·.has "nsagInfos")), some true)]
  | some .subscribeToEvents => [(j.has "expiry", some true), (j.has "amfSetId", status), (j.has "amfId", status), (j.has "taiRangeList", if x.isNot .knowsOnssaiSupport then some false else status),
      (j.has "allAmfSetTaiInd", some (j.has "amfSetId" && bothMaySupport x "SATAS"))] ++ if j.has "nsrpSubscribeInfo" then [((within j "nsrpSubscribeInfo").has "plmnId", some true)] else []
  | _ => []

/-- A request on availability information may have its optional attributes (`optionalInAvailability`). The PUT of the information: the AMF set of the consumer, NSAG information, and, with the feature "ONSSAI", more TAIs or ranges of TAIs with the same slices. A PATCH of it: changes of the NSAG information. A subscription: a suggested expiry time; for changes in the status of S-NSSAIs, the AMF set to which it is limited, the identity of the consumer, and ranges of TAIs beside the list or in its place; with an AMF set and the feature "SATAS", whether it is for all the tracking areas of the set; for the replacement of slices, the PLMN of the S-NSSAIs, also when it does not have to be there. -/
abbrev optionalAvailabilityAttributesMayBeGiven : Rule (NssfSent "optional attributes on availability") where
  sources := [⟨"29.531", "5.3.1"⟩, ⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.6.2.2"⟩, ⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.11"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ ∃ p ∈ optionalInAvailability x, p.2 = some true
  demands x := ∃ p ∈ optionalInAvailability x, p.2 = some true ∧ p.1 = true
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"nsagInfos\":[{\"nsagIds\":[3],\"snssaiList\":[{\"sst\":1}]}]}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAvailabilityAttributesMayBeGiven.watch : Watch optionalAvailabilityAttributesMayBeGiven where read := nssfMessages "optional attributes on availability"

/-- A request on availability information does not have an optional attribute whose condition does not hold (`optionalInAvailability`). In a subscription: no AMF set, no identity of the AMF and no range of TAIs without the event of changes in the status of S-NSSAIs; no range of TAIs either as long as the consumer does not know that the NSSF supports "ONSSAI"; no `allAmfSetTaiInd` without an AMF set, or without the feature "SATAS". In a PUT: no further TAIs and no ranges of TAIs without the feature "ONSSAI". -/
abbrev optionalAvailabilityAttributesStayInTheirCase : Rule (NssfSent "optional attributes on availability out of their case") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ ∃ p ∈ optionalInAvailability x, p.2 = some false
  demands x := ∀ p ∈ optionalInAvailability x, p.2 = some false → p.1 = false
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}", told := [(.knowsOnssaiSupport, false)] }
  broken := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"allAmfSetTaiInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAvailabilityAttributesStayInTheirCase.watch : Watch optionalAvailabilityAttributesStayInTheirCase where read := nssfMessages "optional attributes on availability out of their case"

/-! ## What the information says -/

/-- The tracking areas for which an entry of availability data gives its slices one by one: that of `tai` and those of `taiList`. -/
def areasOf (entry : Json) : List String := (entry.values "tai" ++ elementsAt entry "taiList").filterMap (textAt · "tac")
/-- Each tracking area with each slice, written as in the facts. -/
def slicesByArea (entries : List Json) : List String := entries.flatMap fun e => (areasOf e).flatMap fun t => (snssaisAt e "supportedSnssaiList").map fun s => t ++ " = " ++ s
def associationsIn (j : Json) : List String := (objectsIn 16 j).flatMap fun o => (elementsAt o "nsagInfos").flatMap fun n =>
  ((elementsAt n "nsagIds").filterMap Json.integer?).flatMap fun g => (snssaisAt n "snssaiList").map fun s => toString g.toNat ++ " = " ++ s
/-- The entries of availability data in a message, supported or authorized, also among the new values of a patch. -/
def availabilityEntries {a : String} (x : NssfSent a) : List Json := (objectsIn 16 x.json).filter fun o => o.has "tai" && o.has "supportedSnssaiList"
/-- The attributes of a request on availability information: the texts that each has, if it is there, and what the consumer knows them to be (the things of `FiveG/Nssf/Events.lean`). A list that is empty because it stands for all is not compared, nor are slices given for a range of tracking areas. -/
def availabilityRequestTexts {a : String} (x : NssfSent a) : List (Option (List String) × String) :=
  let j := x.json; let replacement := within j "nsrpSubscribeInfo"; let instances := within j "nsiunSubscribeInfo"
  let list (o : Json) (n : String) (l : List String) : Option (List String) := if o.has n && !isEmptyList o n then some l else none
  match x.op with
  | some .putAvailability => [(if (availabilityEntries x).any (·.has "taiRangeList") then none else some (slicesByArea (elementsAt j "supportedNssaiAvailabilityData")), "S-NSSAI supported in a TA"), (if (associationsIn j).isEmpty then none else some (associationsIn j), "NSAG association"), (list j "amfSetId" (textAt j "amfSetId").toList, "AMF set of the consumer")]
  | some .subscribeToEvents => [(if j.has "taiRangeList" then none else list j "taiList" ((elementsAt j "taiList").filterMap (textAt · "tac")), "TAC that the consumer supports"),
      (list replacement "snssaiToSubscribe" (snssaisAt replacement "snssaiToSubscribe"), "S-NSSAI to watch for replacement"), (list replacement "plmnId" ((replacement.values "plmnId").map networkOf), "PLMN of the S-NSSAI to watch"),
      (list instances "snssaiToSubscribe" (snssaisAt instances "snssaiToSubscribe"), "S-NSSAI of a slice instance to watch"), (list instances "nsiToSubscribe" ((elementsAt instances "nsiToSubscribe").filterMap Json.string?), "NSI to watch"),
      (list j "validityTimeSubList" (snssaisAt j "validityTimeSubList"), "S-NSSAI to watch for validity time")]
  | _ => []

/-- What a request on availability information says is what the consumer knows (`availabilityRequestTexts`), all of it and nothing else. In the PUT: for each tracking area, the S-NSSAIs that the NF and the access network support; the associations between NSAGs and S-NSSAIs; the AMF set of the consumer. In a subscription: the tracking areas that the consumer supports, if they are listed one by one; the S-NSSAIs to watch for replacement, of the VPLMN or of the HPLMN, and their PLMN; the slice instances to watch, and the S-NSSAIs of slice instances; the S-NSSAIs whose validity time is to be watched. -/
abbrev availabilityRequestIsTrue : Rule (NssfSent "truth of a request on availability") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.2"⟩, ⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.8"⟩,
    ⟨"29.531", "6.2.6.2.11"⟩, ⟨"29.531", "6.2.6.2.12"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ comparable x (availabilityRequestTexts x) ≠ []
  demands x := ∀ p ∈ comparable x (availabilityRequestTexts x), sameSet p.1 p.2 = true
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" (facts := [.known "S-NSSAI supported in a TA" "0000a1 = 1"]) }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" (facts := [.known "S-NSSAI supported in a TA" "0000a1 = 1", .known "S-NSSAI supported in a TA" "0000a1 = 2-0000ab"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availabilityRequestIsTrue.watch : Watch availabilityRequestIsTrue where read := nssfMessages "truth of a request on availability"

def sameArea (a b : Json) : Bool := networkOf (within a "plmnId") == networkOf (within b "plmnId") && ((textAt a "tac").any fun s => (textAt b "tac").any (sameText s)) && (textAt a "nid") == (textAt b "nid")
/-- The range of tracking areas has this one: the PLMN is the same, and the TAC is between the first and the last of a range. -/
def rangeHas (range tai : Json) : Bool := networkOf (within range "plmnId") == networkOf (within tai "plmnId") && (elementsAt range "tacRangeList").any fun r => match (textAt r "start").bind (hexNumber ·.toList), (textAt r "end").bind (hexNumber ·.toList), (textAt tai "tac").bind (hexNumber ·.toList) with
  | some s, some e, some t => s ≤ t && t ≤ e
  | _, _, _ => false

/-- In availability data, supported or authorized, `taiList` does not have the tracking area that `tai` already gives. -/
abbrev areaIsNotListedTwice : Rule (NssfSent "further tracking areas") where
  sources := [⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.opIn [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription, .notifyEvents] = true ∧ (availabilityEntries x).any (·.has "taiList") = true
  demands x := ∀ e ∈ availabilityEntries x, ∀ t ∈ e.values "tai", ∀ u ∈ elementsAt e "taiList", sameArea t u = false
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a2\"}]}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaIsNotListedTwice.watch : Watch areaIsNotListedTwice where read := nssfMessages "further tracking areas"

/-- In availability data, supported or authorized, a range of `taiRangeList` may contain the tracking area of `tai`. -/
abbrev rangeMayCoverTheArea : Rule (NssfSent "range around the tracking area") where
  sources := [⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.4"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.opIn [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription, .notifyEvents] = true ∧ (availabilityEntries x).any (·.has "taiRangeList") = true
  demands x := ∃ e ∈ availabilityEntries x, ∃ t ∈ e.values "tai", ∃ r ∈ elementsAt e "taiRangeList", rangeHas r t = true
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"taiRangeList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tacRangeList\":[{\"start\":\"000000\",\"end\":\"0000ff\"}]}]}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"taiRangeList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tacRangeList\":[{\"start\":\"0000b0\",\"end\":\"0000ff\"}]}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangeMayCoverTheArea.watch : Watch rangeMayCoverTheArea where read := nssfMessages "range around the tracking area"

/-- A consumer does not give restricted S-NSSAIs: `restrictedSnssaiList` stands only in what the NSSF sends. -/
abbrev restrictionsComeFromTheNssf : Rule (NssfSent "restrictions from a consumer") where
  sources := [⟨"29.531", "6.2.6.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription] = true
  demands x := ∀ o ∈ objectsIn 16 x.json, o.has "restrictedSnssaiList" = false
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"restrictedSnssaiList\":[{\"homePlmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"sNssaiList\":[{\"sst\":1}]}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsComeFromTheNssf.watch : Watch restrictionsComeFromTheNssf where read := nssfMessages "restrictions from a consumer"

/-! ## Answers of the NSSF -/

/-- The data on availability that the NSSF authorizes, in an answer or in a notification. -/
def authorizedEntries {a : String} (x : NssfSent a) : List Json := elementsAt x.json "authorizedNssaiAvailabilityData"
def bringsAuthorized {a : String} (x : NssfSent a) : Bool := x.byNssf && (x.grants [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription] || x.asksFor [.notifyEvents]) && x.json.has "authorizedNssaiAvailabilityData"
/-- Each tracking area with each S-NSSAI restricted there, and the PLMN for which it is restricted. -/
def restrictionsByArea (entries : List Json) : List String := entries.flatMap fun e => (areasOf e).flatMap fun t => (elementsAt e "restrictedSnssaiList").flatMap fun r => (snssaisAt r "sNssaiList").flatMap fun s =>
  (if isTrue r "roamingRestriction" then ["all"] else (r.values "homePlmnId" ++ elementsAt r "homePlmnIdList").map networkOf).map fun p => t ++ " = " ++ s ++ " for " ++ p
/-- What the authorized data say, and what the NSSF knows it to be. Slices given for a range of tracking areas are not compared. -/
def authorizedTexts {a : String} (x : NssfSent a) : List (Option (List String) × String) :=
  let byRange := (authorizedEntries x).any (·.has "taiRangeList")
  [(if byRange then none else some (slicesByArea (authorizedEntries x)), "S-NSSAI authorized in a TA"), (if byRange then none else some (restrictionsByArea (authorizedEntries x)), "S-NSSAI restricted in a TA"), (some (associationsIn x.json), "NSAG association")]

/-- The authorized availability data that the NSSF sends are complete and true (`authorizedTexts`): for each tracking area, all the S-NSSAIs that the NF and the access network support there and that the NSSF authorizes, and no other one; the S-NSSAIs restricted there, each for the PLMNs of its restriction, or for all of them if `roamingRestriction` is true; the associations between NSAGs and S-NSSAIs. This holds for the answer to a PUT or a PATCH, which gives the state after the change, for the answers on a subscription, and for a notification, which gives all the tracking areas of the subscription. -/
abbrev authorizedAvailabilityIsTrue : Rule (NssfSent "truth of the authorized availability") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.6.2.4"⟩, ⟨"29.531", "6.2.6.2.5"⟩,
    ⟨"29.531", "6.2.6.2.6"⟩, ⟨"29.531", "6.2.6.2.9"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := bringsAuthorized x = true ∧ comparable x (authorizedTexts x) ≠ []
  demands x := ∀ p ∈ comparable x (authorizedTexts x), sameSet p.1 p.2 = true
  respected := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"restrictedSnssaiList\":[{\"homePlmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"sNssaiList\":[{\"sst\":1}]}]}]}" (facts := [.known "S-NSSAI authorized in a TA" "0000a1 = 1", .known "S-NSSAI restricted in a TA" "0000a1 = 1 for 999-01"]) }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" (facts := [.known "S-NSSAI authorized in a TA" "0000a1 = 1", .known "S-NSSAI authorized in a TA" "0000a2 = 1"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedAvailabilityIsTrue.watch : Watch authorizedAvailabilityIsTrue where read := nssfMessages "truth of the authorized availability"

/-- The authorized availability data that the NSSF sends, in an answer to an update or on a subscription and in a notification, have nothing for a tracking area where it authorizes no supported S-NSSAI. -/
abbrev areaWithoutSlicesIsLeftOut : Rule (NssfSent "tracking areas without authorized slice") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "5.3.2.5.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := bringsAuthorized x = true ∧ x.known "TAC without authorized S-NSSAI" ≠ []
  demands x := ∀ t ∈ x.known "TAC without authorized S-NSSAI", ((authorizedEntries x).flatMap areasOf).any (sameText t) = false
  respected := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" (facts := [.known "TAC without authorized S-NSSAI" "0000a2"]) }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" (facts := [.known "TAC without authorized S-NSSAI" "0000a1"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaWithoutSlicesIsLeftOut.watch : Watch areaWithoutSlicesIsLeftOut where read := nssfMessages "tracking areas without authorized slice"

/-- An optional attribute of the authorized data: whether it is there, and whether its condition is known to hold. -/
def optionalInAuthorized {a : String} (x : NssfSent a) : List (Bool × Bool) := let entries := authorizedEntries x; let restricted := entries.flatMap (elementsAt · "restrictedSnssaiList"); let ranges := bothMaySupport x "ONSSAI"
  [(entries.any (·.has "restrictedSnssaiList"), true), (entries.any (·.has "nsagInfos"), true), (entries.any (·.has "taiList"), ranges), (entries.any (·.has "taiRangeList"), ranges),
    (restricted.any (·.has "homePlmnIdList"), ranges), (restricted.any (·.has "roamingRestriction"), ranges)]

/-- For a tracking area, the authorized availability data may have the S-NSSAIs that are restricted there for each PLMN, and the associations of NSAGs with S-NSSAIs. With the feature "ONSSAI" they may also have further TAIs or ranges of TAIs with the same S-NSSAIs, and a restriction may have further home PLMNs, or say with `roamingRestriction` whether it is for all of them. -/
abbrev authorizedDataMayHaveMore : Rule (NssfSent "optional attributes of the authorized data") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "6.2.6.2.4"⟩, ⟨"29.531", "6.2.6.2.5"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := bringsAuthorized x = true ∧ authorizedEntries x ≠ []
  demands x := ∃ p ∈ optionalInAuthorized x, p.2 = true ∧ p.1 = true
  respected := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"restrictedSnssaiList\":[{\"homePlmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"sNssaiList\":[{\"sst\":1}]}]}]}" }
  broken := { sent := nssfAnswer (nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}") 200 "{\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedDataMayHaveMore.watch : Watch authorizedDataMayHaveMore where read := nssfMessages "optional attributes of the authorized data"

/-- The NSAG information in a message, in its body. -/
def nsagsIn {a : String} (x : NssfSent a) : List Json := (objectsIn 16 x.json).flatMap (elementsAt · "nsagInfos")

/-- The information on NSAGs may give, with `taiList` or `taiRangeList`, the tracking areas where the association of the NSAGs with the S-NSSAIs is valid. -/
abbrev nsagMayBeLimitedToAreas : Rule (NssfSent "tracking areas of an NSAG") where
  sources := [⟨"29.531", "6.1.6.2.14"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.op.isSome = true ∧ nsagsIn x ≠ []
  demands x := ∃ n ∈ nsagsIn x, n.has "taiList" = true ∨ n.has "taiRangeList" = true
  respected := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"nsagInfos\":[{\"nsagIds\":[3],\"snssaiList\":[{\"sst\":1}],\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}]}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}],\"nsagInfos\":[{\"nsagIds\":[3],\"snssaiList\":[{\"sst\":1}]}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsagMayBeLimitedToAreas.watch : Watch nsagMayBeLimitedToAreas where read := nssfMessages "tracking areas of an NSAG"

/-- The URI is that of a subscription with this identity: the path of the resource, behind any apiRoot. -/
def isSubscriptionUri (uri id : String) : Bool := id != "" && (Http.Uri.read uri).any fun u => (afterApi u.path) == some ["v1", "nssai-availability", "subscriptions", id] where
  afterApi (path : List String) : Option (List String) := Nrf.afterSegment "nnssf-nssaiavailability" path

/-- The answer 201 to the creation of a subscription has in its Location header the URI of the new subscription, under the resource of the subscriptions, and this URI ends with the identity that the body gives as `subscriptionId`. -/
abbrev createdSubscriptionIsAtItsUri : Rule (NssfSent "URI of a new subscription") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.2"⟩, ⟨"29.531", "6.2.6.2.9"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.answersTo [.subscribeToEvents] = true ∧ x.byNf = true ∧ x.status = 201
  demands x := ∃ l ∈ x.header "location", ∃ i ∈ textAt x.json "subscriptionId", isSubscriptionUri l i = true
  respected := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  broken := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-8")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSubscriptionIsAtItsUri.watch : Watch createdSubscriptionIsAtItsUri where read := nssfMessages "URI of a new subscription"

/-- The events of the subscription that a message is about: those of the request that creates it, or of the earlier one that did, with those that a modification added: this one, or an earlier one that the sender knows. Empty if the creation is not known. -/
def eventsAsked {a : String} (x : NssfSent a) : List String := if x.opIn [.subscribeToEvents] then eventsOf x.askedJson else match x.follows with
  | some t => eventsOf t.request.json ++ x.known "event added to the subscription" ++
      if x.opIn [.patchSubscription] then (patchChanges x.askedJson).flatMap fun (p, v) => if mentions p "additionalEvents" then v.string?.toList ++ v.items.filterMap Json.string? else [] else []
  | none => []
/-- An optional attribute of the answer on a subscription: whether it is there, and whether its condition holds, `none` if this is not known. -/
def optionalInCreated {a : String} (x : NssfSent a) : List (Bool × Option Bool) := let events := eventsAsked x
  [(x.json.has "expiry", some true), (x.json.has "authorizedNssaiAvailabilityData", if events.isEmpty then none else if events.contains statusEvent then nssfSays x.told .authorizedAvailable else some false),
    (x.json.has "acceptedEvents", if events.isEmpty then none else some (1 < events.length))]

/-- The answer to the creation or the modification of a subscription has an expiry time when the policy of the operator, with the time that the consumer suggested, requires one. -/
abbrev neededExpiryIsGiven : Rule (NssfSent "expiry of a subscription") where
  sources := [⟨"29.531", "6.2.6.2.9"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.grants [.subscribeToEvents, .patchSubscription] = true ∧ x.is .expiryNeeded = true
  demands x := x.json.has "expiry" = true
  respected := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\",\"expiry\":\"2027-01-01T00:00:00Z\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")], told := [(.expiryNeeded, true)] }
  broken := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")], told := [(.expiryNeeded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededExpiryIsGiven.watch : Watch neededExpiryIsGiven where read := nssfMessages "expiry of a subscription"

/-- The answer to the creation or the modification of a subscription may have an expiry time; the authorized availability data, if the subscription is to changes in the status of S-NSSAIs and the NSSF has the data; and the list of accepted events, if the subscription is to several events. -/
abbrev optionalSubscriptionDataMayBeGiven : Rule (NssfSent "optional attributes of a subscription") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.9"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.grants [.subscribeToEvents, .patchSubscription] = true ∧ ∃ p ∈ optionalInCreated x, p.2 = some true
  demands x := ∃ p ∈ optionalInCreated x, p.2 = some true ∧ p.1 = true
  respected := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"additionalEvents\":[\"SNSSAI_VALIDITY_TIME_REPORT\"],\"validityTimeSubList\":[{\"sst\":1}]}") 201 "{\"subscriptionId\":\"sub-7\",\"acceptedEvents\":[\"SNSSAI_STATUS_CHANGE_REPORT\"]}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  broken := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSubscriptionDataMayBeGiven.watch : Watch optionalSubscriptionDataMayBeGiven where read := nssfMessages "optional attributes of a subscription"

/-- The answer to the creation or the modification of a subscription does not have authorized availability data if the subscription is not to changes in the status of S-NSSAIs, nor a list of accepted events if it is to one event only. -/
abbrev optionalSubscriptionDataStayInTheirCase : Rule (NssfSent "optional attributes of a subscription out of their case") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.9"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.grants [.subscribeToEvents, .patchSubscription] = true ∧ ∃ p ∈ optionalInCreated x, p.2 = some false
  demands x := ∀ p ∈ optionalInCreated x, p.2 = some false → p.1 = false
  respected := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\"}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  broken := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}") 201 "{\"subscriptionId\":\"sub-7\",\"acceptedEvents\":[\"SNSSAI_STATUS_CHANGE_REPORT\"]}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSubscriptionDataStayInTheirCase.watch : Watch optionalSubscriptionDataStayInTheirCase where read := nssfMessages "optional attributes of a subscription out of their case"

/-- The list of accepted events in the answer on a subscription has the events that the NSSF accepted, and only events of the subscription. -/
abbrev acceptedEventsAreTrue : Rule (NssfSent "accepted events") where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.2.6.2.9"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.grants [.subscribeToEvents, .patchSubscription] = true ∧ x.json.has "acceptedEvents" = true ∧ eventsAsked x ≠ []
  demands x := let accepted := (elementsAt x.json "acceptedEvents").filterMap Json.string?
    (∀ e ∈ accepted, e ∈ eventsAsked x) ∧ (x.known "accepted event" ≠ [] → sameSet accepted (x.known "accepted event") = true)
  respected := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"additionalEvents\":[\"SNSSAI_VALIDITY_TIME_REPORT\"],\"validityTimeSubList\":[{\"sst\":1}]}") 201 "{\"subscriptionId\":\"sub-7\",\"acceptedEvents\":[\"SNSSAI_STATUS_CHANGE_REPORT\"]}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] [.known "accepted event" "SNSSAI_STATUS_CHANGE_REPORT"] }
  broken := { sent := nssfAnswer (nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}],\"additionalEvents\":[\"SNSSAI_VALIDITY_TIME_REPORT\"],\"validityTimeSubList\":[{\"sst\":1}]}") 201 "{\"subscriptionId\":\"sub-7\",\"acceptedEvents\":[\"SNSSAI_REPLACEMENT_REPORT\"]}" [("location", "https://nssf1.example.com/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/sub-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedEventsAreTrue.watch : Watch acceptedEventsAreTrue where read := nssfMessages "accepted events"

end FiveG.Nssf
