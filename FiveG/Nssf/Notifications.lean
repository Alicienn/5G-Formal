import FiveG.Nssf.Availability

/-! The notifications of the NSSF: when they are sent and when not, what they contain, and what the consumer does with them (29.531 5.3.2.5, 6.2.5, 6.2.6.2.10). -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue)

/-! ## When a consumer is notified -/

/-- Something happened to the event that `about` names. -/
def eventHappened (x : NssfDecided .notifies) : Bool :=
  (x.about == statusEvent && x.is .availabilityChanged && x.isNot .causedByThisConsumer) || (x.about == instanceEvent && x.is .nsiUnavailable && x.is .featureSupported) ||
  (x.about == replacementEvent && ((x.is .snssaiUnavailable && x.is .featureSupported) || (x.is .snssaiAvailableAgain && !x.isNot .featureSupported))) || (x.about == validityEvent && x.is .validityChanged)
/-- A reason for which no notification of this event goes to this consumer. -/
def noticeExcluded (x : NssfDecided .notifies) : Bool :=
  x.isNot .subscribedToIt || x.is .subscriptionExpired || (x.about == statusEvent && (x.is .causedByThisConsumer || (x.is .noneAuthorizedAnywhere && x.isNot .subscriberSupportsEanan)))

/-- The NSSF notifies a consumer of an event to which it subscribed: a change, in a tracking area, of the S-NSSAIs that are available or restricted there, unless the change comes from an update by this very AMF; with the feature NSIUN, a slice instance that becomes congested or unavailable; with the feature NSRP, an S-NSSAI that becomes unavailable, and later that it is available again; a change of the validity time of an S-NSSAI. A subscription that has expired is not concerned, nor a consumer without the feature "EANAN" when no S-NSSAI is authorized in any tracking area. -/
abbrev eventsAreNotified : Rule (NssfDecided .notifies) where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.5.2.1"⟩, ⟨"29.531", "6.2.5.2.2"⟩, ⟨"29.531", "6.2.6.3.3"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.is .subscribedToIt = true ∧ eventHappened x = true ∧ noticeExcluded x = false
  demands x := x.done = true
  respected := { nfType := "NSSF", about := replacementEvent, told := [(.subscribedToIt, true), (.featureSupported, true), (.snssaiUnavailable, true)], done := true }
  broken := { nfType := "NSSF", about := statusEvent, told := [(.subscribedToIt, true), (.availabilityChanged, true), (.causedByThisConsumer, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsAreNotified.watch : Watch eventsAreNotified where read := nssfDecided .notifies

/-- The NSSF does not notify an event to a consumer that has no subscription to it for the S-NSSAI, slice instance or tracking area concerned, nor after the subscription has expired. It does not notify a change in the status of S-NSSAIs to the AMF whose update caused it, nor, when no S-NSSAI is authorized in any tracking area, to a consumer that did not tell support of the feature "EANAN". -/
abbrev noticesAreHeldBack : Rule (NssfDecided .notifies) where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.9"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ noticeExcluded x = true
  demands x := x.done = false
  respected := { nfType := "NSSF", about := statusEvent, told := [(.subscribedToIt, true), (.causedByThisConsumer, true)], done := false }
  broken := { nfType := "NSSF", about := statusEvent, told := [(.subscribedToIt, true), (.causedByThisConsumer, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticesAreHeldBack.watch : Watch noticesAreHeldBack where read := nssfDecided .notifies

/-! ## What a notification has -/

/-- A notification of the NSSF. -/
def isNotice {a : String} (x : NssfSent a) : Bool := x.asksFor [.notifyEvents] && x.byNssf
/-- The attribute of a notification for each event, the event, and whether it is what the NSSF notifies here. -/
def noticeParts {a : String} (x : NssfSent a) : List (String × String × Bool) := [("authorizedNssaiAvailabilityData", statusEvent, x.is .availabilityChanged),
  ("altNssai", replacementEvent, x.is .snssaiUnavailable || x.is .snssaiAvailableAgain), ("unavailableNsiList", instanceEvent, x.is .nsiUnavailable), ("nssaiValidityTimeInfoList", validityEvent, x.is .validityChanged)]

/-- A notification has the attribute of each event that it reports (`noticeParts`): the authorized availability data for a change in the status of S-NSSAIs; `altNssai` for the replacement of slices; `unavailableNsiList` for slice instances that are congested or unavailable; for a changed validity time, `nssaiValidityTimeInfoList`, and not only the deprecated `nssaiValidityTimeInfo`. -/
abbrev noticeHasThePartOfItsEvent : Rule (NssfSent "parts of a notification") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ ∃ p ∈ noticeParts x, p.2.2 = true
  demands x := ∀ p ∈ noticeParts x, p.2.2 = true → x.json.has p.1 = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"unavailableNsiList\":[\"nsi-3\"]}", told := [(.nsiUnavailable, true)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"nssaiValidityTimeInfo\":{\"1\":\"2027-01-01T00:00:00Z\"}}", told := [(.validityChanged, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeHasThePartOfItsEvent.watch : Watch noticeHasThePartOfItsEvent where read := nssfMessages "parts of a notification"

/-- A notification has no attribute of an event to which the subscription does not apply (`noticeParts`). -/
abbrev noticeStaysInTheSubscription : Rule (NssfSent "events of a notification") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ eventsAsked x ≠ []
  demands x := ∀ p ∈ noticeParts x, x.json.has p.1 = true → p.2.1 ∈ eventsAsked x
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", follows := some (nssfCreation "{\"event\":\"SNSSAI_REPLACEMENT_REPORT\"}") }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", follows := some (nssfCreation "{\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeStaysInTheSubscription.watch : Watch noticeStaysInTheSubscription where read := nssfMessages "events of a notification"

/-- The `subscriptionId` of a notification is the identity that the NSSF gave to the subscription when it was created. -/
abbrev noticeNamesItsSubscription : Rule (NssfSent "subscription of a notification") where
  sources := [⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ ∃ t ∈ x.follows, ∃ r ∈ t.response, r.json.has "subscriptionId" = true
  demands x := ∀ t ∈ x.follows, ∀ r ∈ t.response, textAt x.json "subscriptionId" = textAt r.json "subscriptionId"
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", follows := some (nssfCreation "{}") }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", follows := some (nssfCreation "{}" "sub-8") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeNamesItsSubscription.watch : Watch noticeNamesItsSubscription where read := nssfMessages "subscription of a notification"

/-- What a notification reports, if it does, and what the NSSF knows of the changes (the things of `FiveG/Nssf/Events.lean`). -/
def noticeTexts {a : String} (x : NssfSent a) : List (Option (List String) × String) := let j := x.json
  [(if j.has "altNssai" then some ((elementsAt j "altNssai").flatMap fun e => (e.values "snssai").map snssaiKey) else none, "S-NSSAI whose status changed"),
    (if j.has "unavailableNsiList" then some ((elementsAt j "unavailableNsiList").filterMap Json.string?) else none, "NSI whose status changed"),
    (if j.has "nssaiValidityTimeInfoList" then some (keysAt j "nssaiValidityTimeInfoList") else none, "S-NSSAI whose validity time changed")]

/-- A notification reports what changed, all of it and nothing else: the S-NSSAIs that became unavailable or available, the slice instances whose status changed, the S-NSSAIs whose validity time changed, each with its validity time. -/
abbrev noticeIsTrue : Rule (NssfSent "truth of a notification") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ comparable x (noticeTexts x) ≠ []
  demands x := ∀ p ∈ comparable x (noticeTexts x), sameSet p.1 p.2 = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}" [.known "S-NSSAI whose status changed" "1"] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}" [.known "S-NSSAI whose status changed" "1", .known "S-NSSAI whose status changed" "3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noticeIsTrue.watch : Watch noticeIsTrue where read := nssfMessages "truth of a notification"

/-! ## Replacement of slices -/

/-- The entries of a notification on S-NSSAIs that have this status. -/
def replacements {a : String} (x : NssfSent a) (status : String) : List Json := (elementsAt x.json "altNssai").filter fun e => textAt e "status" == some status

/-- In a notification on the replacement of slices, each S-NSSAI has its current status: an S-NSSAI that became unavailable is there with UNAVAILABLE, and one that is available again with AVAILABLE. -/
abbrev replacementSaysTheStatus : Rule (NssfSent "status of the slices") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ x.json.has "altNssai" = true
  demands x := (∀ e ∈ elementsAt x.json "altNssai", e.has "status" = true) ∧ (x.is .snssaiUnavailable = true → replacements x "UNAVAILABLE" ≠ []) ∧ (x.is .snssaiAvailableAgain = true → replacements x "AVAILABLE" ≠ [])
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", told := [(.snssaiUnavailable, true)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", told := [(.snssaiAvailableAgain, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementSaysTheStatus.watch : Watch replacementSaysTheStatus where read := nssfMessages "status of the slices"

/-- For each S-NSSAI that a notification reports as unavailable, it gives the S-NSSAI to be replaced and the alternative one together. This holds for S-NSSAIs of the VPLMN and of the HPLMN too. -/
abbrev replacementGivesTheAlternative : Rule (NssfSent "alternative S-NSSAI") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.3.3"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ replacements x "UNAVAILABLE" ≠ []
  demands x := ∀ e ∈ replacements x "UNAVAILABLE", e.has "snssai" = true ∧ e.has "altSnssai" = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}" }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementGivesTheAlternative.watch : Watch replacementGivesTheAlternative where read := nssfMessages "alternative S-NSSAI"

/-- When a roaming UE is concerned and the S-NSSAIs to be replaced are those of the HPLMN, the notification gives the identity of the HPLMN with each of them. -/
abbrev homeReplacementNamesThePlmn : Rule (NssfSent "PLMN of the replaced slices") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ replacements x "UNAVAILABLE" ≠ [] ∧ x.is .roaming = true ∧ x.is .homeSnssaiMeant = true
  demands x := ∀ e ∈ replacements x "UNAVAILABLE", e.has "plmnId" = true ∧ ∀ p ∈ x.known "PLMN of the S-NSSAI to watch", (e.values "plmnId").map networkOf = [p]
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2},\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}}]}", told := [(.roaming, true), (.homeSnssaiMeant, true)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", told := [(.roaming, true), (.homeSnssaiMeant, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeReplacementNamesThePlmn.watch : Watch homeReplacementNamesThePlmn where read := nssfMessages "PLMN of the replaced slices"

/-- For each S-NSSAI that a notification reports as available again, `nsReplTerminInd` says how the replacement ends: it stops for new UEs, or it is terminated for all UEs, whose PDU sessions go back to the S-NSSAI. -/
abbrev endOfReplacementIsExplained : Rule (NssfSent "end of a replacement") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ replacements x "AVAILABLE" ≠ []
  demands x := ∀ e ∈ replacements x "AVAILABLE", textAt e "nsReplTerminInd" = some "NEW_UES_TERMINATION" ∨ textAt e "nsReplTerminInd" = some "ALL_UES_TERMINATION"
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"AVAILABLE\",\"nsReplTerminInd\":\"NEW_UES_TERMINATION\"}]}" }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"AVAILABLE\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfReplacementIsExplained.watch : Watch endOfReplacementIsExplained where read := nssfMessages "end of a replacement"

/-- A notification on the replacement of slices may say how the replacement mitigates a congestion: the percentage of the registered UEs to which it applies, or that it applies to the UEs that newly register with the S-NSSAI. -/
abbrev mitigationMayBeGiven : Rule (NssfSent "mitigation of a congestion") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ x.json.has "altNssai" = true ∧ x.is .nearCongestion = true
  demands x := ∃ e ∈ elementsAt x.json "altNssai", (within e "mitigationInfo").has "percValueNumUes" = true ∨ isTrue (within e "mitigationInfo") "newUesInd" = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2},\"mitigationInfo\":{\"percValueNumUes\":40}}]}", told := [(.nearCongestion, true)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"altNssai\":[{\"snssai\":{\"sst\":1},\"status\":\"UNAVAILABLE\",\"altSnssai\":{\"sst\":2}}]}", told := [(.nearCongestion, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mitigationMayBeGiven.watch : Watch mitigationMayBeGiven where read := nssfMessages "mitigation of a congestion"

/-! ## Empty availability data -/

/-- When no supported S-NSSAI is authorized in any tracking area, a notification on the status of S-NSSAIs to a consumer that told support of the feature "EANAN" has an empty array as authorized availability data. -/
abbrev nothingAuthorizedIsAnEmptyArray : Rule (NssfSent "empty availability data") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ x.is .availabilityChanged = true ∧ x.is .noneAuthorizedAnywhere = true ∧ x.is .subscriberSupportsEanan = true
  demands x := isEmptyList x.json "authorizedNssaiAvailabilityData" = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"authorizedNssaiAvailabilityData\":[]}", told := [(.availabilityChanged, true), (.noneAuthorizedAnywhere, true), (.subscriberSupportsEanan, true)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}", told := [(.availabilityChanged, true), (.noneAuthorizedAnywhere, true), (.subscriberSupportsEanan, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingAuthorizedIsAnEmptyArray.watch : Watch nothingAuthorizedIsAnEmptyArray where read := nssfMessages "empty availability data"

/-- The authorized availability data of a notification are not an empty array if the consumer did not tell support of the feature "EANAN", nor if an S-NSSAI is authorized in some tracking area. -/
abbrev emptyArrayIsForEanan : Rule (NssfSent "empty availability data without the feature") where
  sources := [⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := isNotice x = true ∧ (x.isNot .subscriberSupportsEanan = true ∨ x.isNot .noneAuthorizedAnywhere = true)
  demands x := isEmptyList x.json "authorizedNssaiAvailabilityData" = false
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"authorizedNssaiAvailabilityData\":[{\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"},\"supportedSnssaiList\":[{\"sst\":1}]}]}", told := [(.noneAuthorizedAnywhere, false)] }
  broken := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"authorizedNssaiAvailabilityData\":[]}", told := [(.subscriberSupportsEanan, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyArrayIsForEanan.watch : Watch emptyArrayIsForEanan where read := nssfMessages "empty availability data without the feature"

/-! ## What the consumer does with it -/

/-- A consumer that receives authorized availability data in a notification puts them in the place of those that it received before. -/
abbrev newDataReplaceTheOld : Rule (NssfDecided .replacesStored) where
  sources := [⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byNssf = false ∧ x.isNot .emptyListReceived = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.emptyListReceived, false)], done := true }
  broken := { nfType := "AMF", told := [(.emptyListReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newDataReplaceTheOld.watch : Watch newDataReplaceTheOld where read := nssfDecided .replacesStored

/-- A consumer that receives a notification with an empty array of authorized availability data removes those that it has from the NSSF. -/
abbrev emptyArrayRemovesTheOld : Rule (NssfDecided .removesStored) where
  sources := [⟨"29.531", "6.2.6.2.10"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byNssf = false ∧ x.is .emptyListReceived = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.emptyListReceived, true)], done := true }
  broken := { nfType := "AMF", told := [(.emptyListReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyArrayRemovesTheOld.watch : Watch emptyArrayRemovesTheOld where read := nssfDecided .removesStored

/-- A consumer that uses one callback URI for several subscriptions may find the subscription of a notification by its `subscriptionId`. -/
abbrev subscriptionIdMayCorrelate : Rule (NssfDecided .correlates) where
  sources := [⟨"29.531", "6.2.6.2.10"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.is .sharedCallback = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.sharedCallback, true)], done := true }
  broken := { nfType := "AMF", told := [(.sharedCallback, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIdMayCorrelate.watch : Watch subscriptionIdMayCorrelate where read := nssfDecided .correlates

end FiveG.Nssf
