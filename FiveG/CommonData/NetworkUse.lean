import FiveG.CommonData.Readings

/-! What a node that receives a value about the 5G network takes from it, and what it does because of it (29.571 5.4.3 to 5.4.5). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- The receiver takes the flags and small numbers of the types about the network for what their tables say, and the absence of one with a default for its default (`networkFlags`). -/
abbrev networkFlagsAreUnderstood : Rule (CommonConclusion "network flags are understood") where
  sources := [⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.12"⟩, ⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.39"⟩, ⟨"29.571", "5.4.4.43"⟩,
    ⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.4.72"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.4.97"⟩, ⟨"29.571", "5.4.4.98"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows networkFlags x).isEmpty
  demands x := (readRows networkFlags x).all fun m => m.says = x.result
  respected := { type := "AtsssCapability", value := readJson "{\"mptcp\":true}", field := "mpquic", result := "not supported" }
  broken := { type := "AtsssCapability", value := readJson "{\"mptcp\":true}", field := "mpquic", result := "supported" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkFlagsAreUnderstood.watch : Watch networkFlagsAreUnderstood where read := commonConclusions "network flags are understood"

/-- The receiver takes the absence of these attributes for what their tables say (`absenceMeanings`). -/
abbrev absenceIsUnderstood : Rule (CommonConclusion "absence is understood") where
  sources := [⟨"29.571", "5.4.4.13"⟩, ⟨"29.571", "5.4.4.41"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.4.98"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows absenceMeanings x).isEmpty
  demands x := (readRows absenceMeanings x).all fun m => m.says = x.result
  respected := { type := "ScheduledCommunicationTime", value := readJson "{}", field := "daysOfWeek", result := "every day of the week" }
  broken := { type := "ScheduledCommunicationTime", value := readJson "{}", field := "daysOfWeek", result := "no day" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absenceIsUnderstood.watch : Watch absenceIsUnderstood where read := commonConclusions "absence is understood"

/-- Protection of the user plane that is required. -/
def protectionRequired : List CommonDuty := [
  ⟨"protect the integrity of all the traffic of the PDU session", [["upIntegr is REQUIRED"]]⟩,
  ⟨"cipher all the traffic of the PDU session", [["upConfid is REQUIRED"]]⟩]

/-- All the traffic of a PDU session has the protection of the user plane that is required, integrity or ciphering. -/
abbrev requiredProtectionApplies : Rule (DataDeed "required protection applies") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor protectionRequired x
  demands x := x.done = true
  respected := { deed := "protect the integrity of all the traffic of the PDU session", told := [("upIntegr is REQUIRED", true)], done := true }
  broken := { deed := "protect the integrity of all the traffic of the PDU session", told := [("upIntegr is REQUIRED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredProtectionApplies.watch : Watch requiredProtectionApplies where read := commonDeeds "required protection applies"

/-- Protection of the user plane that is preferred. -/
def protectionPreferred : List CommonDuty := [
  ⟨"protect the integrity of all the traffic of the PDU session", [["upIntegr is PREFERRED"]]⟩,
  ⟨"cipher all the traffic of the PDU session", [["upConfid is PREFERRED"]]⟩]

/-- All the traffic of a PDU session should have the protection of the user plane that is preferred, integrity or ciphering. -/
abbrev preferredProtectionShouldApply : Rule (DataDeed "preferred protection should apply") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor protectionPreferred x
  demands x := x.done = true
  respected := { deed := "cipher all the traffic of the PDU session", told := [("upConfid is PREFERRED", true)], done := true }
  broken := { deed := "cipher all the traffic of the PDU session", told := [("upConfid is PREFERRED", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preferredProtectionShouldApply.watch : Watch preferredProtectionShouldApply where read := commonDeeds "preferred protection should apply"

/-- Protection of the user plane that is not needed. -/
def protectionNotNeeded : List CommonDuty := [
  ⟨"protect the integrity of traffic of the PDU session", [["upIntegr is NOT_NEEDED"]]⟩,
  ⟨"cipher traffic of the PDU session", [["upConfid is NOT_NEEDED"]]⟩]

/-- A PDU session has no integrity protection, or no ciphering, of its user plane when the value says that it is not needed. -/
abbrev unneededProtectionDoesNotApply : Rule (DataDeed "unneeded protection does not apply") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor protectionNotNeeded x
  demands x := x.done = false
  respected := { deed := "protect the integrity of traffic of the PDU session", told := [("upIntegr is NOT_NEEDED", true)], done := false }
  broken := { deed := "protect the integrity of traffic of the PDU session", told := [("upIntegr is NOT_NEEDED", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unneededProtectionDoesNotApply.watch : Watch unneededProtectionDoesNotApply where read := commonDeeds "unneeded protection does not apply"

/-- Parts of a location that do not count. -/
def partsIgnored : List CommonDuty := [
  ⟨"leave tai out of account", [["ignoreTai is true"], ["ntnTaiInfo is there", "the receiver supports ntnTaiInfo"]]⟩,
  ⟨"leave ecgi out of account", [["ignoreEcgi is true"]]⟩,
  ⟨"leave ncgi out of account", [["ignoreNcgi is true"]]⟩]

/-- The receiver of a location leaves out of account the tracking area or the cell that a flag marks, and the tracking area beside the information of a satellite access that it supports. -/
abbrev markedPartsOfALocationAreIgnored : Rule (DataDeed "marked parts of a location are ignored") where
  sources := [⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor partsIgnored x
  demands x := x.done = true
  respected := { deed := "leave tai out of account", told := [("ntnTaiInfo is there", true), ("the receiver supports ntnTaiInfo", true)], done := true }
  broken := { deed := "leave tai out of account", told := [("ntnTaiInfo is there", true), ("the receiver supports ntnTaiInfo", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markedPartsOfALocationAreIgnored.watch : Watch markedPartsOfALocationAreIgnored where read := commonDeeds "marked parts of a location are ignored"

/-- Parts of a location that count: their flag is false or absent, and nothing takes their place. -/
def partsThatCount : List CommonDuty := [
  ⟨"leave tai out of account", [["ignoreTai is false or absent", "ntnTaiInfo is absent"]]⟩,
  ⟨"leave ecgi out of account", [["ignoreEcgi is false or absent"]]⟩,
  ⟨"leave ncgi out of account", [["ignoreNcgi is false or absent"]]⟩]

/-- The receiver of a location does not leave out of account a tracking area or a cell whose flag is false or absent. -/
abbrev otherPartsOfALocationCount : Rule (DataDeed "other parts of a location count") where
  sources := [⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor partsThatCount x
  demands x := x.done = false
  respected := { deed := "leave ecgi out of account", told := [("ignoreEcgi is false or absent", true)], done := false }
  broken := { deed := "leave ecgi out of account", told := [("ignoreEcgi is false or absent", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPartsOfALocationCount.watch : Watch otherPartsOfALocationCount where read := commonDeeds "other parts of a location count"

/-- What a producer does with muted notifications. -/
def mutingDuties : List CommonDuty := [
  ⟨"keep the events that come", [["the notification flag is DEACTIVATE", "an event is available"]]⟩,
  ⟨"mute the notification again", [["the notification flag is RETRIEVAL", "the notifications kept were sent"]]⟩,
  ⟨"handle the notifications kept as the action for them says", [["the notification is muted", "more notifications are kept than maxNoOfNotif"], ["the notification is muted", "notifications were kept longer than durationBufferedNotif"]]⟩]

/-- A producer keeps the events that come while their notification is muted; once it has sent those that the consumer asked for, it mutes the notification again. When it has more of them than the settings allow, or for longer, it does with them what the action for kept notifications says. -/
abbrev mutedEventsAreKept : Rule (DataDeed "muted events are kept") where
  sources := [⟨"29.571", "5.4.3.37"⟩, ⟨"29.571", "5.4.4.84"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isCalledFor mutingDuties x
  demands x := x.done = true
  respected := { deed := "mute the notification again", told := [("the notification flag is RETRIEVAL", true), ("the notifications kept were sent", true)], done := true }
  broken := { deed := "mute the notification again", told := [("the notification flag is RETRIEVAL", true), ("the notifications kept were sent", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutedEventsAreKept.watch : Watch mutedEventsAreKept where read := commonDeeds "muted events are kept"

/-- What the instructions for an exception ask of a producer. -/
def mutingActions : List CommonDuty := [
  ⟨"send all the notifications kept", [["bufferedNotifs is SEND_ALL", "an exception occurs while the notification is muted"]]⟩,
  ⟨"drop all the notifications kept", [["bufferedNotifs is DISCARD_ALL", "an exception occurs while the notification is muted"]]⟩,
  ⟨"drop the oldest notifications kept", [["bufferedNotifs is DROP_OLD", "new notifications have to be kept"]]⟩,
  ⟨"end the subscription", [["subscription is CLOSE", "an exception occurs while the notification is muted"]]⟩,
  ⟨"keep the subscription, muted", [["subscription is CONTINUE_WITH_MUTING", "an exception occurs while the notification is muted"]]⟩,
  ⟨"keep the subscription, no longer muted", [["subscription is CONTINUE_WITHOUT_MUTING", "an exception occurs while the notification is muted"]]⟩]

/-- When an exception occurs at a producer while a notification is muted, it should do what the instructions of the consumer say with the notifications kept, send them or drop them, and with the subscription, end it or keep it muted or not. To drop the oldest notifications should make room for new ones. -/
abbrev exceptionsShouldFollowTheInstructions : Rule (DataDeed "exceptions should follow the instructions") where
  sources := [⟨"29.571", "5.4.3.41"⟩, ⟨"29.571", "5.4.3.42"⟩, ⟨"29.571", "5.4.4.83"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := isCalledFor mutingActions x
  demands x := x.done = true
  respected := { deed := "end the subscription", told := [("subscription is CLOSE", true), ("an exception occurs while the notification is muted", true)], done := true }
  broken := { deed := "end the subscription", told := [("subscription is CLOSE", true), ("an exception occurs while the notification is muted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exceptionsShouldFollowTheInstructions.watch : Watch exceptionsShouldFollowTheInstructions where read := commonDeeds "exceptions should follow the instructions"

/-- What values about slices ask for. -/
def sliceDuties : List CommonDuty := [
  ⟨"move the PDU sessions back from the other slice", [["nsReplTerminInd is ALL_UES_TERMINATION"]]⟩,
  ⟨"apply the replacement of the slice to all registered UEs and to new ones", [["a replacement of a slice is notified", "mitigationInfo is absent"]]⟩,
  ⟨"apply the inactivity timer to 3GPP access and to non-3GPP access", [["deregInactTimer is there"], ["sessInactTimer is there"]]⟩,
  ⟨"take the DNNs listed for the slices listed", [["snssaiList is there", "dnnList is there"]]⟩]

/-- PDU sessions go back to their slice when its replacement ends for all UEs; a replacement without mitigation information applies to registered UEs and new ones alike; an inactivity timer of a slice holds for both kinds of access; slices and DNNs listed together are considered together. -/
abbrev sliceValuesAreFollowed : Rule (DataDeed "slice values are followed") where
  sources := [⟨"29.571", "5.4.3.44"⟩, ⟨"29.571", "5.4.4.91"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor sliceDuties x
  demands x := x.done = true
  respected := { deed := "move the PDU sessions back from the other slice", told := [("nsReplTerminInd is ALL_UES_TERMINATION", true)], done := true }
  broken := { deed := "move the PDU sessions back from the other slice", told := [("nsReplTerminInd is ALL_UES_TERMINATION", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceValuesAreFollowed.watch : Watch sliceValuesAreFollowed where read := commonDeeds "slice values are followed"

/-- What values about servers and offloading ask for. -/
def trafficDuties : List CommonDuty := [
  ⟨"take the addresses and the names for those of one server", [["a ServerAddressingInfo has several addresses or names"]]⟩,
  ⟨"use the address of source on the N3 side of the UPF", [["the address of an EAS is replaced", "traffic goes on the N3 side"]]⟩,
  ⟨"use the address of target on the N6 side of the UPF", [["the address of an EAS is replaced", "traffic goes on the N6 side"]]⟩,
  ⟨"let all the traffic of the PDU session go to the local part of the DN", [["a VplmnOffloadingInfo describes no traffic"]]⟩,
  ⟨"decide on offloading with the policy of the offload identifier", [["a LocalOffloadingManagementInfo describes no traffic"]]⟩]

/-- All the addresses and names of a ServerAddressingInfo are those of one server. The source of a replacement is the address for the N3 side of the UPF and the target the one for the N6 side. Without any description of traffic, an offloading policy for a visited PLMN lets all the traffic of the session out there, and one for local offloading leaves the decision to the policy stored under its identifier. -/
abbrev trafficValuesAreFollowed : Rule (DataDeed "traffic values are followed") where
  sources := [⟨"29.571", "5.4.4.76"⟩, ⟨"29.571", "5.4.4.79"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.97"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor trafficDuties x
  demands x := x.done = true
  respected := { deed := "let all the traffic of the PDU session go to the local part of the DN", told := [("a VplmnOffloadingInfo describes no traffic", true)], done := true }
  broken := { deed := "let all the traffic of the PDU session go to the local part of the DN", told := [("a VplmnOffloadingInfo describes no traffic", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficValuesAreFollowed.watch : Watch trafficValuesAreFollowed where read := commonDeeds "traffic values are followed"

/-- What values about CAGs ask for. -/
def cagDuties : List CommonDuty := [
  ⟨"apply the common periods to each CAG of the list", [["commonValidTimePeriodList has periods"]]⟩,
  ⟨"allow the CAG at all times", [["commonValidTimePeriodList is absent or empty", "the CAG has no period of its own"]]⟩]

/-- The common periods hold for each CAG of the list. A CAG without common period and without period of its own is allowed for ever. -/
abbrev cagPeriodsAreFollowed : Rule (DataDeed "cag periods are followed") where
  sources := [⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := isCalledFor cagDuties x
  demands x := x.done = true
  respected := { deed := "allow the CAG at all times", told := [("commonValidTimePeriodList is absent or empty", true), ("the CAG has no period of its own", true)], done := true }
  broken := { deed := "allow the CAG at all times", told := [("commonValidTimePeriodList is absent or empty", true), ("the CAG has no period of its own", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagPeriodsAreFollowed.watch : Watch cagPeriodsAreFollowed where read := commonDeeds "cag periods are followed"

/-- The CAGs configured for a UE after a provision are those before with the new ones for ADD, those before without the ones listed for REMOVE, and the ones listed alone for REPLACE or when no operation is given. `beside`: those before, and `result`, those after, as JSON arrays. -/
abbrev cagListFollowsItsOperation : Rule (CommonConclusion "cag list follows its operation") where
  sources := [⟨"29.571", "5.4.3.46"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "CagProvisionInformation" && x.field == "CAGs configured"
  demands x := sameMembers (textsIn (readJson x.result)) (cagsAfter (textIn x.value "provisionOperation") ((givenFor x.beside "CAGs before").flatMap fun b => textsIn (readJson b)) ((x.value.values "cagInfo").flatMap textsIn))
  respected := { type := "CagProvisionInformation", value := readJson "{\"cagInfo\":[\"0000000b\"],\"provisionOperation\":\"ADD\",\"commonValidTimePeriodList\":[]}", field := "CAGs configured", beside := [("CAGs before", "[\"0000000a\"]")], result := "[\"0000000a\",\"0000000b\"]" }
  broken := { type := "CagProvisionInformation", value := readJson "{\"cagInfo\":[\"0000000b\"],\"provisionOperation\":\"ADD\",\"commonValidTimePeriodList\":[]}", field := "CAGs configured", beside := [("CAGs before", "[\"0000000a\"]")], result := "[\"0000000b\"]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagListFollowsItsOperation.watch : Watch cagListFollowsItsOperation where read := commonConclusions "cag list follows its operation"

/-- Of several periods tied to the load of the producer, the one that applies goes with the highest load of the list that the producer has reached or passed. `value`: the array of periods; `beside`: the load in percent. -/
abbrev periodFollowsTheLoad : Rule (CommonConclusion "period follows the load") where
  sources := [⟨"29.571", "5.4.4.87"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.type == "VarRepPeriod" && x.field == "period" && (givenFor x.beside "load").any fun n => (periodFor (numberOf n) x.value.items).isSome
  demands x := (givenFor x.beside "load").all fun n => periodFor (numberOf n) x.value.items = some x.result
  respected := { type := "VarRepPeriod", value := readJson "[{\"repPeriod\":60,\"percValueNfLoad\":50},{\"repPeriod\":300,\"percValueNfLoad\":80}]", field := "period", beside := [("load", "85")], result := "300" }
  broken := { type := "VarRepPeriod", value := readJson "[{\"repPeriod\":60,\"percValueNfLoad\":50},{\"repPeriod\":300,\"percValueNfLoad\":80}]", field := "period", beside := [("load", "85")], result := "60" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodFollowsTheLoad.watch : Watch periodFollowsTheLoad where read := commonConclusions "period follows the load"

/-- An extended S-NSSAI stands for the slices of its SST whose SD is in its ranges, for all of them with the wildcard, otherwise for the one with its SD. The SST without SD is among them when the value FFFFFF is in the ranges, or with the wildcard. `beside`: a slice as a text. -/
abbrev extendedSliceCoversItsSlices : Rule (CommonConclusion "extended slice covers its slices") where
  sources := [⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ExtSnssai" && x.field == "covers" && (givenFor x.beside "slice").any isSnssaiText
  demands x := (givenFor x.beside "slice").all fun s => x.result = (if coversSlice x.value s then "yes" else "no")
  respected := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"sd\":\"000001\",\"wildcardSd\":true}", field := "covers", beside := [("slice", "1")], result := "yes" }
  broken := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"sd\":\"000001\",\"wildcardSd\":true}", field := "covers", beside := [("slice", "1")], result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedSliceCoversItsSlices.watch : Watch extendedSliceCoversItsSlices where read := commonConclusions "extended slice covers its slices"

end FiveG.CommonData
