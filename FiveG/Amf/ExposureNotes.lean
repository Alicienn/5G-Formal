import FiveG.Amf.ExposureApi
import FiveG.Amf.ExposureMeanings
import FiveG.Amf.ObjectNotes

/-! What the descriptions and the notes of the data types of the event exposure service ask beyond the presence of the attributes: values due in a case, how a subscription names its UEs, what an event of a subscription may ask for, how a change points to its place, and what a report says of the UE, its location and its counts (29.518 6.2.6.2). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead meaningsIn holdsIn rowsIn saysTrue gives has lists notSo feature PolicyMeaning)
open FiveG.SmPolicy (valuesAlong hasAlong)
open FiveG.Nrf (entriesOf)

/-! ## Values that a case asks for -/

def sourceWantsReachable : String := "the source AMF asks the target AMF to tell the subscriber when the UE becomes reachable"
def newForTheUe : String := "the report tells the subscription that the AMF created in a mobility for a subscription on a single UE"
def newForTheGroup : String := "the report tells the subscription that the AMF created in a mobility for a subscription on a group"
/-- The values that a case asks for. -/
def exposureCases : List CommonCase := [
  ⟨"AmfEventSubscription", "anyUE", [targetsAnyUe], ["true"]⟩, ⟨"AmfEvent", "reportUeReachable", [sourceWantsReachable], ["true"]⟩,
  ⟨"AmfEvent", "maxReports", [eventsMove, targetsGroup, "the subscription has not expired, and all its reports on the UE were sent"], ["0"]⟩,
  ⟨"AmfEventReport", "anyUe", ["the event is that of one UE of a bulk subscription"], ["true"]⟩, ⟨"AmfEventReport", "anyUe", [nobodyInArea], ["true"]⟩,
  ⟨"AmfEventReport", "type", [newForTheUe], ["SUBSCRIPTION_ID_CHANGE"]⟩, ⟨"AmfEventReport", "type", [newForTheGroup], ["SUBSCRIPTION_ID_ADDITION"]⟩, ⟨"TargetArea", "anyTa", ["any tracking area is meant"], ["true"]⟩]

/-- In each case of `exposureCases` the attribute has the value that the case asks for: true for the flag of a subscription for any UE, of any tracking area, of a source AMF that wants the subscriber told when the UE is reachable, and of a report on one UE of a bulk subscription or on an area that no UE is in; 0 reports left for a UE of a group whose reports were all sent; and the event that tells a new identity of a subscription, one for a UE, another for a group. -/
abbrev valuesDueInEventExposureAreGiven : Rule (CommonValue "values due in event exposure are given") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.24"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(casesFor exposureCases x).isEmpty
  demands x := (casesFor exposureCases x).all fun c => x.value.has c.field && c.values.contains (x.text c.field)
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_ADDITION\"}", told := [(newForTheGroup, true)] }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\"}", told := [(newForTheGroup, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesDueInEventExposureAreGiven.watch : Watch valuesDueInEventExposureAreGiven where read := exposureValues "values due in event exposure are given"

/-! ## The UEs of a subscription -/

/-- The ways in which the subscription names its UEs: a single one, a group, or any UE. -/
def targetsNamed (j : Json) : List String := (if ["supi", "gpsi", "pei"].any j.has then ["a single UE"] else []) ++ (if j.has "groupId" then ["a group"] else []) ++ if isTrueIn j "anyUE" then ["any UE"] else []

/-- A subscription to events names its UEs in one way and no other: by an identity of a single UE, by `groupId`, or by `anyUE` true. -/
abbrev subscriptionNamesOneTarget : Rule (CommonValue "subscription names one target") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "AmfEventSubscription"
  demands x := (targetsNamed x.value).length == 1
  respected := { type := "AmfEventSubscription", value := readJson "{\"groupId\":\"0A0B0C0D-123-45-01\",\"anyUE\":false}" }
  broken := { type := "AmfEventSubscription", value := readJson "{\"groupId\":\"0A0B0C0D-123-45-01\",\"anyUE\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionNamesOneTarget.watch : Watch subscriptionNamesOneTarget where read := exposureValues "subscription names one target"

/-- A subscription to events has at most one of `supi`, `gpsi` and `pei`. -/
abbrev subscriptionHasOneIdentityOfTheUe : Rule (CommonValue "subscription has one identity of the ue") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "AmfEventSubscription" && ["supi", "gpsi", "pei"].any x.value.has
  demands x := (["supi", "gpsi", "pei"].filter x.value.has).length ≤ 1
  respected := { type := "AmfEventSubscription", value := readJson "{\"gpsi\":\"msisdn-123456\"}" }
  broken := { type := "AmfEventSubscription", value := readJson "{\"gpsi\":\"msisdn-123456\",\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionHasOneIdentityOfTheUe.watch : Watch subscriptionHasOneIdentityOfTheUe where read := exposureValues "subscription has one identity of the ue"

/-- A subscription to the event `SNSSAI_TA_MAPPING_REPORT` has `anyUE` true. -/
abbrev sliceMappingIsSubscribedForAnyUe : Rule (CommonValue "slice mapping is subscribed for any ue") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEventSubscription" && ((valuesAlong ["eventList", "type"] x.value).map plainText).contains "SNSSAI_TA_MAPPING_REPORT"
  demands x := x.text "anyUE" == "true"
  respected := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"SNSSAI_TA_MAPPING_REPORT\"}],\"anyUE\":true}" }
  broken := { type := "AmfEventSubscription", value := readJson "{\"eventList\":[{\"type\":\"SNSSAI_TA_MAPPING_REPORT\"}],\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceMappingIsSubscribedForAnyUe.watch : Watch sliceMappingIsSubscribedForAnyUe where read := exposureValues "slice mapping is subscribed for any ue"

/-- A target area has lists of tracking areas or of their ranges, or `anyTa` true, and not both. -/
abbrev targetAreaIsNamedInOneWay : Rule (CommonValue "target area is named in one way") where
  sources := [⟨"29.518", "6.2.6.2.24"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "TargetArea"
  demands x := (["taList", "taiRangeList"].any x.value.has) != isTrueIn x.value "anyTa"
  respected := { type := "TargetArea", value := readJson "{\"anyTa\":true}" }
  broken := { type := "TargetArea", value := readJson "{\"anyTa\":true,\"taList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAreaIsNamedInOneWay.watch : Watch targetAreaIsNamedInOneWay where read := exposureValues "target area is named in one way"

/-- When a mapping of slices is about all the tracking areas of the AMF, its `reportingArea` has `anyTa` true, and neither `taList` nor `taiRangeList`. -/
abbrev mappingOfAllAreasSaysAnyArea : Rule (CommonValue "mapping of all areas says any area") where
  sources := [⟨"29.518", "6.2.6.2.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SnssaiTaiMapping" && x.holds ["the mapping is about all the tracking areas of the AMF"]
  demands x := ((valuesAlong ["reportingArea"] x.value).any fun j => isTrueIn j "anyTa" && !j.has "taList" && !j.has "taiRangeList")
  respected := { type := "SnssaiTaiMapping", value := readJson "{\"reportingArea\":{\"anyTa\":true}}", told := [("the mapping is about all the tracking areas of the AMF", true)] }
  broken := { type := "SnssaiTaiMapping", value := readJson "{\"reportingArea\":{\"taList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0A0B\"}]}}", told := [("the mapping is about all the tracking areas of the AMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingOfAllAreasSaysAnyArea.watch : Watch mappingOfAllAreasSaysAnyArea where read := exposureValues "mapping of all areas says any area"

/-! ## Presence reporting areas -/

/-- An event of a subscription has more than one area in `areaList` only for presence reporting areas: each of them then has a `praId`. -/
abbrev severalAreasArePresenceReportingAreas : Rule (CommonValue "several areas are presence reporting areas") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && 1 < (elementsIn x.value "areaList").length
  demands x := (elementsIn x.value "areaList").all (hasAlong ["presenceInfo", "praId"])
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{\"praId\":\"12\"}},{\"presenceInfo\":{\"praId\":\"13\"}}]}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{\"praId\":\"12\"}},{\"ladnInfo\":{\"ladn\":\"internet\"}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalAreasArePresenceReportingAreas.watch : Watch severalAreasArePresenceReportingAreas where read := exposureValues "several areas are presence reporting areas"

/-- Each entry of `presenceInfoList` of an event has its `praId` as its key. -/
abbrev mapOfPresenceAreasIsKeyedByThem : Rule (CommonValue "map of presence areas is keyed by them") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && x.value.has "presenceInfoList"
  demands x := ((x.value.values "presenceInfoList").flatMap entriesOf).all (hasItsKey "praId")
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"presenceInfoList\":{\"12\":{\"praId\":\"12\"}}}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"presenceInfoList\":{\"0\":{\"praId\":\"12\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapOfPresenceAreasIsKeyedByThem.watch : Watch mapOfPresenceAreasIsKeyedByThem where read := exposureValues "map of presence areas is keyed by them"

/-- No entry of `presenceInfoList` of an event has a `presenceState`. -/
abbrev subscribedPresenceAreasHaveNoState : Rule (CommonValue "subscribed presence areas have no state") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && x.value.has "presenceInfoList"
  demands x := ((objectsIn x.value "presenceInfoList" true).any (·.has "presenceState")) == false
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"presenceInfoList\":{\"12\":{\"praId\":\"12\"}}}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"presenceInfoList\":{\"12\":{\"praId\":\"12\",\"presenceState\":\"IN_AREA\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscribedPresenceAreasHaveNoState.watch : Watch subscribedPresenceAreasHaveNoState where read := exposureValues "subscribed presence areas have no state"

/-- The area of a subscription to a presence reporting area of a single UE has the `praId` together with what makes the area: tracking areas, E-UTRA or NR cells, or RAN nodes. -/
abbrev ueSpecificPresenceAreaIsDescribed : Rule (CommonValue "ue specific presence area is described") where
  sources := [⟨"29.518", "6.2.6.2.16"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEventArea" && x.holds ["a presence reporting area of a single UE is subscribed to"]
  demands x := ((valuesAlong ["presenceInfo"] x.value).any fun j => j.has "praId" && ["trackingAreaList", "ecgiList", "ncgiList", "globalRanNodeIdList"].any j.has)
  respected := { type := "AmfEventArea", value := readJson "{\"presenceInfo\":{\"praId\":\"12\",\"ncgiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"nrCellId\":\"0A0B0C0D1\"}]}}", told := [("a presence reporting area of a single UE is subscribed to", true)] }
  broken := { type := "AmfEventArea", value := readJson "{\"presenceInfo\":{\"praId\":\"12\"}}", told := [("a presence reporting area of a single UE is subscribed to", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSpecificPresenceAreaIsDescribed.watch : Watch ueSpecificPresenceAreaIsDescribed where read := exposureValues "ue specific presence area is described"

def setOfAreas : String := "a set of presence reporting areas predefined in the core network is subscribed to"
/-- The identities that `praId` and `additionalPraId` have for a set of predefined areas: with the feature APRA on both sides, those of the set and of the single area; without it, that of the single area and none. -/
def identitiesOfTheSet {a : String} (x : CommonValue a) : Option (List String × List String) := if x.told.contains (feature "APRA", true) then some (x.knows "identity of the set", x.knows "identity of the single area") else if x.told.contains (feature "APRA", false) then some (x.knows "identity of the single area", [""]) else none

/-- For a set of presence reporting areas predefined in the core network, `praId` has the identity of the set and `additionalPraId` that of the single area when both sides support the feature APRA; when one side does not, `praId` has the identity of the single area, and `additionalPraId` is absent. -/
abbrev setOfPresenceAreasHasItsIdentities : Rule (CommonValue "set of presence areas has its identities") where
  sources := [⟨"29.518", "6.2.6.2.16"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEventArea" && x.holds [setOfAreas] && (identitiesOfTheSet x).any (fun (p, q) => !p.isEmpty && !q.isEmpty)
  demands x := (identitiesOfTheSet x).any fun (p, q) => (valuesAlong ["presenceInfo"] x.value).any fun j => p.contains (textIn j "praId") && q.contains (textIn j "additionalPraId")
  respected := { type := "AmfEventArea", value := readJson "{\"presenceInfo\":{\"praId\":\"11238660\",\"additionalPraId\":\"11238661\"}}", told := [(setOfAreas, true), ((feature "APRA"), true)], known := [("identity of the set", "11238660"), ("identity of the single area", "11238661")] }
  broken := { type := "AmfEventArea", value := readJson "{\"presenceInfo\":{\"praId\":\"11238661\"}}", told := [(setOfAreas, true), ((feature "APRA"), true)], known := [("identity of the set", "11238660"), ("identity of the single area", "11238661")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setOfPresenceAreasHasItsIdentities.watch : Watch setOfPresenceAreasHasItsIdentities where read := exposureValues "set of presence areas has its identities"

/-- The filters of `locationTrendsFilterList` are among `TAI`, `CELL_ID`, `RAN_NODE` and `N3IWF`. -/
abbrev trendsOfTheLocationHaveTheirFilters : Rule (CommonValue "trends of the location have their filters") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && x.value.has "locationTrendsFilterList"
  demands x := (elementsIn x.value "locationTrendsFilterList").all fun v => ["TAI", "CELL_ID", "RAN_NODE", "N3IWF"].contains (plainText v)
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"UE_LOCATION_TRENDS\",\"locationTrendsFilterList\":[\"TAI\",\"N3IWF\"]}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"UE_LOCATION_TRENDS\",\"locationTrendsFilterList\":[\"TAI\",\"GLI\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trendsOfTheLocationHaveTheirFilters.watch : Watch trendsOfTheLocationHaveTheirFilters where read := exposureValues "trends of the location have their filters"

/-- A subscription to `UE_MM_TRANSACTION_REPORT` has `snssaiFilter` or `dispersionArea`, and not both. -/
abbrev transactionsAreWantedInOneWay : Rule (CommonValue "transactions are wanted in one way") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && x.text "type" == "UE_MM_TRANSACTION_REPORT"
  demands x := x.value.has "snssaiFilter" != x.value.has "dispersionArea"
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"UE_MM_TRANSACTION_REPORT\",\"snssaiFilter\":[{\"sst\":1}]}" }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"UE_MM_TRANSACTION_REPORT\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transactionsAreWantedInOneWay.watch : Watch transactionsAreWantedInOneWay where read := exposureValues "transactions are wanted in one way"

/-- A consumer that wants the current location does not set `immediateFlag` to true in its subscription to the location: this flag brings the last known one. -/
abbrev currentLocationIsNotAskedForAtOnce : Rule (CommonValue "current location is not asked for at once") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfEvent" && x.text "type" == "LOCATION_REPORT" && x.holds ["the consumer wants the current location, and not the last known one"]
  demands x := (x.text "immediateFlag" == "true") == false
  respected := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\"}", told := [("the consumer wants the current location, and not the last known one", true)] }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\",\"immediateFlag\":true}", told := [("the consumer wants the current location, and not the last known one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentLocationIsNotAskedForAtOnce.watch : Watch currentLocationIsNotAskedForAtOnce where read := exposureValues "current location is not asked for at once"

/-- In a request to create a subscription, no event should have a `maxReports` of its own: the number in the options is for every event. -/
abbrev newSubscriptionCountsItsReportsInOnePlace : Rule (CommonValue "new subscription counts its reports in one place") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.type == "AmfCreateEventSubscription" && x.value.has "subscription"
  demands x := (hasAlong ["subscription", "eventList", "maxReports"] x.value) == false
  respected := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"},{\"type\":\"TIMEZONE_REPORT\"}]}}" }
  broken := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"maxReports\":3},{\"type\":\"TIMEZONE_REPORT\",\"maxReports\":3}]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSubscriptionCountsItsReportsInOnePlace.watch : Watch newSubscriptionCountsItsReportsInOnePlace where read := exposureValues "new subscription counts its reports in one place"

/-- What `maxReports` counts when a subscription goes to another AMF: the type, the case, and the number that the source AMF knows. -/
def transferredNumbers : List (String × String × String) := [
  ("AmfEvent", targetsGroup, "number of reports of the event left for this UE"), ("AmfEvent", "the subscription is for a single UE", "number of reports of the event left"),
  ("AmfEventMode", "the subscription is for a single UE", "number of reports of the event left"), ("AmfEventMode", targetsGroup, "greatest number of reports of each event for each member of the group")]
def transferredNumbersFor {a : String} (x : CommonValue a) : List (List String) := (transferredNumbers.filterMap fun (t, c, k) => if t == x.type && x.holds [eventsMove, c] then some (x.knows k) else none).filter (!·.isEmpty)

/-- When a subscription goes from a source AMF to a target AMF, `maxReports` has the number of its place (`transferredNumbers`): for a single UE, the reports left of the event, in the event and in the options; for a group, the reports left for this UE in the event, and the greatest number of reports of each event for each member in the options. -/
abbrev transferredSubscriptionTellsItsNumbers : Rule (CommonValue "transferred subscription tells its numbers") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.value.has "maxReports" && !(transferredNumbersFor x).isEmpty
  demands x := (transferredNumbersFor x).all fun l => l.contains (x.text "maxReports")
  respected := { type := "AmfEventMode", value := readJson "{\"trigger\":\"CONTINUOUS\",\"maxReports\":9}", told := [(eventsMove, true), (targetsGroup, true)], known := [("greatest number of reports of each event for each member of the group", "9")] }
  broken := { type := "AmfEvent", value := readJson "{\"type\":\"LOCATION_REPORT\",\"maxReports\":9}", told := [(eventsMove, true), (targetsGroup, true)], known := [("number of reports of the event left for this UE", "4")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferredSubscriptionTellsItsNumbers.watch : Watch transferredSubscriptionTellsItsNumbers where read := exposureValues "transferred subscription tells its numbers"

/-- When an answer to a subscription has the trigger `ONE_TIME`, a report of the event, and an `expiry`, this `expiry` is the present time. `known`: the present time. -/
abbrev oneReportInTheAnswerEndsTheSubscription : Rule (CommonValue "one report in the answer ends the subscription") where
  sources := [⟨"29.518", "6.2.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventMode" && x.holds [inSubscribeAnswer, "the answer has a report of the event"] && x.text "trigger" == "ONE_TIME" && x.value.has "expiry" && !(x.knows "present time").isEmpty
  demands x := (x.knows "present time").contains (x.text "expiry")
  respected := { type := "AmfEventMode", value := readJson "{\"trigger\":\"ONE_TIME\",\"expiry\":\"2027-01-02T00:00:00Z\"}", told := [(inSubscribeAnswer, true), ("the answer has a report of the event", true)], known := [("present time", "2027-01-02T00:00:00Z")] }
  broken := { type := "AmfEventMode", value := readJson "{\"trigger\":\"ONE_TIME\",\"expiry\":\"2027-02-02T00:00:00Z\"}", told := [(inSubscribeAnswer, true), ("the answer has a report of the event", true)], known := [("present time", "2027-01-02T00:00:00Z")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneReportInTheAnswerEndsTheSubscription.watch : Watch oneReportInTheAnswerEndsTheSubscription where read := exposureValues "one report in the answer ends the subscription"

/-- When an event of a request to create a subscription has `maxReports`, every event of the request has it, with the same value. -/
abbrev eventsOfANewSubscriptionHaveTheSameNumber : Rule (CommonValue "events of a new subscription have the same number") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfCreateEventSubscription" && hasAlong ["subscription", "eventList", "maxReports"] x.value
  demands x := (((valuesAlong ["subscription", "eventList"] x.value).map (textIn · "maxReports")).eraseDups).length == 1
  respected := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"maxReports\":3},{\"type\":\"TIMEZONE_REPORT\",\"maxReports\":3}]}}" }
  broken := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"maxReports\":3},{\"type\":\"TIMEZONE_REPORT\",\"maxReports\":4}]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsOfANewSubscriptionHaveTheSameNumber.watch : Watch eventsOfANewSubscriptionHaveTheSameNumber where read := exposureValues "events of a new subscription have the same number"

/-- When a request to create a subscription has `maxReports` both in an event and in the options, the AMF takes the one in the options. -/
abbrev optionsPrevailOnTheNumberOfReports : Rule (CommonConclusion "options prevail on the number of reports") where
  sources := [⟨"29.518", "6.2.6.2.3"⟩, ⟨"29.518", "6.2.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfCreateEventSubscription" && x.field == "maxReports" && hasAlong ["subscription", "eventList", "maxReports"] x.value && hasAlong ["subscription", "options", "maxReports"] x.value
  demands x := ((valuesAlong ["subscription", "options", "maxReports"] x.value).map plainText).contains x.result
  respected := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"maxReports\":3},{\"type\":\"TIMEZONE_REPORT\",\"maxReports\":3}],\"options\":{\"trigger\":\"CONTINUOUS\",\"maxReports\":9}}}", field := "maxReports", result := "9" }
  broken := { type := "AmfCreateEventSubscription", value := readJson "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\",\"maxReports\":3},{\"type\":\"TIMEZONE_REPORT\",\"maxReports\":3}],\"options\":{\"trigger\":\"CONTINUOUS\",\"maxReports\":9}}}", field := "maxReports", result := "3" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsPrevailOnTheNumberOfReports.watch : Watch optionsPrevailOnTheNumberOfReports where read := commonConclusions "options prevail on the number of reports"

/-! ## The place of a change -/

/-- A change whose path is the place behind the last event of `eventList` has the operation `add`. -/
abbrev newEventIsOnlyAdded : Rule (CommonValue "new event is only added") where
  sources := [⟨"29.518", "6.2.6.2.14"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfUpdateEventSubscriptionItem" && placeOfPath (x.text "path") == .newEvent
  demands x := x.text "op" == "add"
  respected := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/eventList/-\",\"value\":{}}" }
  broken := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"replace\",\"path\":\"/eventList/-\",\"value\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEventIsOnlyAdded.watch : Watch newEventIsOnlyAdded where read := exposureValues "new event is only added"

/-- What a consumer wants to change in a subscription, and the kind of place to which the path of the change leads. -/
def changesOfSubscriptions : List (String × List ChangedPlace) := [
  ("an event of the subscription is to be changed", [.event]), ("an event is to be added to the subscription", [.newEvent, .event]), ("a presence reporting area is to be changed", [.area]), ("members of the group are to leave the subscription", [.excluded]),
  ("members of the group are to enter the subscription", [.included]), ("the UEs, the groups or the PDU sessions for which the events of an area are reported are to be changed", [.filter])]
/-- The same for the options of a subscription, with the whole path. -/
def changesOfOptions : List (String × String) := [("the expiry time of the subscription is to be changed", "/options/expiry"), ("the notification flag of the subscription is to be changed", "/options/notifFlag"),
  ("the instructions on exceptions to the muting are to be changed", "/options/mutingExcInstructions")]

/-- The path of a change leads to the place of what the consumer wants to change (`changesOfSubscriptions`): an event by its index, a presence reporting area of an event by its `praId`, the lists of excluded members to take members out of the group subscription, the lists of included members to bring them in, and one of the three lists of an event of an area of interest. -/
abbrev changeLeadsToItsPlace : Rule (CommonValue "change leads to its place") where
  sources := [⟨"29.518", "6.2.6.2.14"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfUpdateEventSubscriptionItem" && changesOfSubscriptions.any fun (w, _) => x.holds [w]
  demands x := changesOfSubscriptions.all fun (w, l) => !x.holds [w] || l.contains (placeOfPath (x.text "path"))
  respected := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/excludeSupiList\",\"value\":[\"imsi-123450000000001\"]}", told := [("members of the group are to leave the subscription", true)] }
  broken := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/includeSupiList\",\"value\":[\"imsi-123450000000001\"]}", told := [("members of the group are to leave the subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeLeadsToItsPlace.watch : Watch changeLeadsToItsPlace where read := exposureValues "change leads to its place"

/-- The path of a change of the options leads to the option that the consumer wants to change (`changesOfOptions`): the expiry time, the notification flag, or the instructions on exceptions to the muting. -/
abbrev changeOfAnOptionLeadsToIt : Rule (CommonValue "change of an option leads to it") where
  sources := [⟨"29.518", "6.2.6.2.18"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "AmfUpdateEventOptionItem" && changesOfOptions.any fun (w, _) => x.holds [w]
  demands x := changesOfOptions.all fun (w, p) => !x.holds [w] || x.text "path" == p
  respected := { type := "AmfUpdateEventOptionItem", value := readJson "{\"op\":\"replace\",\"path\":\"/options/notifFlag\",\"value\":\"DEACTIVATE\"}", told := [("the notification flag of the subscription is to be changed", true)] }
  broken := { type := "AmfUpdateEventOptionItem", value := readJson "{\"op\":\"replace\",\"path\":\"/options/expiry\",\"value\":\"DEACTIVATE\"}", told := [("the notification flag of the subscription is to be changed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeOfAnOptionLeadsToIt.watch : Watch changeOfAnOptionLeadsToIt where read := exposureValues "change of an option leads to it"

/-- The feature that both sides need for a change at this place. -/
def featureOfChange (type path : String) : Option String := if type == "AmfUpdateEventSubscriptionItem" then (match placeOfPath path with | .area => some "MPRA" | .excluded | .included => some "DGEM" | .filter => some "AOIEF" | _ => none)
  else if type == "AmfUpdateEventOptionItem" then (if path == "/options/notifFlag" then some "EneNA" else if path == "/options/mutingExcInstructions" then some "ENAPH3" else none) else none
def missingFeatures : List String := ["MPRA", "DGEM", "AOIEF", "EneNA", "ENAPH3"]

/-- A change does not lead to a place whose feature is not supported on both sides (`featureOfChange`): MPRA for a presence reporting area of the map, DGEM for the lists of members, AOIEF for the lists of an event of an area of interest, EneNA for the notification flag, and ENAPH3 for the instructions on exceptions to the muting. -/
abbrev changeNeedsItsFeature : Rule (CommonValue "change needs its feature") where
  sources := [⟨"29.518", "6.2.6.2.14"⟩, ⟨"29.518", "6.2.6.2.18"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := ["AmfUpdateEventSubscriptionItem", "AmfUpdateEventOptionItem"].contains x.type && missingFeatures.any fun n => x.told.contains (feature n, false)
  demands x := ((featureOfChange x.type (x.text "path")).any fun n => x.told.contains (feature n, false)) == false
  respected := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/eventList/-\",\"value\":{}}", told := [((feature "DGEM"), false)] }
  broken := { type := "AmfUpdateEventSubscriptionItem", value := readJson "{\"op\":\"add\",\"path\":\"/excludeSupiList\",\"value\":[]}", told := [((feature "DGEM"), false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeNeedsItsFeature.watch : Watch changeNeedsItsFeature where read := exposureValues "change needs its feature"

/-! ## Reports -/

/-- A report with `subscriptionId` has a `state` whose `active` is true. -/
abbrev reportOfANewSubscriptionIsActive : Rule (CommonValue "report of a new subscription is active") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.value.has "subscriptionId"
  demands x := ((valuesAlong ["state", "active"] x.value).map plainText) == ["true"]
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"state\":{\"active\":true}}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"state\":{\"active\":false}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportOfANewSubscriptionIsActive.watch : Watch reportOfANewSubscriptionIsActive where read := exposureValues "report of a new subscription is active"

/-- The `subscriptionId` in a report and in the answer to a new subscription is an absolute URI, that of the subscription: the resource of one subscription to events, of one AMF or of an AMF set. -/
abbrev identityOfASubscriptionIsItsUri : Rule (CommonValue "identity of a subscription is its uri") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩, ⟨"29.518", "6.2.6.2.13"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AmfEventReport", "AmfCreatedEventSubscription"].contains x.type && x.value.has "subscriptionId"
  demands x := (Http.Uri.read (x.text "subscriptionId")).any fun u => isNamfCreatedPath .subscribe u.path || isNamfCreatedPath .subscribeSet u.path
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"https://amf1.example.com/namf-evts/v1/subscriptions/s7\",\"state\":{\"active\":true}}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"SUBSCRIPTION_ID_CHANGE\",\"subscriptionId\":\"s7\",\"state\":{\"active\":true}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityOfASubscriptionIsItsUri.watch : Watch identityOfASubscriptionIsItsUri where read := exposureValues "identity of a subscription is its uri"

/-- The identity by which the report on a UE names it, for what the subscription has: the same identity for a single UE, the SUPI for a group or for any UE. -/
def identitiesDue : List (List String × String) := [(["the subscription names a single UE by its SUPI"], "supi"), (["the subscription names a single UE by its GPSI"], "gpsi"), (["the subscription names a single UE by its PEI"], "pei"),
  (["the subscription is for a group of UEs or for any UE", "the event is that of a certain UE"], "supi")]
def identitiesDueIn {a : String} (x : CommonValue a) : List String := identitiesDue.filterMap fun (c, i) => if x.holds c then some i else none

/-- The report for a subscription on a single UE has the identity with which the subscription named it: SUPI, GPSI or PEI. The report on a UE for a subscription on a group or on any UE has its SUPI (`identitiesDue`). This is not so for the number of the UEs in an area. -/
abbrev reportNamesItsUe : Rule (CommonValue "report names its ue") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.text "type" != "UES_IN_AREA_REPORT" && !(identitiesDueIn x).isEmpty
  demands x := (identitiesDueIn x).all x.value.has
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"LOCATION_REPORT\",\"gpsi\":\"msisdn-123456\"}", told := [("the subscription names a single UE by its GPSI", true)] }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"LOCATION_REPORT\",\"supi\":\"imsi-123450000000001\"}", told := [("the subscription names a single UE by its GPSI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportNamesItsUe.watch : Watch reportNamesItsUe where read := exposureValues "report names its ue"

/-- When no UE is in the area at the first notification for any UE, the report has `areaList`, and each area in it says that its presence is `IN_AREA`, although nobody is in it. -/
abbrev emptyAreaIsReportedAsSubscribed : Rule (CommonValue "empty area is reported as subscribed") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.holds [nobodyInArea]
  demands x := x.value.has "areaList" && (elementsIn x.value "areaList").all fun j => ([["presenceInfo", "presenceState"], ["ladnInfo", "presence"], ["sliceAreaRestrictionInfo", "presence"]].flatMap fun p => (valuesAlong p j).map plainText) == ["IN_AREA"]
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"anyUe\":true,\"areaList\":[{\"ladnInfo\":{\"ladn\":\"internet\",\"presence\":\"IN_AREA\"}}]}", told := [(nobodyInArea, true)] }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"anyUe\":true,\"areaList\":[{\"ladnInfo\":{\"ladn\":\"internet\",\"presence\":\"OUT_OF_AREA\"}}]}", told := [(nobodyInArea, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyAreaIsReportedAsSubscribed.watch : Watch emptyAreaIsReportedAsSubscribed where read := exposureValues "empty area is reported as subscribed"

/-- The report for a subscription to a set of presence reporting areas predefined in the core network has in each area both the identity subscribed to, `praId`, and that of the single area, `additionalPraId`. -/
abbrev reportOnASetNamesTheSingleArea : Rule (CommonValue "report on a set names the single area") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.text "type" == "PRESENCE_IN_AOI_REPORT" && x.holds [setOfAreas] && x.value.has "areaList"
  demands x := (elementsIn x.value "areaList").all fun j => hasAlong ["presenceInfo", "praId"] j && hasAlong ["presenceInfo", "additionalPraId"] j
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{\"praId\":\"11238660\",\"additionalPraId\":\"11238661\"}}]}", told := [(setOfAreas, true)] }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"PRESENCE_IN_AOI_REPORT\",\"areaList\":[{\"presenceInfo\":{\"praId\":\"11238660\"}}]}", told := [(setOfAreas, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportOnASetNamesTheSingleArea.watch : Watch reportOnASetNamesTheSingleArea where read := exposureValues "report on a set names the single area"

/-- The items of `ueLocationTrends` stand in the order of their `duration`, the longest first. -/
abbrev locationTrendsGoFromLongToShort : Rule (CommonValue "location trends go from long to short") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && x.value.has "ueLocationTrends"
  demands x := decide (((elementsIn x.value "ueLocationTrends").map fun j => numberOf (textIn j "duration")).Pairwise (· ≥ ·))
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"UE_LOCATION_TRENDS\",\"ueLocationTrends\":[{\"duration\":90},{\"duration\":60},{\"duration\":60}]}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"UE_LOCATION_TRENDS\",\"ueLocationTrends\":[{\"duration\":60},{\"duration\":90}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationTrendsGoFromLongToShort.watch : Watch locationTrendsGoFromLongToShort where read := exposureValues "location trends go from long to short"

/-- The kinds of location that an attribute of this object may have. `location` is over 3GPP access when another attribute has the location over non-3GPP access. -/
def locationKindsOf (j : Json) (field : String) : List String := if field == "additionalLocation" then ["n3gaLocation"] else if j.has "additionalLocation" then ["eutraLocation", "nrLocation"] else ["eutraLocation", "nrLocation", "n3gaLocation"]
def locationsGiven {a : String} (x : CommonValue a) : List (List String × Json) := ["location", "additionalLocation"].flatMap fun k => (x.value.values k).map fun v => (locationKindsOf x.value k, v)

/-- In a report, `location` has exactly one location: in E-UTRA, in NR, or over non-3GPP access. When `additionalLocation` is there too, this one is over non-3GPP access, and `location` is in E-UTRA or in NR. -/
abbrev locationIsOfOneKind : Rule (CommonValue "location is of one kind") where
  sources := [⟨"29.518", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AmfEventReport" && !(locationsGiven x).isEmpty
  demands x := (locationsGiven x).all fun (l, v) => l.any v.has && (["eutraLocation", "nrLocation", "n3gaLocation"].filter v.has).length == 1
  respected := { type := "AmfEventReport", value := readJson "{\"type\":\"LOCATION_REPORT\",\"location\":{\"nrLocation\":{}},\"additionalLocation\":{\"n3gaLocation\":{}}}" }
  broken := { type := "AmfEventReport", value := readJson "{\"type\":\"LOCATION_REPORT\",\"location\":{\"n3gaLocation\":{}},\"additionalLocation\":{\"n3gaLocation\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationIsOfOneKind.watch : Watch locationIsOfOneKind where read := exposureValues "location is of one kind"

/-- The correlation identity that a notification gives back: the attribute, and the value that the subscription has for it. That for the changes of the subscription when the notification tells one and the consumer gave such an identity, otherwise that of the subscription. -/
def correlationDue {a : String} (x : AmfSent a) : Option (String × String) := match textUnder (bodyBefore x) ["subscription", "subsChangeNotifyCorrelationId"], textUnder (bodyBefore x) ["subscription", "notifyCorrelationId"] with
  | some c, d => if x.is newSubscriptionIdentity then some ("subsChangeNotifyCorrelationId", c) else if x.isNot newSubscriptionIdentity then d.map ("notifyCorrelationId", ·) else none
  | none, d => d.map ("notifyCorrelationId", ·)

/-- A notification of events gives back the correlation identity of the subscription: `subsChangeNotifyCorrelationId` when it tells a new subscription or a change of its identity and the consumer gave this attribute, and `notifyCorrelationId` in every other case, each with the value of the subscription. -/
abbrev eventNotificationGivesTheCorrelationBack : Rule (AmfSent "event notification gives the correlation back") where
  sources := [⟨"29.518", "6.2.6.2.2"⟩, ⟨"29.518", "6.2.6.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.wants [.notifyEvents] && x.byAmf && [some NamfOp.subscribe, some .subscribeSet].contains (namfBefore x) && (correlationDue x).isSome
  demands x := (correlationDue x).any fun (k, v) => textIn x.json k == v
  respected := { sent := namfAsk .notifyEvents "{\"notifyCorrelationId\":\"c7\"}", follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"notifyCorrelationId\":\"c7\"}}" 201 "{}") }
  broken := { sent := namfAsk .notifyEvents "{\"notifyCorrelationId\":\"c8\"}", follows := some (namfTurn .subscribe "{\"subscription\":{\"eventList\":[{\"type\":\"LOCATION_REPORT\"}],\"eventNotifyUri\":\"https://smf1.example.com/n\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\",\"notifyCorrelationId\":\"c7\"}}" 201 "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventNotificationGivesTheCorrelationBack.watch : Watch eventNotificationGivesTheCorrelationBack where read := amfMessages "event notification gives the correlation back"

/-! ## Counts -/

/-- The numbers of requests that are not in the object itself: the failed ones, those without a response and those rejected, and the successful ones, which are the others. -/
def requestsCounted (j : Json) (field : String) : Option Nat := let failed := numberOf (textIn j "numOfReqUnresp") + numberOf (textIn j "numOfReqReject")
  if field == "number of failed requests" then some failed else if field == "number of successful requests" then some (numberOf (textIn j "numOfReq") - failed) else none

/-- The number of failed requests of a UE is the sum of those without a response and of those rejected; the number of successful requests is that of all the requests without the failed ones. -/
abbrev requestsAreCountedFromTheReport : Rule (CommonConclusion "requests are counted from the report") where
  sources := [⟨"29.518", "6.2.6.2.43"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type == "UeSignallingInfo" && (requestsCounted x.value x.field).isSome
  demands x := (requestsCounted x.value x.field).any fun n => x.result == toString n
  respected := { type := "UeSignallingInfo", value := readJson "{\"ueSignallingType\":\"SERVICE_REQUEST\",\"numOfReq\":9,\"numOfReqUnresp\":2,\"numOfReqReject\":1}", field := "number of successful requests", result := "6" }
  broken := { type := "UeSignallingInfo", value := readJson "{\"ueSignallingType\":\"SERVICE_REQUEST\",\"numOfReq\":9,\"numOfReqUnresp\":2,\"numOfReqReject\":1}", field := "number of successful requests", result := "7" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsAreCountedFromTheReport.watch : Watch requestsAreCountedFromTheReport where read := commonConclusions "requests are counted from the report"

end FiveG.Amf
