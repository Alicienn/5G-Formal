import FiveG.CommonData.Readings

/-! The structured types about trace, minimization of drive tests and measurement of the quality of experience (29.571 5.6.4), and what their receivers do. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the types about trace, MDT and quality of experience is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`traceTypes`). An object may have more attributes than these. -/
abbrev traceObjectsHaveTheirAttributes : Rule (CommonValue "trace objects have their attributes") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.3"⟩, ⟨"29.571", "5.6.4.4"⟩, ⟨"29.571", "5.6.4.5"⟩, ⟨"29.571", "5.6.4.6"⟩, ⟨"29.571", "5.6.4.7"⟩, ⟨"29.571", "5.6.4.8"⟩,
    ⟨"29.571", "5.6.4.9"⟩, ⟨"29.571", "5.6.4.10"⟩, ⟨"29.571", "5.6.4.11"⟩, ⟨"29.571", "5.6.4.12"⟩, ⟨"29.571", "5.6.4.13"⟩, ⟨"29.571", "5.6.4.14"⟩, ⟨"29.571", "5.6.4.15"⟩, ⟨"29.571", "5.6.4.16"⟩,
    ⟨"29.571", "5.6.4.17"⟩, ⟨"29.571", "5.6.4.18"⟩, ⟨"29.571", "5.6.4.19"⟩, ⟨"29.571", "5.6.4.20"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes
  demands x := fitsType x.type x.value
  respected := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\"}" }
  broken := { type := "TraceData", value := readJson "{\"traceRef\":\"262-01-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceObjectsHaveTheirAttributes.watch : Watch traceObjectsHaveTheirAttributes where read := commonValues "trace objects have their attributes"

/-- In the types about trace, MDT and quality of experience, a conditional attribute is there in each case where its row calls for it (`needed` in `traceTypes`). -/
abbrev availableTraceAttributesAreGiven : Rule (CommonValue "available trace attributes are given") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.17"⟩, ⟨"29.571", "5.6.4.18"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\",\"jobType\":\"TRACE_ONLY\"}", told := [("jobType is available", true)] }
  broken := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\"}", told := [("jobType is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableTraceAttributesAreGiven.watch : Watch availableTraceAttributesAreGiven where read := commonValues "available trace attributes are given"

/-- In the types about trace, MDT and quality of experience, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `traceTypes`). -/
abbrev mbsfnAreasAreForLte : Rule (CommonValue "mbsfn areas are for lte") where
  sources := [⟨"29.571", "5.6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MBSFN_MDT\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\"}", told := [("the job is for LTE", false)] }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MBSFN_MDT\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\",\"mbsfnAreaList\":[{\"mbsfnAreaId\":1}]}", told := [("the job is for LTE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsfnAreasAreForLte.watch : Watch mbsfnAreasAreForLte where read := commonValues "mbsfn areas are for lte"

/-- In the types about trace, MDT and quality of experience, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalTraceAttributesMayBeGiven : Rule (CommonValue "optional trace attributes may be given") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.3"⟩, ⟨"29.571", "5.6.4.5"⟩, ⟨"29.571", "5.6.4.6"⟩, ⟨"29.571", "5.6.4.7"⟩, ⟨"29.571", "5.6.4.8"⟩, ⟨"29.571", "5.6.4.9"⟩,
    ⟨"29.571", "5.6.4.12"⟩, ⟨"29.571", "5.6.4.17"⟩, ⟨"29.571", "5.6.4.18"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "QoeTarget", value := readJson "{\"supi\":\"imsi-262011234567890\"}" }
  broken := { type := "QoeTarget", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalTraceAttributesMayBeGiven.watch : Watch optionalTraceAttributesMayBeGiven where read := commonValues "optional trace attributes may be given"

/-- In the types about trace, MDT and quality of experience, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, one with another, or one according to the value of another (the bonds of `traceTypes`). -/
abbrev traceAttributesAgree : Rule (CommonValue "trace attributes agree") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\"}" }
  broken := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceAttributesAgree.watch : Watch traceAttributesAgree where read := commonValues "trace attributes agree"

/-- In the types about trace, MDT and quality of experience, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `traceTypes`). -/
abbrev traceAttributesSayWhatIsKnown : Rule (CommonValue "trace attributes say what is known") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.3"⟩, ⟨"29.571", "5.6.4.4"⟩, ⟨"29.571", "5.6.4.5"⟩, ⟨"29.571", "5.6.4.6"⟩, ⟨"29.571", "5.6.4.7"⟩, ⟨"29.571", "5.6.4.8"⟩,
    ⟨"29.571", "5.6.4.9"⟩, ⟨"29.571", "5.6.4.10"⟩, ⟨"29.571", "5.6.4.11"⟩, ⟨"29.571", "5.6.4.12"⟩, ⟨"29.571", "5.6.4.13"⟩, ⟨"29.571", "5.6.4.14"⟩, ⟨"29.571", "5.6.4.15"⟩, ⟨"29.571", "5.6.4.16"⟩,
    ⟨"29.571", "5.6.4.17"⟩, ⟨"29.571", "5.6.4.18"⟩, ⟨"29.571", "5.6.4.19"⟩, ⟨"29.571", "5.6.4.20"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf traceTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "MeasurementName", value := readJson "{\"wlanName\":\"net\"}", known := [("SSID of the WLAN", "\"net\"")] }
  broken := { type := "MeasurementName", value := readJson "{\"wlanName\":\"other\"}", known := [("SSID of the WLAN", "\"net\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceAttributesSayWhatIsKnown.watch : Watch traceAttributesSayWhatIsKnown where read := commonValues "trace attributes say what is known"

/-- A value of this attribute, or an element of it if it is an array, is one of these. -/
def holdsOneOf (j : Json) (field : String) (values : List String) : Bool := (j.values field).any fun v => match v with | .array l => l.any fun i => values.contains (plainText i) | _ => values.contains (plainText v)
/-- The needs of `mdtNeeds` that the job type, the lists and the circumstances of this configuration bring about. -/
def needsOf {a : String} (x : CommonValue a) : List MdtNeed := mdtNeeds.filter fun n => n.jobs.contains (x.text "jobType") && n.lists.all (fun (l, v) => holdsOneOf x.value l v) && x.holds n.told

/-- A configuration of MDT has each attribute that its job type, its measurements, its reporting triggers and the radio technology call for (`mdtNeeds`): the report type for logged MDT; the measurements and the triggers for immediate MDT; the interval and the amount of regular reports; the thresholds for event A2; the events, the interval and the duration of logging; the periods of the measurements M2 to M5. `told`: whether the job is for LTE and for NR, and whether the UE makes one of the measurements listed. -/
abbrev mdtAttributesFollowTheJob : Rule (CommonValue "mdt attributes follow the job") where
  sources := [⟨"29.571", "5.6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MdtConfiguration" ∧ (needsOf x).isEmpty = false
  demands x := (needsOf x).all fun n => n.attributes.all x.value.has
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\",\"loggingInterval\":\"128\"}", told := [("the job is for LTE", true)] }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\"}", told := [("the job is for LTE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtAttributesFollowTheJob.watch : Watch mdtAttributesFollowTheJob where read := commonValues "mdt attributes follow the job"

/-- The job type of trace data is TRACE_ONLY; that of an MDT configuration is one of the six with MDT; that of a configuration of measurements of the 5G core for a UE is one of the four with such measurements (`jobTypesOf`). -/
abbrev jobTypeFitsItsConfiguration : Rule (CommonValue "job type fits its configuration") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := jobTypesOf.any (·.1 == x.type) && x.value.has "jobType"
  demands x := jobTypesOf.all fun (t, l) => t != x.type || l.contains (x.text "jobType")
  respected := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\",\"jobType\":\"TRACE_ONLY\"}" }
  broken := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\",\"jobType\":\"IMMEDIATE_MDT_AND_TRACE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jobTypeFitsItsConfiguration.watch : Watch jobTypeFitsItsConfiguration where read := commonValues "job type fits its configuration"

/-- The reporting triggers of an MDT configuration, for LTE and NR, are of one sort: regular reports, event A2, and regular reports after event A2 do not stand together. Every RRM event trigger may stand beside one of them. -/
abbrev triggersAreOfOneSort : Rule (CommonValue "triggers are of one sort") where
  sources := [⟨"29.571", "5.6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MdtConfiguration" ∧ x.value.has "reportingTriggerList" = true
  demands x := (["PERIODICAL", "EVENT_A2", "EVENT_A2_PERIODIC"].filter fun t => holdsOneOf x.value "reportingTriggerList" [t]).length ≤ 1
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M1\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\"}" }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M1\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\",\"EVENT_A2\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersAreOfOneSort.watch : Watch triggersAreOfOneSort where read := commonValues "triggers are of one sort"

/-- For LTE, GNSS is the positioning method of an MDT job, or an additional one, only when M1 is among the measurements for LTE. -/
abbrev gnssInLteNeedsM1 : Rule (CommonValue "gnss in lte needs m1") where
  sources := [⟨"29.571", "5.6.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "MdtConfiguration" && x.holds ["the job is for LTE"] && ["positioningMethod", "addPositioningMethodList"].any fun n => holdsOneOf x.value n ["GNSS"]
  demands x := holdsOneOf x.value "measurementLteList" ["M1"] = true
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M1\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\",\"positioningMethod\":\"GNSS\"}", told := [("the job is for LTE", true)] }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M2\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\",\"positioningMethod\":\"GNSS\"}", told := [("the job is for LTE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnssInLteNeedsM1.watch : Watch gnssInLteNeedsM1 where read := commonValues "gnss in lte needs m1"

/-- Each name in a Bluetooth measurement is a Bluetooth name, and each name in a WLAN measurement is that of a WLAN. -/
abbrev measurementNamesAreOfTheirNetwork : Rule (CommonValue "measurement names are of their network") where
  sources := [⟨"29.571", "5.6.4.19"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["BluetoothMeasurement", "WlanMeasurement"].contains x.type && x.value.has "measurementNameList"
  demands x := (placesIn ["measurementNameList", "*"] x.value).all fun n => n.has (if x.type == "WlanMeasurement" then "wlanName" else "bluetoothName")
  respected := { type := "WlanMeasurement", value := readJson "{\"measurementNameList\":[{\"wlanName\":\"net\"}]}" }
  broken := { type := "WlanMeasurement", value := readJson "{\"measurementNameList\":[{\"bluetoothName\":\"net\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementNamesAreOfTheirNetwork.watch : Watch measurementNamesAreOfTheirNetwork where read := commonValues "measurement names are of their network"

/-- Whether an MDT configuration is for the master node alone, and that no list of cells means every cell: the sender gives the value that means what it wants to say, or leaves the attribute out where its absence means it (`traceMeanings`). -/
abbrev traceFlagsSayWhatIsMeant : Rule (CommonValue "trace flags say what is meant") where
  sources := [⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (traceMeanings) x).isEmpty
  demands x := saysWhatIsMeant (traceMeanings) x
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\",\"mnOnlyInd\":true}", known := [("meaning of mnOnlyInd", "the configuration is for the master node alone")] }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\"}", known := [("meaning of mnOnlyInd", "the configuration is for the master node alone")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceFlagsSayWhatIsMeant.watch : Watch traceFlagsSayWhatIsMeant where read := commonValues "trace flags say what is meant"

/-- Whether an MDT configuration is for the master node alone, and that no list of cells means every cell: the receiver takes the value, or the absence of the attribute, for what it means (`traceMeanings`). -/
abbrev traceFlagsAreUnderstood : Rule (CommonConclusion "trace flags are understood") where
  sources := [⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (traceMeanings) x).isEmpty
  demands x := (readRows (traceMeanings) x).all fun m => m.says = x.result
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\"}", field := "mnOnlyInd", result := "the configuration is for the master node and the secondary node" }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"LOGGED_MDT_ONLY\",\"reportType\":\"PERIODICAL\",\"loggingDuration\":\"600\",\"loggingDurationNr\":\"600\"}", field := "mnOnlyInd", result := "the configuration is for the master node alone" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceFlagsAreUnderstood.watch : Watch traceFlagsAreUnderstood where read := commonConclusions "trace flags are understood"

/-- An MBSFN area with an identity and a carrier frequency is this area; with the frequency alone, it stands for every MBSFN area on this carrier; with neither, for every MBSFN area. The text says nothing of an identity alone. -/
abbrev mbsfnAreasAreReadTogether : Rule (CommonConclusion "mbsfn areas are read together") where
  sources := [⟨"29.571", "5.6.4.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "MbsfnArea" && x.field == "areas" && (x.value.has "carrierFrequency" || !x.value.has "mbsfnAreaId")
  demands x := x.result = if x.value.has "mbsfnAreaId" then "this area" else if x.value.has "carrierFrequency" then "every area on the carrier" else "every area"
  respected := { type := "MbsfnArea", value := readJson "{\"carrierFrequency\":1300}", field := "areas", result := "every area on the carrier" }
  broken := { type := "MbsfnArea", value := readJson "{\"carrierFrequency\":1300}", field := "areas", result := "every area" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsfnAreasAreReadTogether.watch : Watch mbsfnAreasAreReadTogether where read := commonConclusions "mbsfn areas are read together"

/-- When trace data have both the URI of the consumer of the reports and an address of the collection entity, the URI prevails. `result`: where the trace is reported. -/
abbrev uriOfTheConsumerComesFirst : Rule (CommonConclusion "uri of the consumer comes first") where
  sources := [⟨"29.571", "5.6.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "TraceData" && x.field == "where to report" && x.value.has "traceReportingConsumerUri" && hasOneOf x.value ["collectionEntityIpv4Addr", "collectionEntityIpv6Addr"]
  demands x := x.result = textIn x.value "traceReportingConsumerUri"
  respected := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\",\"traceReportingConsumerUri\":\"https://t.a.org/x\"}", field := "where to report", result := "https://t.a.org/x" }
  broken := { type := "TraceData", value := readJson "{\"traceRef\":\"26201-0000a1\",\"traceDepth\":\"MINIMUM\",\"neTypeList\":\"08\",\"eventList\":\"01\",\"collectionEntityIpv4Addr\":\"192.0.2.1\",\"traceReportingConsumerUri\":\"https://t.a.org/x\"}", field := "where to report", result := "192.0.2.1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriOfTheConsumerComesFirst.watch : Watch uriOfTheConsumerComesFirst where read := commonConclusions "uri of the consumer comes first"

/-- The attribute with the period in which these measurements are made, in LTE or in NR. -/
def periodAttributes : List (String × String) := [
  ("M2 in LTE", "collectionPeriodRmmLte"), ("M3 in LTE", "collectionPeriodRmmLte"), ("M4_DL in NR", "collectionPeriodRmmNr"), ("M4_UL in NR", "collectionPeriodRmmNr"), ("M5_DL in NR", "collectionPeriodRmmNr"), ("M5_UL in NR", "collectionPeriodRmmNr"),
  ("M4_DL in LTE", "measurementPeriodLte"), ("M4_UL in LTE", "measurementPeriodLte"), ("M5_DL in LTE", "measurementPeriodLte"), ("M5_UL in LTE", "measurementPeriodLte")]
/-- What the nodes do for a trace, an MDT job or a measurement of the experience, as its configuration says. -/
def jobDuties : List CommonDuty := [
  ⟨"collects a measurement for the MDT job", [["the measurement is in the list for its radio technology"], ["the configuration asks for this sensor, Bluetooth or WLAN measurement in the radio technology of the UE", "the measurement is available"]]⟩, ⟨"takes the regular measurements with the interval of the configuration", [["the configuration gives an interval for the radio technology of the UE"]]⟩,
  ⟨"takes as many regular reports as the configuration says", [["the configuration gives an amount, for all the reports or for the measurement"]]⟩,
  ⟨"uses a positioning method for the MDT job", [["the method is in positioningMethod"], ["the method is in addPositioningMethodList"]]⟩,
  ⟨"collects data in a place", [["the area scope of the configuration has the place"]]⟩, ⟨"collects data of MDT for a slice in a PLMN", [["sliceAreaScope has the slice with this PLMN"]]⟩, ⟨"makes the UE log the measurements of a cell", [["its frequency is given without a list of cells"], ["its frequency is given with a list that has the cell"]]⟩,
  ⟨"records the experience of a service", [["serviceType names the service"]]⟩, ⟨"transfers the records of QMC to qoeCollectionEntityAddress", [["the configuration gives this address"]]⟩]
def jobLimits : List CommonDuty := [⟨"collects data in a place", [["the configuration has an area scope, and the place is not in it"]]⟩,
  ⟨"makes the UE measure, signal a log or report it", [["mdtAllowedPlmnIdList is there without the registered PLMN of the UE"]]⟩]

/-- The period that an MDT configuration gives should be the one with which samples are collected, and the same for all the measurements that it covers in the job: M2 and M3 in LTE, or M4 and M5 in NR, for RRM measurements; M4 and M5 in LTE, uplink and downlink alike (`periodAttributes`). `field`: the measurement; `result`: the period used. -/
abbrev periodGivenShouldBeUsed : Rule (CommonConclusion "period given should be used") where
  sources := [⟨"29.571", "5.6.4.2"⟩]
  strength := .should
  actors := ["NG-RAN node"]
  applies x := x.type == "MdtConfiguration" && periodAttributes.any fun (m, a) => m == x.field && x.value.has a
  demands x := periodAttributes.all fun (m, a) => m != x.field || x.result == textIn x.value a
  respected := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M2\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\",\"collectionPeriodRmmLte\":\"1024\"}", field := "M2 in LTE", result := "1024" }
  broken := { type := "MdtConfiguration", value := readJson "{\"jobType\":\"IMMEDIATE_MDT_ONLY\",\"measurementLteList\":[\"M2\"],\"measurementNrList\":[\"M1\"],\"reportingTriggerList\":[\"PERIODICAL\"],\"reportInterval\":\"120\",\"reportIntervalNr\":\"120\",\"reportAmount\":\"8\",\"collectionPeriodRmmLte\":\"1024\"}", field := "M2 in LTE", result := "2048" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodGivenShouldBeUsed.watch : Watch periodGivenShouldBeUsed where read := commonConclusions "period given should be used"

/-- When trace data have no list of interfaces, every interface that applies to the types of network elements listed should be traced. -/
abbrev everyInterfaceShouldBeTraced : Rule (DataDeed "every interface should be traced") where
  sources := [⟨"29.571", "5.6.4.1"⟩]
  strength := .should
  actors := ["NF service producer", "NG-RAN node"]
  applies x := x.deed = "traces an interface" ∧ allHold x.told ["interfaceList is absent", "the interface applies to a type of neTypeList"] = true
  demands x := x.done = true
  respected := { deed := "traces an interface", told := [("interfaceList is absent", true), ("the interface applies to a type of neTypeList", true)], done := true }
  broken := { deed := "traces an interface", told := [("interfaceList is absent", true), ("the interface applies to a type of neTypeList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyInterfaceShouldBeTraced.watch : Watch everyInterfaceShouldBeTraced where read := commonDeeds "every interface should be traced"

/-- The nodes that receive an MDT or QMC configuration collect the measurements that it lists, in the area that it gives, with its interval, its amount of reports and its positioning methods, and send the records where it says (`jobDuties`). -/
abbrev jobIsDoneAsConfigured : Rule (DataDeed "job is done as configured") where
  sources := [⟨"29.571", "5.6.3.21"⟩, ⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.3"⟩, ⟨"29.571", "5.6.4.6"⟩, ⟨"29.571", "5.6.4.7"⟩, ⟨"29.571", "5.6.4.8"⟩, ⟨"29.571", "5.6.4.20"⟩]
  strength := .must
  actors := ["NF service producer", "NG-RAN node"]
  applies x := isCalledFor jobDuties x
  demands x := x.done = true
  respected := { deed := "uses a positioning method for the MDT job", told := [("the method is in addPositioningMethodList", true)], done := true }
  broken := { deed := "uses a positioning method for the MDT job", told := [("the method is in addPositioningMethodList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jobIsDoneAsConfigured.watch : Watch jobIsDoneAsConfigured where read := commonDeeds "job is done as configured"

/-- Data are not collected outside the area scope of a configuration, nor is the UE made to measure or to report in a PLMN that is not in the list of those where this is allowed (`jobLimits`). -/
abbrev jobStaysInItsArea : Rule (DataDeed "job stays in its area") where
  sources := [⟨"29.571", "5.6.4.2"⟩, ⟨"29.571", "5.6.4.3"⟩, ⟨"29.571", "5.6.4.8"⟩]
  strength := .must
  actors := ["NF service producer", "NG-RAN node"]
  applies x := isCalledFor jobLimits x
  demands x := x.done = false
  respected := { deed := "makes the UE measure, signal a log or report it", told := [("mdtAllowedPlmnIdList is there without the registered PLMN of the UE", true)], done := false }
  broken := { deed := "makes the UE measure, signal a log or report it", told := [("mdtAllowedPlmnIdList is there without the registered PLMN of the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jobStaysInItsArea.watch : Watch jobStaysInItsArea where read := commonDeeds "job stays in its area"

end FiveG.CommonData
