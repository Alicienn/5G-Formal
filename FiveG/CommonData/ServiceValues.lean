import FiveG.CommonData.IdentityRules

/-! The values of the simple types and of the enumerations about QoS, barring, charging, trace, MBS, time, IMS and ambient IoT (29.571 5.5 to 5.12): their form, what they mean, and the units of their numbers. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- A value of a simple type about QoS has the type, the range and the pattern of its row: a rate or a volume is a decimal number, one space and a unit of its list; an error rate is a digit, `E-` and a digit (`qosSimpleTypes`). -/
abbrev qosSimpleValuesHaveTheirForm : Rule (CommonValue "qos simple values have their form") where
  sources := [⟨"29.571", "5.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := qosSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "BitRate", value := readJson "\"0.125 Gbps\"" }
  broken := { type := "BitRate", value := readJson "\"125 Kb/s\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosSimpleValuesHaveTheirForm.watch : Watch qosSimpleValuesHaveTheirForm where read := commonValues "qos simple values have their form"

/-- A value of a simple type about charging or ambient IoT has the type, the range and the pattern of its row; the first part of the charging identifier of an SMF is a number of 32 bits (`serviceSimpleTypes`). -/
abbrev chargingAndAreaCodesHaveTheirForm : Rule (CommonValue "charging and area codes have their form") where
  sources := [⟨"29.571", "5.8.2"⟩, ⟨"29.571", "5.12.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "SmfChargingId", value := readJson "\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"" }
  broken := { type := "SmfChargingId", value := readJson "\"4294967296.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingAndAreaCodesHaveTheirForm.watch : Watch chargingAndAreaCodesHaveTheirForm where read := commonValues "charging and area codes have their form"

/-- A value of a simple type about trace has the range or the pattern of its row (`traceSimpleTypes`). -/
abbrev traceSimpleValuesHaveTheirForm : Rule (CommonValue "trace simple values have their form") where
  sources := [⟨"29.571", "5.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := traceSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "PhysCellId", value := readJson "1007" }
  broken := { type := "PhysCellId", value := readJson "1008" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceSimpleValuesHaveTheirForm.watch : Watch traceSimpleValuesHaveTheirForm where read := commonValues "trace simple values have their form"

/-- A value of a simple type about MBS has the type, the range and the pattern of its row; the identity that associates sessions is an SSM or a string (`mbsSimpleTypes`). -/
abbrev mbsSimpleValuesHaveTheirForm : Rule (CommonValue "mbs simple values have their form") where
  sources := [⟨"29.571", "5.9.2"⟩, ⟨"29.571", "5.9.4.21.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := mbsSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "MbsFsaId", value := readJson "\"00a1F2\"" }
  broken := { type := "MbsFsaId", value := readJson "\"a1F2\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSimpleValuesHaveTheirForm.watch : Watch mbsSimpleValuesHaveTheirForm where read := commonValues "mbs simple values have their form"

/-- A value of a simple type about the IMS has the type and the pattern of its row (`imsSimpleTypes`), among them the pattern of a certificate fingerprint and that of a TLS ID. A MaxMessageSize is at most 64, as the OpenAPI annex has it. -/
abbrev imsSimpleValuesHaveTheirForm : Rule (CommonValue "ims simple values have their form") where
  sources := [⟨"29.571", "5.11.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := imsSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value && (x.type != "MaxMessageSize" || fits 2 (.whole none (some 64)) x.value)
  respected := { type := "TlsId", value := readJson "\"abc3de65cddef001be82\"" }
  broken := { type := "TlsId", value := readJson "\"abc3de65\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsSimpleValuesHaveTheirForm.watch : Watch imsSimpleValuesHaveTheirForm where read := commonValues "ims simple values have their form"

/-- The nullable types of 5.5 to 5.12, each with the type whose values it takes beside null. -/
def nullableServiceData : List (String × String) := nullableQosTypes ++ nullableQosEnumerations ++ nullableQosObjects ++ nullableServiceTypes ++ nullableTraceTypes ++ nullableMbsObjects ++ nullableImsTypes

/-- A value of a nullable type is null, or a value of the type that it repeats (`nullableServiceData`). -/
abbrev nullableServiceDataHaveTheirForm : Rule (CommonValue "nullable service data have their form") where
  sources := [⟨"29.571", "5.5.2"⟩, ⟨"29.571", "5.5.3.7"⟩, ⟨"29.571", "5.5.3.8"⟩, ⟨"29.571", "5.5.3.9"⟩, ⟨"29.571", "5.5.3.10"⟩, ⟨"29.571", "5.5.3.11"⟩, ⟨"29.571", "5.5.3.14"⟩, ⟨"29.571", "5.5.3.19"⟩,
    ⟨"29.571", "5.5.3.20"⟩, ⟨"29.571", "5.5.3.21"⟩, ⟨"29.571", "5.5.3.22"⟩, ⟨"29.571", "5.5.3.24"⟩, ⟨"29.571", "5.5.4.5"⟩, ⟨"29.571", "5.5.4.6"⟩, ⟨"29.571", "5.5.4.10"⟩, ⟨"29.571", "5.5.4.12"⟩,
    ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.16"⟩, ⟨"29.571", "5.5.4.18"⟩, ⟨"29.571", "5.6.3.2"⟩, ⟨"29.571", "5.9.4.18"⟩, ⟨"29.571", "5.10.3.4"⟩, ⟨"29.571", "5.10.4.1A"⟩,
    ⟨"29.571", "5.10.4.2A"⟩, ⟨"29.571", "5.11.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableServiceData.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "ArpPriorityLevelRm", value := readJson "15" }
  broken := { type := "ArpPriorityLevelRm", value := readJson "16" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullableServiceDataHaveTheirForm.watch : Watch nullableServiceDataHaveTheirForm where read := commonValues "nullable service data have their form"

/-- A sender may give null for a value of a nullable type (`nullableServiceData`). -/
abbrev nullMayStandForServiceData : Rule (CommonValue "null may stand for service data") where
  sources := [⟨"29.571", "5.5.2"⟩, ⟨"29.571", "5.5.3.7"⟩, ⟨"29.571", "5.5.3.8"⟩, ⟨"29.571", "5.5.3.9"⟩, ⟨"29.571", "5.5.3.10"⟩, ⟨"29.571", "5.5.3.11"⟩, ⟨"29.571", "5.5.3.14"⟩, ⟨"29.571", "5.5.3.19"⟩,
    ⟨"29.571", "5.5.3.20"⟩, ⟨"29.571", "5.5.3.21"⟩, ⟨"29.571", "5.5.3.22"⟩, ⟨"29.571", "5.5.3.24"⟩, ⟨"29.571", "5.5.4.5"⟩, ⟨"29.571", "5.5.4.6"⟩, ⟨"29.571", "5.5.4.10"⟩, ⟨"29.571", "5.5.4.12"⟩,
    ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.16"⟩, ⟨"29.571", "5.5.4.18"⟩, ⟨"29.571", "5.6.3.2"⟩, ⟨"29.571", "5.9.4.18"⟩, ⟨"29.571", "5.10.3.4"⟩, ⟨"29.571", "5.10.4.1A"⟩,
    ⟨"29.571", "5.10.4.2A"⟩, ⟨"29.571", "5.11.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableServiceData.any (·.1 == x.type)
  demands x := fitsType "NullValue" x.value
  respected := { type := "AmbrRm", value := readJson "null" }
  broken := { type := "AmbrRm", value := readJson "{\"uplink\":\"1 Mbps\",\"downlink\":\"1 Mbps\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMayStandForServiceData.watch : Watch nullMayStandForServiceData where read := commonValues "null may stand for service data"

def removableAttributes : List (String × List String) := removableQosAttributes ++ removableClockAttributes

/-- In the types that describe a modification, null may stand for each attribute that the text calls removable (`removableAttributes`). -/
abbrev removableAttributesMayBeNull : Rule (CommonValue "removable attributes may be null") where
  sources := [⟨"29.571", "5.5.4.12"⟩, ⟨"29.571", "5.5.4.13A"⟩, ⟨"29.571", "5.5.4.14A"⟩, ⟨"29.571", "5.5.4.16"⟩, ⟨"29.571", "5.5.4.18"⟩, ⟨"29.571", "5.10.4.1A"⟩, ⟨"29.571", "5.10.4.2A"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := removableAttributes.any (·.1 == x.type)
  demands x := removableAttributes.any fun (t, l) => t == x.type && l.any fun n => x.text n == "null" && (x.value.values n).any (fitsType "NullValue")
  respected := { type := "ClockQualityRm non-null", value := readJson "{\"clockAccuracyIndex\":null}" }
  broken := { type := "ClockQualityRm non-null", value := readJson "{\"clockAccuracyIndex\":\"2F\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removableAttributesMayBeNull.watch : Watch removableAttributesMayBeNull where read := commonValues "removable attributes may be null"

/-- A value of an enumeration about QoS is one of those that its table defines (`qosEnumerations`). -/
abbrev qosEnumerationsHaveOneOfTheirValues : Rule (CommonValue "qos enumerations have one of their values") where
  sources := [⟨"29.571", "5.5.3.1"⟩, ⟨"29.571", "5.5.3.2"⟩, ⟨"29.571", "5.5.3.3"⟩, ⟨"29.571", "5.5.3.5"⟩, ⟨"29.571", "5.5.3.6"⟩, ⟨"29.571", "5.5.3.12"⟩, ⟨"29.571", "5.5.3.13"⟩, ⟨"29.571", "5.5.3.15"⟩,
    ⟨"29.571", "5.5.3.16"⟩, ⟨"29.571", "5.5.3.17"⟩, ⟨"29.571", "5.5.3.18"⟩, ⟨"29.571", "5.5.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := qosEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "QosResourceType", value := readJson "\"CRITICAL_GBR\"" }
  broken := { type := "QosResourceType", value := readJson "\"CRITICAL_GBR_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosEnumerationsHaveOneOfTheirValues.watch : Watch qosEnumerationsHaveOneOfTheirValues where read := commonValues "qos enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about QoS (`qosEnumerations`). `known`: the meaning. -/
abbrev qosValuesSayWhatIsMeant : Rule (CommonValue "qos values say what is meant") where
  sources := [⟨"29.571", "5.5.3.1"⟩, ⟨"29.571", "5.5.3.2"⟩, ⟨"29.571", "5.5.3.3"⟩, ⟨"29.571", "5.5.3.5"⟩, ⟨"29.571", "5.5.3.6"⟩, ⟨"29.571", "5.5.3.12"⟩, ⟨"29.571", "5.5.3.13"⟩, ⟨"29.571", "5.5.3.15"⟩,
    ⟨"29.571", "5.5.3.16"⟩, ⟨"29.571", "5.5.3.17"⟩, ⟨"29.571", "5.5.3.18"⟩, ⟨"29.571", "5.5.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf qosEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf qosEnumerations) x
  respected := { type := "QosResourceType", value := readJson "\"CRITICAL_GBR\"", known := [("meaning", "delay critical GBR")] }
  broken := { type := "QosResourceType", value := readJson "\"NON_GBR\"", known := [("meaning", "delay critical GBR")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosValuesSayWhatIsMeant.watch : Watch qosValuesSayWhatIsMeant where read := commonValues "qos values say what is meant"

/-- The receiver takes a value about QoS for what its table says that it means (`qosEnumerations`). -/
abbrev qosValuesAreUnderstood : Rule (CommonConclusion "qos values are understood") where
  sources := [⟨"29.571", "5.5.3.1"⟩, ⟨"29.571", "5.5.3.2"⟩, ⟨"29.571", "5.5.3.3"⟩, ⟨"29.571", "5.5.3.5"⟩, ⟨"29.571", "5.5.3.6"⟩, ⟨"29.571", "5.5.3.12"⟩, ⟨"29.571", "5.5.3.13"⟩, ⟨"29.571", "5.5.3.15"⟩,
    ⟨"29.571", "5.5.3.16"⟩, ⟨"29.571", "5.5.3.17"⟩, ⟨"29.571", "5.5.3.18"⟩, ⟨"29.571", "5.5.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf qosEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf qosEnumerations) x).all fun m => m.says = x.result
  respected := { type := "QosResourceType", value := readJson "\"CRITICAL_GBR\"", result := "delay critical GBR" }
  broken := { type := "QosResourceType", value := readJson "\"CRITICAL_GBR\"", result := "non-GBR" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosValuesAreUnderstood.watch : Watch qosValuesAreUnderstood where read := commonConclusions "qos values are understood"

/-- A value of an enumeration about barring and clocks is one of those that its table defines (`barringEnumerations`). -/
abbrev barringEnumerationsHaveOneOfTheirValues : Rule (CommonValue "barring enumerations have one of their values") where
  sources := [⟨"29.571", "5.7.3.1"⟩, ⟨"29.571", "5.7.3.2"⟩, ⟨"29.571", "5.10.3.1"⟩, ⟨"29.571", "5.10.3.2"⟩, ⟨"29.571", "5.10.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := barringEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN\"" }
  broken := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barringEnumerationsHaveOneOfTheirValues.watch : Watch barringEnumerationsHaveOneOfTheirValues where read := commonValues "barring enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about barring and clocks (`barringEnumerations`). `known`: the meaning. -/
abbrev barringValuesSayWhatIsMeant : Rule (CommonValue "barring values say what is meant") where
  sources := [⟨"29.571", "5.7.3.1"⟩, ⟨"29.571", "5.7.3.2"⟩, ⟨"29.571", "5.10.3.1"⟩, ⟨"29.571", "5.10.3.2"⟩, ⟨"29.571", "5.10.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf barringEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf barringEnumerations) x
  respected := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN\"", known := [("meaning", "no roaming outside the home network")] }
  broken := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN_COUNTRY\"", known := [("meaning", "no roaming outside the home network")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barringValuesSayWhatIsMeant.watch : Watch barringValuesSayWhatIsMeant where read := commonValues "barring values say what is meant"

/-- The receiver takes a value about barring and clocks for what its table says that it means (`barringEnumerations`). -/
abbrev barringValuesAreUnderstood : Rule (CommonConclusion "barring values are understood") where
  sources := [⟨"29.571", "5.7.3.1"⟩, ⟨"29.571", "5.7.3.2"⟩, ⟨"29.571", "5.10.3.1"⟩, ⟨"29.571", "5.10.3.2"⟩, ⟨"29.571", "5.10.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf barringEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf barringEnumerations) x).all fun m => m.says = x.result
  respected := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN\"", result := "no roaming outside the home network" }
  broken := { type := "RoamingOdb", value := readJson "\"OUTSIDE_HOME_PLMN\"", result := "no roaming outside the country of the home network" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barringValuesAreUnderstood.watch : Watch barringValuesAreUnderstood where read := commonConclusions "barring values are understood"

/-- A value of an enumeration about trace is one of those that its table defines (`traceEnumerations`). -/
abbrev traceEnumerationsHaveOneOfTheirValues : Rule (CommonValue "trace enumerations have one of their values") where
  sources := [⟨"29.571", "5.6.3.1"⟩, ⟨"29.571", "5.6.3.3"⟩, ⟨"29.571", "5.6.3.4"⟩, ⟨"29.571", "5.6.3.5"⟩, ⟨"29.571", "5.6.3.6"⟩, ⟨"29.571", "5.6.3.7"⟩, ⟨"29.571", "5.6.3.8"⟩, ⟨"29.571", "5.6.3.11"⟩,
    ⟨"29.571", "5.6.3.14"⟩, ⟨"29.571", "5.6.3.21"⟩, ⟨"29.571", "5.6.3.22"⟩, ⟨"29.571", "5.6.3.24"⟩, ⟨"29.571", "5.6.3.25"⟩, ⟨"29.571", "5.6.3.26"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := traceEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "JobType", value := readJson "\"LOGGED_MDT_ONLY\"" }
  broken := { type := "JobType", value := readJson "\"LOGGED_MDT_ONLY_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceEnumerationsHaveOneOfTheirValues.watch : Watch traceEnumerationsHaveOneOfTheirValues where read := commonValues "trace enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about trace (`traceEnumerations`). `known`: the meaning. -/
abbrev traceValuesSayWhatIsMeant : Rule (CommonValue "trace values say what is meant") where
  sources := [⟨"29.571", "5.6.3.1"⟩, ⟨"29.571", "5.6.3.3"⟩, ⟨"29.571", "5.6.3.4"⟩, ⟨"29.571", "5.6.3.5"⟩, ⟨"29.571", "5.6.3.6"⟩, ⟨"29.571", "5.6.3.7"⟩, ⟨"29.571", "5.6.3.8"⟩, ⟨"29.571", "5.6.3.11"⟩,
    ⟨"29.571", "5.6.3.14"⟩, ⟨"29.571", "5.6.3.21"⟩, ⟨"29.571", "5.6.3.22"⟩, ⟨"29.571", "5.6.3.24"⟩, ⟨"29.571", "5.6.3.25"⟩, ⟨"29.571", "5.6.3.26"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf traceEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf traceEnumerations) x
  respected := { type := "JobType", value := readJson "\"LOGGED_MDT_ONLY\"", known := [("meaning", "logged MDT")] }
  broken := { type := "JobType", value := readJson "\"TRACE_ONLY\"", known := [("meaning", "logged MDT")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceValuesSayWhatIsMeant.watch : Watch traceValuesSayWhatIsMeant where read := commonValues "trace values say what is meant"

/-- The receiver takes a value about trace for what its table says that it means (`traceEnumerations`). -/
abbrev traceValuesAreUnderstood : Rule (CommonConclusion "trace values are understood") where
  sources := [⟨"29.571", "5.6.3.1"⟩, ⟨"29.571", "5.6.3.3"⟩, ⟨"29.571", "5.6.3.4"⟩, ⟨"29.571", "5.6.3.5"⟩, ⟨"29.571", "5.6.3.6"⟩, ⟨"29.571", "5.6.3.7"⟩, ⟨"29.571", "5.6.3.8"⟩, ⟨"29.571", "5.6.3.11"⟩,
    ⟨"29.571", "5.6.3.14"⟩, ⟨"29.571", "5.6.3.21"⟩, ⟨"29.571", "5.6.3.22"⟩, ⟨"29.571", "5.6.3.24"⟩, ⟨"29.571", "5.6.3.25"⟩, ⟨"29.571", "5.6.3.26"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf traceEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf traceEnumerations) x).all fun m => m.says = x.result
  respected := { type := "JobType", value := readJson "\"LOGGED_MDT_ONLY\"", result := "logged MDT" }
  broken := { type := "JobType", value := readJson "\"LOGGED_MDT_ONLY\"", result := "trace" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceValuesAreUnderstood.watch : Watch traceValuesAreUnderstood where read := commonConclusions "trace values are understood"

/-- A value of an enumeration about the times, counts and core measurements of a trace is one of those that its table defines (`traceCountEnumerations`). -/
abbrev traceCountEnumerationsHaveOneOfTheirValues : Rule (CommonValue "trace count enumerations have one of their values") where
  sources := [⟨"29.571", "5.6.3.9"⟩, ⟨"29.571", "5.6.3.10"⟩, ⟨"29.571", "5.6.3.12"⟩, ⟨"29.571", "5.6.3.13"⟩, ⟨"29.571", "5.6.3.15"⟩, ⟨"29.571", "5.6.3.16"⟩, ⟨"29.571", "5.6.3.17"⟩, ⟨"29.571", "5.6.3.18"⟩,
    ⟨"29.571", "5.6.3.19"⟩, ⟨"29.571", "5.6.3.20"⟩, ⟨"29.571", "5.6.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := traceCountEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "LoggingIntervalMdt", value := readJson "\"128\"" }
  broken := { type := "LoggingIntervalMdt", value := readJson "\"128_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceCountEnumerationsHaveOneOfTheirValues.watch : Watch traceCountEnumerationsHaveOneOfTheirValues where read := commonValues "trace count enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about the times, counts and core measurements of a trace (`traceCountEnumerations`). `known`: the meaning. -/
abbrev traceCountValuesSayWhatIsMeant : Rule (CommonValue "trace count values say what is meant") where
  sources := [⟨"29.571", "5.6.3.9"⟩, ⟨"29.571", "5.6.3.10"⟩, ⟨"29.571", "5.6.3.12"⟩, ⟨"29.571", "5.6.3.13"⟩, ⟨"29.571", "5.6.3.15"⟩, ⟨"29.571", "5.6.3.16"⟩, ⟨"29.571", "5.6.3.17"⟩, ⟨"29.571", "5.6.3.18"⟩,
    ⟨"29.571", "5.6.3.19"⟩, ⟨"29.571", "5.6.3.20"⟩, ⟨"29.571", "5.6.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf traceCountEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf traceCountEnumerations) x
  respected := { type := "LoggingIntervalMdt", value := readJson "\"128\"", known := [("meaning", "1280 milliseconds")] }
  broken := { type := "LoggingIntervalMdt", value := readJson "\"1024\"", known := [("meaning", "1280 milliseconds")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceCountValuesSayWhatIsMeant.watch : Watch traceCountValuesSayWhatIsMeant where read := commonValues "trace count values say what is meant"

/-- The receiver takes a value about the times, counts and core measurements of a trace for what its table says that it means (`traceCountEnumerations`). -/
abbrev traceCountValuesAreUnderstood : Rule (CommonConclusion "trace count values are understood") where
  sources := [⟨"29.571", "5.6.3.9"⟩, ⟨"29.571", "5.6.3.10"⟩, ⟨"29.571", "5.6.3.12"⟩, ⟨"29.571", "5.6.3.13"⟩, ⟨"29.571", "5.6.3.15"⟩, ⟨"29.571", "5.6.3.16"⟩, ⟨"29.571", "5.6.3.17"⟩, ⟨"29.571", "5.6.3.18"⟩,
    ⟨"29.571", "5.6.3.19"⟩, ⟨"29.571", "5.6.3.20"⟩, ⟨"29.571", "5.6.3.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf traceCountEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf traceCountEnumerations) x).all fun m => m.says = x.result
  respected := { type := "LoggingIntervalMdt", value := readJson "\"128\"", result := "1280 milliseconds" }
  broken := { type := "LoggingIntervalMdt", value := readJson "\"128\"", result := "128 milliseconds" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceCountValuesAreUnderstood.watch : Watch traceCountValuesAreUnderstood where read := commonConclusions "trace count values are understood"

/-- A value of an enumeration about MBS is one of those that its table defines (`mbsEnumerations`). -/
abbrev mbsEnumerationsHaveOneOfTheirValues : Rule (CommonValue "mbs enumerations have one of their values") where
  sources := [⟨"29.571", "5.9.3.1"⟩, ⟨"29.571", "5.9.3.2"⟩, ⟨"29.571", "5.9.3.3"⟩, ⟨"29.571", "5.9.3.4"⟩, ⟨"29.571", "5.9.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := mbsEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "NrRedCapUeInfo", value := readJson "\"NON_REDCAP_UE_ONLY\"" }
  broken := { type := "NrRedCapUeInfo", value := readJson "\"NON_REDCAP_UE_ONLY_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsEnumerationsHaveOneOfTheirValues.watch : Watch mbsEnumerationsHaveOneOfTheirValues where read := commonValues "mbs enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about MBS (`mbsEnumerations`). `known`: the meaning. -/
abbrev mbsValuesSayWhatIsMeant : Rule (CommonValue "mbs values say what is meant") where
  sources := [⟨"29.571", "5.9.3.1"⟩, ⟨"29.571", "5.9.3.2"⟩, ⟨"29.571", "5.9.3.3"⟩, ⟨"29.571", "5.9.3.4"⟩, ⟨"29.571", "5.9.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf mbsEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf mbsEnumerations) x
  respected := { type := "NrRedCapUeInfo", value := readJson "\"NON_REDCAP_UE_ONLY\"", known := [("meaning", "only UEs that are neither RedCap nor eRedCap are expected")] }
  broken := { type := "NrRedCapUeInfo", value := readJson "\"BOTH_NR_REDCAP_UE_AND_NON_REDCAP_UE\"", known := [("meaning", "only UEs that are neither RedCap nor eRedCap are expected")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsValuesSayWhatIsMeant.watch : Watch mbsValuesSayWhatIsMeant where read := commonValues "mbs values say what is meant"

/-- The receiver takes a value about MBS for what its table says that it means (`mbsEnumerations`). -/
abbrev mbsValuesAreUnderstood : Rule (CommonConclusion "mbs values are understood") where
  sources := [⟨"29.571", "5.9.3.1"⟩, ⟨"29.571", "5.9.3.2"⟩, ⟨"29.571", "5.9.3.3"⟩, ⟨"29.571", "5.9.3.4"⟩, ⟨"29.571", "5.9.3.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf mbsEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf mbsEnumerations) x).all fun m => m.says = x.result
  respected := { type := "NrRedCapUeInfo", value := readJson "\"NON_REDCAP_UE_ONLY\"", result := "only UEs that are neither RedCap nor eRedCap are expected" }
  broken := { type := "NrRedCapUeInfo", value := readJson "\"NON_REDCAP_UE_ONLY\"", result := "every kind of UE is expected" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsValuesAreUnderstood.watch : Watch mbsValuesAreUnderstood where read := commonConclusions "mbs values are understood"

/-- A value of an enumeration about the IMS is one of those that its table defines (`imsEnumerations`). The events of the IMS are open: an `ImsEvent` may also be another text, for an event that is standardized later or not at all. -/
abbrev imsEnumerationsHaveOneOfTheirValues : Rule (CommonValue "ims enumerations have one of their values") where
  sources := [⟨"29.571", "5.11.3.1"⟩, ⟨"29.571", "5.11.3.2"⟩, ⟨"29.571", "5.11.3.3"⟩, ⟨"29.571", "5.11.3.4"⟩, ⟨"29.571", "5.11.3.5"⟩, ⟨"29.571", "5.11.3.6"⟩, ⟨"29.571", "5.11.3.7"⟩, ⟨"29.571", "5.11.3.8"⟩,
    ⟨"29.571", "5.11.3.9"⟩, ⟨"29.571", "5.11.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := imsEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value = true ∨ (x.type = "ImsEvent" ∧ x.text ≠ "" ∧ x.value.string?.isSome = true)
  respected := { type := "SecuritySetup", value := readJson "\"ACTIVE\"" }
  broken := { type := "SecuritySetup", value := readJson "\"ACTIVE_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsEnumerationsHaveOneOfTheirValues.watch : Watch imsEnumerationsHaveOneOfTheirValues where read := commonValues "ims enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about the IMS (`imsEnumerations`). `known`: the meaning. -/
abbrev imsValuesSayWhatIsMeant : Rule (CommonValue "ims values say what is meant") where
  sources := [⟨"29.571", "5.11.3.1"⟩, ⟨"29.571", "5.11.3.2"⟩, ⟨"29.571", "5.11.3.3"⟩, ⟨"29.571", "5.11.3.4"⟩, ⟨"29.571", "5.11.3.5"⟩, ⟨"29.571", "5.11.3.6"⟩, ⟨"29.571", "5.11.3.7"⟩, ⟨"29.571", "5.11.3.8"⟩,
    ⟨"29.571", "5.11.3.9"⟩, ⟨"29.571", "5.11.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf imsEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf imsEnumerations) x
  respected := { type := "SecuritySetup", value := readJson "\"ACTIVE\"", known := [("meaning", "the endpoint opens the connection")] }
  broken := { type := "SecuritySetup", value := readJson "\"PASSIVE\"", known := [("meaning", "the endpoint opens the connection")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsValuesSayWhatIsMeant.watch : Watch imsValuesSayWhatIsMeant where read := commonValues "ims values say what is meant"

/-- The receiver takes a value about the IMS for what its table says that it means (`imsEnumerations`). -/
abbrev imsValuesAreUnderstood : Rule (CommonConclusion "ims values are understood") where
  sources := [⟨"29.571", "5.11.3.1"⟩, ⟨"29.571", "5.11.3.2"⟩, ⟨"29.571", "5.11.3.3"⟩, ⟨"29.571", "5.11.3.4"⟩, ⟨"29.571", "5.11.3.5"⟩, ⟨"29.571", "5.11.3.6"⟩, ⟨"29.571", "5.11.3.7"⟩, ⟨"29.571", "5.11.3.8"⟩,
    ⟨"29.571", "5.11.3.9"⟩, ⟨"29.571", "5.11.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf imsEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf imsEnumerations) x).all fun m => m.says = x.result
  respected := { type := "SecuritySetup", value := readJson "\"ACTIVE\"", result := "the endpoint opens the connection" }
  broken := { type := "SecuritySetup", value := readJson "\"ACTIVE\"", result := "the endpoint takes the connection that the other opens" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsValuesAreUnderstood.watch : Watch imsValuesAreUnderstood where read := commonConclusions "ims values are understood"

def serviceMeasures : List CommonMeasure := qosMeasures ++ clockMeasures

/-- A number is written in the unit of its type: a prefix of a rate or of a volume is worth a thousand times the one before it, K like k; an error rate is its first digit divided by the power of ten of the second; delays count milliseconds or hundredths of one, losses tenths of a percent, the accuracy of a clock 25 nanoseconds (`serviceMeasures`). `known`: the quantity, in the unit that the table gives to it. -/
abbrev numbersAreWrittenInTheirUnit : Rule (CommonValue "numbers are written in their unit") where
  sources := [⟨"29.571", "5.5.2"⟩, ⟨"29.571", "5.10.4.2"⟩, ⟨"29.571", "5.10.4.2A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceMeasures.any fun m => m.type == x.type && !(x.knows m.quantity).isEmpty && (m.reads (x.text m.field)).isSome
  demands x := serviceMeasures.all fun m => m.type != x.type || (x.knows m.quantity).all fun k => sameAmount (m.reads (x.text m.field)) (decimalParts k)
  respected := { type := "BitRate", value := readJson "\"0.125 Gbps\"", known := [("bits per second", "125000000")] }
  broken := { type := "BitRate", value := readJson "\"128 Mbps\"", known := [("bits per second", "134217728")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersAreWrittenInTheirUnit.watch : Watch numbersAreWrittenInTheirUnit where read := commonValues "numbers are written in their unit"

/-- The receiver reads a number in the unit of its type, and a prefix as a power of a thousand (`serviceMeasures`). `field`: the quantity; `result`: how much it is. -/
abbrev numbersAreReadInTheirUnit : Rule (CommonConclusion "numbers are read in their unit") where
  sources := [⟨"29.571", "5.5.2"⟩, ⟨"29.571", "5.10.4.2"⟩, ⟨"29.571", "5.10.4.2A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceMeasures.any fun m => m.type == x.type && m.quantity == x.field && (m.reads (textIn x.value m.field)).isSome
  demands x := serviceMeasures.all fun m => m.type != x.type || m.quantity != x.field || sameAmount (m.reads (textIn x.value m.field)) (decimalParts x.result)
  respected := { type := "ExtPacketDelBudget", value := readJson "250", field := "delay budget in microseconds", result := "2500" }
  broken := { type := "ExtPacketDelBudget", value := readJson "250", field := "delay budget in microseconds", result := "250000" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersAreReadInTheirUnit.watch : Watch numbersAreReadInTheirUnit where read := commonConclusions "numbers are read in their unit"

/-- Strings of hexadecimal digits that write a number: the type, and the attribute if it is one. -/
def serviceHexadecimals : List (String × String) := [("MbsFsaId", ""), ("Tmgi", "mbsServiceId"), ("AiotAreaCode", ""), ("TraceData", "neTypeList"), ("TraceData", "eventList"), ("TraceData", "interfaceList")]

/-- A code or a list of bits written with hexadecimal digits has its highest four bits in the first digit and its lowest four in the last (`serviceHexadecimals`). `known`: the number that the octets make, the first octet being the highest. -/
abbrev serviceHexadecimalsWriteTheirNumber : Rule (CommonValue "service hexadecimals write their number") where
  sources := [⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.9.2"⟩, ⟨"29.571", "5.9.4.2"⟩, ⟨"29.571", "5.12.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceHexadecimals.any fun (t, n) => t == x.type && !(x.knows (numberIn n)).isEmpty && (n == "" || x.value.has n)
  demands x := serviceHexadecimals.all fun (t, n) => t != x.type || (x.knows (numberIn n)).all fun k => (n != "" && !x.value.has n) || hexValue (x.text n) == k
  respected := { type := "AiotAreaCode", value := readJson "\"0000a1\"", known := [("number", "161")] }
  broken := { type := "AiotAreaCode", value := readJson "\"1a0000\"", known := [("number", "161")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceHexadecimalsWriteTheirNumber.watch : Watch serviceHexadecimalsWriteTheirNumber where read := commonValues "service hexadecimals write their number"

/-- What a value of a simple type is, beside its form and its unit. -/
def serviceContents : List (String × String) := [
  ("Qfi", "the QoS flow"), ("5Qi", "the 5QI"), ("RgWirelineCharacteristics", "RG-level wireline access characteristics, in base64"), ("Metadata", "metadata for the service functions, in base64"), ("PhysCellId", "physical cell identity"),
  ("ArfcnValueNR", "frequency of NR, as an ARFCN"), ("ChargingId", "charging identifier"), ("ApplicationChargingId", "charging identifier given by the application"), ("RatingGroup", "rating group"), ("ServiceId", "service to charge"),
  ("AreaSessionId", "area session identifier"), ("AreaSessionPolicyId", "area session policy identifier"), ("IntendedServiceArea", "coordinates of the intended service area as NGAP writes them, in base64"),
  ("Fingerprint", "fingerprint of the certificate"), ("MediaId", "media flow of the IMS session"), ("MaxMessageSize", "bytes of the longest SCTP message that the endpoint takes"), ("SessionId", "Call-ID of the session"),
  ("TlsId", "TLS identity of the media stream"), ("AiotFilteringInformation", "filtering information for ambient IoT devices, in base64"), ("AiotDevPermId", "permanent identity of the ambient IoT device, in base64")]

/-- A value of a simple type gives the thing for which its type is made, as the sender knows it: an identity, a code, a size (`serviceContents`). -/
abbrev serviceValuesSayWhatIsKnown : Rule (CommonValue "service values say what is known") where
  sources := [⟨"29.571", "5.5.2"⟩, ⟨"29.571", "5.6.2"⟩, ⟨"29.571", "5.8.2"⟩, ⟨"29.571", "5.9.2"⟩, ⟨"29.571", "5.11.2"⟩, ⟨"29.571", "5.12.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceContents.any fun (t, n) => t == x.type && !(x.knows n).isEmpty
  demands x := serviceContents.all fun (t, n) => t != x.type || (x.knows n).all fun k => sameContent 2 x.value (readJson k)
  respected := { type := "SessionId", value := readJson "\"a84b4c76e66710@a.org\"", known := [("Call-ID of the session", "\"a84b4c76e66710@a.org\"")] }
  broken := { type := "SessionId", value := readJson "\"1\"", known := [("Call-ID of the session", "\"a84b4c76e66710@a.org\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceValuesSayWhatIsKnown.watch : Watch serviceValuesSayWhatIsKnown where read := commonValues "service values say what is known"

/-- The parts that are written in a reference, in their order, for a text cut at these characters. A trace reference has the MCC and the MNC in its first part.
`Trace ID`, `QMC ID` and `Trace Recording Session Reference` are numbers. -/
def referenceParts (type : String) (s : String) : List (String × String) := match type, cut '-' s with
  | "TraceData", [network, id] => [("MCC", String.ofList (network.toList.take 3)), ("MNC", String.ofList (network.toList.drop 3)), ("Trace ID", hexValue id)]
  | "QoeReference", [mcc, mnc, id] => [("MCC", mcc), ("MNC", mnc), ("QMC ID", hexValue id)]
  | "MdtAlignmentInfo", [mcc, mnc, id, session] => [("MCC", mcc), ("MNC", mnc), ("Trace ID", hexValue id), ("Trace Recording Session Reference", hexValue session)]
  | "SmfChargingId", _ => match cut '.' s with
    | [base, smf] => [("base charging identifier", base), ("NF instance of the SMF", String.ofList (smf.toList.drop 4))]
    | _ => []
  | _, _ => []

/-- A trace reference has the MCC and the MNC together, then the Trace ID; a QoE reference has MCC, MNC and QMC ID; the information to align with MDT has MCC, MNC, Trace ID and the reference of the recording session; the charging identifier of an SMF has the number that the SMF chose, then the NF instance of this SMF (`referenceParts`). `known`: these parts, those with hexadecimal digits as numbers. -/
abbrev referencesAreMadeOfTheirParts : Rule (CommonValue "references are made of their parts") where
  sources := [⟨"29.571", "5.6.2"⟩, ⟨"29.571", "5.6.4.1"⟩, ⟨"29.571", "5.8.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := (referenceParts x.type (x.text (if x.type == "TraceData" then "traceRef" else ""))).any fun p => !(x.knows p.1).isEmpty
  demands x := (referenceParts x.type (x.text (if x.type == "TraceData" then "traceRef" else ""))).all fun p => (x.knows p.1).all fun k => sameText k p.2
  respected := { type := "QoeReference", value := readJson "\"262-01-0000a1\"", known := [("MCC", "262"), ("MNC", "01"), ("QMC ID", "161")] }
  broken := { type := "QoeReference", value := readJson "\"262-02-0000a1\"", known := [("MCC", "262"), ("MNC", "01"), ("QMC ID", "161")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referencesAreMadeOfTheirParts.watch : Watch referencesAreMadeOfTheirParts where read := commonValues "references are made of their parts"

/-- The part of an identity that has to be new, and where. -/
def newPart (type s : String) : Option String := match type with
  | "SmfChargingId" => (cut '.' s).head?
  | "MediaId" => some s
  | _ => none

/-- The number at the head of a charging identifier is given by an SMF to one thing alone, and the identity of a media flow to one flow of the IMS session. `told`: the value is new; `known`: the numbers that this SMF already gave, or the identities of the other flows of the session, each one apart. -/
abbrev identitiesAreNotGivenTwice : Rule (CommonValue "identities are not given twice") where
  sources := [⟨"29.571", "5.8.2"⟩, ⟨"29.571", "5.11.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := (newPart x.type x.text).isSome && x.holds ["the identity is a new one"] && !(x.knows "given before").isEmpty
  demands x := (newPart x.type x.text).any fun p => !(x.knows "given before").contains p
  respected := { type := "SmfChargingId", value := readJson "\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"", told := [("the identity is a new one", true)], known := [("given before", "9386")] }
  broken := { type := "SmfChargingId", value := readJson "\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"", told := [("the identity is a new one", true)], known := [("given before", "9386"), ("given before", "9387")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesAreNotGivenTwice.watch : Watch identitiesAreNotGivenTwice where read := commonValues "identities are not given twice"

/-- An attribute for a charging identifier that an API defines anew has the type with the number and the SMF, and not the deprecated number of 32 bits. An attribute that existed before keeps its type. -/
abbrev newAttributesCarryTheChargingIdentifierOfTheSmf : Rule (CommonValue "new attributes carry the charging identifier of the smf") where
  sources := [⟨"29.571", "5.8.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["ChargingId", "SmfChargingId"].contains x.type && x.holds ["an API defines the attribute anew"]
  demands x := x.type = "SmfChargingId"
  respected := { type := "SmfChargingId", value := readJson "\"9387.smf-4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"", told := [("an API defines the attribute anew", true)] }
  broken := { type := "ChargingId", value := readJson "9387", told := [("an API defines the attribute anew", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAttributesCarryTheChargingIdentifierOfTheSmf.watch : Watch newAttributesCarryTheChargingIdentifierOfTheSmf where read := commonValues "new attributes carry the charging identifier of the smf"

end FiveG.CommonData
