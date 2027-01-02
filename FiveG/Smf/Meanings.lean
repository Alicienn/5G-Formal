import FiveG.Smf.Service
import FiveG.CommonData.Readings

/-! What the values of the PDU session service of the SMF mean: the flags, the enumerations, the simple types, and attributes that are empty or not there (29.502 6.1.6.2, 6.1.6.3). Each table gives two rules: the sender writes the value that has the meaning, and the receiver takes this meaning from the value. -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (meantIn saysWhatIsWanted meaningsRead meaningsIn)

/-! ## Flags -/

/-- The sender who wants to say something with a flag on the UE, on its access or on the kind of its PDU session writes the value that means it (`sharedFlagMeanings requestFlags`). -/
abbrev flagsOfSmRequestsAreWrittenWithTheirMeaning : Rule (CommonValue "flags of sm requests are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.27"⟩,
    ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (sharedFlagMeanings requestFlags) x).isEmpty
  demands x := saysWhatIsWanted (sharedFlagMeanings requestFlags) x
  respected := { type := "SmContextCreateData", value := readJson "{\"cpOnlyInd\":true}", known := [("meaning of cpOnlyInd", "the PDU session uses nothing but the Control Plane CIoT 5GS Optimisation")] }
  broken := { type := "SmContextCreateData", value := readJson "{}", known := [("meaning of cpOnlyInd", "the PDU session uses nothing but the Control Plane CIoT 5GS Optimisation")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSmRequestsAreWrittenWithTheirMeaning.watch : Watch flagsOfSmRequestsAreWrittenWithTheirMeaning where read := sessionValues "flags of sm requests are written with their meaning"

/-- The receiver takes from a flag on the UE, on its access or on the kind of its PDU session what the table says (`sharedFlagMeanings requestFlags`). -/
abbrev flagsOfSmRequestsAreReadWithTheirMeaning : Rule (CommonConclusion "flags of sm requests are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.27"⟩,
    ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (sharedFlagMeanings requestFlags) x).isEmpty
  demands x := (meaningsRead (sharedFlagMeanings requestFlags) x).any fun m => x.result == m.says
  respected := { type := "SmContextCreateData", value := readJson "{\"cpOnlyInd\":true}", field := "cpOnlyInd", result := "the PDU session uses nothing but the Control Plane CIoT 5GS Optimisation" }
  broken := { type := "SmContextCreateData", value := readJson "{\"cpOnlyInd\":true}", field := "cpOnlyInd", result := "the PDU session is not limited to the Control Plane CIoT 5GS Optimisation" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSmRequestsAreReadWithTheirMeaning.watch : Watch flagsOfSmRequestsAreReadWithTheirMeaning where read := commonConclusions "flags of sm requests are read with their meaning"

/-- The sender who wants to say something with a flag on what is to be done with the PDU session, or on what was done writes the value that means it (`sharedFlagMeanings actionFlags`). -/
abbrev flagsOnSessionActionsAreWrittenWithTheirMeaning : Rule (CommonValue "flags on session actions are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩,
    ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.56"⟩,
    ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (sharedFlagMeanings actionFlags) x).isEmpty
  demands x := saysWhatIsWanted (sharedFlagMeanings actionFlags) x
  respected := { type := "SmContextReleaseData", value := readJson "{\"vsmfReleaseOnly\":true}", known := [("meaning of vsmfReleaseOnly", "the SM context and the PDU session are released in the V-SMF only")] }
  broken := { type := "SmContextReleaseData", value := readJson "{}", known := [("meaning of vsmfReleaseOnly", "the SM context and the PDU session are released in the V-SMF only")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOnSessionActionsAreWrittenWithTheirMeaning.watch : Watch flagsOnSessionActionsAreWrittenWithTheirMeaning where read := sessionValues "flags on session actions are written with their meaning"

/-- The receiver takes from a flag on what is to be done with the PDU session, or on what was done what the table says (`sharedFlagMeanings actionFlags`). -/
abbrev flagsOnSessionActionsAreReadWithTheirMeaning : Rule (CommonConclusion "flags on session actions are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩,
    ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.40"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.55"⟩, ⟨"29.502", "6.1.6.2.56"⟩,
    ⟨"29.502", "6.1.6.2.62"⟩, ⟨"29.502", "6.1.6.2.63"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (sharedFlagMeanings actionFlags) x).isEmpty
  demands x := (meaningsRead (sharedFlagMeanings actionFlags) x).any fun m => x.result == m.says
  respected := { type := "SmContextReleaseData", value := readJson "{\"vsmfReleaseOnly\":true}", field := "vsmfReleaseOnly", result := "the SM context and the PDU session are released in the V-SMF only" }
  broken := { type := "SmContextReleaseData", value := readJson "{\"vsmfReleaseOnly\":true}", field := "vsmfReleaseOnly", result := "the SM context and the PDU session are released in the V-SMF and in the H-SMF" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOnSessionActionsAreReadWithTheirMeaning.watch : Watch flagsOnSessionActionsAreReadWithTheirMeaning where read := commonConclusions "flags on session actions are read with their meaning"

/-- The sender who wants to say something with a flag on what the network supports, grants or keeps for the PDU session writes the value that means it (`sharedFlagMeanings grantFlags`). -/
abbrev flagsOfSessionGrantsAreWrittenWithTheirMeaning : Rule (CommonValue "flags of session grants are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.42"⟩,
    ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.70"⟩, ⟨"29.502", "6.1.6.2.71"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (sharedFlagMeanings grantFlags) x).isEmpty
  demands x := saysWhatIsWanted (sharedFlagMeanings grantFlags) x
  respected := { type := "QosMonitoringInfo", value := readJson "{\"qosMonitoringInd\":true}", known := [("meaning of qosMonitoringInd", "the delay is accumulated end to end in the uplink packets")] }
  broken := { type := "QosMonitoringInfo", value := readJson "{}", known := [("meaning of qosMonitoringInd", "the delay is accumulated end to end in the uplink packets")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSessionGrantsAreWrittenWithTheirMeaning.watch : Watch flagsOfSessionGrantsAreWrittenWithTheirMeaning where read := sessionValues "flags of session grants are written with their meaning"

/-- The receiver takes from a flag on what the network supports, grants or keeps for the PDU session what the table says (`sharedFlagMeanings grantFlags`). -/
abbrev flagsOfSessionGrantsAreReadWithTheirMeaning : Rule (CommonConclusion "flags of session grants are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.42"⟩,
    ⟨"29.502", "6.1.6.2.64"⟩, ⟨"29.502", "6.1.6.2.70"⟩, ⟨"29.502", "6.1.6.2.71"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (sharedFlagMeanings grantFlags) x).isEmpty
  demands x := (meaningsRead (sharedFlagMeanings grantFlags) x).any fun m => x.result == m.says
  respected := { type := "QosMonitoringInfo", value := readJson "{\"qosMonitoringInd\":true}", field := "qosMonitoringInd", result := "the delay is accumulated end to end in the uplink packets" }
  broken := { type := "QosMonitoringInfo", value := readJson "{\"qosMonitoringInd\":true}", field := "qosMonitoringInd", result := "the delay is monitored in another way than end to end in the uplink packets" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSessionGrantsAreReadWithTheirMeaning.watch : Watch flagsOfSessionGrantsAreReadWithTheirMeaning where read := commonConclusions "flags of session grants are read with their meaning"

/-- The sender who wants to say something with a flag that can only be true writes the value that means it (`trueFlagMeanings`). -/
abbrev flagsThatAreOnlyTrueAreWrittenWithTheirMeaning : Rule (CommonValue "flags that are only true are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.18"⟩,
    ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.24"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.81"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (trueFlagMeanings) x).isEmpty
  demands x := saysWhatIsWanted (trueFlagMeanings) x
  respected := { type := "HrsboInfoFromVplmn", value := readJson "{\"hrsboAuthReqInd\":true}", known := [("meaning of hrsboAuthReqInd", "the permission of session breakout is asked for")] }
  broken := { type := "HrsboInfoFromVplmn", value := readJson "{}", known := [("meaning of hrsboAuthReqInd", "the permission of session breakout is asked for")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsThatAreOnlyTrueAreWrittenWithTheirMeaning.watch : Watch flagsThatAreOnlyTrueAreWrittenWithTheirMeaning where read := sessionValues "flags that are only true are written with their meaning"

/-- The receiver takes from a flag that can only be true what the table says (`trueFlagMeanings`). -/
abbrev flagsThatAreOnlyTrueAreReadWithTheirMeaning : Rule (CommonConclusion "flags that are only true are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.18"⟩,
    ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.24"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.81"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (trueFlagMeanings) x).isEmpty
  demands x := (meaningsRead (trueFlagMeanings) x).any fun m => x.result == m.says
  respected := { type := "HrsboInfoFromVplmn", value := readJson "{\"hrsboAuthReqInd\":true}", field := "hrsboAuthReqInd", result := "the permission of session breakout is asked for" }
  broken := { type := "HrsboInfoFromVplmn", value := readJson "{\"hrsboAuthReqInd\":true}", field := "hrsboAuthReqInd", result := "the permission of session breakout is not asked for" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsThatAreOnlyTrueAreReadWithTheirMeaning.watch : Watch flagsThatAreOnlyTrueAreReadWithTheirMeaning where read := commonConclusions "flags that are only true are read with their meaning"

/-! ## Enumerations -/

/-- The sender who wants to say something with a value of an enumeration on the state of a PDU session, on requests and on notifications writes the value that means it (`meaningsIn stateEnumerations`). -/
abbrev valuesOfSessionStatesAreWrittenWithTheirMeaning : Rule (CommonValue "values of session states are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.3"⟩, ⟨"29.502", "6.1.6.3.4"⟩, ⟨"29.502", "6.1.6.3.5"⟩, ⟨"29.502", "6.1.6.3.6"⟩, ⟨"29.502", "6.1.6.3.7"⟩, ⟨"29.502", "6.1.6.3.9"⟩, ⟨"29.502", "6.1.6.3.10"⟩,
    ⟨"29.502", "6.1.6.3.11"⟩, ⟨"29.502", "6.1.6.3.13"⟩, ⟨"29.502", "6.1.6.3.14"⟩, ⟨"29.502", "6.1.6.3.15"⟩, ⟨"29.502", "6.1.6.3.18"⟩, ⟨"29.502", "6.1.6.3.19"⟩, ⟨"29.502", "6.1.6.3.24"⟩,
    ⟨"29.502", "6.1.6.3.25"⟩, ⟨"29.502", "6.1.6.3.26"⟩, ⟨"29.502", "6.1.6.3.34"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (meaningsIn stateEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn stateEnumerations) x
  respected := { type := "UpCnxState", value := readJson "\"DEACTIVATED\"", known := [("meaning", "there is no N3 tunnel between the access network and the UPF")] }
  broken := { type := "UpCnxState", value := readJson "\"ACTIVATED\"", known := [("meaning", "there is no N3 tunnel between the access network and the UPF")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSessionStatesAreWrittenWithTheirMeaning.watch : Watch valuesOfSessionStatesAreWrittenWithTheirMeaning where read := sessionValues "values of session states are written with their meaning"

/-- The receiver takes from a value of an enumeration on the state of a PDU session, on requests and on notifications what the table says (`meaningsIn stateEnumerations`). -/
abbrev valuesOfSessionStatesAreReadWithTheirMeaning : Rule (CommonConclusion "values of session states are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.3"⟩, ⟨"29.502", "6.1.6.3.4"⟩, ⟨"29.502", "6.1.6.3.5"⟩, ⟨"29.502", "6.1.6.3.6"⟩, ⟨"29.502", "6.1.6.3.7"⟩, ⟨"29.502", "6.1.6.3.9"⟩, ⟨"29.502", "6.1.6.3.10"⟩,
    ⟨"29.502", "6.1.6.3.11"⟩, ⟨"29.502", "6.1.6.3.13"⟩, ⟨"29.502", "6.1.6.3.14"⟩, ⟨"29.502", "6.1.6.3.15"⟩, ⟨"29.502", "6.1.6.3.18"⟩, ⟨"29.502", "6.1.6.3.19"⟩, ⟨"29.502", "6.1.6.3.24"⟩,
    ⟨"29.502", "6.1.6.3.25"⟩, ⟨"29.502", "6.1.6.3.26"⟩, ⟨"29.502", "6.1.6.3.34"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (meaningsIn stateEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn stateEnumerations) x).any fun m => x.result == m.says
  respected := { type := "UpCnxState", value := readJson "\"DEACTIVATED\"", result := "there is no N3 tunnel between the access network and the UPF" }
  broken := { type := "UpCnxState", value := readJson "\"DEACTIVATED\"", result := "there is an N3 tunnel between the access network and the UPF" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSessionStatesAreReadWithTheirMeaning.watch : Watch valuesOfSessionStatesAreReadWithTheirMeaning where read := commonConclusions "values of session states are read with their meaning"

/-- A value of an enumeration on the state of a PDU session, on requests and on notifications is one of those in its table (`stateEnumerations`). -/
abbrev valuesOfSessionStatesAreInTheirTable : Rule (CommonValue "values of session states are in their table") where
  sources := [⟨"29.502", "6.1.6.3.3"⟩, ⟨"29.502", "6.1.6.3.4"⟩, ⟨"29.502", "6.1.6.3.5"⟩, ⟨"29.502", "6.1.6.3.6"⟩, ⟨"29.502", "6.1.6.3.7"⟩, ⟨"29.502", "6.1.6.3.9"⟩, ⟨"29.502", "6.1.6.3.10"⟩,
    ⟨"29.502", "6.1.6.3.11"⟩, ⟨"29.502", "6.1.6.3.13"⟩, ⟨"29.502", "6.1.6.3.14"⟩, ⟨"29.502", "6.1.6.3.15"⟩, ⟨"29.502", "6.1.6.3.18"⟩, ⟨"29.502", "6.1.6.3.19"⟩, ⟨"29.502", "6.1.6.3.24"⟩,
    ⟨"29.502", "6.1.6.3.25"⟩, ⟨"29.502", "6.1.6.3.26"⟩, ⟨"29.502", "6.1.6.3.34"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (stateEnumerations).any fun e => e.name == x.type
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "UpCnxState", value := readJson "\"DEACTIVATED\"" }
  broken := { type := "UpCnxState", value := readJson "\"OFF\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSessionStatesAreInTheirTable.watch : Watch valuesOfSessionStatesAreInTheirTable where read := sessionValues "values of session states are in their table"

/-- The sender who wants to say something with a value of an enumeration on the cause of a change or a release writes the value that means it (`meaningsIn [sessionCauses]`). -/
abbrev causesOfSessionEventsAreWrittenWithTheirMeaning : Rule (CommonValue "causes of session events are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (meaningsIn [sessionCauses]) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn [sessionCauses]) x
  respected := { type := "Cause", value := readJson "\"REL_DUE_TO_HO\"", known := [("meaning", "released because of a handover")] }
  broken := { type := "Cause", value := readJson "\"HO_FAILURE\"", known := [("meaning", "released because of a handover")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causesOfSessionEventsAreWrittenWithTheirMeaning.watch : Watch causesOfSessionEventsAreWrittenWithTheirMeaning where read := sessionValues "causes of session events are written with their meaning"

/-- The receiver takes from a value of an enumeration on the cause of a change or a release what the table says (`meaningsIn [sessionCauses]`). -/
abbrev causesOfSessionEventsAreReadWithTheirMeaning : Rule (CommonConclusion "causes of session events are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (meaningsIn [sessionCauses]) x).isEmpty
  demands x := (meaningsRead (meaningsIn [sessionCauses]) x).any fun m => x.result == m.says
  respected := { type := "Cause", value := readJson "\"REL_DUE_TO_HO\"", result := "released because of a handover" }
  broken := { type := "Cause", value := readJson "\"REL_DUE_TO_HO\"", result := "the preparation of the handover failed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causesOfSessionEventsAreReadWithTheirMeaning.watch : Watch causesOfSessionEventsAreReadWithTheirMeaning where read := commonConclusions "causes of session events are read with their meaning"

/-- A value of an enumeration on the cause of a change or a release is one of those in its table (`sessionCauses`). -/
abbrev causesOfSessionEventsAreInTheirTable : Rule (CommonValue "causes of session events are in their table") where
  sources := [⟨"29.502", "6.1.6.3.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ([sessionCauses]).any fun e => e.name == x.type
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "Cause", value := readJson "\"REL_DUE_TO_HO\"" }
  broken := { type := "Cause", value := readJson "\"LOST\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causesOfSessionEventsAreInTheirTable.watch : Watch causesOfSessionEventsAreInTheirTable where read := sessionValues "causes of session events are in their table"

/-- The sender who wants to say something with a value of an enumeration on N2 and N4 information writes the value that means it (`meaningsIn informationEnumerations`). -/
abbrev valuesOnSmInformationAreWrittenWithTheirMeaning : Rule (CommonValue "values on sm information are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.12"⟩, ⟨"29.502", "6.1.6.3.16"⟩, ⟨"29.502", "6.1.6.3.17"⟩, ⟨"29.502", "6.1.6.3.22"⟩, ⟨"29.502", "6.1.6.3.23"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (meaningsIn informationEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn informationEnumerations) x
  respected := { type := "N2SmInfoType", value := readJson "\"HANDOVER_CMD\"", known := [("meaning", "Handover Command Transfer")] }
  broken := { type := "N2SmInfoType", value := readJson "\"HANDOVER_REQUIRED\"", known := [("meaning", "Handover Command Transfer")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOnSmInformationAreWrittenWithTheirMeaning.watch : Watch valuesOnSmInformationAreWrittenWithTheirMeaning where read := sessionValues "values on sm information are written with their meaning"

/-- The receiver takes from a value of an enumeration on N2 and N4 information what the table says (`meaningsIn informationEnumerations`). -/
abbrev valuesOnSmInformationAreReadWithTheirMeaning : Rule (CommonConclusion "values on sm information are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.12"⟩, ⟨"29.502", "6.1.6.3.16"⟩, ⟨"29.502", "6.1.6.3.17"⟩, ⟨"29.502", "6.1.6.3.22"⟩, ⟨"29.502", "6.1.6.3.23"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (meaningsIn informationEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn informationEnumerations) x).any fun m => x.result == m.says
  respected := { type := "N2SmInfoType", value := readJson "\"HANDOVER_CMD\"", result := "Handover Command Transfer" }
  broken := { type := "N2SmInfoType", value := readJson "\"HANDOVER_CMD\"", result := "Handover Required Transfer" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOnSmInformationAreReadWithTheirMeaning.watch : Watch valuesOnSmInformationAreReadWithTheirMeaning where read := commonConclusions "values on sm information are read with their meaning"

/-- A value of an enumeration on N2 and N4 information is one of those in its table (`informationEnumerations`). -/
abbrev valuesOnSmInformationAreInTheirTable : Rule (CommonValue "values on sm information are in their table") where
  sources := [⟨"29.502", "6.1.6.3.12"⟩, ⟨"29.502", "6.1.6.3.16"⟩, ⟨"29.502", "6.1.6.3.17"⟩, ⟨"29.502", "6.1.6.3.22"⟩, ⟨"29.502", "6.1.6.3.23"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (informationEnumerations).any fun e => e.name == x.type
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "N2SmInfoType", value := readJson "\"HANDOVER_CMD\"" }
  broken := { type := "N2SmInfoType", value := readJson "\"HANDOVER\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOnSmInformationAreInTheirTable.watch : Watch valuesOnSmInformationAreInTheirTable where read := sessionValues "values on sm information are in their table"

/-- The sender who wants to say something with a value of an enumeration on the protection and the monitoring of the user plane writes the value that means it (`meaningsIn monitoringEnumerations`). -/
abbrev valuesOfUserPlaneMonitoringAreWrittenWithTheirMeaning : Rule (CommonValue "values of user plane monitoring are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.20"⟩, ⟨"29.502", "6.1.6.3.21"⟩, ⟨"29.502", "6.1.6.3.27"⟩, ⟨"29.502", "6.1.6.3.28"⟩, ⟨"29.502", "6.1.6.3.29"⟩, ⟨"29.502", "6.1.6.3.30"⟩, ⟨"29.502", "6.1.6.3.31"⟩,
    ⟨"29.502", "6.1.6.3.32"⟩, ⟨"29.502", "6.1.6.3.33"⟩, ⟨"29.502", "6.1.6.3.35"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (meaningsIn monitoringEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn monitoringEnumerations) x
  respected := { type := "ActivationStatus", value := readJson "\"ACTIVE\"", known := [("meaning", "the marking or the monitoring is active for the QoS flow")] }
  broken := { type := "ActivationStatus", value := readJson "\"NOT_ACTIVE\"", known := [("meaning", "the marking or the monitoring is active for the QoS flow")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfUserPlaneMonitoringAreWrittenWithTheirMeaning.watch : Watch valuesOfUserPlaneMonitoringAreWrittenWithTheirMeaning where read := sessionValues "values of user plane monitoring are written with their meaning"

/-- The receiver takes from a value of an enumeration on the protection and the monitoring of the user plane what the table says (`meaningsIn monitoringEnumerations`). -/
abbrev valuesOfUserPlaneMonitoringAreReadWithTheirMeaning : Rule (CommonConclusion "values of user plane monitoring are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.3.20"⟩, ⟨"29.502", "6.1.6.3.21"⟩, ⟨"29.502", "6.1.6.3.27"⟩, ⟨"29.502", "6.1.6.3.28"⟩, ⟨"29.502", "6.1.6.3.29"⟩, ⟨"29.502", "6.1.6.3.30"⟩, ⟨"29.502", "6.1.6.3.31"⟩,
    ⟨"29.502", "6.1.6.3.32"⟩, ⟨"29.502", "6.1.6.3.33"⟩, ⟨"29.502", "6.1.6.3.35"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (meaningsIn monitoringEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn monitoringEnumerations) x).any fun m => x.result == m.says
  respected := { type := "ActivationStatus", value := readJson "\"ACTIVE\"", result := "the marking or the monitoring is active for the QoS flow" }
  broken := { type := "ActivationStatus", value := readJson "\"ACTIVE\"", result := "the marking or the monitoring is not active for the QoS flow" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfUserPlaneMonitoringAreReadWithTheirMeaning.watch : Watch valuesOfUserPlaneMonitoringAreReadWithTheirMeaning where read := commonConclusions "values of user plane monitoring are read with their meaning"

/-- A value of an enumeration on the protection and the monitoring of the user plane is one of those in its table (`monitoringEnumerations`). -/
abbrev valuesOfUserPlaneMonitoringAreInTheirTable : Rule (CommonValue "values of user plane monitoring are in their table") where
  sources := [⟨"29.502", "6.1.6.3.20"⟩, ⟨"29.502", "6.1.6.3.21"⟩, ⟨"29.502", "6.1.6.3.27"⟩, ⟨"29.502", "6.1.6.3.28"⟩, ⟨"29.502", "6.1.6.3.29"⟩, ⟨"29.502", "6.1.6.3.30"⟩, ⟨"29.502", "6.1.6.3.31"⟩,
    ⟨"29.502", "6.1.6.3.32"⟩, ⟨"29.502", "6.1.6.3.33"⟩, ⟨"29.502", "6.1.6.3.35"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := (monitoringEnumerations).any fun e => e.name == x.type
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "ActivationStatus", value := readJson "\"ACTIVE\"" }
  broken := { type := "ActivationStatus", value := readJson "\"ON\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfUserPlaneMonitoringAreInTheirTable.watch : Watch valuesOfUserPlaneMonitoringAreInTheirTable where read := sessionValues "values of user plane monitoring are in their table"

/-! ## Other values, and simple types -/

/-- The sender who wants to say something with an attribute that it leaves out, or with an empty one writes the value that means it (`otherMeanings`). -/
abbrev absencesInSmMessagesAreWrittenWithTheirMeaning : Rule (CommonValue "absences in sm messages are written with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.39"⟩,
    ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantIn (otherMeanings) x).isEmpty
  demands x := saysWhatIsWanted (otherMeanings) x
  respected := { type := "VsmfUpdateData", value := readJson "{\"dnaiList\":[]}", known := [("meaning of dnaiList", "no DNAI is of interest for the PDU session any more")] }
  broken := { type := "VsmfUpdateData", value := readJson "{}", known := [("meaning of dnaiList", "no DNAI is of interest for the PDU session any more")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absencesInSmMessagesAreWrittenWithTheirMeaning.watch : Watch absencesInSmMessagesAreWrittenWithTheirMeaning where read := sessionValues "absences in sm messages are written with their meaning"

/-- The receiver takes from an attribute that it leaves out, or with an empty one what the table says (`otherMeanings`). -/
abbrev absencesInSmMessagesAreReadWithTheirMeaning : Rule (CommonConclusion "absences in sm messages are read with their meaning") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.39"⟩,
    ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.72"⟩, ⟨"29.502", "6.1.6.2.73"⟩, ⟨"29.502", "6.1.6.2.81"⟩, ⟨"29.502", "6.1.6.2.82"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meaningsRead (otherMeanings) x).isEmpty
  demands x := (meaningsRead (otherMeanings) x).any fun m => x.result == m.says
  respected := { type := "VsmfUpdateData", value := readJson "{\"dnaiList\":[]}", field := "dnaiList", result := "no DNAI is of interest for the PDU session any more" }
  broken := { type := "VsmfUpdateData", value := readJson "{\"dnaiList\":[]}", field := "dnaiList", result := "the DNAIs of interest are the ones told before" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absencesInSmMessagesAreReadWithTheirMeaning.watch : Watch absencesInSmMessagesAreReadWithTheirMeaning where read := commonConclusions "absences in sm messages are read with their meaning"

/-- The receiver does not conclude from an absent attribute what the table of wrong conclusions has (`notConcluded`): without the features of the anchor SMF, its features are not known; without the indication of the default QoS rule, the QoS flow may still have this rule. -/
abbrev silenceSaysNothingOnSupport : Rule (CommonConclusion "silence says nothing on support") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.19"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !x.value.has x.field && notConcluded.any fun (t, f, _) => t == x.type && f == x.field
  demands x := (notConcluded.any fun (t, f, w) => t == x.type && f == x.field && x.result == w) == false
  respected := { type := "SmContextCreateData", value := readJson "{}", field := "anchorSmfFeatures", result := "the features of the anchor SMF are not known" }
  broken := { type := "SmContextCreateData", value := readJson "{}", field := "anchorSmfFeatures", result := "the anchor SMF supports no feature" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceSaysNothingOnSupport.watch : Watch silenceSaysNothingOnSupport where read := commonConclusions "silence says nothing on support"

/-- A value of a simple type of the service has the form of its table (`sessionSimpleTypes`): numbers within their bounds, eight hexadecimal digits for a TEID and four for the status of the EPS bearers, and base64 for the types that carry information elements of other specifications. -/
abbrev sessionSimpleTypesHaveTheirForm : Rule (CommonValue "session simple types have their form") where
  sources := [⟨"29.502", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := sessionSimpleTypes.any fun (t, _) => t == x.type
  demands x := sessionBook.fitsType x.type x.value
  respected := { type := "Teid", value := readJson "\"5BD60076\"" }
  broken := { type := "Teid", value := readJson "\"5BD6007\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionSimpleTypesHaveTheirForm.watch : Watch sessionSimpleTypesHaveTheirForm where read := sessionValues "session simple types have their form"

/-- What a value of a simple type has to be: the octets of an element, or the number that a name gives. -/
def elementsOfSimpleTypes : List (String × String × String) := encodedSessionElements ++ numberedSessionElements

/-- A value of a type that carries an information element of 29.274, 24.008 or 24.501 has the octets of this element in base64, and a number has the value of the identity or the priority of its type (`elementsOfSimpleTypes`). `known`: under the name of the element, its octets or its number. -/
abbrev sessionElementsAreThoseOfTheirType : Rule (CommonValue "session elements are those of their type") where
  sources := [⟨"29.502", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := elementsOfSimpleTypes.any (fun (t, n, _) => t == x.type && !(x.knows n).isEmpty)
  demands x := elementsOfSimpleTypes.any fun (t, n, _) => t == x.type && (x.knows n).contains (x.text)
  respected := { type := "EpsBearerId", value := readJson "5", known := [("the EPS bearer identity", "5")] }
  broken := { type := "EpsBearerId", value := readJson "6", known := [("the EPS bearer identity", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionElementsAreThoseOfTheirType.watch : Watch sessionElementsAreThoseOfTheirType where read := sessionValues "session elements are those of their type"

/-- The EPS bearers that four digits call active: the digits stand for two octets, the first digit for the upper half of the first one; the first octet has the bits of the bearers 7 to 0, the second one those of 15 to 8. -/
def activeBearers (digits : String) : List Nat := match hexNumber digits.toList with
  | some n => (List.range 16).filter fun b => (n / 256 + n % 256 * 256) / 2 ^ b % 2 == 1
  | none => []

/-- The eight digits of a Teid write the tunnel endpoint identifier in hexadecimal, with its most significant bits first. `known`: the identifier as a decimal number. -/
abbrev tunnelIdentifierWritesItsNumber : Rule (CommonValue "tunnel identifier writes its number") where
  sources := [⟨"29.502", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.type == "Teid" && !(x.knows "tunnel endpoint identifier").isEmpty
  demands x := (x.knows "tunnel endpoint identifier").any fun n => FiveG.CommonData.hexValue (x.text) == n
  respected := { type := "Teid", value := readJson "\"5BD60076\"", known := [("tunnel endpoint identifier", "1540751478")] }
  broken := { type := "Teid", value := readJson "\"76\"", known := [("tunnel endpoint identifier", "1540751478")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelIdentifierWritesItsNumber.watch : Watch tunnelIdentifierWritesItsNumber where read := sessionValues "tunnel identifier writes its number"

/-- The four digits of an EpsBearerContextStatus are octets 3 and 4 of the element of 24.301, with their most significant bits first: exactly the bits of the active EPS bearers are set (`activeBearers`). `known`: the identity of each active bearer. -/
abbrev bearerStatusTellsTheActiveBearers : Rule (CommonValue "bearer status tells the active bearers") where
  sources := [⟨"29.502", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.type == "EpsBearerContextStatus" && !(x.knows "active EPS bearer").isEmpty
  demands x := (List.range 16).all fun b => (activeBearers (x.text)).contains b == (x.knows "active EPS bearer").contains (toString b)
  respected := { type := "EpsBearerContextStatus", value := readJson "\"6402\"", known := [("active EPS bearer", "2"), ("active EPS bearer", "5"), ("active EPS bearer", "6"), ("active EPS bearer", "9")] }
  broken := { type := "EpsBearerContextStatus", value := readJson "\"0264\"", known := [("active EPS bearer", "2"), ("active EPS bearer", "5"), ("active EPS bearer", "6"), ("active EPS bearer", "9")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerStatusTellsTheActiveBearers.watch : Watch bearerStatusTellsTheActiveBearers where read := sessionValues "bearer status tells the active bearers"

end FiveG.Smf
