import FiveG.CommonData.Readings

/-! What the attributes of the structured types about the 5G network hold, and which values some circumstances call for or shut out (29.571 5.4.3 to 5.4.5). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- In slices, networks and their QoS, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `sliceTypes`). -/
abbrev sliceAttributesSayWhatIsKnown : Rule (CommonValue "slice attributes say what is known") where
  sources := [⟨"29.571", "5.4.4.1"⟩, ⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.3"⟩, ⟨"29.571", "5.4.4.33"⟩, ⟨"29.571", "5.4.4.60"⟩, ⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.4.67"⟩, ⟨"29.571", "5.4.4.86"⟩,
    ⟨"29.571", "5.4.4.91"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.5.1"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1},\"altSnssai\":{\"sst\":2}}", known := [("slice that takes its place, of the same PLMN", "{\"sst\":2}")] }
  broken := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1},\"altSnssai\":{\"sst\":3}}", known := [("slice that takes its place, of the same PLMN", "{\"sst\":2}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAttributesSayWhatIsKnown.watch : Watch sliceAttributesSayWhatIsKnown where read := commonValues "slice attributes say what is known"

/-- In locations, cells, tracking areas and RAN nodes, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `locationTypes`). -/
abbrev locationAttributesSayWhatIsKnown : Rule (CommonValue "location attributes say what is known") where
  sources := [⟨"29.571", "5.4.4.4"⟩, ⟨"29.571", "5.4.4.5"⟩, ⟨"29.571", "5.4.4.6"⟩, ⟨"29.571", "5.4.4.7"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.28"⟩,
    ⟨"29.571", "5.4.4.29"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩, ⟨"29.571", "5.4.4.54"⟩, ⟨"29.571", "5.4.4.55"⟩, ⟨"29.571", "5.4.4.56"⟩, ⟨"29.571", "5.4.4.57"⟩, ⟨"29.571", "5.4.4.94"⟩,
    ⟨"29.571", "5.4.4.99"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}", known := [("NR cell", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}")] }
  broken := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"000000001\"}}", known := [("NR cell", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAttributesSayWhatIsKnown.watch : Watch locationAttributesSayWhatIsKnown where read := commonValues "location attributes say what is known"

/-- In areas, presence, access points and CAGs, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `areaTypes`). -/
abbrev areaAttributesSayWhatIsKnown : Rule (CommonValue "area attributes say what is known") where
  sources := [⟨"29.571", "5.4.4.17"⟩, ⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.36"⟩, ⟨"29.571", "5.4.4.38"⟩, ⟨"29.571", "5.4.4.39"⟩, ⟨"29.571", "5.4.4.62"⟩, ⟨"29.571", "5.4.4.64"⟩,
    ⟨"29.571", "5.4.4.74"⟩, ⟨"29.571", "5.4.4.82"⟩, ⟨"29.571", "5.4.4.92"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "TwapId", value := readJson "{\"ssId\":\"net\"}", known := [("SSID received over NGAP", "\"net\"")] }
  broken := { type := "TwapId", value := readJson "{\"ssId\":\"web\"}", known := [("SSID received over NGAP", "\"net\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAttributesSayWhatIsKnown.watch : Watch areaAttributesSayWhatIsKnown where read := commonValues "area attributes say what is known"

/-- In security, capabilities and authorizations of a UE, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `authorizationTypes`). -/
abbrev authorizationsSayWhatIsKnown : Rule (CommonValue "authorizations say what is known") where
  sources := [⟨"29.571", "5.4.4.11"⟩, ⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.43"⟩, ⟨"29.571", "5.4.4.47"⟩, ⟨"29.571", "5.4.4.48"⟩, ⟨"29.571", "5.4.4.49"⟩, ⟨"29.571", "5.4.4.50"⟩, ⟨"29.571", "5.4.4.51"⟩,
    ⟨"29.571", "5.4.4.68"⟩, ⟨"29.571", "5.4.4.81"⟩, ⟨"29.571", "5.4.4.88"⟩, ⟨"29.571", "5.4.4.89"⟩, ⟨"29.571", "5.4.4.90"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "NrA2xAuth", value := readJson "{\"uavUeAuth\":\"NOT_AUTHORIZED\"}", known := [("authorized as UAV", "\"NOT_AUTHORIZED\"")] }
  broken := { type := "NrA2xAuth", value := readJson "{\"uavUeAuth\":\"AUTHORIZED\"}", known := [("authorized as UAV", "\"NOT_AUTHORIZED\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationsSayWhatIsKnown.watch : Watch authorizationsSayWhatIsKnown where read := commonValues "authorizations say what is known"

/-- In routes, servers and offloading, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `trafficTypes`). -/
abbrev trafficAttributesSayWhatIsKnown : Rule (CommonValue "traffic attributes say what is known") where
  sources := [⟨"29.571", "5.4.4.15"⟩, ⟨"29.571", "5.4.4.16"⟩, ⟨"29.571", "5.4.4.45"⟩, ⟨"29.571", "5.4.4.58"⟩, ⟨"29.571", "5.4.4.69"⟩, ⟨"29.571", "5.4.4.71"⟩, ⟨"29.571", "5.4.4.76"⟩, ⟨"29.571", "5.4.4.79"⟩,
    ⟨"29.571", "5.4.4.80"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.96"⟩, ⟨"29.571", "5.4.4.97"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf trafficTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "VplmnDlAmbr", value := readJson "{\"vplmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"sessionDlAmbr\":\"1 Gbps\"}", known := [("downlink AMBR authorized for offloading", "\"1 Gbps\"")] }
  broken := { type := "VplmnDlAmbr", value := readJson "{\"vplmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"sessionDlAmbr\":\"2 Gbps\"}", known := [("downlink AMBR authorized for offloading", "\"1 Gbps\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficAttributesSayWhatIsKnown.watch : Watch trafficAttributesSayWhatIsKnown where read := commonValues "traffic attributes say what is known"

/-- In sessions, counters, statuses and notifications, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `sessionTypes`). -/
abbrev sessionAttributesSayWhatIsKnown : Rule (CommonValue "session attributes say what is known") where
  sources := [⟨"29.571", "5.4.4.12"⟩, ⟨"29.571", "5.4.4.13"⟩, ⟨"29.571", "5.4.4.14"⟩, ⟨"29.571", "5.4.4.35"⟩, ⟨"29.571", "5.4.4.40"⟩, ⟨"29.571", "5.4.4.41"⟩, ⟨"29.571", "5.4.4.59"⟩, ⟨"29.571", "5.4.4.72"⟩,
    ⟨"29.571", "5.4.4.73"⟩, ⟨"29.571", "5.4.4.77"⟩, ⟨"29.571", "5.4.4.78"⟩, ⟨"29.571", "5.4.4.83"⟩, ⟨"29.571", "5.4.4.84"⟩, ⟨"29.571", "5.4.4.87"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "PduSessionInfo", value := readJson "{\"snssai\":{\"sst\":1},\"dnn\":\"b\"}", known := [("DNN of the PDU session, after any replacement", "\"b\"")] }
  broken := { type := "PduSessionInfo", value := readJson "{\"snssai\":{\"sst\":1},\"dnn\":\"a\"}", known := [("DNN of the PDU session, after any replacement", "\"b\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAttributesSayWhatIsKnown.watch : Watch sessionAttributesSayWhatIsKnown where read := commonValues "session attributes say what is known"

/-- The flags and the small numbers of the types about the network are set to what the sender means; where the table has a default, to leave the attribute out means the default (`networkFlags`). An empty list of areas says nowhere, and an empty list of periods that the CAGs have none in common. `known`: the meaning of the attribute. -/
abbrev networkFlagsSayWhatIsMeant : Rule (CommonValue "network flags say what is meant") where
  sources := [⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.12"⟩, ⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.39"⟩, ⟨"29.571", "5.4.4.43"⟩,
    ⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.4.72"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.4.97"⟩, ⟨"29.571", "5.4.4.98"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows networkFlags x).isEmpty
  demands x := saysWhatIsMeant networkFlags x
  respected := { type := "AtsssCapability", value := readJson "{\"mptcp\":true}", known := [("meaning of mptcp", "supported"), ("meaning of mpquic", "not supported")] }
  broken := { type := "AtsssCapability", value := readJson "{\"mpquic\":true}", known := [("meaning of mpquic", "not supported")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkFlagsSayWhatIsMeant.watch : Watch networkFlagsSayWhatIsMeant where read := commonValues "network flags say what is meant"

/-- An attribute whose absence has a meaning is left out only by a sender that means it: every GUAMI, every day, the PLMN that serves the UE, all the DNNs or all the slices, CAGs that take the place of the others, a replacement for all UEs (`absenceMeanings`). -/
abbrev absenceIsMeant : Rule (CommonValue "absence is meant") where
  sources := [⟨"29.571", "5.4.4.13"⟩, ⟨"29.571", "5.4.4.41"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.4.98"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := absenceMeanings.any fun m => m.type == x.type && !x.value.has m.field && !(x.knows (meaningOf m.field)).isEmpty
  demands x := absenceMeanings.all fun m => m.type != x.type || x.value.has m.field || (x.knows (meaningOf m.field)).all (· == m.says)
  respected := { type := "BackupAmfInfo", value := readJson "{\"backupAmf\":\"amf.a.org\"}", known := [("meaning of guamiList", "the backup AMF can serve every GUAMI of the primary AMF")] }
  broken := { type := "BackupAmfInfo", value := readJson "{\"backupAmf\":\"amf.a.org\"}", known := [("meaning of guamiList", "the backup AMF can serve one GUAMI")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absenceIsMeant.watch : Watch absenceIsMeant where read := commonValues "absence is meant"

def satelliteLteM : List String := ["LTE_M_LEO", "LTE_M_MEO", "LTE_M_GEO", "LTE_M_OTHERSAT"]
/-- The values that a circumstance calls for. -/
def networkCases : List CommonCase := [⟨"RatType", "", ["the N3IWF does not know the technology of an untrusted non-3GPP access"], ["VIRTUAL"]⟩, ⟨"RatType", "", ["a category M UE in E-UTRA gave its indication to the NG-RAN", "the value stays in the core network"], "LTE-M" :: satelliteLteM⟩] ++
  ["EutraLocation", "NrLocation", "UtraLocation", "GeraLocation"].map fun t => ⟨t, "ageOfLocationInformation", ["the location was just obtained by paging or by location reporting", "the age is given"], ["0"]⟩
/-- The values that a circumstance shuts out. -/
def networkExclusions : List CommonCase := [⟨"RatType", "", ["the value leaves the core network"], ["LTE-M", "NR_REDCAP", "NR_EREDCAP"] ++ satelliteLteM⟩, ⟨"RatType", "", ["the UE did not give a reduced capability in NR"], ["NR_REDCAP"]⟩,
  ⟨"RatType", "", ["the UE did not give an enhanced reduced capability in NR"], ["NR_EREDCAP"]⟩, ⟨"RatType", "", ["the UDM tells the AMF which technologies are restricted"], ["NB_IOT_LEO", "NB_IOT_MEO", "NB_IOT_GEO"]⟩,
  ⟨"RatType", "", ["the value does not go from the AMF to an MME for a move from 5GS to EPS"], satelliteLteM⟩, ⟨"DnaiChangeType", "", ["the value is not in a subscription to DNAI changes"], ["EARLY_LATE"]⟩,
  ⟨"NotificationFlag", "", ["the value is in the creation of a subscription"], ["RETRIEVAL"]⟩] ++
  ["EutraLocation", "NrLocation", "UtraLocation", "GeraLocation"].map fun t => ⟨t, "ageOfLocationInformation", ["the location is the last one known"], ["0"]⟩

/-- Some circumstances leave one value: VIRTUAL when the N3IWF cannot tell the technology of an untrusted access; LTE-M, by satellite or not, inside the core for a category M UE that said so to the NG-RAN; an age of 0 for a location just obtained by paging or by location reporting (`networkCases`). -/
abbrev circumstancesSettleNetworkValues : Rule (CommonValue "circumstances settle network values") where
  sources := [⟨"29.571", "5.4.3.2"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(casesFor networkCases x).isEmpty
  demands x := (casesFor networkCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "RatType", value := readJson "\"VIRTUAL\"", told := [("the N3IWF does not know the technology of an untrusted non-3GPP access", true)] }
  broken := { type := "RatType", value := readJson "\"WLAN\"", told := [("the N3IWF does not know the technology of an untrusted non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def circumstancesSettleNetworkValues.watch : Watch circumstancesSettleNetworkValues where read := commonValues "circumstances settle network values"

/-- Some values have no place in some circumstances: those of LTE-M and of reduced capability outside the core; those of reduced capability for a UE that did not give it; NB-IoT by a LEO, MEO or GEO satellite in the restrictions that the UDM gives to the AMF; LTE-M by satellite elsewhere than from AMF to MME for a move to EPS; the change of DNAI both early and late elsewhere than in a subscription; the retrieval of notifications when a subscription is created; the age 0 for a location that is only the last one known (`networkExclusions`). -/
abbrev circumstancesShutValuesOut : Rule (CommonValue "circumstances shut values out") where
  sources := [⟨"29.571", "5.4.3.2"⟩, ⟨"29.571", "5.4.3.7"⟩, ⟨"29.571", "5.4.3.37"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(casesFor networkExclusions x).isEmpty
  demands x := (casesFor networkExclusions x).any (fun c => c.values.contains (x.text c.field)) = false
  respected := { type := "NotificationFlag", value := readJson "\"ACTIVATE\"", told := [("the value is in the creation of a subscription", true)] }
  broken := { type := "NotificationFlag", value := readJson "\"RETRIEVAL\"", told := [("the value is in the creation of a subscription", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def circumstancesShutValuesOut.watch : Watch circumstancesShutValuesOut where read := commonValues "circumstances shut values out"

/-- A consumer may subscribe to changes of DNAI told before, after, or both before and after the user plane path changes. -/
abbrev changeOfDnaiMayBeEarlyLateOrBoth : Rule (CommonValue "change of dnai may be early late or both") where
  sources := [⟨"29.571", "5.4.3.7"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.type = "DnaiChangeType" ∧ x.holds ["a consumer subscribes to DNAI changes"]
  demands x := ["EARLY", "LATE", "EARLY_LATE"].contains x.text
  respected := { type := "DnaiChangeType", value := readJson "\"EARLY_LATE\"", told := [("a consumer subscribes to DNAI changes", true)] }
  broken := { type := "DnaiChangeType", value := readJson "\"NONE\"", told := [("a consumer subscribes to DNAI changes", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeOfDnaiMayBeEarlyLateOrBoth.watch : Watch changeOfDnaiMayBeEarlyLateOrBoth where read := commonValues "change of dnai may be early late or both"

/-- The SMF may tell a change of DNAI that it observes as one before, or as one after, the user plane path changes. -/
abbrev observedChangeOfDnaiMayBeEarlyOrLate : Rule (CommonValue "observed change of dnai may be early or late") where
  sources := [⟨"29.571", "5.4.3.7"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.type = "DnaiChangeType" ∧ x.holds ["the SMF tells an observed DNAI change"]
  demands x := ["EARLY", "LATE"].contains x.text
  respected := { type := "DnaiChangeType", value := readJson "\"LATE\"", told := [("the SMF tells an observed DNAI change", true)] }
  broken := { type := "DnaiChangeType", value := readJson "\"EARLY_LATE\"", told := [("the SMF tells an observed DNAI change", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def observedChangeOfDnaiMayBeEarlyOrLate.watch : Watch observedChangeOfDnaiMayBeEarlyOrLate where read := commonValues "observed change of dnai may be early or late"

/-- A location in E-UTRA has a tracking area code among the reserved ones, 0000 and FFFE of 23.003, when the tracking area is not available. -/
abbrev missingTrackingAreaHasAReservedCode : Rule (CommonValue "missing tracking area has a reserved code") where
  sources := [⟨"29.571", "5.4.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "EutraLocation" ∧ x.holds ["the tracking area is not available"]
  demands x := ["0000", "fffe"].any (sameText (textBehind ["tai", "tac"] x.value))
  respected := { type := "EutraLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"0000\"},\"ecgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eutraCellId\":\"5BD6007\"},\"globalENbId\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eNbId\":\"SMacroeNB-34B89\"}}", told := [("the tracking area is not available", true)] }
  broken := { type := "EutraLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ecgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eutraCellId\":\"5BD6007\"},\"globalENbId\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eNbId\":\"SMacroeNB-34B89\"}}", told := [("the tracking area is not available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingTrackingAreaHasAReservedCode.watch : Watch missingTrackingAreaHasAReservedCode where read := commonValues "missing tracking area has a reserved code"

/-- A location in NR through a satellite has in tai the code that the satellite access derived from the place of the UE; without one, the first code broadcast in the cell that is not forbidden to the UE. `known`: these codes. -/
abbrev satelliteLocationHasTheDerivedArea : Rule (CommonValue "satellite location has the derived area") where
  sources := [⟨"29.571", "5.4.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NrLocation" && !(x.knows "TAC derived from the place of the UE" ++ x.knows "first TAC broadcast that is not restricted").isEmpty
  demands x := let l := x.knows "TAC derived from the place of the UE"; (if l.isEmpty then x.knows "first TAC broadcast that is not restricted" else l).any (sameText (textBehind ["tai", "tac"] x.value))
  respected := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}", known := [("TAC derived from the place of the UE", "000001"), ("first TAC broadcast that is not restricted", "000002")] }
  broken := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"000001\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}", known := [("first TAC broadcast that is not restricted", "000002")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteLocationHasTheDerivedArea.watch : Watch satelliteLocationHasTheDerivedArea where read := commonValues "satellite location has the derived area"

/-- The list of codes received from a satellite access has none of the tracking areas that are forbidden to the UE. `known`: their codes. -/
abbrev forbiddenAreasAreLeftOut : Rule (CommonValue "forbidden areas are left out") where
  sources := [⟨"29.571", "5.4.4.94"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NtnTaiInfo" && !(x.knows "forbidden TAC").isEmpty
  demands x := ((x.value.values "tacList").flatMap textsIn).any (fun t => (x.knows "forbidden TAC").any (sameText t)) = false
  respected := { type := "NtnTaiInfo", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tacList\":[\"000001\"]}", known := [("forbidden TAC", "000002")] }
  broken := { type := "NtnTaiInfo", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tacList\":[\"000001\",\"000002\"]}", known := [("forbidden TAC", "000002")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenAreasAreLeftOut.watch : Watch forbiddenAreasAreLeftOut where read := commonValues "forbidden areas are left out"

/-- The geographical and the geodetic information of a location describe the place as an ellipsoid point with an uncertainty circle, and in no other way. -/
abbrev placeIsAPointWithACircle : Rule (CommonValue "place is a point with a circle") where
  sources := [⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["EutraLocation", "NrLocation", "UtraLocation", "GeraLocation"].contains x.type && hasOneOf x.value ["geographicalInformation", "geodeticInformation"] && x.told.any (·.1 == "the place is an ellipsoid point with an uncertainty circle")
  demands x := x.holds ["the place is an ellipsoid point with an uncertainty circle"]
  respected := { type := "UtraLocation", value := readJson "{\"ageOfLocationInformation\":0,\"lai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"lac\":\"0001\"},\"geographicalInformation\":\"1000000000000000\"}", told := [("the place is an ellipsoid point with an uncertainty circle", true)] }
  broken := { type := "UtraLocation", value := readJson "{\"ageOfLocationInformation\":0,\"lai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"lac\":\"0001\"},\"geographicalInformation\":\"1000000000000000\"}", told := [("the place is an ellipsoid point with an uncertainty circle", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeIsAPointWithACircle.watch : Watch placeIsAPointWithACircle where read := commonValues "place is a point with a circle"

/-- The identities that a presence reporting area has, by who defined it. -/
def areaNumbers : List (String × Nat × Nat) := [("the area is dedicated to the UE", 0, 8388607), ("the area is predefined in the core network", 8388608, 16777215)]

/-- The identity of a presence reporting area is a decimal number up to 8388607 for an area dedicated to the UE, and from 8388608 to 16777215 for one predefined in the core network. -/
abbrev presenceAreaHasANumberOfItsSort : Rule (CommonValue "presence area has a number of its sort") where
  sources := [⟨"29.571", "5.4.4.27"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PresenceInfo" && x.value.has "praId" && areaNumbers.any fun (c, _, _) => x.holds [c]
  demands x := areaNumbers.all fun (c, low, high) => !x.holds [c] || (low ≤ numberOf (x.text "praId") && numberOf (x.text "praId") ≤ high)
  respected := { type := "PresenceInfo", value := readJson "{\"praId\":\"11238660\"}", told := [("the area is predefined in the core network", true)] }
  broken := { type := "PresenceInfo", value := readJson "{\"praId\":\"123\"}", told := [("the area is predefined in the core network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceAreaHasANumberOfItsSort.watch : Watch presenceAreaHasANumberOfItsSort where read := commonValues "presence area has a number of its sort"

/-- The state of presence is the one for the single area of the set when that area is named, otherwise the one for the area of praId. `known`: the state for an area, under the identity of this area. -/
abbrev presenceIsToldForTheSingleArea : Rule (CommonValue "presence is told for the single area") where
  sources := [⟨"29.571", "5.4.4.27"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PresenceInfo" && x.value.has "presenceState" && !(x.knows (if x.value.has "additionalPraId" then x.text "additionalPraId" else x.text "praId")).isEmpty
  demands x := (x.knows (if x.value.has "additionalPraId" then x.text "additionalPraId" else x.text "praId")).contains (x.text "presenceState")
  respected := { type := "PresenceInfo", value := readJson "{\"praId\":\"11238660\",\"additionalPraId\":\"11238661\",\"presenceState\":\"IN_AREA\"}", known := [("11238660", "OUT_OF_AREA"), ("11238661", "IN_AREA")] }
  broken := { type := "PresenceInfo", value := readJson "{\"praId\":\"11238660\",\"additionalPraId\":\"11238661\",\"presenceState\":\"IN_AREA\"}", known := [("11238660", "IN_AREA"), ("11238661", "OUT_OF_AREA")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsToldForTheSingleArea.watch : Watch presenceIsToldForTheSingleArea where read := commonValues "presence is told for the single area"

/-- When presence is followed in tracking areas and the UE is in a non-3GPP access, the tracking areas are those of this access. `known`: each of them. -/
abbrev presenceOverNon3gppUsesItsTrackingArea : Rule (CommonValue "presence over non3gpp uses its tracking area") where
  sources := [⟨"29.571", "5.4.4.27"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PresenceInfo" && x.value.has "trackingAreaList" && !(x.knows "tracking area of the non-3GPP access").isEmpty
  demands x := ((x.value.values "trackingAreaList").flatMap Json.items).all fun t => (x.knows "tracking area of the non-3GPP access").any fun k => sameContent 24 t (readJson k)
  respected := { type := "PresenceInfo", value := readJson "{\"trackingAreaList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}]}", known := [("tracking area of the non-3GPP access", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}")] }
  broken := { type := "PresenceInfo", value := readJson "{\"trackingAreaList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"0001\"}]}", known := [("tracking area of the non-3GPP access", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceOverNon3gppUsesItsTrackingArea.watch : Watch presenceOverNon3gppUsesItsTrackingArea where read := commonValues "presence over non3gpp uses its tracking area"

/-- In an extended S-NSSAI with ranges of SD, the SD is a value of one of these ranges. -/
abbrev sdStandsForItsRanges : Rule (CommonValue "sd stands for its ranges") where
  sources := [⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ExtSnssai" && x.value.has "sd" && x.value.has "sdRanges"
  demands x := ((x.value.values "sdRanges").flatMap Json.items).any fun r => isInRange "SdRange" r (x.text "sd") == some true
  respected := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"sd\":\"000005\",\"sdRanges\":[{\"start\":\"000001\",\"end\":\"000009\"}]}" }
  broken := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"sd\":\"00000a\",\"sdRanges\":[{\"start\":\"000001\",\"end\":\"000009\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdStandsForItsRanges.watch : Watch sdStandsForItsRanges where read := commonValues "sd stands for its ranges"

end FiveG.CommonData
