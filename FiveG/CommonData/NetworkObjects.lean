import FiveG.CommonData.Readings

/-! The structured types about the 5G network (29.571 5.4.4, 5.4.5): which attributes each object has, and when. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of slices, networks and their QoS is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `sliceTypes`. An object may have more attributes than these. -/
abbrev sliceObjectsHaveTheirAttributes : Rule (CommonValue "slice objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.1"⟩, ⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.3"⟩, ⟨"29.571", "5.4.4.33"⟩, ⟨"29.571", "5.4.4.60"⟩, ⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.4.67"⟩, ⟨"29.571", "5.4.4.86"⟩,
    ⟨"29.571", "5.4.4.91"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.5.1"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes
  demands x := fitsType x.type x.value
  respected := { type := "Snssai", value := readJson "{\"sst\":1,\"sd\":\"0000ab\"}" }
  broken := { type := "Snssai", value := readJson "{\"sst\":256}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceObjectsHaveTheirAttributes.watch : Watch sliceObjectsHaveTheirAttributes where read := commonValues "slice objects have their attributes"

/-- Every object of locations, cells, tracking areas and RAN nodes is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `locationTypes`. An object may have more attributes than these. -/
abbrev locationObjectsHaveTheirAttributes : Rule (CommonValue "location objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.4"⟩, ⟨"29.571", "5.4.4.5"⟩, ⟨"29.571", "5.4.4.6"⟩, ⟨"29.571", "5.4.4.7"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.28"⟩,
    ⟨"29.571", "5.4.4.29"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩, ⟨"29.571", "5.4.4.54"⟩, ⟨"29.571", "5.4.4.55"⟩, ⟨"29.571", "5.4.4.56"⟩, ⟨"29.571", "5.4.4.57"⟩, ⟨"29.571", "5.4.4.94"⟩,
    ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes
  demands x := fitsType x.type x.value
  respected := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}" }
  broken := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationObjectsHaveTheirAttributes.watch : Watch locationObjectsHaveTheirAttributes where read := commonValues "location objects have their attributes"

/-- Every object of areas, presence, access points and CAGs is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `areaTypes`. An object may have more attributes than these. -/
abbrev areaObjectsHaveTheirAttributes : Rule (CommonValue "area objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.17"⟩, ⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.36"⟩, ⟨"29.571", "5.4.4.38"⟩, ⟨"29.571", "5.4.4.39"⟩, ⟨"29.571", "5.4.4.62"⟩, ⟨"29.571", "5.4.4.64"⟩,
    ⟨"29.571", "5.4.4.74"⟩, ⟨"29.571", "5.4.4.82"⟩, ⟨"29.571", "5.4.4.92"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes
  demands x := fitsType x.type x.value
  respected := { type := "Area", value := readJson "{\"tacs\":[\"4305\"]}" }
  broken := { type := "Area", value := readJson "{\"tacs\":[]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaObjectsHaveTheirAttributes.watch : Watch areaObjectsHaveTheirAttributes where read := commonValues "area objects have their attributes"

/-- Every object of security, capabilities and authorizations of a UE is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `authorizationTypes`. An object may have more attributes than these. -/
abbrev authorizationObjectsHaveTheirAttributes : Rule (CommonValue "authorization objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.11"⟩, ⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.43"⟩, ⟨"29.571", "5.4.4.47"⟩, ⟨"29.571", "5.4.4.48"⟩, ⟨"29.571", "5.4.4.49"⟩, ⟨"29.571", "5.4.4.50"⟩, ⟨"29.571", "5.4.4.51"⟩,
    ⟨"29.571", "5.4.4.68"⟩, ⟨"29.571", "5.4.4.81"⟩, ⟨"29.571", "5.4.4.88"⟩, ⟨"29.571", "5.4.4.89"⟩, ⟨"29.571", "5.4.4.90"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes
  demands x := fitsType x.type x.value
  respected := { type := "UpSecurity", value := readJson "{\"upIntegr\":\"REQUIRED\",\"upConfid\":\"PREFERRED\"}" }
  broken := { type := "UpSecurity", value := readJson "{\"upIntegr\":\"REQUIRED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationObjectsHaveTheirAttributes.watch : Watch authorizationObjectsHaveTheirAttributes where read := commonValues "authorization objects have their attributes"

/-- The types of routes and offloading that the OpenAPI annex declares nullable. -/
def nullableTraffic : List String := ["RouteToLocation", "RouteInformation", "VplmnOffloadingInfo", "VplmnDlAmbr", "LocalOffloadingManagementInfo"]
/-- The value is null and its type is one of these. -/
def isNullTraffic (type : String) (j : Json) : Bool := nullableTraffic.contains type && (match j with | .null => true | _ => false)
/-- Every object of routes, servers and offloading is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `trafficTypes`. An object may have more attributes than these. For the types that the OpenAPI annex makes nullable, null stands as well (`isNullTraffic`). -/
abbrev trafficObjectsHaveTheirAttributes : Rule (CommonValue "traffic objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.15"⟩, ⟨"29.571", "5.4.4.16"⟩, ⟨"29.571", "5.4.4.45"⟩, ⟨"29.571", "5.4.4.58"⟩, ⟨"29.571", "5.4.4.69"⟩, ⟨"29.571", "5.4.4.71"⟩, ⟨"29.571", "5.4.4.76"⟩, ⟨"29.571", "5.4.4.79"⟩,
    ⟨"29.571", "5.4.4.80"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.96"⟩, ⟨"29.571", "5.4.4.97"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf trafficTypes
  demands x := isNullTraffic x.type x.value || fitsType x.type x.value
  respected := { type := "EasServerAddress", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"},\"port\":80}" }
  broken := { type := "EasServerAddress", value := readJson "{\"ip\":{\"ipv4Addr\":\"192.0.2.1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficObjectsHaveTheirAttributes.watch : Watch trafficObjectsHaveTheirAttributes where read := commonValues "traffic objects have their attributes"

/-- Every object of sessions, counters, statuses and notifications is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `sessionTypes`. An object may have more attributes than these. -/
abbrev sessionObjectsHaveTheirAttributes : Rule (CommonValue "session objects have their attributes") where
  sources := [⟨"29.571", "5.4.4.12"⟩, ⟨"29.571", "5.4.4.13"⟩, ⟨"29.571", "5.4.4.14"⟩, ⟨"29.571", "5.4.4.35"⟩, ⟨"29.571", "5.4.4.40"⟩, ⟨"29.571", "5.4.4.41"⟩, ⟨"29.571", "5.4.4.59"⟩, ⟨"29.571", "5.4.4.72"⟩,
    ⟨"29.571", "5.4.4.73"⟩, ⟨"29.571", "5.4.4.77"⟩, ⟨"29.571", "5.4.4.78"⟩, ⟨"29.571", "5.4.4.83"⟩, ⟨"29.571", "5.4.4.84"⟩, ⟨"29.571", "5.4.4.87"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes
  demands x := fitsType x.type x.value
  respected := { type := "NgApCause", value := readJson "{\"group\":1,\"value\":0}" }
  broken := { type := "NgApCause", value := readJson "{\"group\":5,\"value\":0}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionObjectsHaveTheirAttributes.watch : Watch sessionObjectsHaveTheirAttributes where read := commonValues "session objects have their attributes"

/-- In slices, networks and their QoS, a conditional attribute is there in each case where its row calls for it (`needed` in `sliceTypes`). -/
abbrev neededSliceAttributesAreGiven : Rule (CommonValue "needed slice attributes are given") where
  sources := [⟨"29.571", "5.4.4.33"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "PlmnIdNid", value := readJson "{\"mcc\":\"262\",\"mnc\":\"01\",\"nid\":\"000007ed9d5\"}", told := [("the network is an SNPN", true)] }
  broken := { type := "PlmnIdNid", value := readJson "{\"mcc\":\"262\",\"mnc\":\"01\"}", told := [("the network is an SNPN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededSliceAttributesAreGiven.watch : Watch neededSliceAttributesAreGiven where read := commonValues "needed slice attributes are given"

/-- In locations, cells, tracking areas and RAN nodes, a conditional attribute is there in each case where its row calls for it (`needed` in `locationTypes`). -/
abbrev neededLocationAttributesAreGiven : Rule (CommonValue "needed location attributes are given") where
  sources := [⟨"29.571", "5.4.4.4"⟩, ⟨"29.571", "5.4.4.6"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.28"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "Tai", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\",\"nid\":\"000007ed9d5\"}", told := [("the network is an SNPN", true)] }
  broken := { type := "Tai", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}", told := [("the network is an SNPN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededLocationAttributesAreGiven.watch : Watch neededLocationAttributesAreGiven where read := commonValues "needed location attributes are given"

/-- In areas, presence, access points and CAGs, a conditional attribute is there in each case where its row calls for it (`needed` in `areaTypes`). -/
abbrev neededAreaAttributesAreGiven : Rule (CommonValue "needed area attributes are given") where
  sources := [⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.62"⟩, ⟨"29.571", "5.4.4.64"⟩, ⟨"29.571", "5.4.4.74"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "PresenceInfo", value := readJson "{\"ncgiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}]}", told := [("the area is a list of NR cells", true)] }
  broken := { type := "PresenceInfo", value := readJson "{\"ecgiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eutraCellId\":\"5BD6007\"}]}", told := [("the area is a list of NR cells", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAreaAttributesAreGiven.watch : Watch neededAreaAttributesAreGiven where read := commonValues "needed area attributes are given"

/-- In security, capabilities and authorizations of a UE, a conditional attribute is there in each case where its row calls for it (`needed` in `authorizationTypes`). -/
abbrev availableAuthorizationsAreGiven : Rule (CommonValue "available authorizations are given") where
  sources := [⟨"29.571", "5.4.4.47"⟩, ⟨"29.571", "5.4.4.48"⟩, ⟨"29.571", "5.4.4.49"⟩, ⟨"29.571", "5.4.4.50"⟩, ⟨"29.571", "5.4.4.51"⟩, ⟨"29.571", "5.4.4.68"⟩, ⟨"29.571", "5.4.4.88"⟩, ⟨"29.571", "5.4.4.89"⟩,
    ⟨"29.571", "5.4.4.90"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "NrV2xAuth", value := readJson "{\"vehicleUeAuth\":\"AUTHORIZED\"}", told := [("vehicleUeAuth is available", true)] }
  broken := { type := "NrV2xAuth", value := readJson "{}", told := [("vehicleUeAuth is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableAuthorizationsAreGiven.watch : Watch availableAuthorizationsAreGiven where read := commonValues "available authorizations are given"

/-- In routes, servers and offloading, a conditional attribute is there in each case where its row calls for it (`needed` in `trafficTypes`). -/
abbrev availableServerDataAreGiven : Rule (CommonValue "available server data are given") where
  sources := [⟨"29.571", "5.4.4.69"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf trafficTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "EcsServerAddr", value := readJson "{\"ecsFqdnList\":[\"ecs.a.org\"]}", told := [("ecsFqdnList is available", true)] }
  broken := { type := "EcsServerAddr", value := readJson "{}", told := [("ecsFqdnList is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableServerDataAreGiven.watch : Watch availableServerDataAreGiven where read := commonValues "available server data are given"

/-- In sessions, counters, statuses and notifications, a conditional attribute is there in each case where its row calls for it (`needed` in `sessionTypes`). -/
abbrev neededSessionAttributesAreGiven : Rule (CommonValue "needed session attributes are given") where
  sources := [⟨"29.571", "5.4.4.35"⟩, ⟨"29.571", "5.4.4.40"⟩, ⟨"29.571", "5.4.4.77"⟩, ⟨"29.571", "5.4.4.87"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "SACInfo", value := readJson "{\"numericValNumUes\":4}", told := [("the status of the slice for registered UEs is reported", true), ("the threshold on registered UEs was set as a number", true)] }
  broken := { type := "SACInfo", value := readJson "{\"percValueNumUes\":4}", told := [("the status of the slice for registered UEs is reported", true), ("the threshold on registered UEs was set as a number", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededSessionAttributesAreGiven.watch : Watch neededSessionAttributesAreGiven where read := commonValues "needed session attributes are given"

/-- In slices, networks and their QoS, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `sliceTypes`). -/
abbrev sliceAttributesStayInTheirCase : Rule (CommonValue "slice attributes stay in their case") where
  sources := [⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.33"⟩, ⟨"29.571", "5.4.5.1"⟩, ⟨"29.571", "5.4.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "Snssai", value := readJson "{\"sst\":1}", told := [("the SST has an SD", false)] }
  broken := { type := "Snssai", value := readJson "{\"sst\":1,\"sd\":\"0000ab\"}", told := [("the SST has an SD", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAttributesStayInTheirCase.watch : Watch sliceAttributesStayInTheirCase where read := commonValues "slice attributes stay in their case"

/-- In locations, cells, tracking areas and RAN nodes, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `locationTypes`). -/
abbrev locationAttributesStayInTheirCase : Rule (CommonValue "location attributes stay in their case") where
  sources := [⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.94"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "N3gaLocation", value := readJson "{\"ueIpv4Addr\":\"192.0.2.1\"}", told := [("the value goes over N5", true)] }
  broken := { type := "N3gaLocation", value := readJson "{\"ueIpv4Addr\":\"192.0.2.1\",\"n3IwfId\":\"5BD6\"}", told := [("the value goes over N5", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAttributesStayInTheirCase.watch : Watch locationAttributesStayInTheirCase where read := commonValues "location attributes stay in their case"

/-- In areas, presence, access points and CAGs, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `areaTypes`). -/
abbrev areaAttributesStayInTheirCase : Rule (CommonValue "area attributes stay in their case") where
  sources := [⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "CagProvisionInformation", value := readJson "{\"cagInfo\":[\"0000000a\"],\"commonValidTimePeriodList\":[]}", told := [("some CAGs have periods that differ from the common ones", false)] }
  broken := { type := "CagProvisionInformation", value := readJson "{\"cagInfo\":[\"0000000a\"],\"commonValidTimePeriodList\":[],\"additionalValidTimePeriodList\":{\"0000000a\":[{}]}}", told := [("some CAGs have periods that differ from the common ones", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAttributesStayInTheirCase.watch : Watch areaAttributesStayInTheirCase where read := commonValues "area attributes stay in their case"

/-- In security, capabilities and authorizations of a UE, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `authorizationTypes`). -/
abbrev roundTripCapabilityIsOfTheUpf : Rule (CommonValue "round trip capability is of the upf") where
  sources := [⟨"29.571", "5.4.4.32"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "AtsssCapability", value := readJson "{\"mptcp\":true}", told := [("the capability is the one of a UPF", false)] }
  broken := { type := "AtsssCapability", value := readJson "{\"mptcp\":true,\"rttWithoutPmf\":true}", told := [("the capability is the one of a UPF", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roundTripCapabilityIsOfTheUpf.watch : Watch roundTripCapabilityIsOfTheUpf where read := commonValues "round trip capability is of the upf"

/-- In sessions, counters, statuses and notifications, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `sessionTypes`). -/
abbrev sessionAttributesStayInTheirCase : Rule (CommonValue "session attributes stay in their case") where
  sources := [⟨"29.571", "5.4.4.72"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "SACInfo", value := readJson "{\"numericValNumPduSess\":4}", told := [("the status of the slice for registered UEs is reported", false), ("a threshold on registered UEs is configured", false)] }
  broken := { type := "SACInfo", value := readJson "{\"numericValNumUes\":4}", told := [("the status of the slice for registered UEs is reported", false), ("a threshold on registered UEs is configured", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAttributesStayInTheirCase.watch : Watch sessionAttributesStayInTheirCase where read := commonValues "session attributes stay in their case"

/-- In slices, networks and their QoS, an attribute with a case of its own may be given in this case (`offered` in `sliceTypes`). -/
abbrev mitigationOfAReplacementMayBeGiven : Rule (CommonValue "mitigation of a replacement may be given") where
  sources := [⟨"29.571", "5.4.5.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1},\"mitigationInfo\":{\"newUesInd\":true}}", told := [("the replacement of a slice is notified", true)] }
  broken := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1}}", told := [("the replacement of a slice is notified", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mitigationOfAReplacementMayBeGiven.watch : Watch mitigationOfAReplacementMayBeGiven where read := commonValues "mitigation of a replacement may be given"

/-- In locations, cells, tracking areas and RAN nodes, an attribute with a case of its own may be given in this case (`offered` in `locationTypes`). -/
abbrev locationAttributesMayBeGivenInTheirCase : Rule (CommonValue "location attributes may be given in their case") where
  sources := [⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.94"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "N3gaLocation", value := readJson "{\"gli\":\"AAAA\",\"w5gbanLineType\":\"DSL\"}", told := [("a 5G-BRG or FN-BRG comes over wireline access", true)] }
  broken := { type := "N3gaLocation", value := readJson "{\"gli\":\"AAAA\"}", told := [("a 5G-BRG or FN-BRG comes over wireline access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAttributesMayBeGivenInTheirCase.watch : Watch locationAttributesMayBeGivenInTheirCase where read := commonValues "location attributes may be given in their case"

/-- In areas, presence, access points and CAGs, an attribute with a case of its own may be given in this case (`offered` in `areaTypes`). -/
abbrev areaAttributesMayBeGivenInTheirCase : Rule (CommonValue "area attributes may be given in their case") where
  sources := [⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "PresenceInfo", value := readJson "{\"praId\":\"11238660\",\"additionalPraId\":\"11238661\"}", told := [("the area is a set of presence reporting areas of the core network", true)] }
  broken := { type := "PresenceInfo", value := readJson "{\"praId\":\"11238660\"}", told := [("the area is a set of presence reporting areas of the core network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAttributesMayBeGivenInTheirCase.watch : Watch areaAttributesMayBeGivenInTheirCase where read := commonValues "area attributes may be given in their case"

/-- In sessions, counters, statuses and notifications, an attribute with a case of its own may be given in this case (`offered` in `sessionTypes`). -/
abbrev sliceCountsMayBeGiven : Rule (CommonValue "slice counts may be given") where
  sources := [⟨"29.571", "5.4.4.72"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "SACInfo", value := readJson "{\"percValueNumUes\":4}", told := [("the status of the slice for registered UEs is reported", true)] }
  broken := { type := "SACInfo", value := readJson "{}", told := [("the status of the slice for registered UEs is reported", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceCountsMayBeGiven.watch : Watch sliceCountsMayBeGiven where read := commonValues "slice counts may be given"

/-- In slices, networks and their QoS, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalSliceAttributesMayBeSent : Rule (CommonValue "optional slice attributes may be sent") where
  sources := [⟨"29.571", "5.4.4.1"⟩, ⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "Snssai", value := readJson "{\"sst\":1,\"sd\":\"0000ab\"}" }
  broken := { type := "Snssai", value := readJson "{\"sst\":1}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSliceAttributesMayBeSent.watch : Watch optionalSliceAttributesMayBeSent where read := commonValues "optional slice attributes may be sent"

/-- In locations, cells, tracking areas and RAN nodes, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalLocationAttributesMayBeGiven : Rule (CommonValue "optional location attributes may be given") where
  sources := [⟨"29.571", "5.4.4.5"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.9"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"},\"ageOfLocationInformation\":3}" }
  broken := { type := "NrLocation", value := readJson "{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalLocationAttributesMayBeGiven.watch : Watch optionalLocationAttributesMayBeGiven where read := commonValues "optional location attributes may be given"

/-- In areas, presence, access points and CAGs, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalAreaAttributesMayBeGiven : Rule (CommonValue "optional area attributes may be given") where
  sources := [⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.74"⟩, ⟨"29.571", "5.4.4.82"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "SpatialValidityCond", value := readJson "{\"countries\":[\"262\"]}" }
  broken := { type := "SpatialValidityCond", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAreaAttributesMayBeGiven.watch : Watch optionalAreaAttributesMayBeGiven where read := commonValues "optional area attributes may be given"

/-- In security, capabilities and authorizations of a UE, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalCapabilitiesMayBeGiven : Rule (CommonValue "optional capabilities may be given") where
  sources := [⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.43"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "BatteryIndication", value := readJson "{\"batteryInd\":true}" }
  broken := { type := "BatteryIndication", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalCapabilitiesMayBeGiven.watch : Watch optionalCapabilitiesMayBeGiven where read := commonValues "optional capabilities may be given"

/-- In routes, servers and offloading, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalTrafficAttributesMayBeGiven : Rule (CommonValue "optional traffic attributes may be given") where
  sources := [⟨"29.571", "5.4.4.45"⟩, ⟨"29.571", "5.4.4.58"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.97"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf trafficTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "AcsInfo", value := readJson "{\"acsUrl\":\"https://acs.a.org\"}" }
  broken := { type := "DddTrafficDescriptor", value := readJson "{\"macAddr\":\"00-00-5E-00-53-00\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalTrafficAttributesMayBeGiven.watch : Watch optionalTrafficAttributesMayBeGiven where read := commonValues "optional traffic attributes may be given"

/-- In sessions, counters, statuses and notifications, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalSessionAttributesMayBeGiven : Rule (CommonValue "optional session attributes may be given") where
  sources := [⟨"29.571", "5.4.4.41"⟩, ⟨"29.571", "5.4.4.59"⟩, ⟨"29.571", "5.4.4.73"⟩, ⟨"29.571", "5.4.4.83"⟩, ⟨"29.571", "5.4.4.84"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "MutingNotificationsSettings", value := readJson "{\"maxNoOfNotif\":5}" }
  broken := { type := "MutingNotificationsSettings", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSessionAttributesMayBeGiven.watch : Watch optionalSessionAttributesMayBeGiven where read := commonValues "optional session attributes may be given"

/-- In slices, networks and their QoS, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `sliceTypes`). -/
abbrev sliceAttributesAgree : Rule (CommonValue "slice attributes agree") where
  sources := [⟨"29.571", "5.4.4.66"⟩, ⟨"29.571", "5.4.4.91"⟩, ⟨"29.571", "5.4.4.93"⟩, ⟨"29.571", "5.4.4.95"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sliceTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"sd\":\"000001\",\"wildcardSd\":true}" }
  broken := { type := "ExtSnssai", value := readJson "{\"sst\":1,\"wildcardSd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAttributesAgree.watch : Watch sliceAttributesAgree where read := commonValues "slice attributes agree"

/-- In locations, cells, tracking areas and RAN nodes, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `locationTypes`). -/
abbrev locationAttributesAgree : Rule (CommonValue "location attributes agree") where
  sources := [⟨"29.571", "5.4.4.7"⟩, ⟨"29.571", "5.4.4.8"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.28"⟩, ⟨"29.571", "5.4.4.52"⟩, ⟨"29.571", "5.4.4.53"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf locationTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "GlobalRanNodeId", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"gNbId\":{\"bitLength\":22,\"gNBValue\":\"2A3F47\"}}" }
  broken := { type := "GlobalRanNodeId", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAttributesAgree.watch : Watch locationAttributesAgree where read := commonValues "location attributes agree"

/-- In areas, presence, access points and CAGs, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `areaTypes`). -/
abbrev areaAttributesAgree : Rule (CommonValue "area attributes agree") where
  sources := [⟨"29.571", "5.4.4.17"⟩, ⟨"29.571", "5.4.4.18"⟩, ⟨"29.571", "5.4.4.27"⟩, ⟨"29.571", "5.4.4.38"⟩, ⟨"29.571", "5.4.4.39"⟩, ⟨"29.571", "5.4.4.98"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf areaTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "Area", value := readJson "{\"areaCode\":\"x\"}" }
  broken := { type := "Area", value := readJson "{\"areaCode\":\"x\",\"tacs\":[\"4305\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAttributesAgree.watch : Watch areaAttributesAgree where read := commonValues "area attributes agree"

/-- In security, capabilities and authorizations of a UE, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `authorizationTypes`). -/
abbrev capabilitiesAgree : Rule (CommonValue "capabilities agree") where
  sources := [⟨"29.571", "5.4.4.32"⟩, ⟨"29.571", "5.4.4.43"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf authorizationTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "BatteryIndication", value := readJson "{\"batteryInd\":true,\"replaceableInd\":true}" }
  broken := { type := "BatteryIndication", value := readJson "{\"replaceableInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesAgree.watch : Watch capabilitiesAgree where read := commonValues "capabilities agree"

/-- In routes, servers and offloading, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `trafficTypes`). A null, where the OpenAPI annex lets it stand for the object, has no attributes to agree (`isNullTraffic`). -/
abbrev trafficAttributesAgree : Rule (CommonValue "traffic attributes agree") where
  sources := [⟨"29.571", "5.4.4.15"⟩, ⟨"29.571", "5.4.4.16"⟩, ⟨"29.571", "5.4.4.45"⟩, ⟨"29.571", "5.4.4.58"⟩, ⟨"29.571", "5.4.4.71"⟩, ⟨"29.571", "5.4.4.76"⟩, ⟨"29.571", "5.4.4.85"⟩, ⟨"29.571", "5.4.4.97"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf trafficTypes && !isNullTraffic x.type x.value && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "IpAddr", value := readJson "{\"ipv4Addr\":\"192.0.2.1\"}" }
  broken := { type := "IpAddr", value := readJson "{\"ipv4Addr\":\"192.0.2.1\",\"ipv6Addr\":\"2001:db8::1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficAttributesAgree.watch : Watch trafficAttributesAgree where read := commonValues "traffic attributes agree"

/-- In sessions, counters, statuses and notifications, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `sessionTypes`). -/
abbrev sessionIndicationNeedsACount : Rule (CommonValue "session indication needs a count") where
  sources := [⟨"29.571", "5.4.4.72"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf sessionTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "SACInfo", value := readJson "{\"numericValNumUes\":4,\"uesWithPduSessionInd\":true}" }
  broken := { type := "SACInfo", value := readJson "{\"numericValNumPduSess\":4,\"uesWithPduSessionInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionIndicationNeedsACount.watch : Watch sessionIndicationNeedsACount where read := commonValues "session indication needs a count"

/-- The location of a UE may be given for several of the accesses at once. -/
abbrev severalLocationsMayBeGiven : Rule (CommonValue "several locations may be given") where
  sources := [⟨"29.571", "5.4.4.7"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "UserLocation"
  demands x := 2 ≤ ((x.rows.filter fun r => x.value.has r.name).length)
  respected := { type := "UserLocation", value := readJson "{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}},\"n3gaLocation\":{}}" }
  broken := { type := "UserLocation", value := readJson "{\"nrLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ncgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"225BD6007\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalLocationsMayBeGiven.watch : Watch severalLocationsMayBeGiven where read := commonValues "several locations may be given"

/-- A location over a trusted or untrusted non-3GPP access has the local IPv4 address of the UE or its local IPv6 address, when one is available. -/
abbrev localAddressOfTheUeIsGiven : Rule (CommonValue "local address of the ue is given") where
  sources := [⟨"29.571", "5.4.4.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "N3gaLocation" ∧ x.holds [byNon3gpp, "a local address of the UE is available"]
  demands x := hasOneOf x.value ["ueIpv4Addr", "ueIpv6Addr"]
  respected := { type := "N3gaLocation", value := readJson "{\"ueIpv6Addr\":\"2001:db8::1\"}", told := [("the UE comes over a trusted or untrusted non-3GPP access", true), ("a local address of the UE is available", true)] }
  broken := { type := "N3gaLocation", value := readJson "{}", told := [("the UE comes over a trusted or untrusted non-3GPP access", true), ("a local address of the UE is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localAddressOfTheUeIsGiven.watch : Watch localAddressOfTheUeIsGiven where read := commonValues "local address of the ue is given"

/-- On N7, for a UE that has a subscription to the 5GS and does not support the 5G NAS, the node is named as an eNB, and not as an N3IWF, a gNB or an ng-eNB. -/
abbrev eNodeBIsNamedForUesWithoutNas : Rule (CommonValue "e node b is named for ues without nas") where
  sources := [⟨"29.571", "5.4.4.28"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "GlobalRanNodeId" ∧ x.holds ["the value goes over N7 for a UE with a 5GS subscription and no 5G NAS"]
  demands x := x.value.has "eNbId" ∧ hasOneOf x.value ["n3IwfId", "gNbId", "ngeNbId"] = false
  respected := { type := "GlobalRanNodeId", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eNbId\":\"SMacroeNB-34B89\"}", told := [("the value goes over N7 for a UE with a 5GS subscription and no 5G NAS", true)] }
  broken := { type := "GlobalRanNodeId", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"ngeNbId\":\"SMacroNGeNB-34B89\"}", told := [("the value goes over N7 for a UE with a 5GS subscription and no 5G NAS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eNodeBIsNamedForUesWithoutNas.watch : Watch eNodeBIsNamedForUesWithoutNas where read := commonValues "e node b is named for ues without nas"

/-- The attributes of these types that are made for a kind of device: the circumstance, and the attributes for it. Those for other devices have no place then. -/
def devicesOfAreas : List (String × String × List String) := [("WirelineArea", "the area is for a 5G-BRG", ["globalLineIds", "areaCodeB"]), ("WirelineArea", "the area is for an AUN3 device behind a 5G-BRG", ["globalLineIds", "areaCodeB"]),
  ("WirelineArea", "the area is for a 5G-CRG", ["hfcNIds", "areaCodeC", "combGciAndHfcNIds"]), ("WirelineArea", "the area is for an FN-CRG", ["hfcNIds", "areaCodeC"]), ("WirelineArea", "the area is for an AUN3 device behind a 5G-CRG", ["combGciAndHfcNIds"])]
def deviceRows {a : String} (x : CommonValue a) : List (List String) := (devicesOfAreas.filter fun (t, c, _) => t == x.type && x.holds [c]).map (·.2.2)

/-- An area of wireline access is given in the way made for the device: lines or the area code for a 5G-BRG and for the AUN3 devices behind it; HFC nodes or the other area code for a 5G-CRG or FN-CRG; cable identifiers with HFC nodes for a 5G-CRG and for the AUN3 devices behind it (`devicesOfAreas`). -/
abbrev wirelineAreaFitsItsDevice : Rule (CommonValue "wireline area fits its device") where
  sources := [⟨"29.571", "5.4.4.38"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(deviceRows x).isEmpty
  demands x := (deviceRows x).all fun l => x.rows.all fun r => !x.value.has r.name || l.contains r.name
  respected := { type := "WirelineArea", value := readJson "{\"globalLineIds\":[\"AAAA\"]}", told := [("the area is for a 5G-BRG", true)] }
  broken := { type := "WirelineArea", value := readJson "{\"hfcNIds\":[\"AAAA\"]}", told := [("the area is for a 5G-BRG", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineAreaFitsItsDevice.watch : Watch wirelineAreaFitsItsDevice where read := commonValues "wireline area fits its device"

/-- The PLMN of the slices may be given with the replacement of a slice also when nothing asks for it: when the UE is not roaming, or when the slice is one of the visited PLMN. -/
abbrev networkOfTheSliceMayBeGiven : Rule (CommonValue "network of the slice may be given") where
  sources := [⟨"29.571", "5.4.5.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "SnssaiReplaceInfo" ∧ (someFails x.told ["the UE is roaming", "the slice concerned is one of the home PLMN"])
  demands x := x.value.has "plmnId"
  respected := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1},\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}", told := [("the UE is roaming", false)] }
  broken := { type := "SnssaiReplaceInfo", value := readJson "{\"snssai\":{\"sst\":1}}", told := [("the UE is roaming", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkOfTheSliceMayBeGiven.watch : Watch networkOfTheSliceMayBeGiven where read := commonValues "network of the slice may be given"

end FiveG.CommonData
