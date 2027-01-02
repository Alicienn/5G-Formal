import FiveG.Udm.Service

/-! The structured data types for the network functions that serve a UE (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the network functions that serve a UE: the attributes of each, with their presence and the circumstances that the text gives. -/
def servingContextsTypes : List CommonType := [
  ⟨"UeContextInSmfData", "6.1.6.2.16", [
    free "pduSessions" (.either .emptyObject (.mapFrom (.such (decimalTo 255)) (one "PduSession"))) "the PDU sessions of the UE",
    free "pgwInfo" (many "PgwInfo") "the gateways for the interworking with EPS", free "emergencyInfo" (one "EmergencyInfo") "the emergency session"], []⟩,
  ⟨"PduSession", "6.1.6.2.17", [
    need "dnn" (one "Dnn") "the DNN of the PDU session without its operator", need "smfInstanceId" (one "NfInstanceId") "the SMF of the PDU session",
    need "plmnId" (one "PlmnId") "the network of the SMF",
    { name := "singleNssai", form := (one "Snssai"), says := "the slice of the PDU session", optional := true, needed := [["the same SMF has to be found for further PDU sessions to the same DNN and slice"]] }], []⟩,
  ⟨"PgwInfo", "6.1.6.2.28", [
    need "dnn" (one "Dnn") "the DNN or APN without its operator", need "pgwFqdn" (.either (one "Fqdn") (.oneOf [""])) "the domain name of the gateway, or an empty text when the HSS has none",
    free "pgwIpAddr" (one "IpAddress") "the IP address of the gateway", free "plmnId" (one "PlmnId") "the network of the gateway", free "epdgInd" .flagValue "whether the access is from an ePDG",
    cond "pcfId" (one "NfInstanceId") "the PCF that the AMF is to select" [["the PCF selection assistance was received from the UDM"]],
    offer "registrationTime" (one "DateTime") "when the gateway registered" [["it is used by the HSS inside UeContextInPgwData"]],
    free "wildcardInd" .flagValue "whether the context is for a wildcard DNN"], []⟩,
  ⟨"EmergencyInfo", "6.1.6.2.32", [
    { name := "pgwFqdn", form := (one "Fqdn"), says := "the domain name of the gateway for the emergency session", wanted := [["the domain name and the IP address of the gateway are both available"]] },
    loose "pgwIpAddress" (one "IpAddress") "the IP address of the gateway for the emergency session", free "smfInstanceId" (one "NfInstanceId") "the SMF of the emergency session",
    free "epdgInd" .flagValue "whether the access is from an ePDG", free "plmnId" (one "PlmnId") "the network of the gateway",
    free "emergencyRegistrationTime" (one "DateTime") "when the emergency registration took place"], []⟩,
  ⟨"UeContextInSmfDataSubFilter", "6.1.6.2.86", [
    { name := "dnnList", form := (many "Dnn"), says := "the DNNs whose PDU sessions and gateways are followed", optional := true, needed := [["the changes of PDU sessions and gateways for certain DNNs are wanted"]] },
    offer "snssaiList" (many "Snssai") "the slices to which the DNNs are limited" [[has "dnnList"]],
    { name := "emergencyInd", form := .flagValue, says := "whether the changes of the emergency session are followed", optional := true, needed := [["the changes of the emergency session are wanted"]] }], []⟩,
  ⟨"UeContextInSmsfData", "6.1.6.2.23", [
    free "smsfInfo3GppAccess" (one "SmsfInfo") "the SMSF for 3GPP access", free "smsfInfoNon3GppAccess" (one "SmsfInfo") "the SMSF for non-3GPP access"], []⟩,
  ⟨"SmsfInfo", "6.1.6.2.24", [
    need "smsfInstanceId" (one "NfInstanceId") "the SMSF", need "plmnId" (one "PlmnId") "the network of the SMSF",
    cond "smsfSetId" (one "NfSetId") "the set of the SMSF" [["the registration of the SMSF gave its set"]]], []⟩,
  ⟨"UeContextInAmfData", "6.1.6.2.70", [
    free "epsInterworkingInfo" (one "EpsInterworkingInfo") "the gateways that the AMF selected for the interworking with EPS",
    free "amfInfo" (.listFrom 1 (some 2) (one "AmfInfo")) "the AMFs of the UE"], []⟩,
  ⟨"AmfInfo", "6.1.6.2.81", [
    need "amfInstanceId" (one "NfInstanceId") "the identity with which the AMF registers in the NRF", need "guami" (one "Guami") "the GUAMI of the serving AMF",
    loose "accessType" (one "AccessType") "the access type for which the AMF serves the UE"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the network functions that serve a UE. -/
def servingContextsBonds : List PolicyBond := [
  ⟨"EmergencyInfo", [], .oneOnly ["pgwFqdn", "pgwIpAddress"]⟩]

/-- The values that a case settles in the types for the network functions that serve a UE, each as a text. -/
def servingContextsCases : List CommonCase := [
  ⟨"UeContextInSmfDataSubFilter", "emergencyInd", ["the changes of the emergency session are wanted"], ["true"]⟩]

/-- What the values of attributes in the types for the network functions that serve a UE mean, those of an absent attribute included, with an empty text. -/
def servingContextsMeanings : List PolicyMeaning := [
  ⟨"PgwInfo", "epdgInd", "true", "the access is from an ePDG", false⟩, ⟨"PgwInfo", "epdgInd", "false", "the access is not from an ePDG", false⟩,
  ⟨"PgwInfo", "epdgInd", "", "the access is not from an ePDG", false⟩, ⟨"EmergencyInfo", "epdgInd", "true", "the access is from an ePDG", false⟩,
  ⟨"EmergencyInfo", "epdgInd", "false", "the access is not from an ePDG", false⟩, ⟨"EmergencyInfo", "epdgInd", "", "the access is not from an ePDG", false⟩,
  ⟨"PgwInfo", "wildcardInd", "true", "the context is allocated for a wildcard DNN", false⟩, ⟨"PgwInfo", "wildcardInd", "false", "the context is allocated for a distinct DNN", false⟩,
  ⟨"PgwInfo", "wildcardInd", "", "the sender does not support the indication on the wildcard", false⟩,
  ⟨"UeContextInSmfDataSubFilter", "emergencyInd", "true", "the changes of the emergency session are to be notified", false⟩,
  ⟨"UeContextInSmfDataSubFilter", "emergencyInd", "false", "the changes of the emergency session are not to be notified", false⟩,
  ⟨"UeContextInSmfDataSubFilter", "emergencyInd", "", "the changes of the emergency session are not to be notified", false⟩]

/-- What the network functions do with the network functions that serve a UE. -/
def servingContextsDuties : List UdmDuty := [
  ⟨["UDM"], "notifies the changes of the PDU sessions and gateways for the DNN", [["dnnList has the DNN, and snssaiList is absent"], ["dnnList has the DNN, and snssaiList has the slice"]]⟩,
  ⟨["UDM"], "notifies the changes of the emergency session", [["emergencyInd of the filter is true"]]⟩]

/-- What the network functions do not do with the network functions that serve a UE. -/
def servingContextsProhibitions : List UdmDuty := [
  ⟨["UDM"], "notifies changes of PDU sessions and gateways under the filter", [["the subscription has the filter for the context in SMF data, without dnnList"]]⟩,
  ⟨["UDM"], "notifies a change of the emergency session under the filter", [["emergencyInd of the filter is false or absent"]]⟩,
  ⟨["UDM"], "notifies a change of pgwInfo or emergencyInfo", [["the subscription has nfChangeFilter"]]⟩,
  ⟨["UDM"], "notifies a change of epsInterworkingInfo", [["the subscription has nfChangeFilter"]]⟩]

/-- What the network functions should do with the network functions that serve a UE. -/
def servingContextsAdvice : List UdmDuty := [
  ⟨["AMF"], "uses an SMF or a set of SMFs for emergency services that is configured locally", [["it cannot reach the SMF or the gateway that emergencyInfo names"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the network functions that serve a UE is as its table says (`servingContextsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfServingContextsHaveTheirAttributes : Rule (CommonValue "types of serving contexts have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.16"⟩, ⟨"29.503", "6.1.6.2.17"⟩, ⟨"29.503", "6.1.6.2.23"⟩, ⟨"29.503", "6.1.6.2.24"⟩, ⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.32"⟩, ⟨"29.503", "6.1.6.2.70"⟩,
    ⟨"29.503", "6.1.6.2.81"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes
  demands x := hasItsAttributes servingContextsTypes x
  respected := { type := "PduSession", value := readJson "{\"dnn\":\"internet\",\"smfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}" }
  broken := { type := "PduSession", value := readJson "{\"smfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfServingContextsHaveTheirAttributes.watch : Watch typesOfServingContextsHaveTheirAttributes where read := sdmValues "types of serving contexts have their attributes"

/-- In the types for the network functions that serve a UE, an attribute is there in each case for which its row calls for it (`needed` in `servingContextsTypes`). -/
abbrev neededAttributesOfServingContextsAreGiven : Rule (CommonValue "needed attributes of serving contexts are given") where
  sources := [⟨"29.503", "6.1.6.2.17"⟩, ⟨"29.503", "6.1.6.2.24"⟩, ⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(neededIn servingContextsTypes x).isEmpty
  demands x := (neededIn servingContextsTypes x).all fun r => x.value.has r.name
  respected := { type := "PduSession", value := readJson "{\"dnn\":\"internet\",\"smfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"singleNssai\":{\"sst\":1}}", told := [("the same SMF has to be found for further PDU sessions to the same DNN and slice", true)] }
  broken := { type := "PduSession", value := readJson "{\"dnn\":\"internet\",\"smfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the same SMF has to be found for further PDU sessions to the same DNN and slice", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfServingContextsAreGiven.watch : Watch neededAttributesOfServingContextsAreGiven where read := sdmValues "needed attributes of serving contexts are given"

/-- In the types for the network functions that serve a UE, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `servingContextsTypes`). -/
abbrev attributesOfServingContextsStayInTheirCase : Rule (CommonValue "attributes of serving contexts stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(shutOutIn servingContextsTypes x).isEmpty
  demands x := (shutOutIn servingContextsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\"}", told := [("it is used by the HSS inside UeContextInPgwData", false)] }
  broken := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"registrationTime\":\"2026-05-01T10:00:00Z\"}", told := [("it is used by the HSS inside UeContextInPgwData", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfServingContextsStayInTheirCase.watch : Watch attributesOfServingContextsStayInTheirCase where read := sdmValues "attributes of serving contexts stay in their case"

/-- In the types for the network functions that serve a UE, an attribute with a case of its own may be given in this case (`offered` in `servingContextsTypes`). -/
abbrev attributesOfServingContextsMayBeGivenInTheirCase : Rule (CommonValue "attributes of serving contexts may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .may
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(offeredIn servingContextsTypes x).isEmpty
  demands x := (offeredIn servingContextsTypes x).any fun r => x.value.has r.name
  respected := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"registrationTime\":\"2026-05-01T10:00:00Z\"}", told := [("it is used by the HSS inside UeContextInPgwData", true)] }
  broken := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\"}", told := [("it is used by the HSS inside UeContextInPgwData", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfServingContextsMayBeGivenInTheirCase.watch : Watch attributesOfServingContextsMayBeGivenInTheirCase where read := sdmValues "attributes of serving contexts may be given in their case"

/-- In the types for the network functions that serve a UE, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfServingContextsMayBeGiven : Rule (CommonValue "optional attributes of serving contexts may be given") where
  sources := [⟨"29.503", "6.1.6.2.16"⟩, ⟨"29.503", "6.1.6.2.17"⟩, ⟨"29.503", "6.1.6.2.23"⟩, ⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.32"⟩, ⟨"29.503", "6.1.6.2.70"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .may
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(openIn servingContextsTypes x).isEmpty
  demands x := (openIn servingContextsTypes x).any fun r => x.value.has r.name
  respected := { type := "UeContextInSmfData", value := readJson "{\"pduSessions\":{\"5\":{\"dnn\":\"internet\",\"smfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}}" }
  broken := { type := "UeContextInSmfData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfServingContextsMayBeGiven.watch : Watch optionalAttributesOfServingContextsMayBeGiven where read := sdmValues "optional attributes of serving contexts may be given"

/-- In the types for the network functions that serve a UE, an attribute should be there in each case for which its row recommends it (`wanted` in `servingContextsTypes`). -/
abbrev recommendedAttributesOfServingContextsAreGiven : Rule (CommonValue "recommended attributes of serving contexts are given") where
  sources := [⟨"29.503", "6.1.6.2.32"⟩]
  strength := .should
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(wantedIn servingContextsTypes x).isEmpty
  demands x := (wantedIn servingContextsTypes x).all fun r => x.value.has r.name
  respected := { type := "EmergencyInfo", value := readJson "{\"pgwFqdn\":\"pgw1.example.com\"}", told := [("the domain name and the IP address of the gateway are both available", true)] }
  broken := { type := "EmergencyInfo", value := readJson "{}", told := [("the domain name and the IP address of the gateway are both available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedAttributesOfServingContextsAreGiven.watch : Watch recommendedAttributesOfServingContextsAreGiven where read := sdmValues "recommended attributes of serving contexts are given"

/-- In the types for the network functions that serve a UE, an attribute that is there gives what its row names, as the sender knows it (`says` in `servingContextsTypes`). -/
abbrev attributesOfServingContextsSayWhatIsKnown : Rule (CommonValue "attributes of serving contexts say what is known") where
  sources := [⟨"29.503", "6.1.6.2.16"⟩, ⟨"29.503", "6.1.6.2.17"⟩, ⟨"29.503", "6.1.6.2.23"⟩, ⟨"29.503", "6.1.6.2.24"⟩, ⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.32"⟩, ⟨"29.503", "6.1.6.2.70"⟩,
    ⟨"29.503", "6.1.6.2.81"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := x.isOf servingContextsTypes && !(knownIn servingContextsTypes x).isEmpty
  demands x := (knownIn servingContextsTypes x).all (givesWhatIsKnown x)
  respected := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":true}", known := [("whether the access is from an ePDG", "true")] }
  broken := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":true}", known := [("whether the access is from an ePDG", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfServingContextsSayWhatIsKnown.watch : Watch attributesOfServingContextsSayWhatIsKnown where read := sdmValues "attributes of serving contexts say what is known"

/-- In the types for the network functions that serve a UE, the attributes of an object keep to what the text asks of them together (`servingContextsBonds`). -/
abbrev attributesOfServingContextsKeepTheirBonds : Rule (CommonValue "attributes of serving contexts keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.32"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := !(bondsFor servingContextsBonds x).isEmpty
  demands x := (bondsFor servingContextsBonds x).all (bondHolds x)
  respected := { type := "EmergencyInfo", value := readJson "{\"pgwFqdn\":\"pgw1.example.com\"}" }
  broken := { type := "EmergencyInfo", value := readJson "{\"pgwFqdn\":\"pgw1.example.com\",\"pgwIpAddress\":{\"ipv4Addr\":\"198.51.100.9\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfServingContextsKeepTheirBonds.watch : Watch attributesOfServingContextsKeepTheirBonds where read := sdmValues "attributes of serving contexts keep their bonds"

/-- In the types for the network functions that serve a UE, an attribute that is there has, in each case of `servingContextsCases`, one of the values of the row. -/
abbrev valuesOfServingContextsFitTheirCase : Rule (CommonValue "values of serving contexts fit their case") where
  sources := [⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := !(casesIn servingContextsCases x).isEmpty
  demands x := (casesIn servingContextsCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "UeContextInSmfDataSubFilter", value := readJson "{\"emergencyInd\":true}", told := [("the changes of the emergency session are wanted", true)] }
  broken := { type := "UeContextInSmfDataSubFilter", value := readJson "{\"emergencyInd\":false}", told := [("the changes of the emergency session are wanted", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfServingContextsFitTheirCase.watch : Watch valuesOfServingContextsFitTheirCase where read := sdmValues "values of serving contexts fit their case"

/-- The sender who wants to say something with an attribute of the types for the network functions that serve a UE writes the value that means it, or leaves the attribute out where its absence means it (`servingContextsMeanings`). -/
abbrev valuesOfServingContextsAreWrittenWithTheirMeaning : Rule (CommonValue "values of serving contexts are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.32"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := !(meantIn servingContextsMeanings x).isEmpty
  demands x := saysWhatIsWanted servingContextsMeanings x
  respected := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":true}", known := [("meaning of epdgInd", "the access is from an ePDG")] }
  broken := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":false}", known := [("meaning of epdgInd", "the access is from an ePDG")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfServingContextsAreWrittenWithTheirMeaning.watch : Watch valuesOfServingContextsAreWrittenWithTheirMeaning where read := sdmValues "values of serving contexts are written with their meaning"

/-- The receiver takes from an attribute of the types for the network functions that serve a UE, or from its absence, what the table says (`servingContextsMeanings`). -/
abbrev valuesOfServingContextsAreReadWithTheirMeaning : Rule (CommonConclusion "values of serving contexts are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.32"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM", "HSS"]
  applies x := !(meaningsRead servingContextsMeanings x).isEmpty
  demands x := (meaningsRead servingContextsMeanings x).any fun m => x.result == m.says
  respected := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":true}", field := "epdgInd", result := "the access is from an ePDG" }
  broken := { type := "PgwInfo", value := readJson "{\"dnn\":\"internet\",\"pgwFqdn\":\"pgw1.example.com\",\"epdgInd\":true}", field := "epdgInd", result := "the access is not from an ePDG" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfServingContextsAreReadWithTheirMeaning.watch : Watch valuesOfServingContextsAreReadWithTheirMeaning where read := commonConclusions "values of serving contexts are read with their meaning"

/-- Each deed of `servingContextsDuties` is done in its case: UDM notifies the changes of the PDU sessions and gateways for the DNN; UDM notifies the changes of the emergency session. -/
abbrev dutiesOnServingContextsAreDone : Rule (AmfDeed "duties on serving contexts are done") where
  sources := [⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn servingContextsDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "notifies the changes of the PDU sessions and gateways for the DNN", told := [("dnnList has the DNN, and snssaiList is absent", true)], done := true }
  broken := { nfType := "UDM", deed := "notifies the changes of the PDU sessions and gateways for the DNN", told := [("dnnList has the DNN, and snssaiList is absent", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnServingContextsAreDone.watch : Watch dutiesOnServingContextsAreDone where read := amfDeeds "duties on serving contexts are done"

/-- Each deed of `servingContextsProhibitions` is not done in its case: UDM notifies changes of PDU sessions and gateways under the filter; UDM notifies a change of the emergency session under the filter; UDM notifies a change of pgwInfo or emergencyInfo; UDM notifies a change of epsInterworkingInfo. -/
abbrev prohibitionsOnServingContextsAreKept : Rule (AmfDeed "prohibitions on serving contexts are kept") where
  sources := [⟨"29.503", "6.1.6.2.16"⟩, ⟨"29.503", "6.1.6.2.70"⟩, ⟨"29.503", "6.1.6.2.86"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn servingContextsProhibitions x
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "notifies changes of PDU sessions and gateways under the filter", told := [("the subscription has the filter for the context in SMF data, without dnnList", true)], done := false }
  broken := { nfType := "UDM", deed := "notifies changes of PDU sessions and gateways under the filter", told := [("the subscription has the filter for the context in SMF data, without dnnList", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnServingContextsAreKept.watch : Watch prohibitionsOnServingContextsAreKept where read := amfDeeds "prohibitions on serving contexts are kept"

/-- Each deed of `servingContextsAdvice` should be done in its case: AMF uses an SMF or a set of SMFs for emergency services that is configured locally. -/
abbrev adviceOnServingContextsIsFollowed : Rule (AmfDeed "advice on serving contexts is followed") where
  sources := [⟨"29.503", "6.1.6.2.32"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := dueIn servingContextsAdvice x
  demands x := x.done
  respected := { nfType := "AMF", deed := "uses an SMF or a set of SMFs for emergency services that is configured locally", told := [("it cannot reach the SMF or the gateway that emergencyInfo names", true)], done := true }
  broken := { nfType := "AMF", deed := "uses an SMF or a set of SMFs for emergency services that is configured locally", told := [("it cannot reach the SMF or the gateway that emergencyInfo names", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnServingContextsIsFollowed.watch : Watch adviceOnServingContextsIsFollowed where read := amfDeeds "advice on serving contexts is followed"

/-! ## The subject -/

def servingContextsSubject : Subject where
  title := "5G UDM subscriber data: the network functions that serve a UE"
  members := [⟨typesOfServingContextsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfServingContextsAreGiven.watch⟩, ⟨attributesOfServingContextsStayInTheirCase.watch⟩,
    ⟨attributesOfServingContextsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfServingContextsMayBeGiven.watch⟩, ⟨recommendedAttributesOfServingContextsAreGiven.watch⟩,
    ⟨attributesOfServingContextsSayWhatIsKnown.watch⟩, ⟨attributesOfServingContextsKeepTheirBonds.watch⟩, ⟨valuesOfServingContextsFitTheirCase.watch⟩,
    ⟨valuesOfServingContextsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfServingContextsAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnServingContextsAreDone.watch⟩,
    ⟨prohibitionsOnServingContextsAreKept.watch⟩, ⟨adviceOnServingContextsIsFollowed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfServingContextsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfServingContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfServingContextsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfServingContextsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfServingContextsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfServingContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfServingContextsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 8 attributesOfServingContextsKeepTheirBonds.respected ++
    SmPolicy.courseOfPolicyValue 9 valuesOfServingContextsFitTheirCase.respected ++ SmPolicy.courseOfPolicyValue 10 valuesOfServingContextsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 11 valuesOfServingContextsAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 12 dutiesOnServingContextsAreDone.respected ++
    courseOfAmfDeed 13 prohibitionsOnServingContextsAreKept.respected ++ courseOfAmfDeed 14 adviceOnServingContextsIsFollowed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
