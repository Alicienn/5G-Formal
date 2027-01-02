import FiveG.Udm.Service

/-! The structured data types for services between UEs, multicast and the consent of the user (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for services between UEs, multicast and the consent of the user: the attributes of each, with their presence and the circumstances that the text gives. -/
def proximityServicesTypes : List CommonType := [
  ⟨"V2xSubscriptionData", "6.1.6.2.71", [
    free "nrV2xServicesAuth" (one "NrV2xAuth") "whether the UE may use the NR sidelink for V2x services",
    free "lteV2xServicesAuth" (one "LteV2xAuth") "whether the UE may use the LTE sidelink for V2x services",
    free "nrUePc5Ambr" (one "BitRate") "the maximum bit rate of the UE over the NR sidelink for V2x", free "ltePc5Ambr" (one "BitRate") "the maximum bit rate of the UE over the LTE sidelink for V2x"], []⟩,
  ⟨"A2xSubscriptionData", "6.1.6.2.101", [
    free "nrA2xServicesAuth" (one "NrA2xAuth") "whether the UE may use the NR sidelink for A2x services",
    free "lteA2xServicesAuth" (one "LteA2xAuth") "whether the UE may use the LTE sidelink for A2x services",
    free "nrUePc5Ambr" (one "BitRate") "the maximum bit rate of the UE over the NR sidelink for A2x", free "ltePc5Ambr" (one "BitRate") "the maximum bit rate of the UE over the LTE sidelink for A2x"], []⟩,
  ⟨"ProseSubscriptionData", "6.1.6.2.76", [
    free "proseServiceAuth" (one "ProseServiceAuth") "whether the UE may use the ProSe services", free "nrUePc5Ambr" (one "BitRate") "the maximum bit rate of the UE over the NR sidelink for ProSe",
    free "proseAllowedPlmn" (many "ProSeAllowedPlmn") "the networks in which the UE may use ProSe, with the services"], []⟩,
  ⟨"ProSeAllowedPlmn", "6.1.6.2.82", [
    need "visitedPlmn" (one "PlmnId") "the network in which the UE may use ProSe", free "proseDirectAllowed" (many "ProseDirectAllowed") "the ProSe direct services that the UE may use in the network"], []⟩,
  ⟨"RangingSlPosSubscriptionData", "6.1.6.2.97", [
    free "rangingSlPosAuth" (one "RangingSlPosAuth") "whether the UE may use the services of ranging and sidelink positioning",
    free "rangingSlPosPlmn" (many "RangingSlPosPlmn") "the networks in which the UE may use these services",
    free "rangingSlPosQos" (one "RangingSlPosQos") "the quality of ranging and sidelink positioning"], []⟩,
  ⟨"RangingSlPosPlmn", "6.1.6.2.98", [
    need "rangingSlPosPlmn" (one "PlmnId") "the network in which the UE may use ranging and sidelink positioning",
    free "rangingSlPosAllowed" (many "RangingSlPosAllowed") "the services that the UE may use in the network"], []⟩,
  ⟨"RangingSlPosQos", "6.1.6.2.102", [
    free "hAccuracy" (one "Accuracy") "the horizontal accuracy", free "vAccuracy" (one "Accuracy") "the vertical accuracy",
    free "relativeHAccuracy" (one "Accuracy") "the horizontal accuracy of a relative position", free "relativeVAccuracy" (one "Accuracy") "the vertical accuracy of a relative position",
    free "distanceAccuracy" (one "Accuracy") "the accuracy of the distance", free "directionAccuracy" (one "Accuracy") "the accuracy of the direction",
    free "verticalRequested" .flagValue "whether the vertical accuracy is asked for", free "responseTime" (one "ResponseTime") "how much delay is accepted",
    { name := "lcsQosClass", form := (one "LcsQosClass"), says := "the class of quality, best effort or assured", offered := [[has "hAccuracy"], [has "vAccuracy"]] },
    free "rangingSlPosPriorityLevel" (.whole (some 1) (some 8)) "the priority level", free "rangingSlPosDelayBudget" (.whole (some 0) (some 1023)) "the delay budget"], []⟩,
  ⟨"MbsSubscriptionData", "6.1.6.2.84", [
    free "mbsAllowed" .flagValue "whether the UE may receive the data of multicast sessions",
    cond "mbsSessionIdList" (many "MbsSessionId") "the sessions that the UE may join" [[saysTrue "mbsAllowed", "the sessions are available"]],
    free "ueMbsAssistanceInfo" (many "MbsSessionId") "the sessions that can have assistance"], []⟩,
  ⟨"UcSubscriptionData", "6.1.6.2.85", [
    free "userConsentPerPurposeList" (.mapFrom (one "UcPurpose") (one "UserConsent")) "the consent of the user for each purpose"], []⟩]

/-- The values that a case settles in the types for services between UEs, multicast and the consent of the user, each as a text. -/
def proximityServicesCases : List CommonCase := [
  ⟨"RangingSlPosQos", "lcsQosClass", [], ["BEST_EFFORT", "ASSURED"]⟩]

/-- What the values of attributes in the types for services between UEs, multicast and the consent of the user mean, those of an absent attribute included, with an empty text. -/
def proximityServicesMeanings : List PolicyMeaning := [
  ⟨"MbsSubscriptionData", "mbsAllowed", "true", "the UE may receive the data of multicast sessions", false⟩,
  ⟨"MbsSubscriptionData", "mbsAllowed", "false", "the UE must not receive the data of multicast sessions", false⟩,
  ⟨"MbsSubscriptionData", "mbsAllowed", "", "the UE must not receive the data of multicast sessions", false⟩,
  ⟨"RangingSlPosQos", "verticalRequested", "true", "the vertical accuracy is asked for", false⟩, ⟨"RangingSlPosQos", "verticalRequested", "false", "the vertical accuracy is not asked for", false⟩,
  ⟨"ProSeAllowedPlmn", "proseDirectAllowed", "", "all ProSe direct services are allowed in the network", false⟩,
  ⟨"RangingSlPosPlmn", "rangingSlPosAllowed", "", "all services of ranging and sidelink positioning are allowed in the network", false⟩]

/-! ## The rules -/

/-- Every object of the types for services between UEs, multicast and the consent of the user is as its table says (`proximityServicesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfProximityServicesHaveTheirAttributes : Rule (CommonValue "types of proximity services have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.71"⟩, ⟨"29.503", "6.1.6.2.76"⟩, ⟨"29.503", "6.1.6.2.82"⟩, ⟨"29.503", "6.1.6.2.84"⟩, ⟨"29.503", "6.1.6.2.85"⟩, ⟨"29.503", "6.1.6.2.97"⟩, ⟨"29.503", "6.1.6.2.98"⟩,
    ⟨"29.503", "6.1.6.2.101"⟩, ⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes
  demands x := hasItsAttributes proximityServicesTypes x
  respected := { type := "ProSeAllowedPlmn", value := readJson "{\"visitedPlmn\":{\"mcc\":\"123\",\"mnc\":\"45\"}}" }
  broken := { type := "ProSeAllowedPlmn", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfProximityServicesHaveTheirAttributes.watch : Watch typesOfProximityServicesHaveTheirAttributes where read := sdmValues "types of proximity services have their attributes"

/-- In the types for services between UEs, multicast and the consent of the user, an attribute is there in each case for which its row calls for it (`needed` in `proximityServicesTypes`). -/
abbrev neededAttributesOfProximityServicesAreGiven : Rule (CommonValue "needed attributes of proximity services are given") where
  sources := [⟨"29.503", "6.1.6.2.84"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes && !(neededIn proximityServicesTypes x).isEmpty
  demands x := (neededIn proximityServicesTypes x).all fun r => x.value.has r.name
  respected := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":true,\"mbsSessionIdList\":[{\"tmgi\":{\"mbsServiceId\":\"0a1b2c\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}]}", told := [("the sessions are available", true)] }
  broken := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":true}", told := [("the sessions are available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfProximityServicesAreGiven.watch : Watch neededAttributesOfProximityServicesAreGiven where read := sdmValues "needed attributes of proximity services are given"

/-- In the types for services between UEs, multicast and the consent of the user, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `proximityServicesTypes`). -/
abbrev attributesOfProximityServicesStayInTheirCase : Rule (CommonValue "attributes of proximity services stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes && !(shutOutIn proximityServicesTypes x).isEmpty
  demands x := (shutOutIn proximityServicesTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "RangingSlPosQos", value := readJson "{}" }
  broken := { type := "RangingSlPosQos", value := readJson "{\"lcsQosClass\":\"ASSURED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfProximityServicesStayInTheirCase.watch : Watch attributesOfProximityServicesStayInTheirCase where read := sdmValues "attributes of proximity services stay in their case"

/-- In the types for services between UEs, multicast and the consent of the user, an attribute with a case of its own may be given in this case (`offered` in `proximityServicesTypes`). -/
abbrev attributesOfProximityServicesMayBeGivenInTheirCase : Rule (CommonValue "attributes of proximity services may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.102"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes && !(offeredIn proximityServicesTypes x).isEmpty
  demands x := (offeredIn proximityServicesTypes x).any fun r => x.value.has r.name
  respected := { type := "RangingSlPosQos", value := readJson "{\"hAccuracy\":10,\"lcsQosClass\":\"ASSURED\"}" }
  broken := { type := "RangingSlPosQos", value := readJson "{\"hAccuracy\":10}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfProximityServicesMayBeGivenInTheirCase.watch : Watch attributesOfProximityServicesMayBeGivenInTheirCase where read := sdmValues "attributes of proximity services may be given in their case"

/-- In the types for services between UEs, multicast and the consent of the user, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfProximityServicesMayBeGiven : Rule (CommonValue "optional attributes of proximity services may be given") where
  sources := [⟨"29.503", "6.1.6.2.71"⟩, ⟨"29.503", "6.1.6.2.76"⟩, ⟨"29.503", "6.1.6.2.82"⟩, ⟨"29.503", "6.1.6.2.84"⟩, ⟨"29.503", "6.1.6.2.85"⟩, ⟨"29.503", "6.1.6.2.97"⟩, ⟨"29.503", "6.1.6.2.98"⟩,
    ⟨"29.503", "6.1.6.2.101"⟩, ⟨"29.503", "6.1.6.2.102"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes && !(openIn proximityServicesTypes x).isEmpty
  demands x := (openIn proximityServicesTypes x).any fun r => x.value.has r.name
  respected := { type := "V2xSubscriptionData", value := readJson "{\"nrV2xServicesAuth\":{}}" }
  broken := { type := "V2xSubscriptionData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfProximityServicesMayBeGiven.watch : Watch optionalAttributesOfProximityServicesMayBeGiven where read := sdmValues "optional attributes of proximity services may be given"

/-- In the types for services between UEs, multicast and the consent of the user, an attribute that is there gives what its row names, as the sender knows it (`says` in `proximityServicesTypes`). -/
abbrev attributesOfProximityServicesSayWhatIsKnown : Rule (CommonValue "attributes of proximity services say what is known") where
  sources := [⟨"29.503", "6.1.6.2.71"⟩, ⟨"29.503", "6.1.6.2.76"⟩, ⟨"29.503", "6.1.6.2.82"⟩, ⟨"29.503", "6.1.6.2.84"⟩, ⟨"29.503", "6.1.6.2.85"⟩, ⟨"29.503", "6.1.6.2.97"⟩, ⟨"29.503", "6.1.6.2.98"⟩,
    ⟨"29.503", "6.1.6.2.101"⟩, ⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf proximityServicesTypes && !(knownIn proximityServicesTypes x).isEmpty
  demands x := (knownIn proximityServicesTypes x).all (givesWhatIsKnown x)
  respected := { type := "RangingSlPosQos", value := readJson "{\"verticalRequested\":true}", known := [("whether the vertical accuracy is asked for", "true")] }
  broken := { type := "RangingSlPosQos", value := readJson "{\"verticalRequested\":true}", known := [("whether the vertical accuracy is asked for", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfProximityServicesSayWhatIsKnown.watch : Watch attributesOfProximityServicesSayWhatIsKnown where read := sdmValues "attributes of proximity services say what is known"

/-- In the types for services between UEs, multicast and the consent of the user, an attribute that is there has, in each case of `proximityServicesCases`, one of the values of the row. -/
abbrev valuesOfProximityServicesFitTheirCase : Rule (CommonValue "values of proximity services fit their case") where
  sources := [⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(casesIn proximityServicesCases x).isEmpty
  demands x := (casesIn proximityServicesCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "RangingSlPosQos", value := readJson "{\"hAccuracy\":10,\"lcsQosClass\":\"BEST_EFFORT\"}" }
  broken := { type := "RangingSlPosQos", value := readJson "{\"hAccuracy\":10,\"lcsQosClass\":\"OTHER\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfProximityServicesFitTheirCase.watch : Watch valuesOfProximityServicesFitTheirCase where read := sdmValues "values of proximity services fit their case"

/-- The sender who wants to say something with an attribute of the types for services between UEs, multicast and the consent of the user writes the value that means it, or leaves the attribute out where its absence means it (`proximityServicesMeanings`). -/
abbrev valuesOfProximityServicesAreWrittenWithTheirMeaning : Rule (CommonValue "values of proximity services are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.82"⟩, ⟨"29.503", "6.1.6.2.84"⟩, ⟨"29.503", "6.1.6.2.98"⟩, ⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn proximityServicesMeanings x).isEmpty
  demands x := saysWhatIsWanted proximityServicesMeanings x
  respected := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":true}", known := [("meaning of mbsAllowed", "the UE may receive the data of multicast sessions")] }
  broken := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":false}", known := [("meaning of mbsAllowed", "the UE may receive the data of multicast sessions")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfProximityServicesAreWrittenWithTheirMeaning.watch : Watch valuesOfProximityServicesAreWrittenWithTheirMeaning where read := sdmValues "values of proximity services are written with their meaning"

/-- The receiver takes from an attribute of the types for services between UEs, multicast and the consent of the user, or from its absence, what the table says (`proximityServicesMeanings`). -/
abbrev valuesOfProximityServicesAreReadWithTheirMeaning : Rule (CommonConclusion "values of proximity services are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.82"⟩, ⟨"29.503", "6.1.6.2.84"⟩, ⟨"29.503", "6.1.6.2.98"⟩, ⟨"29.503", "6.1.6.2.102"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meaningsRead proximityServicesMeanings x).isEmpty
  demands x := (meaningsRead proximityServicesMeanings x).any fun m => x.result == m.says
  respected := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":true}", field := "mbsAllowed", result := "the UE may receive the data of multicast sessions" }
  broken := { type := "MbsSubscriptionData", value := readJson "{\"mbsAllowed\":true}", field := "mbsAllowed", result := "the UE must not receive the data of multicast sessions" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfProximityServicesAreReadWithTheirMeaning.watch : Watch valuesOfProximityServicesAreReadWithTheirMeaning where read := commonConclusions "values of proximity services are read with their meaning"

/-! ## The subject -/

def proximityServicesSubject : Subject where
  title := "5G UDM subscriber data: services between UEs, multicast and the consent of the user"
  members := [⟨typesOfProximityServicesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfProximityServicesAreGiven.watch⟩, ⟨attributesOfProximityServicesStayInTheirCase.watch⟩,
    ⟨attributesOfProximityServicesMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfProximityServicesMayBeGiven.watch⟩, ⟨attributesOfProximityServicesSayWhatIsKnown.watch⟩,
    ⟨valuesOfProximityServicesFitTheirCase.watch⟩, ⟨valuesOfProximityServicesAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfProximityServicesAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfProximityServicesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfProximityServicesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfProximityServicesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfProximityServicesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfProximityServicesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfProximityServicesSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfProximityServicesFitTheirCase.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfProximityServicesAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfProximityServicesAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
