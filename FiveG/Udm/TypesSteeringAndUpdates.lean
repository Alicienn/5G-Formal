import FiveG.Udm.Service

/-! The structured data types for the steering of roaming and the update of the UE parameters (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the steering of roaming and the update of the UE parameters: the attributes of each, with their presence and the circumstances that the text gives. -/
def steeringAndUpdatesTypes : List CommonType := [
  ⟨"AcknowledgeInfo", "6.1.6.2.25", [
    { name := "sorMacIue", form := (one "SorMac"), says := "the code of the UE for the steering of roaming", needed := [[acksSor, notSo (saysTrue "ueNotReachable"), notSo (has "sorTransparentContainer")]], barred := [(has "sorTransparentContainer", true)] },
    { name := "upuMacIue", form := (one "UpuMac"), says := "the code of the UE for the update of its parameters", needed := [[acksUpu, notSo (saysTrue "ueNotReachable"), notSo (has "upuTransparentContainer")]], barred := [(has "upuTransparentContainer", true)] },
    need "provisioningTime" (one "DateTime") "the time of the change that is acknowledged",
    cond "sorTransparentContainer" (one "SorTransparentContainer") "the container of the UE for the steering of roaming" [[acksSor, notSo (saysTrue "ueNotReachable"), "the UDM supports the transparent container for the steering of roaming"]],
    offer "ueNotReachable" .flagValue "whether the data did not reach the UE" [[notSo (has "sorMacIue"), notSo (has "upuMacIue"), notSo (has "sorTransparentContainer")]],
    cond "upuTransparentContainer" (one "UpuTransparentContainer") "the container of the UE for the update of its parameters" [[acksUpu, notSo (saysTrue "ueNotReachable"), "the UDM supports the transparent container for the update of the UE parameters"]],
    { name := "uph", form := .flagValue, says := "whether the UE supports the protection of the header", needed := [[acksUpu, notSo (saysTrue "ueNotReachable"), notSo (has "upuTransparentContainer")]], barred := [(has "upuTransparentContainer", true)] }], []⟩,
  ⟨"SorInfo", "6.1.6.2.26", [
    need "ackInd" (one "AckInd") "whether the UE has to acknowledge",
    { name := "sorMacIausf", form := (one "SorMac"), says := "the code of the AUSF for the steering of roaming", needed := [[onNudm, inAmData, notSo (has "sorTransparentContainer")]], barred := [(onNudm, false), (inPpData, true), (has "sorTransparentContainer", true)] },
    { name := "countersor", form := (one "CounterSor"), says := "the counter for the steering of roaming", needed := [[onNudm, inAmData, notSo (has "sorTransparentContainer")]], barred := [(onNudm, false), (inPpData, true), (has "sorTransparentContainer", true)] },
    { name := "steeringContainer", form := (one "SteeringContainer"), says := "the list of preferred networks in the order of priority, or a secured packet", needed := [[inPpData]], barred := [("the list of preferred networks in the USIM need not change", true), (has "sorTransparentContainer", true)] },
    need "provisioningTime" (one "DateTime") "when the steering of roaming was provided",
    { name := "sorTransparentContainer", form := (one "SorTransparentContainer"), says := "the protected container for the steering of roaming", needed := [[onNudm, "the consumer supports the transparent container for the steering of roaming"]], barred := [(onNudm, false), (inPpData, true)] },
    { name := "sorCmci", form := (one "SorCmci"), says := "the criteria for the UE to change its network while connected", optional := true, barred := [(onNudm, true)] },
    { name := "storeSorCmciInMe", form := .flagValue, says := "whether the UE stores the criteria", optional := true, barred := [(onNudm, true)] },
    { name := "usimSupportOfSorCmci", form := .flagValue, says := "whether the USIM supports the criteria", optional := true, barred := [(onNudm, true)] },
    { name := "sorSnpnSiLs", form := (one "SorSnpnSiLs"), says := "the SNPNs for localized services", optional := true, barred := [(onNudm, true)] },
    { name := "sorSnpnSi", form := (one "SorSnpnSi"), says := "the preferred SNPNs", optional := true, barred := [(onNudm, true)] }], []⟩,
  ⟨"SorUpdateInfo", "6.1.6.2.55", [
    need "vplmnId" (one "PlmnId") "the network that serves the UE", free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports"], []⟩,
  ⟨"UpuInfo", "6.1.6.2.33", [
    { name := "upuDataList", form := (many "UpuData"), says := "the new parameters of the UE", barred := [(has "upuTransparentContainer", true)] },
    { name := "upuRegInd", form := (one "UpuRegInd"), says := "whether the UE has to register again", barred := [(has "upuTransparentContainer", true)] },
    { name := "upuAckInd", form := (one "UpuAckInd"), says := "whether the UE has to acknowledge", barred := [(has "upuTransparentContainer", true)] },
    cond "upuHeader" (one "UpuHeader") "the header of the update" [["the UE supports the protection of the header, and the header has to be protected with the data"]],
    { name := "upuMacIausf", form := (one "UpuMac"), says := "the code of the AUSF for the update", needed := [[onNudm, inAmData, notSo (has "upuTransparentContainer")]], barred := [(onNudm, false), (has "upuTransparentContainer", true)] },
    { name := "counterUpu", form := (one "CounterUpu"), says := "the counter for the update", needed := [[onNudm, inAmData, notSo (has "upuTransparentContainer")]], barred := [(onNudm, false), (has "upuTransparentContainer", true)] },
    need "provisioningTime" (one "DateTime") "when the update was provided",
    { name := "upuTransparentContainer", form := (one "UpuTransparentContainer"), says := "the protected container for the update", needed := [[onNudm, "the consumer supports the transparent container for the update of the UE parameters"]], barred := [(onNudm, false), (inPpData, true)] }], []⟩]

/-- What the values of attributes in the types for the steering of roaming and the update of the UE parameters mean, those of an absent attribute included, with an empty text. -/
def steeringAndUpdatesMeanings : List PolicyMeaning := [
  ⟨"AcknowledgeInfo", "ueNotReachable", "true", "the data did not reach the UE, because it could not be reached", false⟩,
  ⟨"AcknowledgeInfo", "ueNotReachable", "false", "the UE could be reached", false⟩, ⟨"AcknowledgeInfo", "ueNotReachable", "", "the UE could be reached", false⟩,
  ⟨"AcknowledgeInfo", "uph", "true", "the UE supports the protection of the header", false⟩, ⟨"AcknowledgeInfo", "uph", "false", "the UE does not support the protection of the header", false⟩,
  ⟨"AcknowledgeInfo", "uph", "", "the UE does not support the protection of the header", false⟩, ⟨"SorInfo", "storeSorCmciInMe", "true", "the UE stores the criteria", false⟩,
  ⟨"SorInfo", "storeSorCmciInMe", "false", "the UE need not store the criteria", false⟩, ⟨"SorInfo", "storeSorCmciInMe", "", "the UE need not store the criteria", false⟩,
  ⟨"SorInfo", "usimSupportOfSorCmci", "true", "the USIM supports the criteria", false⟩, ⟨"SorInfo", "usimSupportOfSorCmci", "false", "the USIM does not support the criteria", false⟩,
  ⟨"SorInfo", "usimSupportOfSorCmci", "", "the USIM does not support the criteria", false⟩]

/-- What the network functions do with the steering of roaming and the update of the UE parameters. -/
def steeringAndUpdatesDuties : List UdmDuty := [
  ⟨["UDM"], "matches the acknowledgement to the change by provisioningTime", [["it received an acknowledgement"]]⟩,
  ⟨["UDM"], "gives a new routing indicator in a secured packet", [["it sends a new routing indicator for the UE to its consumer"]]⟩]

/-- What the network functions should do with the steering of roaming and the update of the UE parameters. -/
def steeringAndUpdatesAdvice : List UdmDuty := [
  ⟨["AMF"], "ignores ackInd", [["sorTransparentContainer is there"]]⟩, ⟨["UDM"], "writes the right length in octets 2 and 3 of the SOR transparent container", [["it gives sorTransparentContainer"]]⟩]

/-- What the network functions may do with the steering of roaming and the update of the UE parameters. -/
def steeringAndUpdatesOptions : List UdmDuty := [
  ⟨["AMF"], "writes the length of the SOR transparent container anew", [["it finds that the length from the UDM is not right"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the steering of roaming and the update of the UE parameters is as its table says (`steeringAndUpdatesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSteeringAndUpdatesHaveTheirAttributes : Rule (CommonValue "types of steering and updates have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.33"⟩, ⟨"29.503", "6.1.6.2.55"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes
  demands x := hasItsAttributes steeringAndUpdatesTypes x
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\"}" }
  broken := { type := "AcknowledgeInfo", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSteeringAndUpdatesHaveTheirAttributes.watch : Watch typesOfSteeringAndUpdatesHaveTheirAttributes where read := sdmValues "types of steering and updates have their attributes"

/-- In the types for the steering of roaming and the update of the UE parameters, an attribute is there in each case for which its row calls for it (`needed` in `steeringAndUpdatesTypes`). -/
abbrev neededAttributesOfSteeringAndUpdatesAreGiven : Rule (CommonValue "needed attributes of steering and updates are given") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.33"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes && !(neededIn steeringAndUpdatesTypes x).isEmpty
  demands x := (neededIn steeringAndUpdatesTypes x).all fun r => x.value.has r.name
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"sorMacIue\":\"0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a\"}", told := [(acksSor, true)] }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", told := [(acksSor, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfSteeringAndUpdatesAreGiven.watch : Watch neededAttributesOfSteeringAndUpdatesAreGiven where read := sdmValues "needed attributes of steering and updates are given"

/-- In the types for the steering of roaming and the update of the UE parameters, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `steeringAndUpdatesTypes`). -/
abbrev attributesOfSteeringAndUpdatesStayInTheirCase : Rule (CommonValue "attributes of steering and updates stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.33"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes && !(shutOutIn steeringAndUpdatesTypes x).isEmpty
  demands x := (shutOutIn steeringAndUpdatesTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"sorTransparentContainer\":\"AAAA\"}" }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"sorTransparentContainer\":\"AAAA\",\"sorMacIue\":\"0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSteeringAndUpdatesStayInTheirCase.watch : Watch attributesOfSteeringAndUpdatesStayInTheirCase where read := sdmValues "attributes of steering and updates stay in their case"

/-- In the types for the steering of roaming and the update of the UE parameters, an attribute with a case of its own may be given in this case (`offered` in `steeringAndUpdatesTypes`). -/
abbrev attributesOfSteeringAndUpdatesMayBeGivenInTheirCase : Rule (CommonValue "attributes of steering and updates may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes && !(offeredIn steeringAndUpdatesTypes x).isEmpty
  demands x := (offeredIn steeringAndUpdatesTypes x).any fun r => x.value.has r.name
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"ueNotReachable\":true}" }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSteeringAndUpdatesMayBeGivenInTheirCase.watch : Watch attributesOfSteeringAndUpdatesMayBeGivenInTheirCase where read := sdmValues "attributes of steering and updates may be given in their case"

/-- In the types for the steering of roaming and the update of the UE parameters, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSteeringAndUpdatesMayBeGiven : Rule (CommonValue "optional attributes of steering and updates may be given") where
  sources := [⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.55"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes && !(openIn steeringAndUpdatesTypes x).isEmpty
  demands x := (openIn steeringAndUpdatesTypes x).any fun r => x.value.has r.name
  respected := { type := "SorUpdateInfo", value := readJson "{\"vplmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"supportedFeatures\":\"1F\"}" }
  broken := { type := "SorUpdateInfo", value := readJson "{\"vplmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSteeringAndUpdatesMayBeGiven.watch : Watch optionalAttributesOfSteeringAndUpdatesMayBeGiven where read := sdmValues "optional attributes of steering and updates may be given"

/-- In the types for the steering of roaming and the update of the UE parameters, an attribute that is there gives what its row names, as the sender knows it (`says` in `steeringAndUpdatesTypes`). -/
abbrev attributesOfSteeringAndUpdatesSayWhatIsKnown : Rule (CommonValue "attributes of steering and updates say what is known") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩, ⟨"29.503", "6.1.6.2.33"⟩, ⟨"29.503", "6.1.6.2.55"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf steeringAndUpdatesTypes && !(knownIn steeringAndUpdatesTypes x).isEmpty
  demands x := (knownIn steeringAndUpdatesTypes x).all (givesWhatIsKnown x)
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", known := [("the time of the change that is acknowledged", "\"2026-05-01T10:00:00Z\"")] }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", known := [("the time of the change that is acknowledged", "\"other\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSteeringAndUpdatesSayWhatIsKnown.watch : Watch attributesOfSteeringAndUpdatesSayWhatIsKnown where read := sdmValues "attributes of steering and updates say what is known"

/-- The sender who wants to say something with an attribute of the types for the steering of roaming and the update of the UE parameters writes the value that means it, or leaves the attribute out where its absence means it (`steeringAndUpdatesMeanings`). -/
abbrev valuesOfSteeringAndUpdatesAreWrittenWithTheirMeaning : Rule (CommonValue "values of steering and updates are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meantIn steeringAndUpdatesMeanings x).isEmpty
  demands x := saysWhatIsWanted steeringAndUpdatesMeanings x
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"ueNotReachable\":true}", known := [("meaning of ueNotReachable", "the data did not reach the UE, because it could not be reached")] }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"ueNotReachable\":false}", known := [("meaning of ueNotReachable", "the data did not reach the UE, because it could not be reached")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSteeringAndUpdatesAreWrittenWithTheirMeaning.watch : Watch valuesOfSteeringAndUpdatesAreWrittenWithTheirMeaning where read := sdmValues "values of steering and updates are written with their meaning"

/-- The receiver takes from an attribute of the types for the steering of roaming and the update of the UE parameters, or from its absence, what the table says (`steeringAndUpdatesMeanings`). -/
abbrev valuesOfSteeringAndUpdatesAreReadWithTheirMeaning : Rule (CommonConclusion "values of steering and updates are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.26"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meaningsRead steeringAndUpdatesMeanings x).isEmpty
  demands x := (meaningsRead steeringAndUpdatesMeanings x).any fun m => x.result == m.says
  respected := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"ueNotReachable\":true}", field := "ueNotReachable", result := "the data did not reach the UE, because it could not be reached" }
  broken := { type := "AcknowledgeInfo", value := readJson "{\"provisioningTime\":\"2026-05-01T10:00:00Z\",\"ueNotReachable\":true}", field := "ueNotReachable", result := "the UE could be reached" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSteeringAndUpdatesAreReadWithTheirMeaning.watch : Watch valuesOfSteeringAndUpdatesAreReadWithTheirMeaning where read := commonConclusions "values of steering and updates are read with their meaning"

/-- Each deed of `steeringAndUpdatesDuties` is done in its case: UDM matches the acknowledgement to the change by provisioningTime; UDM gives a new routing indicator in a secured packet. -/
abbrev dutiesOnSteeringAndUpdatesAreDone : Rule (AmfDeed "duties on steering and updates are done") where
  sources := [⟨"29.503", "6.1.6.2.25"⟩, ⟨"29.503", "6.1.6.2.33"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn steeringAndUpdatesDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "matches the acknowledgement to the change by provisioningTime", told := [("it received an acknowledgement", true)], done := true }
  broken := { nfType := "UDM", deed := "matches the acknowledgement to the change by provisioningTime", told := [("it received an acknowledgement", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSteeringAndUpdatesAreDone.watch : Watch dutiesOnSteeringAndUpdatesAreDone where read := amfDeeds "duties on steering and updates are done"

/-- Each deed of `steeringAndUpdatesAdvice` should be done in its case: AMF ignores ackInd; UDM writes the right length in octets 2 and 3 of the SOR transparent container. -/
abbrev adviceOnSteeringAndUpdatesIsFollowed : Rule (AmfDeed "advice on steering and updates is followed") where
  sources := [⟨"29.503", "6.1.6.2.26"⟩]
  strength := .should
  actors := ["AMF", "UDM"]
  applies x := dueIn steeringAndUpdatesAdvice x
  demands x := x.done
  respected := { nfType := "AMF", deed := "ignores ackInd", told := [("sorTransparentContainer is there", true)], done := true }
  broken := { nfType := "AMF", deed := "ignores ackInd", told := [("sorTransparentContainer is there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnSteeringAndUpdatesIsFollowed.watch : Watch adviceOnSteeringAndUpdatesIsFollowed where read := amfDeeds "advice on steering and updates is followed"

/-- Each deed of `steeringAndUpdatesOptions` may be done in its case: AMF writes the length of the SOR transparent container anew. -/
abbrev optionsOnSteeringAndUpdatesMayBeUsed : Rule (AmfDeed "options on steering and updates may be used") where
  sources := [⟨"29.503", "6.1.6.2.26"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := dueIn steeringAndUpdatesOptions x
  demands x := x.done
  respected := { nfType := "AMF", deed := "writes the length of the SOR transparent container anew", told := [("it finds that the length from the UDM is not right", true)], done := true }
  broken := { nfType := "AMF", deed := "writes the length of the SOR transparent container anew", told := [("it finds that the length from the UDM is not right", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnSteeringAndUpdatesMayBeUsed.watch : Watch optionsOnSteeringAndUpdatesMayBeUsed where read := amfDeeds "options on steering and updates may be used"

/-! ## The subject -/

def steeringAndUpdatesSubject : Subject where
  title := "5G UDM subscriber data: the steering of roaming and the update of the UE parameters"
  members := [⟨typesOfSteeringAndUpdatesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSteeringAndUpdatesAreGiven.watch⟩, ⟨attributesOfSteeringAndUpdatesStayInTheirCase.watch⟩,
    ⟨attributesOfSteeringAndUpdatesMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfSteeringAndUpdatesMayBeGiven.watch⟩, ⟨attributesOfSteeringAndUpdatesSayWhatIsKnown.watch⟩,
    ⟨valuesOfSteeringAndUpdatesAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSteeringAndUpdatesAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnSteeringAndUpdatesAreDone.watch⟩,
    ⟨adviceOnSteeringAndUpdatesIsFollowed.watch⟩, ⟨optionsOnSteeringAndUpdatesMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSteeringAndUpdatesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSteeringAndUpdatesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSteeringAndUpdatesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSteeringAndUpdatesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfSteeringAndUpdatesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfSteeringAndUpdatesSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfSteeringAndUpdatesAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 8 valuesOfSteeringAndUpdatesAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 9 dutiesOnSteeringAndUpdatesAreDone.respected ++
    courseOfAmfDeed 10 adviceOnSteeringAndUpdatesIsFollowed.respected ++ courseOfAmfDeed 11 optionsOnSteeringAndUpdatesMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
