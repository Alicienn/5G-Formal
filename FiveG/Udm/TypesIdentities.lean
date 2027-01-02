import FiveG.Udm.Service

/-! The structured data types for the identities of UEs and groups (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the identities of UEs and groups: the attributes of each, with their presence and the circumstances that the text gives. -/
def identitiesTypes : List CommonType := [
  ⟨"IdTranslationResult", "6.1.6.2.18", [
    free "supportedFeatures" (one "SupportedFeatures") "the features of the service that the sender supports", need "supi" (one "Supi") "the SUPI of the UE",
    cond "gpsi" (one "Gpsi") "the GPSI of the UE, an MSISDN or an external identifier" [[ueIsSupi, "a valid GPSI is available"]],
    offer "additionalSupis" (many "Supi") "more SUPIs of the UE" [[ueIsGpsi, "the UDR gave more than one SUPI"]],
    offer "additionalGpsis" (many "Gpsi") "more GPSIs of the UE" [[ueIsSupi, "the UDR gave more than one GPSI"]]], []⟩,
  ⟨"GroupIdentifiers", "6.1.6.2.34", [
    free "extGroupId" (one "ExtGroupId") "the external identifier of the group", free "intGroupId" (one "GroupId") "the internal identifier of the group",
    free "ueIdList" (many "UeId") "the UEs of the group"], []⟩,
  ⟨"UeId", "6.1.6.2.67", [
    need "supi" (one "Supi") "the SUPI of the member", free "gpsiList" (many "Gpsi") "the GPSIs of the member"], []⟩,
  ⟨"UeIdentifiers", "6.1.6.2.87", [
    free "ueIdList" (.mapFrom (one "Gpsi") (one "SupiInfo")) "the SUPIs of each GPSI that was asked for",
    free "ueIdGpsiList" (.mapFrom (one "Supi") (one "GpsiInformation")) "the GPSIs of each SUPI that was asked for"], []⟩,
  ⟨"SupiInfo", "6.1.6.2.88", [
    need "supiList" (.listFrom 0 none (one "Supi")) "all SUPIs of the GPSI, none of them when it has none"], []⟩,
  ⟨"GpsiInformation", "6.1.6.2.124", [
    need "gpsiList" (.listFrom 0 none (one "Gpsi")) "the GPSIs of the SUPI, none of them when it has none"], []⟩]

/-- What the network functions do with the identities of UEs and groups. -/
def identitiesDuties : List UdmDuty := [
  ⟨["UDM"], "gives in supi the first SUPI that came from the UDR", [["the UDR gave more than one SUPI"]]⟩,
  ⟨["UDM"], "gives in additionalSupis the SUPIs after the first, in the order of the UDR", [["the UDR gave more than one SUPI", "it gives additionalSupis"]]⟩,
  ⟨["UDM"], "authorizes the translation with the list of allowed AFs of the UDR", [["the request has af-id"]]⟩,
  ⟨["UDM"], "takes the information on the AF into account to find the GPSI", [["the request has a SUPI or a list of SUPIs", afAsked]]⟩,
  ⟨["UDM"], "gives in gpsi the GPSI of its own for the AF", [["the request asks for the translation of one SUPI", afGpsi]]⟩,
  ⟨["UDM"], "gives in gpsi the first GPSI that came from the UDR", [["the request asks for the translation of one SUPI", "the UDR gave more than one GPSI", notSo afGpsi, notSo ("the UDM makes a GPSI of its own for the AF")]]⟩,
  ⟨["UDM"], "gives in additionalGpsis the GPSIs after the first, in the order of the UDR", [["the UDR gave more than one GPSI", "it gives additionalGpsis", notSo afGpsi]]⟩,
  ⟨["UDM"], "gives in gpsi a GPSI that it makes for the AF, or the first one that came from the UDR", [["the request asks for the translation of one SUPI", "the AF is authorized", notSo afGpsi]]⟩,
  ⟨["UDM"], "gives the GPSI of its own for the AF as the first of the SUPI", [["the request has a list of SUPIs", afGpsi]]⟩,
  ⟨["UDM"], "gives the first GPSI of the UDR for the SUPI", [["the request has a list of SUPIs", notSo afGpsi]]⟩,
  ⟨["UDM"], "gives an MSISDN to the AF only as the policy of the operator, the local rules and the consent of the user let it", [["the GPSI for the AF is an MSISDN"]]⟩,
  ⟨["UDM"], "makes the GPSI for the AF with the fixed method that all UDMs of its group share", [["the UDM makes a GPSI of its own for the AF"]]⟩,
  ⟨["UDM"], "makes a GPSI for the AF that leads the consumers to the right UDM", [["the UDM makes a GPSI of its own for the AF"]]⟩,
  ⟨["UDM"], "finds the SUPI from a GPSI that a UDM of its group made for an AF", [["it receives such a GPSI"]]⟩]

/-- What the network functions may do with the identities of UEs and groups. -/
def identitiesOptions : List UdmDuty := [
  ⟨["UDM"], "makes a GPSI of its own for the AF", [["the AF is authorized", notSo afGpsi, "its local configuration asks for it"]]⟩,
  ⟨["UDM"], "adds the other GPSIs that came from the UDR", [["the UDR gave more than one GPSI"]]⟩,
  ⟨["UDM"], "stores, changes or deletes in the UDR the GPSI that it makes for the AF", [["the UDM makes a GPSI of its own for the AF"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the identities of UEs and groups is as its table says (`identitiesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfIdentitiesHaveTheirAttributes : Rule (CommonValue "types of identities have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.34"⟩, ⟨"29.503", "6.1.6.2.67"⟩, ⟨"29.503", "6.1.6.2.87"⟩, ⟨"29.503", "6.1.6.2.88"⟩, ⟨"29.503", "6.1.6.2.124"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes
  demands x := hasItsAttributes identitiesTypes x
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\"}" }
  broken := { type := "IdTranslationResult", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfIdentitiesHaveTheirAttributes.watch : Watch typesOfIdentitiesHaveTheirAttributes where read := sdmValues "types of identities have their attributes"

/-- In the types for the identities of UEs and groups, an attribute is there in each case for which its row calls for it (`needed` in `identitiesTypes`). -/
abbrev neededAttributesOfIdentitiesAreGiven : Rule (CommonValue "needed attributes of identities are given") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes && !(neededIn identitiesTypes x).isEmpty
  demands x := (neededIn identitiesTypes x).all fun r => x.value.has r.name
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"gpsi\":\"msisdn-33612345678\"}", told := [(ueIsSupi, true), ("a valid GPSI is available", true)] }
  broken := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\"}", told := [(ueIsSupi, true), ("a valid GPSI is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfIdentitiesAreGiven.watch : Watch neededAttributesOfIdentitiesAreGiven where read := sdmValues "needed attributes of identities are given"

/-- In the types for the identities of UEs and groups, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `identitiesTypes`). -/
abbrev attributesOfIdentitiesStayInTheirCase : Rule (CommonValue "attributes of identities stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes && !(shutOutIn identitiesTypes x).isEmpty
  demands x := (shutOutIn identitiesTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\"}", told := [(ueIsGpsi, false)] }
  broken := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"additionalSupis\":[\"imsi-123450000000001\"]}", told := [(ueIsGpsi, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfIdentitiesStayInTheirCase.watch : Watch attributesOfIdentitiesStayInTheirCase where read := sdmValues "attributes of identities stay in their case"

/-- In the types for the identities of UEs and groups, an attribute with a case of its own may be given in this case (`offered` in `identitiesTypes`). -/
abbrev attributesOfIdentitiesMayBeGivenInTheirCase : Rule (CommonValue "attributes of identities may be given in their case") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes && !(offeredIn identitiesTypes x).isEmpty
  demands x := (offeredIn identitiesTypes x).any fun r => x.value.has r.name
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"additionalSupis\":[\"imsi-123450000000001\"]}", told := [(ueIsGpsi, true), ("the UDR gave more than one SUPI", true)] }
  broken := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\"}", told := [(ueIsGpsi, true), ("the UDR gave more than one SUPI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfIdentitiesMayBeGivenInTheirCase.watch : Watch attributesOfIdentitiesMayBeGivenInTheirCase where read := sdmValues "attributes of identities may be given in their case"

/-- In the types for the identities of UEs and groups, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfIdentitiesMayBeGiven : Rule (CommonValue "optional attributes of identities may be given") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.34"⟩, ⟨"29.503", "6.1.6.2.67"⟩, ⟨"29.503", "6.1.6.2.87"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes && !(openIn identitiesTypes x).isEmpty
  demands x := (openIn identitiesTypes x).any fun r => x.value.has r.name
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"supportedFeatures\":\"1F\"}" }
  broken := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfIdentitiesMayBeGiven.watch : Watch optionalAttributesOfIdentitiesMayBeGiven where read := sdmValues "optional attributes of identities may be given"

/-- In the types for the identities of UEs and groups, an attribute that is there gives what its row names, as the sender knows it (`says` in `identitiesTypes`). -/
abbrev attributesOfIdentitiesSayWhatIsKnown : Rule (CommonValue "attributes of identities say what is known") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.34"⟩, ⟨"29.503", "6.1.6.2.67"⟩, ⟨"29.503", "6.1.6.2.87"⟩, ⟨"29.503", "6.1.6.2.88"⟩, ⟨"29.503", "6.1.6.2.124"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf identitiesTypes && !(knownIn identitiesTypes x).isEmpty
  demands x := (knownIn identitiesTypes x).all (givesWhatIsKnown x)
  respected := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"supportedFeatures\":\"1F\"}", known := [("the features of the service that the sender supports", "\"1F\"")] }
  broken := { type := "IdTranslationResult", value := readJson "{\"supi\":\"imsi-123450000000001\",\"supportedFeatures\":\"1F\"}", known := [("the features of the service that the sender supports", "\"other\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfIdentitiesSayWhatIsKnown.watch : Watch attributesOfIdentitiesSayWhatIsKnown where read := sdmValues "attributes of identities say what is known"

/-- Each deed of `identitiesDuties` is done in its case: UDM gives in supi the first SUPI that came from the UDR; UDM gives in additionalSupis the SUPIs after the first, in the order of the UDR; UDM authorizes the translation with the list of allowed AFs of the UDR; UDM takes the information on the AF into account to find the GPSI; UDM gives in gpsi the GPSI of its own for the AF; UDM gives in gpsi the first GPSI that came from the UDR; UDM gives in additionalGpsis the GPSIs after the first, in the order of the UDR; UDM gives in gpsi a GPSI that it makes for the AF, or the first one that came from the UDR; UDM gives the GPSI of its own for the AF as the first of the SUPI; UDM gives the first GPSI of the UDR for the SUPI; UDM gives an MSISDN to the AF only as the policy of the operator, the local rules and the consent of the user let it; UDM makes the GPSI for the AF with the fixed method that all UDMs of its group share; UDM makes a GPSI for the AF that leads the consumers to the right UDM; UDM finds the SUPI from a GPSI that a UDM of its group made for an AF. -/
abbrev dutiesOnIdentitiesAreDone : Rule (AmfDeed "duties on identities are done") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.87"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn identitiesDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives in supi the first SUPI that came from the UDR", told := [("the UDR gave more than one SUPI", true)], done := true }
  broken := { nfType := "UDM", deed := "gives in supi the first SUPI that came from the UDR", told := [("the UDR gave more than one SUPI", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnIdentitiesAreDone.watch : Watch dutiesOnIdentitiesAreDone where read := amfDeeds "duties on identities are done"

/-- Each deed of `identitiesOptions` may be done in its case: UDM makes a GPSI of its own for the AF; UDM adds the other GPSIs that came from the UDR; UDM stores, changes or deletes in the UDR the GPSI that it makes for the AF. -/
abbrev optionsOnIdentitiesMayBeUsed : Rule (AmfDeed "options on identities may be used") where
  sources := [⟨"29.503", "6.1.6.2.18"⟩, ⟨"29.503", "6.1.6.2.87"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := dueIn identitiesOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "makes a GPSI of its own for the AF", told := [("the AF is authorized", true), (notSo afGpsi, true), ("its local configuration asks for it", true)], done := true }
  broken := { nfType := "UDM", deed := "makes a GPSI of its own for the AF", told := [("the AF is authorized", true), (notSo afGpsi, true), ("its local configuration asks for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnIdentitiesMayBeUsed.watch : Watch optionsOnIdentitiesMayBeUsed where read := amfDeeds "options on identities may be used"

/-! ## The subject -/

def identitiesSubject : Subject where
  title := "5G UDM subscriber data: the identities of UEs and groups"
  members := [⟨typesOfIdentitiesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfIdentitiesAreGiven.watch⟩, ⟨attributesOfIdentitiesStayInTheirCase.watch⟩, ⟨attributesOfIdentitiesMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfIdentitiesMayBeGiven.watch⟩, ⟨attributesOfIdentitiesSayWhatIsKnown.watch⟩, ⟨dutiesOnIdentitiesAreDone.watch⟩, ⟨optionsOnIdentitiesMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfIdentitiesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfIdentitiesAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfIdentitiesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfIdentitiesMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfIdentitiesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfIdentitiesSayWhatIsKnown.respected ++
    courseOfAmfDeed 7 dutiesOnIdentitiesAreDone.respected ++ courseOfAmfDeed 8 optionsOnIdentitiesMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
