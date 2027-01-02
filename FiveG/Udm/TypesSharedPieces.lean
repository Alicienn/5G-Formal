import FiveG.Udm.Service

/-! The structured data types for the data that several UEs share (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the data that several UEs share: the attributes of each, with their presence and the circumstances that the text gives. -/
def sharedPiecesTypes : List CommonType := [
  ⟨"SharedData", "6.1.6.2.27", [
    need "sharedDataId" (one "SharedDataId") "the identifier of the shared data", free "sharedAmData" (one "AccessAndMobilitySubscriptionData") "shared access and mobility data",
    free "sharedSmsSubsData" (one "SmsSubscriptionData") "shared SMS data", free "sharedSmsMngSubsData" (one "SmsManagementSubscriptionData") "shared SMS management data",
    free "sharedDnnConfigurations" (.mapFrom (.either (one "Dnn") (one "WildcardDnn")) (one "DnnConfiguration")) "shared configurations of DNNs",
    free "sharedTraceData" (one "TraceData") "shared trace requirements", free "sharedSnssaiInfos" (.mapFrom (.such isSnssaiText) (one "SnssaiInfo")) "shared slices with their DNNs",
    free "sharedVnGroupDatas" (.mapFrom (one "GroupId") (one "VnGroupData")) "shared data on 5G VN groups",
    free "treatmentInstructions" (.mapFrom (.such isPointer) (one "SharedDataTreatmentInstruction")) "how each attribute of the shared data meets the individual one",
    free "sharedSmSubsData" (one "SessionManagementSubscriptionData") "shared session management data",
    free "sharedEcsAddrConfigInfo" (one "EcsAddrConfigInfo") "a shared address of an edge configuration server",
    free "sharedMonitoringSuspension" (one "MonitoringSuspension") "a shared suspension of the monitoring"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the data that several UEs share. -/
def sharedPiecesBonds : List PolicyBond := [
  ⟨"SharedData", [], .oneOnly ["sharedAmData", "sharedSmsSubsData", "sharedSmsMngSubsData", "sharedDnnConfigurations", "sharedTraceData", "sharedSnssaiInfos", "sharedVnGroupDatas", "sharedSmSubsData", "sharedEcsAddrConfigInfo", "sharedMonitoringSuspension"]⟩]

/-- What the network functions do with the data that several UEs share. -/
def sharedPiecesDuties : List UdmDuty := [
  ⟨[], "lets the individual data prevail over the shared data", [["the individual and the shared data clash", "the feature SharedDataTreatment is not in use"], ["the individual and the shared data clash", "no treatment instruction says otherwise"]]⟩,
  ⟨[], "treats the clash as the treatment instruction says", [["the individual and the shared data clash", "the feature SharedDataTreatment is in use", "a treatment instruction for the attribute says otherwise"]]⟩,
  ⟨[], "takes the attribute as absent for the UE", [["the individual attribute is null", "no treatment instruction for the attribute is there"]]⟩,
  ⟨[], "takes the array as empty for the UE", [["the individual array is there and empty", "no treatment instruction for the attribute is there"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the data that several UEs share is as its table says (`sharedPiecesTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfSharedPiecesHaveTheirAttributes : Rule (CommonValue "types of shared pieces have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf sharedPiecesTypes
  demands x := hasItsAttributes sharedPiecesTypes x
  respected := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\",\"sharedAmData\":{}}" }
  broken := { type := "SharedData", value := readJson "{\"sharedAmData\":{}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfSharedPiecesHaveTheirAttributes.watch : Watch typesOfSharedPiecesHaveTheirAttributes where read := sdmValues "types of shared pieces have their attributes"

/-- In the types for the data that several UEs share, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfSharedPiecesMayBeGiven : Rule (CommonValue "optional attributes of shared pieces may be given") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isOf sharedPiecesTypes && !(openIn sharedPiecesTypes x).isEmpty
  demands x := (openIn sharedPiecesTypes x).any fun r => x.value.has r.name
  respected := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\",\"sharedAmData\":{}}" }
  broken := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfSharedPiecesMayBeGiven.watch : Watch optionalAttributesOfSharedPiecesMayBeGiven where read := sdmValues "optional attributes of shared pieces may be given"

/-- In the types for the data that several UEs share, an attribute that is there gives what its row names, as the sender knows it (`says` in `sharedPiecesTypes`). -/
abbrev attributesOfSharedPiecesSayWhatIsKnown : Rule (CommonValue "attributes of shared pieces say what is known") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isOf sharedPiecesTypes && !(knownIn sharedPiecesTypes x).isEmpty
  demands x := (knownIn sharedPiecesTypes x).all (givesWhatIsKnown x)
  respected := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\",\"sharedAmData\":{}}", known := [("the identifier of the shared data", "\"12345-abc\"")] }
  broken := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\",\"sharedAmData\":{}}", known := [("the identifier of the shared data", "\"other\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSharedPiecesSayWhatIsKnown.watch : Watch attributesOfSharedPiecesSayWhatIsKnown where read := sdmValues "attributes of shared pieces say what is known"

/-- In the types for the data that several UEs share, the attributes of an object keep to what the text asks of them together (`sharedPiecesBonds`). -/
abbrev attributesOfSharedPiecesKeepTheirBonds : Rule (CommonValue "attributes of shared pieces keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(bondsFor sharedPiecesBonds x).isEmpty
  demands x := (bondsFor sharedPiecesBonds x).all (bondHolds x)
  respected := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\",\"sharedAmData\":{}}" }
  broken := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-abc\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfSharedPiecesKeepTheirBonds.watch : Watch attributesOfSharedPiecesKeepTheirBonds where read := sdmValues "attributes of shared pieces keep their bonds"

/-- Each deed of `sharedPiecesDuties` is done in its case: an NF lets the individual data prevail over the shared data; an NF treats the clash as the treatment instruction says; an NF takes the attribute as absent for the UE; an NF takes the array as empty for the UE. -/
abbrev dutiesOnSharedPiecesAreDone : Rule (AmfDeed "duties on shared pieces are done") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["NF"]
  applies x := dueIn sharedPiecesDuties x
  demands x := x.done
  respected := { nfType := "AMF", deed := "lets the individual data prevail over the shared data", told := [("the individual and the shared data clash", true), ("the feature SharedDataTreatment is not in use", true)], done := true }
  broken := { nfType := "AMF", deed := "lets the individual data prevail over the shared data", told := [("the individual and the shared data clash", true), ("the feature SharedDataTreatment is not in use", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnSharedPiecesAreDone.watch : Watch dutiesOnSharedPiecesAreDone where read := amfDeeds "duties on shared pieces are done"

/-! ## The subject -/

def sharedPiecesSubject : Subject where
  title := "5G UDM subscriber data: the data that several UEs share"
  members := [⟨typesOfSharedPiecesHaveTheirAttributes.watch⟩, ⟨optionalAttributesOfSharedPiecesMayBeGiven.watch⟩, ⟨attributesOfSharedPiecesSayWhatIsKnown.watch⟩, ⟨attributesOfSharedPiecesKeepTheirBonds.watch⟩,
    ⟨dutiesOnSharedPiecesAreDone.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfSharedPiecesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 optionalAttributesOfSharedPiecesMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfSharedPiecesSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSharedPiecesKeepTheirBonds.respected ++
    courseOfAmfDeed 5 dutiesOnSharedPiecesAreDone.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
