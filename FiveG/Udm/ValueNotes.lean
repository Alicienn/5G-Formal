import FiveG.Udm.Service
import FiveG.CommonData.Readings
import FiveG.Nrf.BootstrapApi
import FiveG.Nrf.QueryTable

/-! What the notes under the tables of the data types of Nudm_SubscriberDataManagement ask of the values (29.503 6.1.6.2): the number of slices and their groups, lists that exclude each other, attributes that stand once in a map, VLAN tags, what shared data must not hold, DNNs without operator, periods, port pairs, bit maps and thresholds. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-! ## Slices -/

/-- The slices of a subscription, the default ones first. -/
def slicesOf {a : String} (x : CommonValue a) : List Json := (x.value.values "defaultSingleNssais" ++ x.value.values "singleNssais").flatMap Json.items
/-- The groups that additionalSnssaiData gives to a slice, whose key is the slice as a text. -/
def groupsOfSlice {a : String} (x : CommonValue a) (slice : Json) : List String :=
  ((x.value.values "additionalSnssaiData").flatMap Nrf.entriesOf).flatMap fun (k, v) => if sameText k (objectText slice) then (v.values "subscribedNsSrgList").flatMap textsIn else []
/-- The value gives a group to some slice. -/
def hasSliceGroups {a : String} (x : CommonValue a) : Bool := ((x.value.values "additionalSnssaiData").flatMap Nrf.entriesOf).any fun (_, v) => v.has "subscribedNsSrgList"

/-- A subscription has 16 slices at most, the default ones and the others together. -/
abbrev subscriptionHasAtMostSixteenSlices : Rule (CommonValue "subscription has at most sixteen slices") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "Nssai"
  demands x := (slicesOf x).length ≤ 16
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}" }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"singleNssais\":[{\"sst\":2},{\"sst\":3},{\"sst\":4},{\"sst\":5},{\"sst\":6},{\"sst\":7},{\"sst\":8},{\"sst\":9},{\"sst\":10},{\"sst\":11},{\"sst\":12},{\"sst\":13},{\"sst\":14},{\"sst\":15},{\"sst\":16},{\"sst\":17}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionHasAtMostSixteenSlices.watch : Watch subscriptionHasAtMostSixteenSlices where read := sdmValues "subscription has at most sixteen slices"

/-- Towards a consumer that does not support the feature Nssaa, the UDM leaves out each slice with an authentication and authorization of its own: in the answer to a GET, in the report at once of a subscription and in a notification. `known`: each slice with such an authentication, as a text. -/
abbrev slicesWithOwnAuthenticationAreWithheld : Rule (CommonValue "slices with own authentication are withheld") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "Nssai" && x.told.contains (feature "Nssaa", false) && !(x.knows "slice with an authentication of its own").isEmpty
  demands x := (slicesOf x).all fun s => !(x.knows "slice with an authentication of its own").any (sameText · (objectText s))
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}]}", told := [(feature "Nssaa", false)], known := [("slice with an authentication of its own", "2")] }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1}],\"singleNssais\":[{\"sst\":2}]}", told := [(feature "Nssaa", false)], known := [("slice with an authentication of its own", "2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slicesWithOwnAuthenticationAreWithheld.watch : Watch slicesWithOwnAuthenticationAreWithheld where read := sdmValues "slices with own authentication are withheld"

/-- When a subscription has groups of slices that can be registered together and more than one default slice, all default slices have the same groups. -/
abbrev defaultSlicesShareTheirGroups : Rule (CommonValue "default slices share their groups") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "Nssai" && hasSliceGroups x && 2 ≤ ((x.value.values "defaultSingleNssais").flatMap Json.items).length
  demands x := ((x.value.values "defaultSingleNssais").flatMap Json.items).all fun s => ((x.value.values "defaultSingleNssais").flatMap Json.items).all fun t => (groupsOfSlice x s).all (groupsOfSlice x t).contains
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1},{\"sst\":2}],\"additionalSnssaiData\":{\"1\":{\"subscribedNsSrgList\":[\"a1\"]},\"2\":{\"subscribedNsSrgList\":[\"a1\"]}}}" }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1},{\"sst\":2}],\"additionalSnssaiData\":{\"1\":{\"subscribedNsSrgList\":[\"a1\"]},\"2\":{\"subscribedNsSrgList\":[\"b2\"]}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultSlicesShareTheirGroups.watch : Watch defaultSlicesShareTheirGroups where read := sdmValues "default slices share their groups"

/-- When a subscription has groups of slices that can be registered together, each of its slices has one group at least. -/
abbrev eachSliceHasAGroup : Rule (CommonValue "each slice has a group") where
  sources := [⟨"29.503", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "Nssai" && hasSliceGroups x
  demands x := (slicesOf x).all fun s => !(groupsOfSlice x s).isEmpty
  respected := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1},{\"sst\":2}],\"additionalSnssaiData\":{\"1\":{\"subscribedNsSrgList\":[\"a1\"]},\"2\":{\"subscribedNsSrgList\":[\"a1\"]}}}" }
  broken := { type := "Nssai", value := readJson "{\"defaultSingleNssais\":[{\"sst\":1},{\"sst\":2}],\"additionalSnssaiData\":{\"1\":{\"subscribedNsSrgList\":[\"a1\"]}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachSliceHasAGroup.watch : Watch eachSliceHasAGroup where read := sdmValues "each slice has a group"

/-! ## Lists and maps of the subscription data -/

/-- No RAT type is both in splmnRatUsageControl and in ratRestrictions. -/
abbrev dynamicRatTypesAreNotRestricted : Rule (CommonValue "dynamic rat types are not restricted") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "AccessAndMobilitySubscriptionData" && x.value.has "splmnRatUsageControl"
  demands x := ((x.value.values "splmnRatUsageControl").flatMap textsIn).all fun r => !((x.value.values "ratRestrictions").flatMap textsIn).contains r
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"splmnRatUsageControl\":[\"NR\"],\"ratRestrictions\":[\"EUTRA\"]}" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"splmnRatUsageControl\":[\"NR\"],\"ratRestrictions\":[\"NR\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicRatTypesAreNotRestricted.watch : Watch dynamicRatTypesAreNotRestricted where read := sdmValues "dynamic rat types are not restricted"

/-- The RAT types that the serving network may restrict by its policy; the satellite ones are those of NR and of E-UTRA in 29.571. -/
def dynamicRatTypes : List String := ["NR", "EUTRA", "UTRA", "GERA", "NR_LEO", "NR_MEO", "NR_GEO", "NR_OTHER_SAT", "WB_E_UTRAN_LEO", "WB_E_UTRAN_MEO", "WB_E_UTRAN_GEO", "WB_E_UTRAN_OTHERSAT", "NB_IOT_LEO", "NB_IOT_MEO", "NB_IOT_GEO",
  "NB_IOT_OTHERSAT"]

/-- splmnRatUsageControl may have NR, EUTRA, UTRA, GERA and the satellite types of NR and of E-UTRA (`dynamicRatTypes`). -/
abbrev dynamicRatTypesMayBeGiven : Rule (CommonValue "dynamic rat types may be given") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.type == "AccessAndMobilitySubscriptionData" && x.value.has "splmnRatUsageControl"
  demands x := ((x.value.values "splmnRatUsageControl").flatMap textsIn).any dynamicRatTypes.contains
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"splmnRatUsageControl\":[\"NR\"],\"ratRestrictions\":[\"EUTRA\"]}" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"splmnRatUsageControl\":[\"WLAN\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dynamicRatTypesMayBeGiven.watch : Watch dynamicRatTypesMayBeGiven where read := sdmValues "dynamic rat types may be given"

/-- Where a DNN stands without its operator: the type and the attribute, a list or a single value. -/
def namesWithoutOperator : List (String × String) := [("AccessAndMobilitySubscriptionData", "subscribedDnnList"), ("SdmSubscription", "dnn"), ("SdmSubsModification", "dnn"), ("DnnInfo", "dnn"), ("PduSession", "dnn"), ("PgwInfo", "dnn"), ("VnGroupData", "dnn"), ("DnnLadnServiceArea", "dnn")]
/-- The DNNs that the keys of a map give, without their operator. -/
def mapsByDnn : List (String × String) := [("SessionManagementSubscriptionData", "dnnConfigurations"), ("SessionManagementSubscriptionData", "expectedUeBehaviourData"), ("SessionManagementSubscriptionData", "appSpecificExpectedUeBehaviourData"), ("SharedData", "sharedDnnConfigurations")]
def dnnsIn {a : String} (x : CommonValue a) : List String :=
  (namesWithoutOperator.filter (·.1 == x.type)).flatMap (fun (_, n) => (x.value.values n).flatMap fun v => match v with | .array l => l.map plainText | v => [plainText v]) ++
  (mapsByDnn.filter (·.1 == x.type)).flatMap fun (_, n) => ((x.value.values n).flatMap Nrf.entriesOf).map (·.1)

/-- A DNN in the data of a subscription, or as a key of one of its maps, has its network identifier only, and no operator identifier (`namesWithoutOperator`, `mapsByDnn`). -/
abbrev dnnsHaveNoOperator : Rule (CommonValue "dnns have no operator") where
  sources := [⟨"29.503", "6.1.6.1"⟩, ⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.6"⟩, ⟨"29.503", "6.1.6.2.8"⟩, ⟨"29.503", "6.1.6.2.17"⟩, ⟨"29.503", "6.1.6.2.27"⟩,
    ⟨"29.503", "6.1.6.2.28"⟩, ⟨"29.503", "6.1.6.2.31"⟩, ⟨"29.503", "6.1.6.2.39"⟩, ⟨"29.503", "6.1.6.2.106"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF"]
  applies x := !(dnnsIn x).isEmpty
  demands x := (dnnsIn x).all fun d => (Nrf.dnnParts d).operator == none
  respected := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet\"}" }
  broken := { type := "DnnInfo", value := readJson "{\"dnn\":\"internet.mnc045.mcc123.gprs\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnsHaveNoOperator.watch : Watch dnnsHaveNoOperator where read := sdmValues "dnns have no operator"

/-- The names of the attributes of all entries of a map. -/
def namesInEntries (map : Json) : List String := (Nrf.entriesOf map).flatMap fun (_, v) => (Nrf.entriesOf v).map (·.1)
/-- The groups of entries in which an attribute stands once: the map of the AMF, the inner map of each DNN for the SMF, and there the entries of one application. The attributes that only qualify the others are left out. -/
def behaviourGroups {a : String} (x : CommonValue a) : List (List String) :=
  let qualifiers := ["confidenceLevel", "accuracyLevel", "validityTime", "acceptDeviateTime", "appId", "trafficFilters"]
  let names (m : Json) : List String := (namesInEntries m).filter fun n => !qualifiers.contains n
  let ofApp (m : Json) (app : String) : Json := .object ((Nrf.entriesOf m).filter fun (_, v) => textIn v "appId" == app)
  (if x.type == "AccessAndMobilitySubscriptionData" then (x.value.values "expectedUeBehaviourData").map names else []) ++
  (if x.type == "SessionManagementSubscriptionData" then ((x.value.values "expectedUeBehaviourData").flatMap Nrf.entriesOf).map (fun (_, m) => names m) ++
    ((x.value.values "appSpecificExpectedUeBehaviourData").flatMap Nrf.entriesOf).flatMap (fun (_, m) => (((Nrf.entriesOf m).map fun (_, v) => textIn v "appId").eraseDups.filter (· != "")).map fun app => names (ofApp m app)) else [])

/-- Each attribute of the expected behaviour stands in one entry of its map only: of the map for the AMF, of the map of each DNN for the SMF, and there of the entries of one application (`behaviourGroups`). The confidence, the accuracy, the validity and the deviation go with the attribute that they qualify, and can come in each entry. -/
abbrev expectedBehaviourIsGivenOnce : Rule (CommonValue "expected behaviour is given once") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(behaviourGroups x).isEmpty
  demands x := (behaviourGroups x).all fun l => l.eraseDups.length == l.length
  respected := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"expectedUeBehaviourData\":{\"a\":{\"periodicTime\":60,\"confidenceLevel\":\"0.50\"},\"b\":{\"communicationDurationTime\":30,\"confidenceLevel\":\"0.90\"}}}" }
  broken := { type := "AccessAndMobilitySubscriptionData", value := readJson "{\"expectedUeBehaviourData\":{\"a\":{\"periodicTime\":60,\"confidenceLevel\":\"0.50\"},\"b\":{\"periodicTime\":30,\"confidenceLevel\":\"0.90\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectedBehaviourIsGivenOnce.watch : Watch expectedBehaviourIsGivenOnce where read := sdmValues "expected behaviour is given once"

/-- The barring of packet services in the session management data is the one in the access and mobility data of the same UE. `known`: the latter. -/
abbrev barringIsTheSameInBothDataSets : Rule (CommonValue "barring is the same in both data sets") where
  sources := [⟨"29.503", "6.1.6.2.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "SessionManagementSubscriptionData" && x.value.has "odbPacketServices" && !(x.knows "odbPacketServices of the access and mobility data").isEmpty
  demands x := (x.knows "odbPacketServices of the access and mobility data").contains (textIn x.value "odbPacketServices")
  respected := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"odbPacketServices\":\"ALL_PACKET_SERVICES\"}", known := [("odbPacketServices of the access and mobility data", "ALL_PACKET_SERVICES")] }
  broken := { type := "SessionManagementSubscriptionData", value := readJson "{\"singleNssai\":{\"sst\":1},\"odbPacketServices\":\"ALL_PACKET_SERVICES\"}", known := [("odbPacketServices of the access and mobility data", "ROAMER_ACCESS_HPLMN_AP")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barringIsTheSameInBothDataSets.watch : Watch barringIsTheSameInBothDataSets where read := sdmValues "barring is the same in both data sets"

/-- What a piece of shared data must not hold: the attribute of SharedData, and the attribute inside it. The first four would be the data of one UE, and the others point to shared data of the same type. -/
def notInSharedData : List (String × String) := [("sharedAmData", "upuInfo"), ("sharedAmData", "sorInfo"), ("sharedAmData", "stnSr"), ("sharedAmData", "cMsisdn"), ("sharedAmData", "sharedAmDataIds"), ("sharedSmsSubsData", "sharedSmsSubsDataId"),
  ("sharedSmsMngSubsData", "sharedSmsMngDataIds")]

/-- Shared access and mobility data have none of upuInfo, sorInfo, stnSr and cMsisdn, and shared data of a type have no identifiers of shared data of the same type (`notInSharedData`). -/
abbrev sharedDataHoldNothingOfTheirOwnKind : Rule (CommonValue "shared data hold nothing of their own kind") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "SharedData"
  demands x := notInSharedData.all fun (p, n) => (x.value.values p).all fun v => !v.has n
  respected := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{\"rfspIndex\":3}}" }
  broken := { type := "SharedData", value := readJson "{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{\"sharedAmDataIds\":[\"12345-b\"]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataHoldNothingOfTheirOwnKind.watch : Watch sharedDataHoldNothingOfTheirOwnKind where read := sdmValues "shared data hold nothing of their own kind"

/-! ## VLAN tags -/

def tagsHandled {a : String} (x : CommonValue a) : List Json := (x.value.values "vlanTagHandlingInfo").flatMap Json.items
def tagsAllowed {a : String} (x : CommonValue a) : List Json := (x.value.values "vlanTagAllowed").flatMap Json.items

/-- vlanTagHandlingInfo has two tags at most: one of the service VLAN and one of the customer VLAN, or one of them. -/
abbrev atMostTwoVlanTagsAreHandled : Rule (CommonValue "at most two vlan tags are handled") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "DnnConfiguration" && x.value.has "vlanTagHandlingInfo"
  demands x := (tagsHandled x).length ≤ 2 && ((tagsHandled x).flatMap fun t => (t.values "vlanTagType").map plainText).eraseDups.length == ((tagsHandled x).flatMap fun t => (t.values "vlanTagType").map plainText).length
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1b\"},\"vlanTagType\":\"S_VLAN_TAG\"}]}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1b\"},\"vlanTagType\":\"S_VLAN_TAG\"},{\"vlanTag\":{\"vlanTagValue\":\"0a1c\"},\"vlanTagType\":\"S_VLAN_TAG\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostTwoVlanTagsAreHandled.watch : Watch atMostTwoVlanTagsAreHandled where read := sdmValues "at most two vlan tags are handled"

/-- vlanTagAllowed has 16 tags at most. -/
abbrev atMostSixteenVlanTagsAreAllowed : Rule (CommonValue "at most sixteen vlan tags are allowed") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "DnnConfiguration" && x.value.has "vlanTagAllowed"
  demands x := (tagsAllowed x).length ≤ 16
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0a1b\"}]}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0000\"},{\"vlanTagValue\":\"0001\"},{\"vlanTagValue\":\"0002\"},{\"vlanTagValue\":\"0003\"},{\"vlanTagValue\":\"0004\"},{\"vlanTagValue\":\"0005\"},{\"vlanTagValue\":\"0006\"},{\"vlanTagValue\":\"0007\"},{\"vlanTagValue\":\"0008\"},{\"vlanTagValue\":\"0009\"},{\"vlanTagValue\":\"000a\"},{\"vlanTagValue\":\"000b\"},{\"vlanTagValue\":\"000c\"},{\"vlanTagValue\":\"000d\"},{\"vlanTagValue\":\"000e\"},{\"vlanTagValue\":\"000f\"},{\"vlanTagValue\":\"0010\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostSixteenVlanTagsAreAllowed.watch : Watch atMostSixteenVlanTagsAreAllowed where read := sdmValues "at most sixteen vlan tags are allowed"

/-- The tags of vlanTagHandlingInfo should not stand in vlanTagAllowed. -/
abbrev handledVlanTagsShouldNotBeAllowedOnes : Rule (CommonValue "handled vlan tags should not be allowed ones") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := x.type == "DnnConfiguration" && x.value.has "vlanTagAllowed" && x.value.has "vlanTagHandlingInfo"
  demands x := (tagsHandled x).all fun t => (t.values "vlanTag").all fun v => !(tagsAllowed x).any (Json.same v)
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0a1b\"}],\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1c\"},\"vlanTagType\":\"S_VLAN_TAG\"}]}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0a1b\"}],\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1b\"},\"vlanTagType\":\"S_VLAN_TAG\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handledVlanTagsShouldNotBeAllowedOnes.watch : Watch handledVlanTagsShouldNotBeAllowedOnes where read := sdmValues "handled vlan tags should not be allowed ones"

/-- With vlanTagAllowed, vlanTagHandlingInfo has one element only, a tag of the service VLAN. -/
abbrev onlyTheServiceTagIsHandledWithAllowedTags : Rule (CommonValue "only the service tag is handled with allowed tags") where
  sources := [⟨"29.503", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "DnnConfiguration" && x.value.has "vlanTagAllowed" && x.value.has "vlanTagHandlingInfo"
  demands x := (tagsHandled x).length == 1 && (tagsHandled x).all fun t => !t.has "vlanTagType" || textIn t "vlanTagType" == "S_VLAN_TAG"
  respected := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0a1b\"}],\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1c\"},\"vlanTagType\":\"S_VLAN_TAG\"}]}" }
  broken := { type := "DnnConfiguration", value := readJson "{\"pduSessionTypes\":{\"defaultSessionType\":\"ETHERNET\"},\"sscModes\":{\"defaultSscMode\":\"SSC_MODE_1\"},\"vlanTagAllowed\":[{\"vlanTagValue\":\"0a1b\"}],\"vlanTagHandlingInfo\":[{\"vlanTag\":{\"vlanTagValue\":\"0a1c\"},\"vlanTagType\":\"C_VLAN_TAG\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheServiceTagIsHandledWithAllowedTags.watch : Watch onlyTheServiceTagIsHandledWithAllowedTags where read := sdmValues "only the service tag is handled with allowed tags"

/-! ## Identifiers, periods, bit maps and thresholds -/

/-- The identifier of an aerial UE, 3gppUavId, is a GPSI in the form of an external identifier. -/
abbrev uavIdentifierIsAnExternalIdentifier : Rule (CommonValue "uav identifier is an external identifier") where
  sources := [⟨"29.503", "6.1.6.2.78"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "AerialUeSubscriptionInfo" && x.value.has "3gppUavId"
  demands x := (after "extid-" (textIn x.value "3gppUavId")).isSome
  respected := { type := "AerialUeSubscriptionInfo", value := readJson "{\"aerialUeInd\":\"AERIAL_UE_ALLOWED\",\"3gppUavId\":\"extid-uav1@example.com\"}" }
  broken := { type := "AerialUeSubscriptionInfo", value := readJson "{\"aerialUeInd\":\"AERIAL_UE_ALLOWED\",\"3gppUavId\":\"msisdn-33612345678\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uavIdentifierIsAnExternalIdentifier.watch : Watch uavIdentifierIsAnExternalIdentifier where read := sdmValues "uav identifier is an external identifier"

/-- An absolute URI, or a path that starts with one slash. -/
def isResourceReference (s : String) : Bool := (Http.Uri.read s).isSome || (s.toList.head? == some '/' && s.toList[1]? != some '/')
def watchedUris {a : String} (x : CommonValue a) : List String := (x.value.values "monitoredResourceUris").flatMap textsIn

/-- Each URI of monitoredResourceUris is an absolute URI or a path that starts with a slash. -/
abbrev monitoredResourcesAreUrisOrPaths : Rule (CommonValue "monitored resources are uris or paths") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩, ⟨"29.503", "6.1.6.2.31"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NF"]
  applies x := ["SdmSubscription", "SdmSubsModification"].contains x.type && x.value.has "monitoredResourceUris"
  demands x := (watchedUris x).all isResourceReference
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"implicitUnsubscribe\":true}" }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"am-data\"],\"implicitUnsubscribe\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredResourcesAreUrisOrPaths.watch : Watch monitoredResourcesAreUrisOrPaths where read := sdmValues "monitored resources are uris or paths"

/-- The URIs of monitoredResourceUris should have no query parameters: attributes of the subscription such as singleNssai, dnn and plmnId filter the notifications. -/
abbrev monitoredResourcesShouldHaveNoQuery : Rule (CommonValue "monitored resources should have no query") where
  sources := [⟨"29.503", "6.1.6.2.3"⟩]
  strength := .should
  actors := ["AMF", "SMF", "SMSF", "NF"]
  applies x := x.type == "SdmSubscription" && x.value.has "monitoredResourceUris"
  demands x := (watchedUris x).all fun u => !u.toList.contains '?'
  respected := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"/nudm-sdm/v2/imsi-123450000000001/am-data\"],\"implicitUnsubscribe\":true}" }
  broken := { type := "SdmSubscription", value := readJson "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03\",\"callbackReference\":\"https://amf1.example.com/cb\",\"monitoredResourceUris\":[\"/nudm-sdm/v2/imsi-123450000000001/am-data?plmn-id=1\"],\"implicitUnsubscribe\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredResourcesShouldHaveNoQuery.watch : Watch monitoredResourcesShouldHaveNoQuery where read := sdmValues "monitored resources should have no query"

/-- The instant that a date and time writes, in thousandths of a second from the year 0. A fraction counts with its first three digits. -/
def instantOf (s : String) : Option Nat :=
  let cs := s.toList
  let number (from_ count : Nat) : Nat := (decimalNumber ((cs.drop from_).take count)).getD 0
  if !(Json.string s).isDateTime then none else
  let (y, m, d) := (number 0 4, number 5 2, number 8 2)
  let (y', m') := if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)
  let days := 365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + d
  let rest := cs.drop 19
  let fraction := if rest.head? == some '.' then (rest.drop 1).takeWhile Char.isDigit else []
  let zone := if rest.head? == some '.' then (rest.drop 1).dropWhile Char.isDigit else rest
  let shift := 60 * ((decimalNumber ((zone.drop 1).take 2)).getD 0) + (decimalNumber ((zone.drop 4).take 2)).getD 0
  let minutes := (days + 2) * 1440 + number 11 2 * 60 + number 14 2
  let utc := if zone.head? == some '+' then minutes - shift else minutes + shift
  some ((utc * 60 + number 17 2) * 1000 + (decimalNumber ((fraction ++ ['0', '0', '0']).take 3)).getD 0)
example : (instantOf "2026-05-01T10:00:00Z" == instantOf "2026-05-01T12:00:00.000+02:00", (do return (← instantOf "2026-03-01T00:00:00Z") - (← instantOf "2026-02-28T23:59:59Z"))) = (true, some 1000) := by decide +kernel

/-- When a period has a start and an end, the end is later than the start. -/
abbrev validityEndsAfterItsStart : Rule (CommonValue "validity ends after its start") where
  sources := [⟨"29.503", "6.1.6.2.46"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "ValidTimePeriod" && x.value.has "startTime" && x.value.has "endTime"
  demands x := (instantOf (textIn x.value "startTime")).any fun s => (instantOf (textIn x.value "endTime")).any fun e => s < e
  respected := { type := "ValidTimePeriod", value := readJson "{\"startTime\":\"2026-05-01T10:00:00Z\",\"endTime\":\"2026-05-02T10:00:00Z\"}" }
  broken := { type := "ValidTimePeriod", value := readJson "{\"startTime\":\"2026-05-01T10:00:00Z\",\"endTime\":\"2026-05-01T10:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityEndsAfterItsStart.watch : Watch validityEndsAfterItsStart where read := sdmValues "validity ends after its start"

/-- The key for a pair of ports: the port that receives, a colon and the port that sends, each in decimal digits without a zero in front, or a hyphen for one that is absent. -/
def portKey (ports : Json) : String := let side (n : String) : String := if ports.has n then textIn ports n else "-"; side "destinationPort" ++ ":" ++ side "originatorPort"
example : (portKey (readJson "{\"destinationPort\":8000,\"originatorPort\":4000}"), portKey (readJson "{\"destinationPort\":765}")) = ("8000:4000", "765:-") := by decide +kernel

/-- An AppPortId as the key of a map is the text of its two ports (`portKey`). `known`: the key. -/
abbrev portPairIsWrittenAsAKey : Rule (CommonValue "port pair is written as a key") where
  sources := [⟨"29.503", "6.1.6.2.41"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "AppPortId" && !(x.knows "key of the map").isEmpty
  demands x := (x.knows "key of the map").all (· == portKey x.value)
  respected := { type := "AppPortId", value := readJson "{\"destinationPort\":765}", known := [("key of the map", "765:-")] }
  broken := { type := "AppPortId", value := readJson "{\"destinationPort\":765}", known := [("key of the map", "0765:")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def portPairIsWrittenAsAKey.watch : Watch portPairIsWrittenAsAKey where read := sdmValues "port pair is written as a key"

/-- The types of positioning system information, octet by octet from the last octet of the bit map, each row from bit 8 to bit 1. -/
def positioningSibTypes : List (List String) := [
  ["1-1", "1-2", "1-3", "1-4", "1-5", "1-6", "1-7", "1-8"], ["2-1", "2-2", "2-3", "2-4", "2-5", "2-6", "2-7", "2-8"], ["2-9", "2-10", "2-11", "2-12", "2-13", "2-14", "2-15", "2-16"],
  ["2-17", "2-18", "2-19", "2-20", "2-21", "2-22", "2-23", "2-24"], ["6-4", "2-25", "3-1", "4-1", "5-1", "6-1", "6-2", "6-3"], ["1-9", "1-10", "6-5", "6-6", "2-17a", "2-18a", "2-20a", "2-26"],
  ["2-27", "1-11", "1-12", "6-7", "7-1", "7-2", "7-3", "7-4"]]
/-- The octets of the bit map, the last one first. -/
def assistanceOctets {a : String} (x : CommonValue a) : List Nat := ((unbase64 (((textIn x.value "locationAssistanceType").toList.filter (· != '=')).map fun c => if c == '+' then '-' else if c == '/' then '_' else c)).map UInt8.toNat).reverse
def isAssisted {a : String} (x : CommonValue a) (octet place : Nat) : Bool := ((assistanceOctets x).getD octet 0) / 2 ^ (7 - place) % 2 == 1
/-- Whether the bit of this type is set. A bit that the map does not have counts as zero. -/
def sibIsAssisted {a : String} (x : CommonValue a) (sib : String) : Bool := positioningSibTypes.zipIdx.any fun (row, i) => row.zipIdx.any fun (s, k) => s == sib && isAssisted x i k

/-- The bit of each type of positioning system information is 1 exactly when the UE is subscribed to its ciphering keys (`positioningSibTypes`); a bit that is not there counts as 0. `known`: the types of the subscription. -/
abbrev assistanceBitsAreThoseOfTheirType : Rule (CommonValue "assistance bits are those of their type") where
  sources := [⟨"29.503", "6.1.6.2.72"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "LcsBroadcastAssistanceTypesData" && !(x.knows "positioning SIB type of the subscription").isEmpty
  demands x := (positioningSibTypes.flatMap id).all fun s => sibIsAssisted x s == (x.knows "positioning SIB type of the subscription").contains s
  respected := { type := "LcsBroadcastAssistanceTypesData", value := readJson "{\"locationAssistanceType\":\"gIA=\"}", known := [("positioning SIB type of the subscription", "1-1"), ("positioning SIB type of the subscription", "2-1")] }
  broken := { type := "LcsBroadcastAssistanceTypesData", value := readJson "{\"locationAssistanceType\":\"AAE=\"}", known := [("positioning SIB type of the subscription", "1-1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistanceBitsAreThoseOfTheirType.watch : Watch assistanceBitsAreThoseOfTheirType where read := sdmValues "assistance bits are those of their type"

/-- The bits of the map that stand for no type are zero: those before its seven last octets. -/
abbrev assistanceBitsWithoutTypeAreZero : Rule (CommonValue "assistance bits without type are zero") where
  sources := [⟨"29.503", "6.1.6.2.72"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "LcsBroadcastAssistanceTypesData"
  demands x := ((assistanceOctets x).drop positioningSibTypes.length).all (· == 0)
  respected := { type := "LcsBroadcastAssistanceTypesData", value := readJson "{\"locationAssistanceType\":\"gIA=\"}" }
  broken := { type := "LcsBroadcastAssistanceTypesData", value := readJson "{\"locationAssistanceType\":\"AQAAAAAAAIA=\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistanceBitsWithoutTypeAreZero.watch : Watch assistanceBitsWithoutTypeAreZero where read := sdmValues "assistance bits without type are zero"

/-- A level in hundredths, from a text such as `0.5` or `0.50`. -/
def levelOf (s : String) : Option Nat := match cut '.' s with
  | [w, d] => if (w == "0" || w == "1") && charsIn Char.isDigit 1 2 d.toList then some (numberOf w * 100 + numberOf d * (if d.toList.length == 1 then 10 else 1)) else none
  | [w] => if w == "1" then some 100 else none
  | _ => none
/-- The operator at the start of a part of a threshold, and what follows. An operator that is none of the five is taken with all its characters. -/
def splitOperator (s : String) : String × String := (String.ofList (s.toList.takeWhile fun c => !c.isDigit), String.ofList (s.toList.dropWhile fun c => !c.isDigit))
def thresholdOperators : List String := ["=", ">", ">=", "<", "<="]
/-- A threshold as its text gives it: one or two parts around `&`, each an operator, or none, and a level from 0.01 to 1.00. -/
def isThreshold (s : String) : Bool := let l := cut '&' s; 1 ≤ l.length && l.length ≤ 2 && l.all fun p => ("" :: thresholdOperators).contains (splitOperator p).1 && (levelOf (splitOperator p).2).any fun n => 1 ≤ n && n ≤ 100
/-- The level meets the threshold: each part of it. Without an operator, or with an unknown one, it has to be equal. -/
def meetsThreshold (threshold : String) (level : Nat) : Bool := (cut '&' threshold).all fun p => (levelOf (splitOperator p).2).any fun n => match (splitOperator p).1 with
  | ">" => n < level | ">=" => n ≤ level | "<" => level < n | "<=" => level ≤ n | _ => level == n
example : ([">0.2&<0.4", "0.5", ">0.60", "0.005", "=1.01"].map isThreshold, meetsThreshold ">0.2&<0.4" 30, meetsThreshold ">0.2&<0.4" 40) = ([true, true, true, false, false], true, false) := by decide +kernel

/-- A threshold on the confidence or on the accuracy has one or two parts, with `&` between them: each an operator of `thresholdOperators`, or none, and a level from 0.01 to 1.00 with two decimals at most (`isThreshold`). -/
abbrev thresholdsHaveTheirForm : Rule (CommonValue "thresholds have their form") where
  sources := [⟨"29.503", "6.1.6.2.100"⟩]
  strength := .must
  actors := ["AMF", "SMF", "NF"]
  applies x := x.type == "ExpectedUeBehaviourThreshold"
  demands x := (x.value.values "confidenceLevel" ++ x.value.values "accuracyLevel").all fun v => isThreshold (plainText v)
  respected := { type := "ExpectedUeBehaviourThreshold", value := readJson "{\"confidenceLevel\":\">0.20&<0.40\"}" }
  broken := { type := "ExpectedUeBehaviourThreshold", value := readJson "{\"confidenceLevel\":\"1.20\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsHaveTheirForm.watch : Watch thresholdsHaveTheirForm where read := sdmValues "thresholds have their form"

/-- The UDM takes a level as within a threshold when each part of it holds: equal, greater, greater or equal, less, less or equal; without an operator, or with an unknown one, equal (`meetsThreshold`). `known`: the threshold, the level, and whether it was taken as met. -/
abbrev thresholdsAreReadWithTheirOperators : Rule (AmfDeed "thresholds are read with their operators") where
  sources := [⟨"29.503", "6.1.6.2.100"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.deed == "decides whether the expected behaviour meets the threshold of the subscription" && x.done && (x.knows "threshold").any (fun t => (cut '&' t).all fun p => (levelOf (splitOperator p).2).isSome) && (x.knows "level").any fun l => (levelOf l).isSome
  demands x := (x.knows "threshold").all fun t => (x.knows "level").all fun l => (levelOf l).all fun n => x.knows "met" == [if meetsThreshold t n then "true" else "false"]
  respected := { nfType := "UDM", deed := "decides whether the expected behaviour meets the threshold of the subscription", known := [("threshold", ">0.2&<0.4"), ("level", "0.30"), ("met", "true")], done := true }
  broken := { nfType := "UDM", deed := "decides whether the expected behaviour meets the threshold of the subscription", known := [("threshold", ">0.2&<0.4"), ("level", "0.40"), ("met", "true")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsAreReadWithTheirOperators.watch : Watch thresholdsAreReadWithTheirOperators where read := amfDeeds "thresholds are read with their operators"

/-! ## The subjects -/

def slicesOfASubscriptionSubject : Subject where
  title := "5G UDM subscriber data: notes on slices"
  members := [⟨subscriptionHasAtMostSixteenSlices.watch⟩, ⟨slicesWithOwnAuthenticationAreWithheld.watch⟩, ⟨defaultSlicesShareTheirGroups.watch⟩, ⟨eachSliceHasAGroup.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 subscriptionHasAtMostSixteenSlices.respected ++ SmPolicy.courseOfPolicyValue 2 slicesWithOwnAuthenticationAreWithheld.respected ++
    SmPolicy.courseOfPolicyValue 3 defaultSlicesShareTheirGroups.respected ++ SmPolicy.courseOfPolicyValue 4 eachSliceHasAGroup.respected
  together := Or.inr (by decide +kernel)

def listsOfTheSubscriptionSubject : Subject where
  title := "5G UDM subscriber data: notes on lists and maps"
  members := [⟨dynamicRatTypesAreNotRestricted.watch⟩, ⟨dynamicRatTypesMayBeGiven.watch⟩, ⟨dnnsHaveNoOperator.watch⟩, ⟨expectedBehaviourIsGivenOnce.watch⟩, ⟨barringIsTheSameInBothDataSets.watch⟩,
    ⟨sharedDataHoldNothingOfTheirOwnKind.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 dynamicRatTypesAreNotRestricted.respected ++ SmPolicy.courseOfPolicyValue 2 dynamicRatTypesMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 dnnsHaveNoOperator.respected ++ SmPolicy.courseOfPolicyValue 4 expectedBehaviourIsGivenOnce.respected ++
    SmPolicy.courseOfPolicyValue 5 barringIsTheSameInBothDataSets.respected ++ SmPolicy.courseOfPolicyValue 6 sharedDataHoldNothingOfTheirOwnKind.respected
  together := Or.inr (by decide +kernel)

def vlanTagsSubject : Subject where
  title := "5G UDM subscriber data: notes on VLAN tags"
  members := [⟨atMostTwoVlanTagsAreHandled.watch⟩, ⟨atMostSixteenVlanTagsAreAllowed.watch⟩, ⟨handledVlanTagsShouldNotBeAllowedOnes.watch⟩, ⟨onlyTheServiceTagIsHandledWithAllowedTags.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 atMostTwoVlanTagsAreHandled.respected ++ SmPolicy.courseOfPolicyValue 2 atMostSixteenVlanTagsAreAllowed.respected ++
    SmPolicy.courseOfPolicyValue 3 handledVlanTagsShouldNotBeAllowedOnes.respected ++ SmPolicy.courseOfPolicyValue 4 onlyTheServiceTagIsHandledWithAllowedTags.respected
  together := Or.inr (by decide +kernel)

def identifiersAndThresholdsSubject : Subject where
  title := "5G UDM subscriber data: notes on identifiers, periods, bit maps and thresholds"
  members := [⟨uavIdentifierIsAnExternalIdentifier.watch⟩, ⟨monitoredResourcesAreUrisOrPaths.watch⟩, ⟨monitoredResourcesShouldHaveNoQuery.watch⟩, ⟨validityEndsAfterItsStart.watch⟩,
    ⟨portPairIsWrittenAsAKey.watch⟩, ⟨assistanceBitsAreThoseOfTheirType.watch⟩, ⟨assistanceBitsWithoutTypeAreZero.watch⟩, ⟨thresholdsHaveTheirForm.watch⟩, ⟨thresholdsAreReadWithTheirOperators.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 uavIdentifierIsAnExternalIdentifier.respected ++ SmPolicy.courseOfPolicyValue 2 monitoredResourcesAreUrisOrPaths.respected ++
    SmPolicy.courseOfPolicyValue 3 monitoredResourcesShouldHaveNoQuery.respected ++ SmPolicy.courseOfPolicyValue 4 validityEndsAfterItsStart.respected ++
    SmPolicy.courseOfPolicyValue 5 portPairIsWrittenAsAKey.respected ++ SmPolicy.courseOfPolicyValue 6 assistanceBitsAreThoseOfTheirType.respected ++
    SmPolicy.courseOfPolicyValue 7 assistanceBitsWithoutTypeAreZero.respected ++ SmPolicy.courseOfPolicyValue 8 thresholdsHaveTheirForm.respected ++
    courseOfAmfDeed 9 thresholdsAreReadWithTheirOperators.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
