import FiveG.Udm.Service
import FiveG.CommonData.Readings

/-! The simple data types and the enumerations of the service Nudm_SubscriberDataManagement, and the types that are neither objects nor strings (29.503 6.1.6.2, 6.1.6.3): the form of their values, what the values mean, and how shared data meet the individual data of a UE. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.SmPolicy (meaningsIn)

/-! ## Simple types -/

/-- The simple types of Table 6.1.6.3.2-1 with their forms. The form of the charging characteristics stands only in the table, the two patterns and the bounds of a priority also in the OpenAPI file. The patterns stand for the whole string. -/
def sdmSimpleTypes : List (String × CommonForm) := [
  ("DnnIndicator", .flagValue), ("LboRoamingAllowed", .flagValue), ("UeUsageType", .whole none none), ("MpsPriorityIndicator", .flagValue), ("McsPriorityIndicator", .flagValue),
  ("3GppChargingCharacteristics", .such isChargingText), ("MicoAllowed", .flagValue), ("SmsSubscribed", .flagValue), ("SharedDataId", .such isSharedDataId), ("IwkEpsInd", .flagValue),
  ("SecuredPacket", .such isBase64), ("UpuRegInd", .flagValue), ("ExtGroupId", .such isExtGroup), ("NbIoTUePriority", .whole (some 0) (some 255)), ("CodeWord", words), ("AfId", words), ("LcsClientId", words),
  ("SorTransparentContainer", .such isBase64), ("UpuTransparentContainer", .such isBase64), ("SorCmci", .such isBase64), ("SorSnpnSiLs", .such isBase64), ("SorSnpnSi", .such isBase64)]

/-- A value of a simple type of the service has the form of its table (`sdmSimpleTypes`): four hexadecimal digits with capital letters for the charging characteristics, the patterns of the shared data identifier and of the external group identifier, a priority from 0 to 255, and base64 for the secured packet and for the types that carry elements of 24.501. -/
abbrev simpleTypesOfSdmHaveTheirForm : Rule (CommonValue "simple types of sdm have their form") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := sdmSimpleTypes.any (·.1 == x.type)
  demands x := sdmSimpleTypes.any fun (t, f) => t == x.type && kinds.fitsIn 24 f x.value
  respected := { type := "3GppChargingCharacteristics", value := readJson "\"123A\"" }
  broken := { type := "3GppChargingCharacteristics", value := readJson "\"123a\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleTypesOfSdmHaveTheirForm.watch : Watch simpleTypesOfSdmHaveTheirForm where read := sdmValues "simple types of sdm have their form"

/-- The four digits of the charging characteristics write their 16 bits in hexadecimal, with the most significant bits first. `known`: the bits as a decimal number. -/
abbrev chargingCharacteristicsWriteTheirBits : Rule (CommonValue "charging characteristics write their bits") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "3GppChargingCharacteristics" && !(x.knows "charging characteristics").isEmpty
  demands x := (x.knows "charging characteristics").any fun n => hexValue x.text == n
  respected := { type := "3GppChargingCharacteristics", value := readJson "\"123A\"", known := [("charging characteristics", "4666")] }
  broken := { type := "3GppChargingCharacteristics", value := readJson "\"A321\"", known := [("charging characteristics", "4666")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingCharacteristicsWriteTheirBits.watch : Watch chargingCharacteristicsWriteTheirBits where read := sdmValues "charging characteristics write their bits"

/-- What a value of each of these simple types has to be, and where it is defined. -/
def sdmElements : List (String × String × String) := [
  ("SecuredPacket", "the secured packet", "24.501"), ("SorTransparentContainer", "the SOR transparent container from octet 1", "24.501 9.11.3.51"),
  ("UpuTransparentContainer", "the UE parameters update transparent container from octet 1", "24.501 9.11.3.53A"), ("SorCmci", "the SOR-CMCI from octet 1", "24.501 9.11.3.51"),
  ("SorSnpnSiLs", "the SOR-SNPN-SI-LS from octet 1", "24.501 9.11.3.51"), ("SorSnpnSi", "the SOR-SNPN-SI from octet 1", "24.501 9.11.3.51"), ("UeUsageType", "the usage characteristics of the UE", "29.503 6.1.6.3.2"),
  ("NbIoTUePriority", "the priority of the UE in NB-IoT, lower for a higher priority", "23.501 5.31.17"), ("CodeWord", "the code word", "23.273 5.4.2.2.3"), ("AfId", "the identifier of the AF", "23.273 5.4.2.2.3"),
  ("LcsClientId", "the identifier of the LCS client", "23.273 5.4.2.2.3"), ("ExtGroupId", "the external identifier of the group", "29.503 6.1.6.3.2"), ("SharedDataId", "the identifier of the shared data", "29.503 6.1.6.3.2")]

/-- A value of a simple type that carries an element of 24.501 has the octets of this element in base64, and any other one has the identifier, the word or the number that its type names (`sdmElements`). `known`: under the name of the element, the text of the value. -/
abbrev elementsOfSdmAreThoseOfTheirType : Rule (CommonValue "elements of sdm are those of their type") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := sdmElements.any fun (t, n, _) => t == x.type && !(x.knows n).isEmpty
  demands x := sdmElements.any fun (t, n, _) => t == x.type && (x.knows n).contains x.text
  respected := { type := "SorCmci", value := readJson "\"AAEC\"", known := [("the SOR-CMCI from octet 1", "AAEC")] }
  broken := { type := "SorCmci", value := readJson "\"AAED\"", known := [("the SOR-CMCI from octet 1", "AAEC")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsOfSdmAreThoseOfTheirType.watch : Watch elementsOfSdmAreThoseOfTheirType where read := sdmValues "elements of sdm are those of their type"

/-- The identifier of shared data starts with the country code and the network code of the home network, then a hyphen. `known`: these digits. -/
abbrev sharedDataIdentifiersStartWithTheHomeNetwork : Rule (CommonValue "shared data identifiers start with the home network") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.type == "SharedDataId" && !(x.knows "digits of the home network").isEmpty
  demands x := (x.knows "digits of the home network").any fun n => (after (n ++ "-") x.text).isSome
  respected := { type := "SharedDataId", value := readJson "\"12345-gold\"", known := [("digits of the home network", "12345")] }
  broken := { type := "SharedDataId", value := readJson "\"20801-gold\"", known := [("digits of the home network", "12345")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataIdentifiersStartWithTheHomeNetwork.watch : Watch sharedDataIdentifiersStartWithTheHomeNetwork where read := sdmValues "shared data identifiers start with the home network"

/-- No two pieces of shared data have the same identifier, in this network or in another one. -/
abbrev sharedDataIdentifiersAreUnique : Rule (AmfDeed "shared data identifiers are unique") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.deed == "gives two pieces of shared data the same identifier"
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "gives two pieces of shared data the same identifier", done := false }
  broken := { nfType := "UDM", deed := "gives two pieces of shared data the same identifier", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataIdentifiersAreUnique.watch : Watch sharedDataIdentifiersAreUnique where read := amfDeeds "shared data identifiers are unique"

/-- The network functions that offer or use the service support its simple data types (`sdmSimpleTypes`). `about`: the type. -/
abbrev simpleTypesOfSdmAreSupported : Rule (AmfDeed "simple types of sdm are supported") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM", "NF"]
  applies x := x.isNf && x.deed == "supports a simple data type of Nudm_SDM" && sdmSimpleTypes.any (·.1 == x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports a simple data type of Nudm_SDM", about := "NbIoTUePriority", done := true }
  broken := { nfType := "UDM", deed := "supports a simple data type of Nudm_SDM", about := "NbIoTUePriority", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleTypesOfSdmAreSupported.watch : Watch simpleTypesOfSdmAreSupported where read := amfDeeds "simple types of sdm are supported"

/-- The simple types that are true or false, with what each value says. -/
def sdmFlagMeanings : List PolicyMeaning := [
  ⟨"DnnIndicator", "", "true", "the DNN is the default one", false⟩, ⟨"DnnIndicator", "", "false", "the DNN is not the default one", false⟩,
  ⟨"LboRoamingAllowed", "", "true", "local breakout is allowed when the UE roams", false⟩, ⟨"LboRoamingAllowed", "", "false", "local breakout is not allowed when the UE roams", false⟩,
  ⟨"MpsPriorityIndicator", "", "true", "the UE is subscribed to the multimedia priority service", false⟩, ⟨"MpsPriorityIndicator", "", "false", "the UE is not subscribed to the multimedia priority service", false⟩,
  ⟨"McsPriorityIndicator", "", "true", "the UE is subscribed to the mission critical service", false⟩, ⟨"McsPriorityIndicator", "", "false", "the UE is not subscribed to the mission critical service", false⟩,
  ⟨"MicoAllowed", "", "true", "MICO mode is allowed for the UE", false⟩, ⟨"MicoAllowed", "", "false", "MICO mode is not allowed for the UE", false⟩,
  ⟨"SmsSubscribed", "", "true", "the subscription allows SMS over NAS", false⟩, ⟨"SmsSubscribed", "", "false", "the subscription does not allow SMS over NAS", false⟩,
  ⟨"IwkEpsInd", "", "true", "interworking with EPS and with EPC or ePDG is supported", false⟩, ⟨"IwkEpsInd", "", "false", "interworking with EPS and with EPC or ePDG is not supported", false⟩,
  ⟨"UpuRegInd", "", "true", "the UE has to register again after the update of its parameters", false⟩]

/-- The sender who wants to say something with a simple type that is true or false writes the value that means it (`sdmFlagMeanings`). -/
abbrev flagsOfSdmTypesAreWrittenWithTheirMeaning : Rule (CommonValue "flags of sdm types are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn sdmFlagMeanings x).isEmpty
  demands x := saysWhatIsWanted sdmFlagMeanings x
  respected := { type := "MicoAllowed", value := readJson "true", known := [("meaning", "MICO mode is allowed for the UE")] }
  broken := { type := "MicoAllowed", value := readJson "false", known := [("meaning", "MICO mode is allowed for the UE")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSdmTypesAreWrittenWithTheirMeaning.watch : Watch flagsOfSdmTypesAreWrittenWithTheirMeaning where read := sdmValues "flags of sdm types are written with their meaning"

/-- The receiver takes from a simple type that is true or false what the table says (`sdmFlagMeanings`). -/
abbrev flagsOfSdmTypesAreReadWithTheirMeaning : Rule (CommonConclusion "flags of sdm types are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := !(meaningsRead sdmFlagMeanings x).isEmpty
  demands x := (meaningsRead sdmFlagMeanings x).any fun m => x.result == m.says
  respected := { type := "MicoAllowed", value := readJson "true", result := "MICO mode is allowed for the UE" }
  broken := { type := "MicoAllowed", value := readJson "true", result := "MICO mode is not allowed for the UE" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfSdmTypesAreReadWithTheirMeaning.watch : Watch flagsOfSdmTypesAreReadWithTheirMeaning where read := commonConclusions "flags of sdm types are read with their meaning"

/-- A value of a type that is a list or one of several kinds has the kind and the number of elements of its table (`sdmKinds`): two data set names at least, a list of steering information or one secured packet, a whole number or a string as the index of IP addresses, the session management data of each slice or the extended ones, and the data sets of the UE or a list of shared data as the report at once. -/
abbrev typesWithAlternativesHaveTheirForm : Rule (CommonValue "types with alternatives have their form") where
  sources := [⟨"29.503", "6.1.6.2.30"⟩, ⟨"29.503", "6.1.6.2.73"⟩, ⟨"29.503", "6.1.6.2.77"⟩, ⟨"29.503", "6.1.6.2.79"⟩, ⟨"29.503", "6.1.6.2.83"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := ["SteeringContainer", "DatasetNames", "IpIndex", "SmSubsData", "ImmediateReport"].contains x.type
  demands x := kinds.fitsType x.type x.value
  respected := { type := "DatasetNames", value := readJson "[\"AM\",\"SM\"]" }
  broken := { type := "DatasetNames", value := readJson "[\"AM\"]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesWithAlternativesHaveTheirForm.watch : Watch typesWithAlternativesHaveTheirForm where read := sdmValues "types with alternatives have their form"

/-- The lists whose elements are all different: the type and the attribute, none for the type itself. For the names of data sets and the identifiers of shared data the OpenAPI file says it. -/
def listsWithoutDoubles : List (String × String) := [("DatasetNames", ""), ("AccessAndMobilitySubscriptionData", "ratRestrictions"), ("AccessAndMobilitySubscriptionData", "splmnRatUsageControl"), ("AccessAndMobilitySubscriptionData", "primaryRatRestrictions"), ("AccessAndMobilitySubscriptionData", "secondaryRatRestrictions"), ("AccessAndMobilitySubscriptionData", "allowedRATs"), ("PlmnRestriction", "ratRestrictions"), ("PlmnRestriction", "primaryRatRestrictions"), ("PlmnRestriction", "secondaryRatRestrictions"), ("SharedDataIds", "")]

/-- The elements of the list in this place of the value. -/
def elementsAt {a : String} (x : CommonValue a) (field : String) : List Json := if field == "" then x.value.items else (x.value.values field).flatMap Json.items

/-- No element comes twice in a list of restricted or allowed RAT types, in the names of data sets that are asked for, or in the identifiers of shared data that are asked for (`listsWithoutDoubles`). -/
abbrev listsOfSdmHaveNoDoubles : Rule (CommonValue "lists of sdm have no doubles") where
  sources := [⟨"29.503", "6.1.6.2.4"⟩, ⟨"29.503", "6.1.6.2.73"⟩, ⟨"29.503", "6.1.6.2.74"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := listsWithoutDoubles.any fun (t, n) => t == x.type && !(elementsAt x n).isEmpty
  demands x := listsWithoutDoubles.all fun (t, n) => t != x.type || ((elementsAt x n).map plainText).eraseDups.length == (elementsAt x n).length
  respected := { type := "DatasetNames", value := readJson "[\"AM\",\"SM\"]" }
  broken := { type := "DatasetNames", value := readJson "[\"AM\",\"AM\"]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsOfSdmHaveNoDoubles.watch : Watch listsOfSdmHaveNoDoubles where read := sdmValues "lists of sdm have no doubles"

/-! ## Enumerations -/

/-- The enumerations on data sets, consents, slices, sessions and UEs. -/
def subscriptionEnumerationsOfSdm : List CommonEnumeration := [
  ⟨"DataSetName", "6.1.6.3.3", [
    ("AM", "the access and mobility data"), ("SMF_SEL", "the SMF selection data"), ("UEC_SMF", "the context of the UE in the SMF"), ("UEC_SMSF", "the context of the UE in the SMSF"),
    ("SMS_SUB", "the SMS data"), ("SM", "the session management data"), ("TRACE", "the trace data"), ("SMS_MNG", "the SMS management data"), ("LCS_PRIVACY", "the privacy data for location services"),
    ("LCS_MO", "the data for location requests by the UE"), ("LCS_SUB", "the location services data"), ("UEC_AMF", "the context of the UE in the AMF"), ("V2X", "the V2X data"),
    ("LCS_BCA", "the broadcast assistance data for location services"), ("PROSE", "the ProSe data"), ("UC", "the consent of the user"), ("MBS", "the 5MBS data"), ("A2X", "the A2X data"),
    ("RANGINGSL_PRIVACY", "the privacy data for ranging and sidelink positioning")]⟩,
  ⟨"PduSessionContinuityInd", "6.1.6.3.7", [
    ("MAINTAIN_PDUSESSION", "the PDU session is kept"), ("RECONNECT_PDUSESSION", "the PDU session is ended, and the UE is asked to activate it again"),
    ("RELEASE_PDUSESSION", "the PDU session is ended, and the UE is not asked to activate it again")]⟩,
  ⟨"OperationMode", "6.1.6.3.12", [
    ("WB_S1", "E-UTRAN with EPC"), ("NB_S1", "NB-IoT with EPC"), ("WB_N1", "E-UTRAN with 5GC"), ("NB_N1", "NB-IoT with 5GC"), ("NR_N1", "NR with 5GC"),
    ("NR_N1_REDCAP", "NR with 5GC for a RedCap UE"), ("NR_N1_EREDCAP", "NR with 5GC for an eRedCap UE")]⟩,
  ⟨"SorUpdateIndicator", "6.1.6.3.13", [
    ("INITIAL_REGISTRATION", "the initial registration"), ("EMERGENCY_REGISTRATION", "the emergency registration")]⟩,
  ⟨"MdtUserConsent", "6.1.6.3.15", [
    ("CONSENT_GIVEN", "the user agrees to the activation of MDT"), ("CONSENT_NOT_GIVEN", "the user does not agree to the activation of MDT")]⟩,
  ⟨"GpsiType", "6.1.6.3.17", [
    ("MSISDN", "the GPSI is an MSISDN"), ("EXT_ID", "the GPSI is an external identifier"), ("EXT_GROUP_ID", "the GPSI is an external identifier of a group")]⟩,
  ⟨"AerialUeIndication", "6.1.6.3.18", [
    ("AERIAL_UE_ALLOWED", "the UE may use the aerial service"), ("AERIAL_UE_NOT_ALLOWED", "the UE must not use the aerial service")]⟩,
  ⟨"UcPurpose", "6.1.6.3.20", [
    ("ANALYTICS", "consent for analytics"), ("MODEL_TRAINING", "consent for the training of models and for watching how well they do"),
    ("NW_CAP_EXPOSURE", "consent for the exposure of network capabilities"), ("EDGEAPP_UE_LOCATION", "consent for an edge application server to fetch the location of the UE"),
    ("ENERGY", "consent for the collection and use of information on energy")]⟩,
  ⟨"UserConsent", "6.1.6.3.21", [
    ("CONSENT_NOT_GIVEN", "the user does not agree"), ("CONSENT_GIVEN", "the user agrees")]⟩,
  ⟨"NsacAdmissionMode", "6.1.6.3.22", [
    ("VPLMN_ADMISSION", "the visited network controls the admission"), ("VPLMN_WITH_HPLMN_ASSISTANCE", "the visited network controls the admission with the help of the home network"),
    ("HPLMN_ADMISSION", "the home network controls the admission")]⟩,
  ⟨"ExpectedUeBehaviourDataset", "6.1.6.3.29", [
    ("STATIONARY_INDICATION", "whether the UE stays in place or moves"), ("COMMUNICATION_DURATION_TIME", "how long the UE stays connected to send data"),
    ("PERIODIC_TIME", "the interval of periodic communication"), ("SCHEDULED_COMMUNICATION_TIME", "the time and the days at which the UE can communicate"),
    ("SCHEDULED_COMMUNICATION_TYPE", "the type of scheduled communication"), ("EXPECTED_UMTS", "the movement that is expected of the UE"),
    ("TRAFFIC_PROFILE", "whether one, two or many packets are sent at a time"), ("BATTERY_INDICATION", "the kinds of power supply of the UE"),
    ("EXPECTED_INACTIVITY_TIME", "the time without traffic of the application that is expected of a PDU session")]⟩,
  ⟨"RecurType", "6.1.6.3.31", [
    ("DAILY", "every day"), ("WEEKLY", "every week"), ("MONTHLY_BY_DATE", "every month on dates"), ("MONTHLY_BY_DAY", "every month on days of the week"), ("YEARLY", "every year"),
    ("WEEKDAYS_ONLY", "on working days only"), ("WEEKENDS_ONLY", "on weekends only")]⟩,
  ⟨"VlanTagType", "6.1.6.3.34", [
    ("C_VLAN_TAG", "the tag of the customer VLAN"), ("S_VLAN_TAG", "the tag of the service VLAN")]⟩]

/-- The sender who wants to say something with an enumeration on data sets, consents, slices, sessions and UEs writes the value that means it (`(meaningsIn subscriptionEnumerationsOfSdm)`). -/
abbrev valuesOfSubscriptionEnumerationsAreWrittenWithTheirMeaning : Rule (CommonValue "values of subscription enumerations are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.3"⟩, ⟨"29.503", "6.1.6.3.7"⟩, ⟨"29.503", "6.1.6.3.12"⟩, ⟨"29.503", "6.1.6.3.13"⟩, ⟨"29.503", "6.1.6.3.15"⟩, ⟨"29.503", "6.1.6.3.17"⟩, ⟨"29.503", "6.1.6.3.18"⟩,
    ⟨"29.503", "6.1.6.3.20"⟩, ⟨"29.503", "6.1.6.3.21"⟩, ⟨"29.503", "6.1.6.3.22"⟩, ⟨"29.503", "6.1.6.3.29"⟩, ⟨"29.503", "6.1.6.3.31"⟩, ⟨"29.503", "6.1.6.3.34"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn (meaningsIn subscriptionEnumerationsOfSdm) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn subscriptionEnumerationsOfSdm) x
  respected := { type := "UserConsent", value := readJson "\"CONSENT_GIVEN\"", known := [("meaning", "the user agrees")] }
  broken := { type := "UserConsent", value := readJson "\"CONSENT_NOT_GIVEN\"", known := [("meaning", "the user agrees")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSubscriptionEnumerationsAreWrittenWithTheirMeaning.watch : Watch valuesOfSubscriptionEnumerationsAreWrittenWithTheirMeaning where read := sdmValues "values of subscription enumerations are written with their meaning"

/-- The receiver takes from an enumeration on data sets, consents, slices, sessions and UEs what the table says (`(meaningsIn subscriptionEnumerationsOfSdm)`). -/
abbrev valuesOfSubscriptionEnumerationsAreReadWithTheirMeaning : Rule (CommonConclusion "values of subscription enumerations are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.3"⟩, ⟨"29.503", "6.1.6.3.7"⟩, ⟨"29.503", "6.1.6.3.12"⟩, ⟨"29.503", "6.1.6.3.13"⟩, ⟨"29.503", "6.1.6.3.15"⟩, ⟨"29.503", "6.1.6.3.17"⟩, ⟨"29.503", "6.1.6.3.18"⟩,
    ⟨"29.503", "6.1.6.3.20"⟩, ⟨"29.503", "6.1.6.3.21"⟩, ⟨"29.503", "6.1.6.3.22"⟩, ⟨"29.503", "6.1.6.3.29"⟩, ⟨"29.503", "6.1.6.3.31"⟩, ⟨"29.503", "6.1.6.3.34"⟩]
  strength := .must
  actors := ["NF"]
  applies x := !(meaningsRead (meaningsIn subscriptionEnumerationsOfSdm) x).isEmpty
  demands x := (meaningsRead (meaningsIn subscriptionEnumerationsOfSdm) x).any fun m => x.result == m.says
  respected := { type := "UserConsent", value := readJson "\"CONSENT_GIVEN\"", result := "the user agrees" }
  broken := { type := "UserConsent", value := readJson "\"CONSENT_GIVEN\"", result := "the user does not agree" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfSubscriptionEnumerationsAreReadWithTheirMeaning.watch : Watch valuesOfSubscriptionEnumerationsAreReadWithTheirMeaning where read := commonConclusions "values of subscription enumerations are read with their meaning"

/-- The enumerations on location services, ranging and sidelink positioning. -/
def locationEnumerationsOfSdm : List CommonEnumeration := [
  ⟨"LocationPrivacyInd", "6.1.6.3.8", [
    ("LOCATION_DISALLOWED", "the location of the UE is not allowed"), ("LOCATION_ALLOWED", "the location of the UE is allowed")]⟩,
  ⟨"PrivacyCheckRelatedAction", "6.1.6.3.9", [
    ("LOCATION_NOT_ALLOWED", "the location is not allowed"), ("LOCATION_ALLOWED_WITH_NOTIFICATION", "the location is allowed, and the UE is notified"),
    ("LOCATION_ALLOWED_WITHOUT_NOTIFICATION", "the location is allowed, and the UE is not notified"),
    ("LOCATION_ALLOWED_WITHOUT_RESPONSE", "the UE is notified and asked, and the location is allowed if it does not answer"),
    ("LOCATION_RESTRICTED_WITHOUT_RESPONSE", "the UE is notified and asked, and the location is refused if it does not answer")]⟩,
  ⟨"LcsClientClass", "6.1.6.3.10", [
    ("BROADCAST_SERVICE", "a client that broadcasts information related to location"), ("OM_IN_HPLMN", "a client for operation and maintenance in the home network"),
    ("OM_IN_VPLMN", "a client for operation and maintenance in the visited network"), ("ANONYMOUS_LOCATION_SERVICE", "a client that records locations without names"),
    ("SPECIFIC_SERVICE", "a client that supports a service of the UE"), ("NWDAF_IN_HPLMN", "an NWDAF of the home network"), ("NWDAF_IN_VPLMN", "an NWDAF of the visited network")]⟩,
  ⟨"LcsMoServiceClass", "6.1.6.3.11", [
    ("BASIC_SELF_LOCATION", "the UE asks for its own location"), ("AUTONOMOUS_SELF_LOCATION", "the UE asks for assistance data to find its location"),
    ("TRANSFER_TO_THIRD_PARTY", "the UE asks to send its location to another client")]⟩,
  ⟨"CodeWordInd", "6.1.6.3.14", [
    ("CODEWORD_CHECK_IN_UE", "the UE has to check the code word"), ("CODEWORD_CHECK_IN_GMLC", "the GMLC has to check one or more code words")]⟩,
  ⟨"PruInd", "6.1.6.3.23", [
    ("NON_PRU", "the UE must not be a positioning reference unit"), ("STATIONARY_PRU", "the UE may be a positioning reference unit that stays in place"),
    ("NON_STATIONARY_PRU", "the UE may be a positioning reference unit that moves")]⟩,
  ⟨"AreaUsageInd", "6.1.6.3.24", [
    ("INSIDE_REPORTING", "the UE may send the event report while it is inside the expected area"), ("OUTSIDE_REPORTING", "the UE may send the event report while it is outside the expected area")]⟩,
  ⟨"UpLocRepIndAf", "6.1.6.3.30", [
    ("USER_PLANE_REPORT_ALLOWED", "the UE may report location events over the user plane to a client or an AF"),
    ("USER_PLANE_REPORT_NOT_ALLOWED", "the UE must not report location events over the user plane to a client or an AF")]⟩,
  ⟨"RangingSlPosAllowed", "6.1.6.3.28", [
    ("PC5", "the user may use ranging and sidelink positioning over PC5 in the network"),
    ("ANNOUNCE", "the user may announce in the network, with discovery model A for ranging and sidelink positioning"),
    ("MONITOR", "the user may monitor in the network, with discovery model A for ranging and sidelink positioning"),
    ("DISCOVERER", "the user may be a discoverer in the network, with discovery model B for ranging and sidelink positioning"),
    ("DISCOVEREE", "the user may be a discoveree in the network, with discovery model B for ranging and sidelink positioning"), ("LOCATED_UE", "the user may be a located UE"),
    ("SL_SERVER_UE", "the user may be a sidelink positioning server UE"), ("SL_CLIENT_UE", "the user may be a sidelink positioning client UE")]⟩,
  ⟨"RangingSlPrivacyInd", "6.1.6.3.32", [
    ("RANGINGSL_DISALLOWED", "ranging and sidelink positioning of the UE is not allowed"), ("RANGINGSL_ALLOWED", "ranging and sidelink positioning of the UE is allowed")]⟩,
  ⟨"RangingSlPrivacyCheckRelatedAction", "6.1.6.3.33", [
    ("RANGINGSL_NOT_ALLOWED", "ranging and sidelink positioning is not allowed"), ("RANGINGSL_ALLOWED_WITH_NOTIFICATION", "ranging and sidelink positioning is allowed, and the UE is notified"),
    ("RANGINGSL_ALLOWED_WITHOUT_NOTIFICATION", "ranging and sidelink positioning is allowed, and the UE is not notified"),
    ("RANGINGSL_ALLOWED_WITHOUT_RESPONSE", "the UE is notified and asked, and ranging and sidelink positioning is allowed if it does not answer"),
    ("RANGINGSL_RESTRICTED_WITHOUT_RESPONSE", "the UE is notified and asked, and ranging and sidelink positioning is refused if it does not answer")]⟩]

/-- The sender who wants to say something with an enumeration on location services, ranging and sidelink positioning writes the value that means it (`(meaningsIn locationEnumerationsOfSdm)`). -/
abbrev valuesOfLocationEnumerationsAreWrittenWithTheirMeaning : Rule (CommonValue "values of location enumerations are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.8"⟩, ⟨"29.503", "6.1.6.3.9"⟩, ⟨"29.503", "6.1.6.3.10"⟩, ⟨"29.503", "6.1.6.3.11"⟩, ⟨"29.503", "6.1.6.3.14"⟩, ⟨"29.503", "6.1.6.3.23"⟩, ⟨"29.503", "6.1.6.3.24"⟩,
    ⟨"29.503", "6.1.6.3.28"⟩, ⟨"29.503", "6.1.6.3.30"⟩, ⟨"29.503", "6.1.6.3.32"⟩, ⟨"29.503", "6.1.6.3.33"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn (meaningsIn locationEnumerationsOfSdm) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn locationEnumerationsOfSdm) x
  respected := { type := "LocationPrivacyInd", value := readJson "\"LOCATION_ALLOWED\"", known := [("meaning", "the location of the UE is allowed")] }
  broken := { type := "LocationPrivacyInd", value := readJson "\"LOCATION_DISALLOWED\"", known := [("meaning", "the location of the UE is allowed")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLocationEnumerationsAreWrittenWithTheirMeaning.watch : Watch valuesOfLocationEnumerationsAreWrittenWithTheirMeaning where read := sdmValues "values of location enumerations are written with their meaning"

/-- The receiver takes from an enumeration on location services, ranging and sidelink positioning what the table says (`(meaningsIn locationEnumerationsOfSdm)`). -/
abbrev valuesOfLocationEnumerationsAreReadWithTheirMeaning : Rule (CommonConclusion "values of location enumerations are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.8"⟩, ⟨"29.503", "6.1.6.3.9"⟩, ⟨"29.503", "6.1.6.3.10"⟩, ⟨"29.503", "6.1.6.3.11"⟩, ⟨"29.503", "6.1.6.3.14"⟩, ⟨"29.503", "6.1.6.3.23"⟩, ⟨"29.503", "6.1.6.3.24"⟩,
    ⟨"29.503", "6.1.6.3.28"⟩, ⟨"29.503", "6.1.6.3.30"⟩, ⟨"29.503", "6.1.6.3.32"⟩, ⟨"29.503", "6.1.6.3.33"⟩]
  strength := .must
  actors := ["NF"]
  applies x := !(meaningsRead (meaningsIn locationEnumerationsOfSdm) x).isEmpty
  demands x := (meaningsRead (meaningsIn locationEnumerationsOfSdm) x).any fun m => x.result == m.says
  respected := { type := "LocationPrivacyInd", value := readJson "\"LOCATION_ALLOWED\"", result := "the location of the UE is allowed" }
  broken := { type := "LocationPrivacyInd", value := readJson "\"LOCATION_ALLOWED\"", result := "the location of the UE is not allowed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfLocationEnumerationsAreReadWithTheirMeaning.watch : Watch valuesOfLocationEnumerationsAreReadWithTheirMeaning where read := commonConclusions "values of location enumerations are read with their meaning"

/-- The ProSe direct services that a user may use in a network. The table has LAYER2_REMOTE where the OpenAPI file has LAYER3_REMOTE: both are here, each with the meaning of its name. -/
def proseEnumerationsOfSdm : List CommonEnumeration := [
  ⟨"ProseDirectAllowed", "6.1.6.3.19", [
    ("ANNOUNCE", "the user may announce in the network for open direct discovery with model A"), ("MONITOR", "the user may monitor in the network for open direct discovery with model A"),
    ("RESTRICTD_ANNOUNCE", "the user may announce in the network for restricted direct discovery with model A"),
    ("RESTRICTD_MONITOR", "the user may monitor in the network for restricted direct discovery with model A"),
    ("DISCOVERER", "the user may be a discoverer in the network for restricted direct discovery with model B"),
    ("DISCOVEREE", "the user may be a discoveree in the network for restricted direct discovery with model B"),
    ("BROADCAST", "the user may use direct communication over NR PC5 in broadcast mode in the network"),
    ("GROUPCAST", "the user may use direct communication over NR PC5 in groupcast mode in the network"),
    ("UNICAST", "the user may use direct communication over NR PC5 in unicast mode in the network"), ("LAYER2_RELAY", "the user may be a layer-2 relay between UE and network"),
    ("LAYER3_RELAY", "the user may be a layer-3 relay between UE and network"), ("LAYER2_REMOTE", "the user may be a layer-2 remote UE"), ("LAYER3_REMOTE", "the user may be a layer-3 remote UE"),
    ("LAYER2_UE_RELAY", "the user may be a layer-2 relay between UEs"), ("LAYER3_UE_RELAY", "the user may be a layer-3 relay between UEs"), ("LAYER2_END", "the user may be a layer-2 end UE"),
    ("LAYER3_END", "the user may be a layer-3 end UE"), ("LAYER2_RELAY_INTERMEDIATE", "the user may be a layer-2 intermediate relay between UE and network"),
    ("LAYER3_RELAY_INTERMEDIATE", "the user may be a layer-3 intermediate relay between UE and network"),
    ("LAYER2_RELAY_MULTI_HOP", "the user may be a layer-2 relay between UE and network over several hops"),
    ("LAYER3_RELAY_MULTI_HOP", "the user may be a layer-3 relay between UE and network over several hops"),
    ("LAYER3_UE_RELAY_MULTI_HOP", "the user may be a layer-3 relay between UEs over several hops"), ("LAYER3_END_MULTI_HOP", "the user may be a layer-3 end UE over several hops"),
    ("LAYER2_REMOTE_MULTI_HOP", "the user may be a layer-2 remote UE over several hops")]⟩]

/-- The sender who wants to say something with the enumeration of the ProSe direct services writes the value that means it (`(meaningsIn proseEnumerationsOfSdm)`). -/
abbrev valuesOfProseEnumerationsAreWrittenWithTheirMeaning : Rule (CommonValue "values of prose enumerations are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.19"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn (meaningsIn proseEnumerationsOfSdm) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn proseEnumerationsOfSdm) x
  respected := { type := "ProseDirectAllowed", value := readJson "\"UNICAST\"", known := [("meaning", "the user may use direct communication over NR PC5 in unicast mode in the network")] }
  broken := { type := "ProseDirectAllowed", value := readJson "\"BROADCAST\"", known := [("meaning", "the user may use direct communication over NR PC5 in unicast mode in the network")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfProseEnumerationsAreWrittenWithTheirMeaning.watch : Watch valuesOfProseEnumerationsAreWrittenWithTheirMeaning where read := sdmValues "values of prose enumerations are written with their meaning"

/-- The receiver takes from the enumeration of the ProSe direct services what the table says (`(meaningsIn proseEnumerationsOfSdm)`). -/
abbrev valuesOfProseEnumerationsAreReadWithTheirMeaning : Rule (CommonConclusion "values of prose enumerations are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.19"⟩]
  strength := .must
  actors := ["NF"]
  applies x := !(meaningsRead (meaningsIn proseEnumerationsOfSdm) x).isEmpty
  demands x := (meaningsRead (meaningsIn proseEnumerationsOfSdm) x).any fun m => x.result == m.says
  respected := { type := "ProseDirectAllowed", value := readJson "\"UNICAST\"", result := "the user may use direct communication over NR PC5 in unicast mode in the network" }
  broken := { type := "ProseDirectAllowed", value := readJson "\"UNICAST\"", result := "the user may use direct communication over NR PC5 in broadcast mode in the network" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfProseEnumerationsAreReadWithTheirMeaning.watch : Watch valuesOfProseEnumerationsAreReadWithTheirMeaning where read := commonConclusions "values of prose enumerations are read with their meaning"

/-- How a shared attribute meets the individual one. -/
def treatmentEnumerationsOfSdm : List CommonEnumeration := [
  ⟨"SharedDataTreatmentInstruction", "6.1.6.3.16", [
    ("USE_IF_NO_CLASH", "the shared value counts when there is no individual one, and the individual value counts otherwise"),
    ("OVERWRITE", "the shared value counts in any case, and without one the attribute is absent"), ("MAX", "the higher of the two values counts, and the shared one without an individual one"),
    ("MIN", "the lower of the two values counts, and the shared one without an individual one")]⟩]

/-- The sender who wants to say something with an instruction on the treatment of shared data writes the value that means it (`(meaningsIn treatmentEnumerationsOfSdm)`). -/
abbrev valuesOfTreatmentInstructionsAreWrittenWithTheirMeaning : Rule (CommonValue "values of treatment instructions are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.16"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := !(meantIn (meaningsIn treatmentEnumerationsOfSdm) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn treatmentEnumerationsOfSdm) x
  respected := { type := "SharedDataTreatmentInstruction", value := readJson "\"MAX\"", known := [("meaning", "the higher of the two values counts, and the shared one without an individual one")] }
  broken := { type := "SharedDataTreatmentInstruction", value := readJson "\"MIN\"", known := [("meaning", "the higher of the two values counts, and the shared one without an individual one")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfTreatmentInstructionsAreWrittenWithTheirMeaning.watch : Watch valuesOfTreatmentInstructionsAreWrittenWithTheirMeaning where read := sdmValues "values of treatment instructions are written with their meaning"

/-- The receiver takes from an instruction on the treatment of shared data what the table says (`(meaningsIn treatmentEnumerationsOfSdm)`). -/
abbrev valuesOfTreatmentInstructionsAreReadWithTheirMeaning : Rule (CommonConclusion "values of treatment instructions are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.3.16"⟩]
  strength := .must
  actors := ["NF"]
  applies x := !(meaningsRead (meaningsIn treatmentEnumerationsOfSdm) x).isEmpty
  demands x := (meaningsRead (meaningsIn treatmentEnumerationsOfSdm) x).any fun m => x.result == m.says
  respected := { type := "SharedDataTreatmentInstruction", value := readJson "\"MAX\"", result := "the higher of the two values counts, and the shared one without an individual one" }
  broken := { type := "SharedDataTreatmentInstruction", value := readJson "\"MAX\"", result := "the lower of the two values counts, and the shared one without an individual one" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfTreatmentInstructionsAreReadWithTheirMeaning.watch : Watch valuesOfTreatmentInstructionsAreReadWithTheirMeaning where read := commonConclusions "values of treatment instructions are read with their meaning"

/-- The value that counts for the UE, from the individual value and the shared one, each as a text and absent when its attribute is. Without an instruction the individual value counts when there is one. `none` when the instruction compares what is no number.
From: 29.503 6.1.6.2.27, 29.503 6.1.6.3.16 -/
def treatedValue (instruction : String) (own shared : Option String) : Option (Option String) :=
  let pick (higher : Bool) : Option (Option String) := match own, shared with
    | none, s => some s
    | o, none => some o
    | some o, some s => (decimalNumber o.toList).bind fun a => (decimalNumber s.toList).map fun b => some (if (b < a) == higher then o else s)
  match instruction with
  | "OVERWRITE" => some shared
  | "MAX" => pick true
  | "MIN" => pick false
  | _ => some (own.orElse fun _ => shared)
example : (treatedValue "MAX" (some "7") (some "12"), treatedValue "MIN" (some "7") (some "12"), treatedValue "OVERWRITE" (some "7") none, treatedValue "" none (some "3")) = (some (some "12"), some (some "7"), some none, some (some "3")) := by decide +kernel

/-- What a network function uses for an attribute of a UE follows from the individual value, the shared value and the treatment instruction (`treatedValue`): without an instruction, or with USE_IF_NO_CLASH, the individual value if there is one and the shared one otherwise; with OVERWRITE the shared value, or none when it is absent; with MAX or MIN the higher or the lower number of the two, or the shared one without an individual one. `known`: the instruction, the two values and the value used, each only when it is there. -/
abbrev sharedValuesAreTreatedAsInstructed : Rule (AmfDeed "shared values are treated as instructed") where
  sources := [⟨"29.503", "6.1.6.2.27"⟩, ⟨"29.503", "6.1.6.3.16"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.isNf && x.done && x.deed == "uses an attribute that individual and shared data can give" && (treatedValue ((x.knows "instruction").headD "") (x.knows "individual value").head? (x.knows "shared value").head?).isSome
  demands x := treatedValue ((x.knows "instruction").headD "") (x.knows "individual value").head? (x.knows "shared value").head? == some (x.knows "value used").head?
  respected := { nfType := "AMF", deed := "uses an attribute that individual and shared data can give", about := "rfspIndex", known := [("instruction", "MAX"), ("individual value", "7"), ("shared value", "12"), ("value used", "12")], done := true }
  broken := { nfType := "AMF", deed := "uses an attribute that individual and shared data can give", about := "rfspIndex", known := [("individual value", "7"), ("shared value", "12"), ("value used", "12")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedValuesAreTreatedAsInstructed.watch : Watch sharedValuesAreTreatedAsInstructed where read := amfDeeds "shared values are treated as instructed"

/-! ## The subjects -/

def simpleValuesSubject : Subject where
  title := "5G UDM subscriber data: simple types and lists"
  members := [⟨simpleTypesOfSdmHaveTheirForm.watch⟩, ⟨chargingCharacteristicsWriteTheirBits.watch⟩, ⟨elementsOfSdmAreThoseOfTheirType.watch⟩, ⟨sharedDataIdentifiersStartWithTheHomeNetwork.watch⟩,
    ⟨sharedDataIdentifiersAreUnique.watch⟩, ⟨simpleTypesOfSdmAreSupported.watch⟩, ⟨flagsOfSdmTypesAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfSdmTypesAreReadWithTheirMeaning.watch⟩,
    ⟨typesWithAlternativesHaveTheirForm.watch⟩, ⟨listsOfSdmHaveNoDoubles.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 simpleTypesOfSdmHaveTheirForm.respected ++ SmPolicy.courseOfPolicyValue 2 chargingCharacteristicsWriteTheirBits.respected ++
    SmPolicy.courseOfPolicyValue 3 elementsOfSdmAreThoseOfTheirType.respected ++ SmPolicy.courseOfPolicyValue 4 sharedDataIdentifiersStartWithTheHomeNetwork.respected ++
    courseOfAmfDeed 5 sharedDataIdentifiersAreUnique.respected ++ courseOfAmfDeed 6 simpleTypesOfSdmAreSupported.respected ++
    SmPolicy.courseOfPolicyValue 7 flagsOfSdmTypesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 8 flagsOfSdmTypesAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 9 typesWithAlternativesHaveTheirForm.respected ++ SmPolicy.courseOfPolicyValue 10 listsOfSdmHaveNoDoubles.respected
  together := Or.inr (by decide +kernel)

def enumerationsSubject : Subject where
  title := "5G UDM subscriber data: enumerations and the treatment of shared data"
  members := [⟨valuesOfSubscriptionEnumerationsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfSubscriptionEnumerationsAreReadWithTheirMeaning.watch⟩,
    ⟨valuesOfLocationEnumerationsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfLocationEnumerationsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfProseEnumerationsAreWrittenWithTheirMeaning.watch⟩,
    ⟨valuesOfProseEnumerationsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfTreatmentInstructionsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfTreatmentInstructionsAreReadWithTheirMeaning.watch⟩,
    ⟨sharedValuesAreTreatedAsInstructed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfSubscriptionEnumerationsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 2 valuesOfSubscriptionEnumerationsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfLocationEnumerationsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 4 valuesOfLocationEnumerationsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 5 valuesOfProseEnumerationsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 6 valuesOfProseEnumerationsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfTreatmentInstructionsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 8 valuesOfTreatmentInstructionsAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 9 sharedValuesAreTreatedAsInstructed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
