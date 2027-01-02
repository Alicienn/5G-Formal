import FiveG.Amf.Communication
import FiveG.SmPolicy.Shared
import FiveG.Sbi.Headers

/-! What the descriptions and the notes of the data types of the communication service ask beyond the presence of the attributes: values due in a case, what an object in an attribute may not have, keys of maps, the content of N2 information, names of data networks, and attributes that carry the value of a header (29.518 6.1.6.2). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (bondsFor bondHolds valuesAlong hasAlong saysTrue)
open FiveG.Nrf (entriesOf)

/-! ## Values that a case asks for -/

/-- The values that a case asks for. -/
def commCases : List CommonCase := [
  ⟨"N1N2MessageTransferReqData", "skipInd", [onlyWhenConnected], ["true"]⟩, ⟨"UeContext", "lteCatMInd", [ueIs "of LTE category M"], ["true"]⟩, ⟨"UeContext", "redCapInd", [ueIs "an NR RedCap UE"], ["true"]⟩,
  ⟨"UeContext", "eRedCapInd", [ueIs "an NR eRedCap UE"], ["true"]⟩, ⟨"UeContext", "managementMdtInd", ["management based MDT is allowed for the UE"], ["true"]⟩,
  ⟨"SeafData", "keyAmfChangeInd", ["the source AMF wants new access stratum keys in the N2 handover"], ["true"]⟩, ⟨"SeafData", "keyAmfHDerivationInd", ["the source AMF derived a new KAMF horizontally"], ["true"]⟩,
  ⟨"N2InformationNotification", "n2NotifySubscriptionId", [implicitSubscription, "it is not part of a planned removal of an AMF with UDSF"], ["implicit"]⟩, ⟨"N2InformationNotification", "n2NotifySubscriptionId", [plannedRemovalWithUdsf], [""]⟩,
  ⟨"N1MessageNotification", "n1NotifySubscriptionId", [implicitSubscription], ["implicit"]⟩]

/-- In each case of `commCases` the attribute has the value that the case asks for: true for a flag whose condition holds; `implicit` as the identity of a subscription that exists only through the profile in the NRF; an empty identity in the notifications of a planned removal of an AMF with UDSF. -/
abbrev valuesDueInACaseAreGiven : Rule (CommonValue "values due in a case are given") where
  sources := [⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.35"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(casesFor commCases x).isEmpty
  demands x := (casesFor commCases x).all fun c => x.value.has c.field && c.values.contains (x.text c.field)
  respected := { type := "N1MessageNotification", value := readJson "{\"n1NotifySubscriptionId\":\"implicit\"}", told := [(implicitSubscription, true)] }
  broken := { type := "UeContext", value := readJson "{\"redCapInd\":false}", told := [(ueIs "an NR RedCap UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesDueInACaseAreGiven.watch : Watch valuesDueInACaseAreGiven where read := commValues "values due in a case are given"

/-- When the event subscription has to be synchronised with the UDM in a mobility registration from EPS to 5GS, `eventSyncInd` should be true. -/
abbrev synchronisedSubscriptionShouldSayTrue : Rule (CommonValue "synchronised subscription should say true") where
  sources := [⟨"29.518", "6.1.6.2.66"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := ["AmfEventSubscriptionAddInfo", "ExtAmfEventSubscription"].contains x.type && x.holds ["the subscription has to be synchronised with the UDM in a mobility registration from EPS to 5GS"]
  demands x := x.text "eventSyncInd" == "true"
  respected := { type := "AmfEventSubscriptionAddInfo", value := readJson "{\"eventSyncInd\":true}", told := [("the subscription has to be synchronised with the UDM in a mobility registration from EPS to 5GS", true)] }
  broken := { type := "AmfEventSubscriptionAddInfo", value := readJson "{\"eventSyncInd\":false}", told := [("the subscription has to be synchronised with the UDM in a mobility registration from EPS to 5GS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronisedSubscriptionShouldSayTrue.watch : Watch synchronisedSubscriptionShouldSayTrue where read := commValues "synchronised subscription should say true"

/-- The N2 information is an indication of the RAN: PWS Failure Indication or PWS Restart Indication, by their procedure codes. -/
def isIndicationOfTheRan (pws : Json) : Bool := (valuesAlong ["pwsContainer", "ngapMessageType"] pws).any fun c => ["33", "34"].contains (plainText c)

/-- When `pwsContainer` carries a PWS Failure Indication or a PWS Restart Indication, `messageIdentifier` and `serialNumber` are 0. -/
abbrev indicationOfTheRanHasNoMessageNumbers : Rule (CommonValue "indication of the ran has no message numbers") where
  sources := [⟨"29.518", "6.1.6.2.29"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "PwsInformation" && isIndicationOfTheRan x.value
  demands x := x.text "messageIdentifier" == "0" && x.text "serialNumber" == "0"
  respected := { type := "PwsInformation", value := readJson "{\"messageIdentifier\":0,\"serialNumber\":0,\"pwsContainer\":{\"ngapMessageType\":34,\"ngapData\":{\"contentId\":\"n2\"}}}" }
  broken := { type := "PwsInformation", value := readJson "{\"messageIdentifier\":4370,\"serialNumber\":0,\"pwsContainer\":{\"ngapMessageType\":34,\"ngapData\":{\"contentId\":\"n2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicationOfTheRanHasNoMessageNumbers.watch : Watch indicationOfTheRanHasNoMessageNumbers where read := commValues "indication of the ran has no message numbers"


/-- When the answer to the transfer had no Location header, `n1n2MsgDataUri` in the notification of its failure is a URI without authority and with an empty path, such as `http:`. -/
abbrev failureWithoutLocationHasADummyUri : Rule (CommonValue "failure without location has a dummy uri") where
  sources := [⟨"29.518", "6.1.6.2.30"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "N1N2MsgTxfrFailureNotification" && x.holds ["the answer to the transfer had no Location header"]
  demands x := isDummyUri (x.text "n1n2MsgDataUri")
  respected := { type := "N1N2MsgTxfrFailureNotification", value := readJson "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"http:\"}", told := [("the answer to the transfer had no Location header", true)] }
  broken := { type := "N1N2MsgTxfrFailureNotification", value := readJson "{\"cause\":\"UE_NOT_RESPONDING\",\"n1n2MsgDataUri\":\"https://amf1.example.com/x\"}", told := [("the answer to the transfer had no Location header", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureWithoutLocationHasADummyUri.watch : Watch failureWithoutLocationHasADummyUri where read := commValues "failure without location has a dummy uri"

/-- `retryAfter`, in the error of a transfer or in the notification of its failure, should be less than 600 seconds. -/
abbrev throttlingLastsLessThanTenMinutes : Rule (CommonValue "throttling lasts less than ten minutes") where
  sources := [⟨"29.518", "6.1.6.2.30"⟩, ⟨"29.518", "6.1.6.2.32"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := ["N1N2MsgTxfrFailureNotification", "N1N2MsgTxfrErrDetail"].contains x.type && x.value.has "retryAfter"
  demands x := numberOf (x.text "retryAfter") < 600
  respected := { type := "N1N2MsgTxfrErrDetail", value := readJson "{\"retryAfter\":599}" }
  broken := { type := "N1N2MsgTxfrErrDetail", value := readJson "{\"retryAfter\":600}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttlingLastsLessThanTenMinutes.watch : Watch throttlingLastsLessThanTenMinutes where read := commValues "throttling lasts less than ten minutes"

/-- `regRequest` in a request to transfer the context of a UE has the message class 5GMM, and refers to the binary part with the registration request. -/
abbrev registrationRequestHasItsClass : Rule (CommonValue "registration request has its class") where
  sources := [⟨"29.518", "6.1.6.2.23"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "UeContextTransferReqData" && x.value.has "regRequest"
  demands x := (valuesAlong ["regRequest", "n1MessageClass"] x.value).map plainText == ["5GMM"] && hasAlong ["regRequest", "n1MessageContent", "contentId"] x.value
  respected := { type := "UeContextTransferReqData", value := readJson "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\",\"regRequest\":{\"n1MessageClass\":\"5GMM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}" }
  broken := { type := "UeContextTransferReqData", value := readJson "{\"reason\":\"INIT_REG\",\"accessType\":\"3GPP_ACCESS\",\"regRequest\":{\"n1MessageClass\":\"SM\",\"n1MessageContent\":{\"contentId\":\"n1\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationRequestHasItsClass.watch : Watch registrationRequestHasItsClass where read := commValues "registration request has its class"

/-! ## Bonds, exclusions and keys of maps -/

/-- The attributes of an object keep what the notes ask of them (`commBonds`): an analytics subscription has `nwdafId` or `nwdafSetId`, or both; `hNwPubKeyId` in the context of a UE comes with `routingIndicator`. -/
abbrev attributesOfCommObjectsKeepTheirBonds : Rule (CommonValue "attributes of comm objects keep their bonds") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.73"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(bondsFor commBonds x).isEmpty
  demands x := (bondsFor commBonds x).all (bondHolds x)
  respected := { type := "AnalyticsSubscription", value := readJson "{\"nwdafSetId\":\"set1.nwdafset.5gc.mnc045.mcc123\",\"nwdafSubscriptionList\":[]}" }
  broken := { type := "UeContext", value := readJson "{\"hNwPubKeyId\":1}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfCommObjectsKeepTheirBonds.watch : Watch attributesOfCommObjectsKeepTheirBonds where read := commValues "attributes of comm objects keep their bonds"

/-- What an object that stands in an attribute may not have here: the type that has the attribute, the attribute, whether it is a map, and the attributes that stay out. -/
def innerExclusions : List (String × String × Bool × List String) := [
  ("UeContext", "cagData", false, ["provisioningTime"]), ("UeContext", "praInAmPolicy", true, ["presenceState"]), ("UeContext", "praInUePolicy", true, ["presenceState"]),
  ("N2InfoNotificationRspData", "secRatDataUsageList", false, ["sNssai", "subjectToHo"])]
/-- The objects in this attribute: the entries of a map, the elements of an array, or the one value. -/
def objectsIn (j : Json) (field : String) (isMap : Bool) : List Json := if isMap then (j.values field).flatMap fun m => (entriesOf m).map (·.2) else valuesAlong [field] j
def exclusionsFor {a : String} (x : CommonValue a) : List (String × String × Bool × List String) := innerExclusions.filter fun (t, f, _) => t == x.type && x.value.has f

/-- Some objects leave out an attribute of their type because of the place where they stand (`innerExclusions`): `cagData` in the context of a UE has no `provisioningTime`; the presence reporting areas of the AM and UE policies have no `presenceState`; an entry of `secRatDataUsageList` has neither `sNssai` nor `subjectToHo`. -/
abbrev innerObjectsLeaveOutWhatIsShutOut : Rule (CommonValue "inner objects leave out what is shut out") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(exclusionsFor x).isEmpty
  demands x := (exclusionsFor x).any (fun (_, f, m, l) => (objectsIn x.value f m).any fun o => l.any o.has) == false
  respected := { type := "UeContext", value := readJson "{\"praInAmPolicy\":{\"12\":{\"praId\":\"12\"}}}" }
  broken := { type := "N2InfoNotificationRspData", value := readJson "{\"secRatDataUsageList\":[{\"pduSessionId\":5,\"sNssai\":{\"sst\":1}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def innerObjectsLeaveOutWhatIsShutOut.watch : Watch innerObjectsLeaveOutWhatIsShutOut where read := commValues "inner objects leave out what is shut out"

/-- The maps whose key is a value of their entries: the type, the map, the attribute of the entry. -/
def commMaps : List (String × String × String) := [("UeContext", "praInAmPolicy", "praId"), ("UeContext", "praInUePolicy", "praId"), ("AmPolicyInfoContainer", "sliceUsgCtrlInfoSets", "sNssai")]
def keyedMapsIn {a : String} (x : CommonValue a) : List (String × Json) := commMaps.filterMap fun (t, f, k) => if t == x.type then (x.value.values f).head?.map (k, ·) else none
/-- The entry has the key as this attribute: a text, or a slice written as the text of 29.571. -/
def hasItsKey (field : String) (entry : String × Json) : Bool := (entry.2.values field).any fun v => match v with | .object _ => sameText (objectText v) entry.1 | _ => plainText v == entry.1

/-- Each entry of a map of `commMaps` has as its key what the entry itself gives: the identity of the presence reporting area, or the slice of the usage control information. -/
abbrev commMapsAreKeyedByTheirEntries : Rule (CommonValue "comm maps are keyed by their entries") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.80"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(keyedMapsIn x).isEmpty
  demands x := (keyedMapsIn x).all fun (k, m) => (entriesOf m).all (hasItsKey k)
  respected := { type := "AmPolicyInfoContainer", value := readJson "{\"sliceUsgCtrlInfoSets\":{\"1-0A0B0C\":{\"sNssai\":{\"sst\":1,\"sd\":\"0A0B0C\"},\"deregInactTimer\":600}}}" }
  broken := { type := "UeContext", value := readJson "{\"praInUePolicy\":{\"12\":{\"praId\":\"13\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commMapsAreKeyedByTheirEntries.watch : Watch commMapsAreKeyedByTheirEntries where read := commValues "comm maps are keyed by their entries"

/-- The kinds of RAN node that an attribute may name: the type, the attribute, and the identities allowed. -/
def nodeKinds : List (String × String × List String) := [
  ("N2InformationNotification", "ranNodeId", ["gNbId", "ngeNbId"]), ("RegistrationContextContainer", "ranNodeId", ["gNbId", "ngeNbId"]), ("NgRanTargetId", "ranNodeId", ["gNbId", "ngeNbId"]), ("TssRspPerNgran", "ngranId", ["gNbId"]),
  ("NrppaRspPerNgran", "ngranId", ["gNbId"]), ("MmContext", "n3IwfId", ["n3IwfId"]), ("MmContext", "wagfId", ["wagfId"]), ("MmContext", "tngfId", ["tngfId"])]
def nodeKindsFor {a : String} (x : CommonValue a) : List (String × String × List String) := nodeKinds.filter fun (t, f, _) => t == x.type && x.value.has f

/-- A global RAN node identity names a node of the kind that its attribute is for (`nodeKinds`): a gNB or an ng-eNB in a notification, in the container of a registration and in the target of a handover; a gNB in the answers for each NG-RAN node; an N3IWF, a W-AGF or a TNGF in the attributes with these names. -/
abbrev nodesAreOfTheirKind : Rule (CommonValue "nodes are of their kind") where
  sources := [⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.44"⟩, ⟨"29.518", "6.1.6.2.86"⟩, ⟨"29.518", "6.1.6.2.89"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(nodeKindsFor x).isEmpty
  demands x := (nodeKindsFor x).all fun (_, f, l) => (x.value.values f).all fun n => l.any n.has
  respected := { type := "NrppaRspPerNgran", value := readJson "{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"gNbId\":{\"bitLength\":24,\"gNBValue\":\"0A0B0C\"}}}" }
  broken := { type := "NrppaRspPerNgran", value := readJson "{\"ngranId\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"ngeNbId\":\"SMacroNGeNB-34B89\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodesAreOfTheirKind.watch : Watch nodesAreOfTheirKind where read := commValues "nodes are of their kind"

/-- When the request had the same ARP more than once, and the AMF cannot give an identity for each of them, the answer may have this ARP both in `assignedEbiList` and in `failedArpList`. -/
abbrev sameArpMayBeInBothLists : Rule (CommonValue "same arp may be in both lists") where
  sources := [⟨"29.518", "6.1.6.2.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.type == "AssignedEbiData" && x.holds ["the request has the same ARP several times, and not each of them gets an EPS bearer identity"]
  demands x := (valuesAlong ["assignedEbiList", "arp"] x.value).any fun a => (valuesAlong ["failedArpList"] x.value).any (sameContent 24 a)
  respected := { type := "AssignedEbiData", value := readJson "{\"pduSessionId\":5,\"assignedEbiList\":[{\"epsBearerId\":6,\"arp\":{\"priorityLevel\":8}}],\"failedArpList\":[{\"priorityLevel\":8}]}", told := [("the request has the same ARP several times, and not each of them gets an EPS bearer identity", true)] }
  broken := { type := "AssignedEbiData", value := readJson "{\"pduSessionId\":5,\"assignedEbiList\":[{\"epsBearerId\":6,\"arp\":{\"priorityLevel\":8}}]}", told := [("the request has the same ARP several times, and not each of them gets an EPS bearer identity", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameArpMayBeInBothLists.watch : Watch sameArpMayBeInBothLists where read := commValues "same arp may be in both lists"

/-! ## The content of N2 information -/

/-- The attributes whose NGAP information element the text names: the type, the way to the N2InfoContent, and the kinds of `ngapIeType`. -/
def namedElements : List (String × List String × List String) := [
  ("UeContextCreateData", ["sourceToTargetData"], ["SRC_TO_TAR_CONTAINER"]), ("UeContextCreateData", ["pduSessionList", "n2InfoContent"], ["HANDOVER_REQUIRED"]), ("UeContextCreateData", ["ueRadioCapability"], ["UE_RADIO_CAPABILITY"]),
  ("UeContextCreateData", ["ueRadioCapabilityForPaging"], ["UE_RADIO_CAPABILITY_FOR_PAGING"]), ("UeContextTransferRspData", ["ueRadioCapability"], ["UE_RADIO_CAPABILITY"]), ("UeContextTransferRspData", ["ueRadioCapabilityForPaging"], ["UE_RADIO_CAPABILITY_FOR_PAGING"]),
  ("UeContextRelocateData", ["sourceToTargetData"], ["SRC_TO_TAR_CONTAINER"]), ("UeContextRelocateData", ["pduSessionList", "n2InfoContent"], ["PDU_RES_SETUP_REQ"]), ("UeContextRelocateData", ["ueRadioCapability"], ["UE_RADIO_CAPABILITY"]),
  ("UeContextCreatedData", ["targetToSourceData"], ["TAR_TO_SRC_CONTAINER"]), ("UeContextCreatedData", ["pduSessionList", "n2InfoContent"], ["HANDOVER_CMD"]), ("UeContextCreatedData", ["failedSessionList", "n2InfoContent"], ["HANDOVER_PREP_FAIL"]),
  ("UeContextCreateError", ["targetToSourceFailureData"], ["TAR_TO_SRC_FAIL_CONTAINER"]), ("N2InfoNotificationRspData", ["secRatDataUsageList", "n2InfoContent"], ["SECONDARY_RAT_USAGE"]), ("NrppaInformation", ["nrppaPdu"], ["NRPPA_PDU"])]
/-- The kinds found at the places of this table in a value, each with those that its place allows. -/
def kindsAt {a : String} (l : List (String × List String × List String)) (x : CommonValue a) : List (String × List String) := (l.filter (·.1 == x.type)).flatMap fun (_, way, k) => (valuesAlong (way ++ ["ngapIeType"]) x.value).map (plainText · , k)

/-- An attribute for which the text names an NGAP information element carries this one, and `ngapIeType` says so (`namedElements`). Containers go from the source to the target of a handover or back; the entries for the PDU sessions carry the transfer element of the request, of the command or of the failure; the radio capabilities and the NRPPa message are those that the name says. -/
abbrev namedElementsAreInTheirAttribute : Rule (CommonValue "named elements are in their attribute") where
  sources := [⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.28"⟩, ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.6.2.42"⟩, ⟨"29.518", "6.1.6.2.43"⟩, ⟨"29.518", "6.1.6.2.54"⟩, ⟨"29.518", "6.1.6.2.61"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(kindsAt namedElements x).isEmpty
  demands x := (kindsAt namedElements x).all fun (k, l) => l.contains k
  respected := { type := "UeContextCreatedData", value := readJson "{\"targetToSourceData\":{\"ngapIeType\":\"TAR_TO_SRC_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  broken := { type := "UeContextCreatedData", value := readJson "{\"targetToSourceData\":{\"ngapIeType\":\"SRC_TO_TAR_CONTAINER\",\"ngapData\":{\"contentId\":\"n2\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedElementsAreInTheirAttribute.watch : Watch namedElementsAreInTheirAttribute where read := commValues "named elements are in their attribute"

/-- The NGAP information elements that N2 information of each class may encode, by their place in the container. -/
def elementsOfClasses : List (String × List String × List String) := [
  ("N2InfoContainer", ["smInfo", "n2InfoContent"], ["PDU_RES_SETUP_REQ", "PDU_RES_REL_CMD", "PDU_RES_MOD_REQ", "HANDOVER_CMD", "HANDOVER_REQUIRED", "HANDOVER_PREP_FAIL", "SECONDARY_RAT_USAGE"]),
  ("N2InfoContainer", ["ranInfo", "n2InfoContent"], ["SRC_TO_TAR_CONTAINER", "TAR_TO_SRC_CONTAINER", "TAR_TO_SRC_FAIL_CONTAINER", "UE_RADIO_CAPABILITY", "UE_RADIO_CAPABILITY_FOR_PAGING", "SON_CONFIG_TRANSFER", "RAN_STATUS_TRANS_CONTAINER",
    "EARLY_STATUS_TRANS_CONTAINER", "RIM_INFO_TRANSFER"]),
  ("N2InfoContainer", ["nrppaInfo", "nrppaPdu"], ["NRPPA_PDU"]), ("N2InfoContainer", ["v2xInfo", "n2Pc5Pol"], ["PC5_QOS_PARA"]), ("N2InfoContainer", ["a2xInfo", "n2Pc5Pol"], ["PC5_QOS_PARA"])]

/-- N2 information of a class may encode one of the NGAP information elements that the tables list for this class (`elementsOfClasses`): transfer elements of PDU sessions for SM, containers, radio capabilities and configuration transfers for RAN, the NRPPa message for NRPPa, the PC5 QoS parameters for V2X and A2X. `ngapIeType` tells which one. The elements for PROSE and RANGING_SL have no value of `ngapIeType`. -/
abbrev classesMayEncodeTheirElements : Rule (CommonValue "classes may encode their elements") where
  sources := [⟨"29.518", "6.1.6.4.3.1"⟩, ⟨"29.518", "6.1.6.4.3.2"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "N2InfoContainer" && ["SM", "RAN", "NRPPa", "V2X", "A2X"].contains (x.text "n2InformationClass") && x.holds ["the N2 information is an NGAP information element"]
  demands x := (kindsAt elementsOfClasses x).any fun (k, l) => l.contains k
  respected := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\",\"smInfo\":{\"pduSessionId\":5,\"n2InfoContent\":{\"ngapIeType\":\"PDU_RES_MOD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}}", told := [("the N2 information is an NGAP information element", true)] }
  broken := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\",\"smInfo\":{\"pduSessionId\":5,\"n2InfoContent\":{\"ngapIeType\":\"NRPPA_PDU\",\"ngapData\":{\"contentId\":\"n2\"}}}}", told := [("the N2 information is an NGAP information element", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classesMayEncodeTheirElements.watch : Watch classesMayEncodeTheirElements where read := commValues "classes may encode their elements"

/-- The places of N2 information in a container, with the attribute that tells its kind there. -/
def kindAttributes : List (List String × String) := [
  (["smInfo", "n2InfoContent"], "ngapIeType"), (["nrppaInfo", "nrppaPdu"], "ngapIeType"), (["v2xInfo", "n2Pc5Pol"], "ngapIeType"), (["proseInfo", "n2Pc5ProSePol"], "ngapIeType"), (["rslpInfo", "n2Pc5RslpPol"], "ngapIeType"),
  (["pwsInfo", "pwsContainer"], "ngapMessageType"), (["tssInfo", "tssContainer"], "ngapMessageType")]
/-- Each content with the attribute that it has to have. For the class RAN, this is the kind of the information element, and the one of the message when an N2 message is passed on in a planned removal of an AMF. -/
def contentsToName {a : String} (x : CommonValue a) : List (Json × String) := if x.type != "N2InfoContainer" then [] else kindAttributes.flatMap (fun (way, k) => (valuesAlong way x.value).map (·, k)) ++
  (valuesAlong ["ranInfo", "n2InfoContent"] x.value).map (·, if x.holds [plannedRemovalWithUdsf] then "ngapMessageType" else "ngapIeType")

/-- In a container of N2 information, each content says what it is: `ngapIeType` for the classes SM, RAN, V2X, PROSE, RANGING_SL and NRPPa; `ngapMessageType` for public warnings and for the timing synchronisation status, and for an N2 message of the RAN that is passed on in a planned removal of an AMF with UDSF. -/
abbrev contentTellsItsKind : Rule (CommonValue "content tells its kind") where
  sources := [⟨"29.518", "6.1.6.2.27"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(contentsToName x).isEmpty
  demands x := (contentsToName x).all fun (j, k) => j.has k
  respected := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\",\"smInfo\":{\"pduSessionId\":5,\"n2InfoContent\":{\"ngapIeType\":\"PDU_RES_MOD_REQ\",\"ngapData\":{\"contentId\":\"n2\"}}}}" }
  broken := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"SM\",\"smInfo\":{\"pduSessionId\":5,\"n2InfoContent\":{\"ngapData\":{\"contentId\":\"n2\"}}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentTellsItsKind.watch : Watch contentTellsItsKind where read := commValues "content tells its kind"

/-- The NGAP messages for the classes whose N2 information is a whole message: the class, the way to the content, and the procedure codes of 38.413 9.4.7: 51 Write-Replace Warning, 32 PWS Cancel, 34 PWS Restart Indication, 33 PWS Failure Indication, 76 Timing Synchronisation Status, 77 its report. -/
def messagesOfClasses : List (String × List String × List String) := [
  ("PWS", ["pwsInfo", "pwsContainer"], ["51", "32"]), ("PWS-BCAL", ["pwsInfo", "pwsContainer"], ["51", "32"]), ("PWS-RF", ["pwsInfo", "pwsContainer"], ["34", "33"]), ("TSS", ["tssInfo", "tssContainer"], ["76", "77"])]
/-- The procedure codes in the container, each with those that its class allows. -/
def codesIn {a : String} (x : CommonValue a) : List (String × List String) := if x.type != "N2InfoContainer" then [] else
  (messagesOfClasses.filter (·.1 == x.text "n2InformationClass")).flatMap fun (_, way, l) => (valuesAlong (way ++ ["ngapMessageType"]) x.value).map (plainText ·, l)

/-- For the classes of whole messages, N2 information encodes one of the NGAP messages of the class, and `ngapMessageType` has its procedure code (`messagesOfClasses`): for PWS and PWS-BCAL the requests and the answers of Write-Replace Warning and of PWS Cancel, for PWS-RF the indications of a restart or of a failure, for TSS the messages on the timing synchronisation status. A request and its answer have the same code. -/
abbrev classesEncodeTheirMessages : Rule (CommonValue "classes encode their messages") where
  sources := [⟨"29.518", "6.1.6.2.27"⟩, ⟨"29.518", "6.1.6.4.3.3"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(codesIn x).isEmpty
  demands x := (codesIn x).all fun (c, l) => l.contains c
  respected := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"PWS-RF\",\"pwsInfo\":{\"messageIdentifier\":0,\"serialNumber\":0,\"pwsContainer\":{\"ngapMessageType\":34,\"ngapData\":{\"contentId\":\"n2\"}}}}" }
  broken := { type := "N2InfoContainer", value := readJson "{\"n2InformationClass\":\"PWS-RF\",\"pwsInfo\":{\"messageIdentifier\":0,\"serialNumber\":0,\"pwsContainer\":{\"ngapMessageType\":51,\"ngapData\":{\"contentId\":\"n2\"}}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classesEncodeTheirMessages.watch : Watch classesEncodeTheirMessages where read := commValues "classes encode their messages"

/-! ## Names of data networks, identities of SMFs, and values of headers -/

/-- The attributes with the name of a data network. -/
def dnnAttributes : List (String × String) := [("PduSessionContext", "dnn"), ("PduSessionContext", "selectedDnn"), ("SmallDataRateStatusInfo", "dnn")]
/-- The name ends with an operator identifier: `mnc`, `mcc` and `gprs`. -/
def isFullDnn (s : String) : Bool := match (cut '.' s).reverse with
  | g :: c :: n :: _ :: _ => sameText g "gprs" && match c.toList, n.toList with | 'm' :: 'c' :: 'c' :: l, 'm' :: 'n' :: 'c' :: k => l.length == 3 && l.all Char.isDigit && k.length == 3 && k.all Char.isDigit | _, _ => false
  | _ => false
def dnnsIn {a : String} (x : CommonValue a) : List String := (dnnAttributes.filter fun (t, f) => t == x.type && x.value.has f).map fun (_, f) => x.text f

/-- For a home-routed PDU session, the name of the data network has both the network identifier and the operator identifier. -/
abbrev dnnOfAHomeRoutedSessionIsFull : Rule (CommonValue "dnn of a home routed session is full") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.55"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.holds [homeRouted] && !(dnnsIn x).isEmpty
  demands x := (dnnsIn x).all isFullDnn
  respected := { type := "PduSessionContext", value := readJson "{\"dnn\":\"internet.mnc045.mcc123.gprs\"}", told := [(homeRouted, true)] }
  broken := { type := "PduSessionContext", value := readJson "{\"dnn\":\"internet\"}", told := [(homeRouted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnOfAHomeRoutedSessionIsFull.watch : Watch dnnOfAHomeRoutedSessionIsFull where read := commValues "dnn of a home routed session is full"

/-- For a PDU session without roaming or with local breakout, the name of the data network should have the operator identifier too. -/
abbrev otherDnnShouldBeFull : Rule (CommonValue "other dnn should be full") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.55"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := (x.holds [nonRoaming] || x.holds ["the PDU session is one of local breakout"]) && !(dnnsIn x).isEmpty
  demands x := (dnnsIn x).all isFullDnn
  respected := { type := "SmallDataRateStatusInfo", value := readJson "{\"dnn\":\"internet.mnc045.mcc123.gprs\"}", told := [(nonRoaming, true)] }
  broken := { type := "SmallDataRateStatusInfo", value := readJson "{\"dnn\":\"internet\"}", told := [(nonRoaming, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherDnnShouldBeFull.watch : Watch otherDnnShouldBeFull where read := commValues "other dnn should be full"

/-- A name of a data network without an operator identifier is taken for one of the operator of the serving core network. -/
abbrev shortDnnBelongsToTheServingNetwork : Rule (CommonConclusion "short dnn belongs to the serving network") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.55"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := dnnAttributes.contains (x.type, x.field) && x.value.has x.field && !isFullDnn (textIn x.value x.field)
  demands x := x.result == "a data network of the serving core network operator"
  respected := { type := "PduSessionContext", value := readJson "{\"dnn\":\"internet\"}", field := "dnn", result := "a data network of the serving core network operator" }
  broken := { type := "PduSessionContext", value := readJson "{\"dnn\":\"internet\"}", field := "dnn", result := "a data network of the home network operator" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortDnnBelongsToTheServingNetwork.watch : Watch shortDnnBelongsToTheServingNetwork where read := commonConclusions "short dnn belongs to the serving network"

/-- The SMF that the N1 message of a PDU session names: the circumstance, and the name under which the sender knows this SMF. -/
def smfsOfSessions : List (String × String) := [(homeRouted, "identity of the V-SMF"), ("the PDU session has an I-SMF", "identity of the I-SMF")]
def smfsFor {a : String} (x : CommonValue a) : List String := smfsOfSessions.flatMap fun (c, k) => if x.holds [c] then x.knows k else []

/-- `nfId` in the container of an N1 message has the identity of the V-SMF for a home-routed PDU session, and that of the I-SMF for a PDU session with one. -/
abbrev sessionMessageNamesItsSmf : Rule (CommonValue "session message names its smf") where
  sources := [⟨"29.518", "6.1.6.2.17"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "N1MessageContainer" && x.value.has "nfId" && !(smfsFor x).isEmpty
  demands x := (smfsFor x).contains (x.text "nfId")
  respected := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"SM\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"}", told := [(homeRouted, true)], known := [("identity of the V-SMF", "6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02")] }
  broken := { type := "N1MessageContainer", value := readJson "{\"n1MessageClass\":\"SM\",\"nfId\":\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a03\"}", told := [(homeRouted, true)], known := [("identity of the V-SMF", "6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMessageNamesItsSmf.watch : Watch sessionMessageNamesItsSmf where read := commValues "session message names its smf"

/-- When an SMF releases the N2 resources of a PDU session in the old access, in a handover between 3GPP and non-3GPP access within one AMF, `targetAccess` is the old access type. -/
abbrev releaseInTheOldAccessNamesIt : Rule (CommonValue "release in the old access names it") where
  sources := [⟨"29.518", "6.1.6.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "N1N2MessageTransferReqData" && x.holds [bySmf, "the N2 resources in the old access are released in a handover between 3GPP and non-3GPP access within one AMF"] && !(x.knows "old access type").isEmpty
  demands x := (x.knows "old access type").contains (x.text "targetAccess")
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"targetAccess\":\"NON_3GPP_ACCESS\"}", told := [(bySmf, true), ("the N2 resources in the old access are released in a handover between 3GPP and non-3GPP access within one AMF", true)], known := [("old access type", "NON_3GPP_ACCESS")] }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{\"targetAccess\":\"3GPP_ACCESS\"}", told := [(bySmf, true), ("the N2 resources in the old access are released in a handover between 3GPP and non-3GPP access within one AMF", true)], known := [("old access type", "NON_3GPP_ACCESS")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseInTheOldAccessNamesIt.watch : Watch releaseInTheOldAccessNamesIt where read := commValues "release in the old access names it"

/-- The attributes that carry the value of a header of 29.500, without its name: the type, the attribute, and the grammar of the header. -/
def headerAttributes : List (String × String × Abnf) := (([("UeContext", "pcfUepBindingInfo"), ("UeContext", "pcfAmpBindingInfo"), ("UeContext", "smsfBindingInfo"), ("PduSessionContext", "smfBindingInfo"), ("PduSessionContext", "vsmfBindingInfo"),
  ("PduSessionContext", "ismfBindingInfo"), ("UpdpSubscriptionData", "updpCallbackBinding"), ("AmfEventSubscriptionAddInfo", "bindingInfo"), ("ExtAmfEventSubscription", "bindingInfo")] : List (String × String)).map fun (t, f) => (t, f, bindingIndications)) ++
  [("AmfEventSubscriptionAddInfo", "nfConsumerInfo", consumerInfo), ("ExtAmfEventSubscription", "nfConsumerInfo", consumerInfo)]
/-- The texts at these attributes, each with its grammar. -/
def headerTexts {a : String} (x : CommonValue a) : List (String × Abnf) := (headerAttributes.filter (·.1 == x.type)).flatMap fun (_, f, g) => (valuesAlong [f] x.value).map (plainText ·, g)

/-- An attribute with a binding indication has the value of the header 3gpp-Sbi-Binding of 29.500, without the name of the header; each entry of `nfConsumerInfo` has that of the header 3gpp-Sbi-Consumer-Info (`headerAttributes`). -/
abbrev bindingsAreWrittenAsInTheirHeader : Rule (CommonValue "bindings are written as in their header") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.66"⟩, ⟨"29.518", "6.1.6.2.75"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(headerTexts x).isEmpty
  demands x := (headerTexts x).all fun (s, g) => g.accepts s
  respected := { type := "UeContext", value := readJson "{\"pcfAmpBindingInfo\":\"bl=nf-set; nfset=set1.pcfset.5gc.mnc045.mcc123\"}" }
  broken := { type := "UeContext", value := readJson "{\"pcfAmpBindingInfo\":\"3gpp-Sbi-Binding: bl=nf-set; nfset=set1.pcfset.5gc.mnc045.mcc123\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingsAreWrittenAsInTheirHeader.watch : Watch bindingsAreWrittenAsInTheirHeader where read := commValues "bindings are written as in their header"

/-- `accessToken` of an event subscription is a signed JSON object in the compact form of JWS: three parts with dots between them. -/
abbrev accessTokenIsACompactJws : Rule (CommonValue "access token is a compact jws") where
  sources := [⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AmfEventSubscriptionAddInfo", "ExtAmfEventSubscription"].contains x.type && x.value.has "accessToken"
  demands x := jwt.accepts (x.text "accessToken")
  respected := { type := "AmfEventSubscriptionAddInfo", value := readJson "{\"accessToken\":\"eyJh.eyJi.c2ln\"}" }
  broken := { type := "AmfEventSubscriptionAddInfo", value := readJson "{\"accessToken\":\"{}\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessTokenIsACompactJws.watch : Watch accessTokenIsACompactJws where read := commValues "access token is a compact jws"

/-- That `hrsboAllowedInd` or `localOffloadingMgtAllowedInd` is absent from the context of a PDU session is not read as a permission, nor as a refusal, of session breakout or of local offloading by the I-SMF. -/
abbrev silenceOnASessionSaysNothing : Rule (CommonConclusion "silence on a session says nothing") where
  sources := [⟨"29.518", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "PduSessionContext" && ["hrsboAllowedInd", "localOffloadingMgtAllowedInd"].contains x.field && !x.value.has x.field
  demands x := ["it is allowed", "it is not allowed"].contains x.result == false
  respected := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5}", field := "hrsboAllowedInd", result := "it is not known whether it is allowed" }
  broken := { type := "PduSessionContext", value := readJson "{\"pduSessionId\":5}", field := "hrsboAllowedInd", result := "it is not allowed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceOnASessionSaysNothing.watch : Watch silenceOnASessionSaysNothing where read := commonConclusions "silence on a session says nothing"

/-- A subscription to N2 information that belongs to no UE, without `globalRanNodeList` and without `anTypeList`, is for the N2 information of every access network node that is connected, over any access type. -/
abbrev subscriptionWithoutSourcesIsForAll : Rule (CommonConclusion "subscription without sources is for all") where
  sources := [⟨"29.518", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "NonUeN2InfoSubscriptionCreateData" && x.field == "sources" && !x.value.has "globalRanNodeList" && !x.value.has "anTypeList"
  demands x := x.result == "every connected access network node, over any access type"
  respected := { type := "NonUeN2InfoSubscriptionCreateData", value := readJson "{\"n2InformationClass\":\"PWS\"}", field := "sources", result := "every connected access network node, over any access type" }
  broken := { type := "NonUeN2InfoSubscriptionCreateData", value := readJson "{\"n2InformationClass\":\"PWS\"}", field := "sources", result := "the nodes of the 3GPP access" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionWithoutSourcesIsForAll.watch : Watch subscriptionWithoutSourcesIsForAll where read := commonConclusions "subscription without sources is for all"

/-- With `taiRangeList` in it, an area of validity is made of the tracking areas of `taiList` and of those of `taiRangeList` together. -/
abbrev areaOfValidityJoinsBothLists : Rule (CommonConclusion "area of validity joins both lists") where
  sources := [⟨"29.518", "6.1.6.2.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "AreaOfValidity" && x.field == "area" && x.value.has "taiRangeList"
  demands x := x.result == "the tracking areas of taiList and of taiRangeList"
  respected := { type := "AreaOfValidity", value := readJson "{\"taiList\":[],\"taiRangeList\":[{}]}", field := "area", result := "the tracking areas of taiList and of taiRangeList" }
  broken := { type := "AreaOfValidity", value := readJson "{\"taiList\":[],\"taiRangeList\":[{}]}", field := "area", result := "the tracking areas of taiList" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaOfValidityJoinsBothLists.watch : Watch areaOfValidityJoinsBothLists where read := commonConclusions "area of validity joins both lists"

end FiveG.Amf
