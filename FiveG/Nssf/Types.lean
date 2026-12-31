import FiveG.Nssf.Node

/-! The data types of the NSSF services: which attributes each has, of which type and how many (29.531 6.1.6, 6.2.6), and the messages that carry them (6.1.3, 6.2.3, 6.2.5). When a conditional attribute is there is said in the other files. -/
namespace FiveG.Nssf
open FiveG.Sbi

/-! ## The tables -/

/-- What the value of an attribute has to be.
From: 29.531 6.1.6, 29.531 6.2.6 -/
inductive NssfForm where
  | text
  | flag
  /-- A URI. -/
  | link
  | dateTime
  /-- An NF instance ID: a UUID. -/
  | instanceId
  /-- A bit mask of features in hexadecimal digits. -/
  | features
  /-- An AMF set: MCC, MNC, AMF region and AMF set ID, the last two in hexadecimal digits. -/
  | amfSet
  /-- An integer from 0, up to `most` if it is given. -/
  | number (most : Option Nat)
  /-- So many hexadecimal digits, one of the counts. -/
  | hexadecimal (counts : List Nat)
  /-- So many decimal digits, one of the counts. -/
  | decimalDigits (counts : List Nat)
  | among (values : List String)
  /-- An S-NSSAI written as text. -/
  | sliceKey
  /-- The name of a service of the NRF. -/
  | nrfService
  /-- An object of a type of `nssfTypes`. -/
  | object (type : String)
  /-- An array of so many elements at least. -/
  | list (least : Nat) (item : NssfForm)
  /-- A map of at least one entry, with its keys and its values. -/
  | table (key item : NssfForm)

/-- An attribute of a data type: `mandatory` if it is always there; it is never there twice.
From: 29.531 6.1.6.2, 29.531 6.2.6.2 -/
structure NssfAttribute where
  name : String
  form : NssfForm
  mandatory : Bool := false

def eventTypes : List String := ["SNSSAI_STATUS_CHANGE_REPORT", "SNSSAI_REPLACEMENT_REPORT", "NSI_UNAVAILABILITY_REPORT", "SNSSAI_VALIDITY_TIME_REPORT"]
/-- The data types of the two services, with the parameters of the GET request as the type "query"; and, for the types that they take from 29.571 and 29.510, what is needed to recognize them. -/
def nssfTypes : List (String × List NssfAttribute) :=
  let slices := NssfForm.list 1 (.object "Snssai"); let tais := NssfForm.list 1 (.object "Tai"); let ranges := NssfForm.list 1 (.object "TaiRange"); [
  ("query", [⟨"nf-type", .text, true⟩, ⟨"nf-id", .instanceId, true⟩, ⟨"slice-info-request-for-registration", .object "SliceInfoForRegistration", false⟩, ⟨"slice-info-request-for-pdu-session", .object "SliceInfoForPDUSession", false⟩,
    ⟨"slice-info-request-for-ue-cu", .object "SliceInfoForUEConfigurationUpdate", false⟩, ⟨"slice-info-request-for-pdn-connection", slices, false⟩, ⟨"slice-info-request-for-other-purpose", slices, false⟩,
    ⟨"home-plmn-id", .object "PlmnId", false⟩, ⟨"tai", .object "Tai", false⟩, ⟨"supported-features", .features, false⟩]),
  ("AuthorizedNetworkSliceInfo", [⟨"allowedNssaiList", .list 1 (.object "AllowedNssai"), false⟩, ⟨"configuredNssai", .list 1 (.object "ConfiguredSnssai"), false⟩, ⟨"targetAmfSet", .amfSet, false⟩, ⟨"candidateAmfList", .list 1 .instanceId, false⟩,
    ⟨"rejectedNssaiInPlmn", slices, false⟩, ⟨"rejectedNssaiInTa", slices, false⟩, ⟨"nsiInformation", .object "NsiInformation", false⟩, ⟨"supportedFeatures", .features, false⟩, ⟨"nrfAmfSet", .link, false⟩, ⟨"nrfAmfSetNfMgtUri", .link, false⟩,
    ⟨"nrfAmfSetAccessTokenUri", .link, false⟩, ⟨"nrfOauth2Required", .table .nrfService .flag, false⟩, ⟨"targetAmfServiceSet", .text, false⟩, ⟨"targetNssai", slices, false⟩, ⟨"nsagInfos", .list 1 (.object "NsagInfo"), false⟩,
    ⟨"mappingOfNssai", .list 1 (.object "MappingOfSnssai"), false⟩, ⟨"snssaiInfoRspData", .table .sliceKey (.object "SnssaiInfo"), false⟩]),
  ("SubscribedSnssai", [⟨"subscribedSnssai", .object "Snssai", true⟩, ⟨"defaultIndication", .flag, false⟩, ⟨"subscribedNsSrgList", .list 1 .text, false⟩]),
  ("AllowedSnssai", [⟨"allowedSnssai", .object "Snssai", true⟩, ⟨"nsiInformationList", .list 1 (.object "NsiInformation"), false⟩, ⟨"mappedHomeSnssai", .object "Snssai", false⟩]),
  ("AllowedNssai", [⟨"allowedSnssaiList", .list 1 (.object "AllowedSnssai"), true⟩, ⟨"accessType", .among ["3GPP_ACCESS", "NON_3GPP_ACCESS"], true⟩]),
  ("NsiInformation", [⟨"nrfId", .link, true⟩, ⟨"nsiId", .text, false⟩, ⟨"nrfNfMgtUri", .link, false⟩, ⟨"nrfAccessTokenUri", .link, false⟩, ⟨"nrfOauth2Required", .table .nrfService .flag, false⟩]),
  ("MappingOfSnssai", [⟨"servingSnssai", .object "Snssai", true⟩, ⟨"homeSnssai", .object "Snssai", true⟩]),
  ("SliceInfoForRegistration", [⟨"subscribedNssai", .list 1 (.object "SubscribedSnssai"), false⟩, ⟨"allowedNssaiCurrentAccess", .object "AllowedNssai", false⟩, ⟨"allowedNssaiOtherAccess", .object "AllowedNssai", false⟩, ⟨"sNssaiForMapping", slices, false⟩,
    ⟨"mappingOfNssai", .list 1 (.object "MappingOfSnssai"), false⟩, ⟨"requestedNssai", slices, false⟩, ⟨"defaultConfiguredSnssaiInd", .flag, false⟩, ⟨"requestMapping", .flag, false⟩, ⟨"ueSupNssrgInd", .flag, false⟩, ⟨"suppressNssrgInd", .flag, false⟩, ⟨"nsagSupported", .flag, false⟩]),
  ("SliceInfoForPDUSession", [⟨"sNssai", .object "Snssai", true⟩, ⟨"roamingIndication", .among ["NON_ROAMING", "LOCAL_BREAKOUT", "HOME_ROUTED_ROAMING"], true⟩, ⟨"homeSnssai", .object "Snssai", false⟩]),
  ("ConfiguredSnssai", [⟨"configuredSnssai", .object "Snssai", true⟩, ⟨"mappedHomeSnssai", .object "Snssai", false⟩]),
  ("SliceInfoForUEConfigurationUpdate", [⟨"subscribedNssai", .list 1 (.object "SubscribedSnssai"), false⟩, ⟨"allowedNssaiCurrentAccess", .object "AllowedNssai", false⟩, ⟨"allowedNssaiOtherAccess", .object "AllowedNssai", false⟩, ⟨"defaultConfiguredSnssaiInd", .flag, false⟩,
    ⟨"requestedNssai", slices, false⟩, ⟨"mappingOfNssai", .list 1 (.object "MappingOfSnssai"), false⟩, ⟨"ueSupNssrgInd", .flag, false⟩, ⟨"suppressNssrgInd", .flag, false⟩, ⟨"rejectedNssaiRa", slices, false⟩, ⟨"nsagSupported", .flag, false⟩]),
  ("NsagInfo", [⟨"nsagIds", .list 1 (.number none), true⟩, ⟨"snssaiList", slices, true⟩, ⟨"taiList", tais, false⟩, ⟨"taiRangeList", ranges, false⟩]),
  ("SnssaiInfo", [⟨"nsiIds", .list 1 .text, false⟩]),
  ("NssaiAvailabilityInfo", [⟨"supportedNssaiAvailabilityData", .list 1 (.object "SupportedNssaiAvailabilityData"), true⟩, ⟨"supportedFeatures", .features, false⟩, ⟨"amfSetId", .amfSet, false⟩]),
  ("SupportedNssaiAvailabilityData", [⟨"tai", .object "Tai", true⟩, ⟨"supportedSnssaiList", .list 1 (.object "ExtSnssai"), true⟩, ⟨"taiList", tais, false⟩, ⟨"taiRangeList", ranges, false⟩, ⟨"nsagInfos", .list 1 (.object "NsagInfo"), false⟩]),
  ("AuthorizedNssaiAvailabilityData", [⟨"tai", .object "Tai", true⟩, ⟨"supportedSnssaiList", .list 1 (.object "ExtSnssai"), true⟩, ⟨"restrictedSnssaiList", .list 1 (.object "RestrictedSnssai"), false⟩, ⟨"taiList", tais, false⟩, ⟨"taiRangeList", ranges, false⟩,
    ⟨"nsagInfos", .list 1 (.object "NsagInfo"), false⟩]),
  ("RestrictedSnssai", [⟨"homePlmnId", .object "PlmnId", true⟩, ⟨"sNssaiList", .list 1 (.object "ExtSnssai"), true⟩, ⟨"homePlmnIdList", .list 1 (.object "PlmnId"), false⟩, ⟨"roamingRestriction", .flag, false⟩]),
  ("AuthorizedNssaiAvailabilityInfo", [⟨"authorizedNssaiAvailabilityData", .list 1 (.object "AuthorizedNssaiAvailabilityData"), true⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("NssfEventSubscriptionCreateData", [⟨"nfNssaiAvailabilityUri", .link, true⟩, ⟨"taiList", .list 0 (.object "Tai"), false⟩, ⟨"event", .among eventTypes, true⟩, ⟨"additionalEvents", .list 1 (.among eventTypes), false⟩, ⟨"expiry", .dateTime, false⟩, ⟨"amfSetId", .amfSet, false⟩,
    ⟨"taiRangeList", ranges, false⟩, ⟨"amfId", .instanceId, false⟩, ⟨"supportedFeatures", .features, false⟩, ⟨"allAmfSetTaiInd", .flag, false⟩, ⟨"nsrpSubscribeInfo", .object "SnssaiReplacementSubscribeInfo", false⟩,
    ⟨"nsiunSubscribeInfo", .object "NsiUnavailabilitySubscribeInfo", false⟩, ⟨"validityTimeSubList", slices, false⟩]),
  ("NssfEventSubscriptionCreatedData", [⟨"subscriptionId", .text, true⟩, ⟨"expiry", .dateTime, false⟩, ⟨"authorizedNssaiAvailabilityData", .list 1 (.object "AuthorizedNssaiAvailabilityData"), false⟩, ⟨"supportedFeatures", .features, false⟩,
    ⟨"acceptedEvents", .list 1 (.among eventTypes), false⟩]),
  ("NssfEventNotification", [⟨"subscriptionId", .text, true⟩, ⟨"authorizedNssaiAvailabilityData", .list 0 (.object "AuthorizedNssaiAvailabilityData"), false⟩, ⟨"altNssai", .list 1 (.object "SnssaiReplaceInfo"), false⟩, ⟨"unavailableNsiList", .list 1 .text, false⟩,
    ⟨"nssaiValidityTimeInfo", .table .sliceKey .dateTime, false⟩, ⟨"nssaiValidityTimeInfoList", .table .sliceKey (.list 1 (.object "RecurTime")), false⟩]),
  ("SnssaiReplacementSubscribeInfo", [⟨"snssaiToSubscribe", .list 0 (.object "Snssai"), true⟩, ⟨"nfType", .text, true⟩, ⟨"nfId", .instanceId, true⟩, ⟨"plmnId", .object "PlmnId", false⟩]),
  ("NsiUnavailabilitySubscribeInfo", [⟨"nsiToSubscribe", .list 0 .text, false⟩, ⟨"snssaiToSubscribe", .list 0 (.object "Snssai"), false⟩]),
  ("Snssai", [⟨"sst", .number (some 255), true⟩, ⟨"sd", .hexadecimal [6], false⟩]), ("ExtSnssai", [⟨"sst", .number (some 255), true⟩, ⟨"sd", .hexadecimal [6], false⟩]),
  ("PlmnId", [⟨"mcc", .decimalDigits [3], true⟩, ⟨"mnc", .decimalDigits [2, 3], true⟩]), ("Tai", [⟨"plmnId", .object "PlmnId", true⟩, ⟨"tac", .hexadecimal [4, 6], true⟩]),
  ("TaiRange", [⟨"plmnId", .object "PlmnId", true⟩, ⟨"tacRangeList", .list 1 (.object "TacRange"), true⟩]), ("TacRange", []), ("RecurTime", []),
  ("SnssaiReplaceInfo", [⟨"snssai", .object "Snssai", true⟩, ⟨"altSnssai", .object "Snssai", false⟩, ⟨"plmnId", .object "PlmnId", false⟩]),
  ("PatchItem", [⟨"op", .among ["add", "copy", "move", "remove", "replace", "test"], true⟩, ⟨"path", .text, true⟩, ⟨"from", .text, false⟩])]

/-! ## Comparing a value with the tables -/

def amfSetForm : Abnf := exactly 3 Char.isDigit ++ "-" ++ .run 2 (some 3) Char.isDigit ++ "-" ++ exactly 2 isHex ++ "-" ++ exactly 1 (fun c => '0' ≤ c && c ≤ '3') ++ exactly 2 isHex
/-- An S-NSSAI as text: an SST from 0 to 255 without useless zero, and "-" and six hexadecimal digits if it has a slice differentiator. -/
def isSliceKey (s : String) : Bool :=
  let sst := s.toList.takeWhile Char.isDigit; let rest := s.toList.dropWhile Char.isDigit
  (decimalNumber sst).any (fun n => n < 256 && toString n == String.ofList sst) && (rest.isEmpty || (rest.length == 7 && rest.head? == some '-' && (rest.drop 1).all isHex))
/-- A value has this form. `fuel` bounds the depth. -/
def fitsForm : (fuel : Nat) → NssfForm → Json → Bool
  | 0, _, _ => false
  | _ + 1, .text, j => j.isString
  | _ + 1, .flag, .bool _ => true
  | _ + 1, .link, .string s => uri.accepts s
  | _ + 1, .dateTime, j => j.isDateTime
  | _ + 1, .instanceId, .string s => uuid.accepts s
  | _ + 1, .features, .string s => s.toList.all isHex
  | _ + 1, .amfSet, .string s => amfSetForm.accepts s
  | _ + 1, .number most, .integer n => 0 ≤ n && most.all fun m => n ≤ (m : Int)
  | _ + 1, .hexadecimal l, .string s => s.toList.all isHex && l.contains s.toList.length
  | _ + 1, .decimalDigits l, .string s => s.toList.all Char.isDigit && l.contains s.toList.length
  | _ + 1, .among l, j => j.isOneOf l
  | _ + 1, .sliceKey, .string s => isSliceKey s
  | _ + 1, .nrfService, .string s => Nrf.startsWithText s "nnrf-"
  | fuel + 1, .object type, .object l => match nssfTypes.find? (·.1 == type) with
    | some (_, attributes) => attributes.all fun a => (if a.mandatory then Json.one else Json.atMostOne) (.object l) a.name (fitsForm fuel a.form)
    | none => false
  | fuel + 1, .list least item, .array l => least ≤ l.length && l.all (fitsForm fuel item)
  | fuel + 1, .table key item, .object l => !l.isEmpty && l.all fun (k, v) => fitsForm fuel key (.string k) && fitsForm fuel item v
  | _ + 1, _, _ => false

/-- The value that a message carries, with the form that the tables of its method or of its status code give to it. A response without entry in the tables, such as 204, has none. -/
def typedContent {a : String} (x : NssfSent a) : Option (NssfForm × Json) := match x.op with
  | some .getSliceInformation => if x.isRequest then some (.object "query", x.query) else if x.status == 200 then some (.object "AuthorizedNetworkSliceInfo", x.json) else none
  | some .putAvailability => if x.isRequest then some (.object "NssaiAvailabilityInfo", x.json) else if x.status == 200 then some (.object "AuthorizedNssaiAvailabilityInfo", x.json) else none
  | some .patchAvailability => if x.isRequest then some (.list 1 (.object "PatchItem"), x.json) else if x.status == 200 then some (.object "AuthorizedNssaiAvailabilityInfo", x.json) else none
  | some .subscribeToEvents => if x.isRequest then some (.object "NssfEventSubscriptionCreateData", x.json) else if x.status == 201 then some (.object "NssfEventSubscriptionCreatedData", x.json) else none
  | some .patchSubscription => if x.isRequest then some (.list 1 (.object "PatchItem"), x.json) else if x.status == 200 then some (.object "NssfEventSubscriptionCreatedData", x.json) else none
  | some .notifyEvents => if x.isRequest then some (.object "NssfEventNotification", x.json) else none
  | _ => none
def hasTypedContent {a : String} (x : NssfSent a) : Bool := (typedContent x).isSome
def contentFits {a : String} (x : NssfSent a) : Bool := (typedContent x).all fun (f, j) => fitsForm 16 f j

/-! ## Rules -/

/-- The query of a request for slice information has the parameters `nf-type` and `nf-id`, and each parameter that it has, once and with a value of its data type. The objects in them have their mandatory attributes, each attribute at most once and of its data type, and no empty array: SliceInfoForRegistration, SliceInfoForPDUSession, SliceInfoForUEConfigurationUpdate, SubscribedSnssai, AllowedNssai, AllowedSnssai, MappingOfSnssai (`nssfTypes`). -/
abbrev sliceRequestHasItsTypes : Rule (NssfSent "types of a request for slice information") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.3"⟩, ⟨"29.531", "6.1.6.2.5"⟩, ⟨"29.531", "6.1.6.2.6"⟩, ⟨"29.531", "6.1.6.2.8"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.11"⟩,
    ⟨"29.531", "6.1.6.2.13"⟩, ⟨"29.531", "6.1.6.3.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true
  demands x := contentFits x = true
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1,\"sd\":\"0000ab\"},\"roamingIndication\":\"NON_ROAMING\"}")] }
  broken := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1,\"sd\":\"0000ab\"}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceRequestHasItsTypes.watch : Watch sliceRequestHasItsTypes where read := nssfMessages "types of a request for slice information"

/-- The answer 200 to a request for slice information has a body of the type AuthorizedNetworkSliceInfo. It and the objects in it have their mandatory attributes, each attribute at most once and of its data type, and neither an empty array nor an empty map: AllowedNssai with its access type, AllowedSnssai, ConfiguredSnssai, NsiInformation with the URI of an NRF, MappingOfSnssai, NsagInfo, SnssaiInfo; the keys of `nrfOauth2Required` are names of NRF services, those of `snssaiInfoRspData` are S-NSSAIs; the target AMF set has MCC, MNC, region and set (`nssfTypes`). -/
abbrev sliceInformationHasItsTypes : Rule (NssfSent "types of slice information") where
  sources := [⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.5"⟩, ⟨"29.531", "6.1.6.2.6"⟩, ⟨"29.531", "6.1.6.2.7"⟩, ⟨"29.531", "6.1.6.2.8"⟩, ⟨"29.531", "6.1.6.2.12"⟩,
    ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.1.6.2.15"⟩, ⟨"29.531", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.answersTo [.getSliceInformation] = true ∧ hasTypedContent x = true
  demands x := contentFits x = true
  respected := { sent := nssfAnswer (sliceAsk []) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}],\"accessType\":\"3GPP_ACCESS\"}],\"targetAmfSet\":\"123-45-0a-3ff\",\"nrfOauth2Required\":{\"nnrf-disc\":false}}" }
  broken := { sent := nssfAnswer (sliceAsk []) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}}]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceInformationHasItsTypes.watch : Watch sliceInformationHasItsTypes where read := nssfMessages "types of slice information"

/-- The body of a request to the NSSAIAvailability service has the type of its method: PUT of the availability information, NssaiAvailabilityInfo; POST of a subscription, NssfEventSubscriptionCreateData; PATCH of either, a JSON Patch document with one instruction or more. It and the objects in it have their mandatory attributes, each attribute at most once and of its data type; arrays are not empty, except `taiList` of a subscription and the lists of what to watch for a replacement. Event types are the four that the text defines; an AMF set has MCC, MNC, region and set (`nssfTypes`). -/
abbrev availabilityRequestHasItsTypes : Rule (NssfSent "types of a request on availability") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩,
    ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.6.2.2"⟩, ⟨"29.531", "6.2.6.2.3"⟩, ⟨"29.531", "6.2.6.2.7"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.11"⟩, ⟨"29.531", "6.2.6.2.12"⟩,
    ⟨"29.531", "6.2.6.3.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription] = true
  demands x := contentFits x = true
  respected := { sent := nssfAsk .subscribeToEvents "{\"nfNssaiAvailabilityUri\":\"https://amf1.example.com/notify/7\",\"event\":\"SNSSAI_STATUS_CHANGE_REPORT\",\"taiList\":[{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}]}" }
  broken := { sent := nssfAsk .putAvailability "{\"supportedNssaiAvailabilityData\":[]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availabilityRequestHasItsTypes.watch : Watch availabilityRequestHasItsTypes where read := nssfMessages "types of a request on availability"

/-- The body that the NSSF sends has the type of its case: the answer 200 to a PUT or a PATCH of the availability information, AuthorizedNssaiAvailabilityInfo; the answer 201 to the creation of a subscription and the answer 200 to its modification, NssfEventSubscriptionCreatedData; a notification, one NssfEventNotification. It and the objects in it have their mandatory attributes, each attribute at most once and of its data type. Arrays and maps are not empty, except `authorizedNssaiAvailabilityData` in a notification; the keys of the maps of validity times are S-NSSAIs written as text (`nssfTypes`). -/
abbrev availabilityInformationHasItsTypes : Rule (NssfSent "types of availability information") where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.1.6.3.2"⟩, ⟨"29.531", "6.2.3.2.3.1"⟩,
    ⟨"29.531", "6.2.3.2.3.2"⟩, ⟨"29.531", "6.2.3.3.3.1"⟩, ⟨"29.531", "6.2.3.4.3.2"⟩, ⟨"29.531", "6.2.5.2.3.1"⟩, ⟨"29.531", "6.2.6.2.4"⟩, ⟨"29.531", "6.2.6.2.5"⟩, ⟨"29.531", "6.2.6.2.6"⟩,
    ⟨"29.531", "6.2.6.2.9"⟩, ⟨"29.531", "6.2.6.2.10"⟩, ⟨"29.531", "6.2.6.3.3"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := (x.answersTo [.putAvailability, .patchAvailability, .subscribeToEvents, .patchSubscription] = true ∨ x.asksFor [.notifyEvents] = true) ∧ hasTypedContent x = true
  demands x := contentFits x = true
  respected := { sent := nssfNotice "{\"subscriptionId\":\"sub-7\",\"nssaiValidityTimeInfoList\":{\"1-0000ab\":[{\"recurType\":\"DAILY\"}]}}" }
  broken := { sent := nssfNotice "{\"authorizedNssaiAvailabilityData\":[]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availabilityInformationHasItsTypes.watch : Watch availabilityInformationHasItsTypes where read := nssfMessages "types of availability information"

/-- The lists of allowed S-NSSAIs in the message, one for each access. -/
def allowedLists {a : String} (x : NssfSent a) : List Json := ((Nrf.objectsIn 16 (if x.isRequest then x.query else x.json)).filter (·.has "accessType")).flatMap (·.values "allowedSnssaiList")

/-- An Allowed NSSAI, in a request or in an answer, has eight S-NSSAIs at most: the number that 24.501 sets. -/
abbrev allowedNssaiIsBounded : Rule (NssfSent "length of an Allowed NSSAI") where
  sources := [⟨"29.531", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.opIn [.getSliceInformation] = true ∧ allowedLists x ≠ []
  demands x := ∀ l ∈ allowedLists x, l.items.length ≤ 8
  respected := { sent := nssfAnswer (sliceAsk []) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}},{\"allowedSnssai\":{\"sst\":2}},{\"allowedSnssai\":{\"sst\":3}},{\"allowedSnssai\":{\"sst\":4}},{\"allowedSnssai\":{\"sst\":5}},{\"allowedSnssai\":{\"sst\":6}},{\"allowedSnssai\":{\"sst\":7}},{\"allowedSnssai\":{\"sst\":8}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  broken := { sent := nssfAnswer (sliceAsk []) 200 "{\"allowedNssaiList\":[{\"allowedSnssaiList\":[{\"allowedSnssai\":{\"sst\":1}},{\"allowedSnssai\":{\"sst\":2}},{\"allowedSnssai\":{\"sst\":3}},{\"allowedSnssai\":{\"sst\":4}},{\"allowedSnssai\":{\"sst\":5}},{\"allowedSnssai\":{\"sst\":6}},{\"allowedSnssai\":{\"sst\":7}},{\"allowedSnssai\":{\"sst\":8}},{\"allowedSnssai\":{\"sst\":9}}],\"accessType\":\"3GPP_ACCESS\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedNssaiIsBounded.watch : Watch allowedNssaiIsBounded where read := nssfMessages "length of an Allowed NSSAI"

end FiveG.Nssf
