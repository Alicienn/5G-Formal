import FiveG.Nrf.Answers
import FiveG.Nrf.NfmApi
import FiveG.Nssf.Node
import FiveG.Sbi.Bounds
import FiveG.Nrf.BootstrapApi

/-! The table of the query parameters of a discovery request (29.510 6.2.3.2.3.1), as data: what the value of each one looks like, the NF types for which it may be there, and the parameters that it needs beside it; and how the rules read a request and its answer.
The rules are in `DiscoveryParameters.lean`, for what the consumer sends, in `DiscoverySelection.lean`, for the profiles that the NRF returns, and in `DiscoveryAnswers.lean`, for its preferences and its errors. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Values of parameters -/

/-- A query writes an array of texts as its items separated by commas, and an object, or an array of objects, in JSON. -/
def isJsonText (v : String) : Bool := startsWithText v "{" || startsWithText v "["
/-- The value as JSON: itself if it is written so, otherwise the text. -/
def valueOf (v : String) : Json := if isJsonText v then (Json.read (ascii v)).getD .null else .string v
/-- The items of the value: those of an array, or the value itself. -/
def itemsOf (v : String) : List Json := if isJsonText v then (match valueOf v with | .array l => l | j => [j]) else (Http.pieces ',' v.toList []).map .string

def isFilled (v : String) : Bool := v != ""
def isFlag (v : String) : Bool := v == "true" || v == "false"
def isOnlyTrue (v : String) : Bool := v == "true"
/-- So many decimal digits. -/
def isDigitText (least most : Nat) (v : String) : Bool := v.toList.all Char.isDigit && least ≤ v.toList.length && v.toList.length ≤ most
/-- An integer within these bounds. -/
def isCount (least most : Nat) (v : String) : Bool := (decimalNumber v.toList).any fun n => least ≤ n && n ≤ most
def isFeatureMask (v : String) : Bool := v.toList.all isHex
/-- So many items at least, separated by commas, each of this form. -/
def isTextList (least : Nat) (item : String → Bool) (v : String) : Bool := least ≤ (Http.pieces ',' v.toList []).length && (Http.pieces ',' v.toList []).all item
def inJson (form : Json → Bool) (v : String) : Bool := isJsonText v && form (valueOf v)
/-- An array of at least one item of this form, written in JSON. -/
def isJsonList (form : Json → Bool) (v : String) : Bool := inJson (Json.isArrayOf form) v
/-- A map of at least one entry, with this form of its keys and of its values. -/
def isJsonMap (key : String → Bool) (form : Json → Bool) (v : String) : Bool := isJsonText v && !(entriesOf (valueOf v)).isEmpty && (entriesOf (valueOf v)).all fun (k, j) => key k && form j

def textThat (p : String → Bool) (j : Json) : Bool := j.string?.any p
def isPlmnObject (j : Json) : Bool := j.one "mcc" (textThat (isDigitText 3 3)) && j.one "mnc" (textThat (isDigitText 2 3))
def isSnpnObject (j : Json) : Bool := isPlmnObject j && j.one "nid" (textThat fun s => s.toList.length == 11 && s.toList.all isHex)
def isSlice (j : Json) : Bool := j.one "sst" (fun n => n.integer?.any fun i => 0 ≤ i && i ≤ 255) && j.atMostOne "sd" (textThat fun s => s.toList.length == 6 && s.toList.all isHex)
def isTai (j : Json) : Bool := j.one "plmnId" isPlmnObject && j.one "tac" (textThat fun s => (s.toList.length == 4 || s.toList.length == 6) && s.toList.all isHex)
def isGuami (j : Json) : Bool := j.one "plmnId" isPlmnObject && j.one "amfId" (textThat fun s => s.toList.length == 6 && s.toList.all isHex)
/-- S-NSSAIs of one PLMN. -/
def isPlmnSlices (j : Json) : Bool := j.one "plmnId" isPlmnObject && j.one "sNssaiList" (Json.isArrayOf isSlice)
def isEnterpriseCode (s : String) : Bool := isDigitText 6 6 s
def isVendorFeatures : Json → Bool := Json.isArrayOf fun f => f.one "featureName" Json.isString && f.one "featureVersion" Json.isString
/-- A Presence Reporting Area that the core network predefines. -/
def isCorePra (s : String) : Bool := isCount 8388608 16777215 s
def isLocality (j : Json) : Bool := j.one "localityType" Json.isString && j.one "localityValue" Json.isString

/-- The Network Identifier of a DNN, and its Operator Identifier, the labels `mnc<MNC>.mcc<MCC>.gprs` at its end, if it has one.
From: 29.510 6.2.3.2.3.1
Also: APN, Access Point Name -/
structure DnnParts where
  network : String
  operator : Option String
deriving DecidableEq
def dnnParts (dnn : String) : DnnParts :=
  let labels := (Http.pieces '.' dnn.toList []).map fun s => String.ofList (s.toList.map Char.toLower)
  let join (l : List String) : String := l.foldl (fun s p => if s == "" then p else s ++ "." ++ p) ""
  let last := labels.drop (labels.length - 3)
  if labels.length ≥ 3 && last.getLast? == some "gprs" && startsWithText (last.headD "") "mnc" then ⟨join (labels.take (labels.length - 3)), some (join last)⟩ else ⟨join labels, none⟩
/-- It contains a Network Identifier. -/
def isDnn (v : String) : Bool := (dnnParts v).network != ""
/-- The Operator Identifier of this PLMN, with an MNC of three digits. -/
def operatorIdentifier (mcc mnc : String) : String := "mnc" ++ (if mnc.toList.length == 2 then "0" else "") ++ mnc ++ ".mcc" ++ mcc ++ ".gprs"

/-! ## The table -/

/-- A query parameter: its value, when it is there, `fits`. `targets`: the NF types for which the table lets it be there; none written when the table names none, or only examples. `needs`: the parameters that have to be there with it.
From: 29.510 6.2.3.2.3.1 -/
structure QueryRow where
  name : String
  fits : String → Bool
  targets : List String := []
  needs : List String := []

/-- The parameters that have a cardinality of at most one value; an array or a map is one value. -/
def queryRows : List QueryRow := [
  ⟨"target-nf-type", isFilled, [], []⟩, ⟨"requester-nf-type", isFilled, [], []⟩, ⟨"preferred-collocated-nf-types", isTextList 1 isFilled, [], []⟩, ⟨"requester-nf-instance-id", uuid.accepts, [], []⟩,
  ⟨"service-names", isTextList 1 isFilled, [], []⟩, ⟨"requester-nf-instance-fqdn", fqdn.accepts, [], []⟩, ⟨"target-plmn-list", isJsonList isPlmnObject, [], []⟩, ⟨"requester-plmn-list", isJsonList isPlmnObject, [], []⟩,
  ⟨"requester-snpn-list", isJsonList isSnpnObject, [], []⟩, ⟨"target-nf-instance-id", uuid.accepts, [], []⟩, ⟨"target-nf-instance-id-list", isTextList 2 uuid.accepts, [], []⟩, ⟨"target-nf-fqdn", fqdn.accepts, [], []⟩, ⟨"hnrf-uri", uri.accepts, [], []⟩,
  ⟨"snssais", isJsonList isSlice, [], []⟩, ⟨"additional-snssais", isJsonList isSlice, [], ["snssais"]⟩, ⟨"requester-snssais", isJsonList isSlice, [], []⟩, ⟨"plmn-specific-snssai-list", isJsonList isPlmnSlices, [], []⟩,
  ⟨"requester-plmn-specific-snssai-list", isJsonList isPlmnSlices, [], []⟩, ⟨"nsi-list", isTextList 1 isFilled, [], []⟩, ⟨"dnn", isDnn, [], []⟩, ⟨"ipv4-index", isFilled, ["UPF", "SMF"], ["dnn"]⟩, ⟨"ipv6-index", isFilled, ["UPF", "SMF"], ["dnn"]⟩,
  ⟨"smf-serving-area", isFilled, ["UPF"], []⟩, ⟨"mbsmf-serving-area", isFilled, ["MB_UPF"], []⟩, ⟨"tai", inJson isTai, [], []⟩, ⟨"amf-region-id", fun s => s.toList.length == 2 && s.toList.all isHex, [], []⟩,
  ⟨"amf-set-id", fun s => s.toList.length == 3 && s.toList.all isHex, [], []⟩, ⟨"guami", inJson isGuami, [], []⟩, ⟨"supi", isFilled, [], []⟩, ⟨"ue-ipv4-address", isFilled, ["BSF", "PCSCF", "UPF"], []⟩, ⟨"ip-domain", isFilled, ["BSF", "UPF"], []⟩,
  ⟨"ue-ipv6-prefix", isFilled, ["BSF", "PCSCF", "UPF"], []⟩, ⟨"pgw-ind", isFlag, [], []⟩, ⟨"preferred-pgw-ind", isFlag, [], []⟩, ⟨"pgw", fqdn.accepts, [], []⟩, ⟨"pgw-ip", inJson Json.isObject, [], []⟩,
  ⟨"gpsi", isFilled, ["CHF", "PCF", "BSF", "UDM", "TSCTSF", "UDR", "PCSCF"], []⟩, ⟨"external-group-identity", isFilled, ["UDM", "UDR", "HSS", "TSCTSF"], []⟩, ⟨"pfd-data", inJson Json.isObject, ["NEF"], []⟩, ⟨"data-set", isFilled, ["UDR"], []⟩,
  ⟨"routing-indicator", isDigitText 1 4, ["AUSF", "AANF", "UDM"], []⟩, ⟨"group-id-list", isTextList 1 isFilled, ["UDR", "UDM", "HSS", "PCF", "AUSF", "BSF", "UDSF", "CHF", "PCSCF"], []⟩, ⟨"dnai-list", isTextList 1 isFilled, ["UPF", "SMF", "EASDF", "NEF"], []⟩,
  ⟨"upf-iwk-eps-ind", isFlag, [], []⟩, ⟨"chf-supported-plmn", inJson isPlmnObject, ["CHF"], []⟩, ⟨"preferred-locality", isFilled, [], []⟩, ⟨"ext-preferred-locality", isJsonMap isPositive (Json.isArrayOf isLocality), [], []⟩,
  ⟨"access-type", (["3GPP_ACCESS", "NON_3GPP_ACCESS"].contains ·), [], []⟩, ⟨"supported-features", isFeatureMask, [], ["service-names"]⟩, ⟨"required-features", isTextList 1 isFeatureMask, [], ["service-names"]⟩, ⟨"complex-query", inJson Json.isObject, [], []⟩,
  ⟨"limit", isPositive, [], []⟩, ⟨"max-payload-size", isCount 0 2000, [], []⟩, ⟨"max-payload-size-ext", isDigitText 1 12, [], []⟩, ⟨"pdu-session-types", isTextList 1 isFilled, [], []⟩, ⟨"event-id-list", isTextList 1 isFilled, [], []⟩,
  ⟨"nwdaf-event-list", isTextList 1 isFilled, [], []⟩, ⟨"upf-event-list", isTextList 1 isFilled, [], []⟩, ⟨"atsss-capability", inJson Json.isObject, [], []⟩, ⟨"upf-ue-ip-addr-ind", isFlag, [], []⟩, ⟨"client-type", isFilled, ["LMF", "GMLC"], []⟩,
  ⟨"lmf-id", isFilled, ["LMF"], []⟩, ⟨"an-node-type", isFilled, [], []⟩, ⟨"rat-type", isFilled, [], []⟩, ⟨"target-snpn", inJson isSnpnObject, [], []⟩, ⟨"af-ee-data", inJson Json.isObject, ["NEF"], []⟩, ⟨"w-agf-info", inJson Json.isObject, [], []⟩,
  ⟨"tngf-info", inJson Json.isObject, [], []⟩, ⟨"twif-info", inJson Json.isObject, [], []⟩, ⟨"upf-select-epdg-info", inJson Json.isObject, [], []⟩, ⟨"target-nf-set-id", isFilled, [], []⟩, ⟨"target-nf-service-set-id", isFilled, [], []⟩,
  ⟨"preferred-tai", inJson isTai, [], []⟩, ⟨"nef-id", isFilled, ["NEF"], []⟩, ⟨"preferred-nf-instances", isTextList 1 uuid.accepts, [], []⟩, ⟨"notification-type", isFilled, [], []⟩, ⟨"n1-msg-class", isFilled, [], ["notification-type"]⟩,
  ⟨"n2-info-class", isFilled, [], ["notification-type"]⟩, ⟨"serving-scope", isTextList 1 isFilled, [], []⟩, ⟨"preferred-serving-scope", isFilled, [], []⟩, ⟨"ims-domain-name", isFilled, ["DCSF"], []⟩, ⟨"imsi", isDigitText 5 15, ["HSS", "DCSF"], []⟩,
  ⟨"ims-private-identity", isFilled, ["HSS", "DCSF"], []⟩, ⟨"ims-public-identity", isFilled, ["HSS", "DCSF"], []⟩, ⟨"msisdn", isFilled, ["HSS", "DCSF"], []⟩, ⟨"internal-group-identity", isFilled, ["UDM", "NSSAAF", "TSCTSF"], []⟩,
  ⟨"preferred-api-versions", isJsonMap isFilled Json.isString, [], []⟩, ⟨"v2x-support-ind", isFlag, [], []⟩, ⟨"redundant-gtpu", isFlag, [], []⟩, ⟨"redundant-transport", isFlag, [], []⟩, ⟨"ipups", isFlag, [], []⟩, ⟨"sxa-ind", isFlag, [], []⟩,
  ⟨"scp-domain-list", isTextList 1 isFilled, [], []⟩, ⟨"address-domain", fqdn.accepts, ["SCP"], []⟩, ⟨"ipv4-addr", isFilled, ["SCP"], []⟩, ⟨"ipv6-prefix", isFilled, ["SCP"], []⟩, ⟨"served-nf-set-id", isFilled, ["SCP"], []⟩,
  ⟨"remote-plmn-id", inJson isPlmnObject, ["SCP", "SEPP"], []⟩, ⟨"remote-snpn-id", inJson isSnpnObject, ["SCP", "SEPP"], []⟩, ⟨"data-forwarding", isFlag, ["UPF"], []⟩, ⟨"preferred-full-plmn", isFlag, [], []⟩, ⟨"requester-features", isFeatureMask, [], []⟩,
  ⟨"realm-id", isFilled, ["UDSF"], []⟩, ⟨"storage-id", isFilled, ["UDSF"], ["realm-id"]⟩, ⟨"vsmf-support-ind", isFlag, ["SMF"], []⟩, ⟨"ismf-support-ind", isFlag, ["SMF"], []⟩, ⟨"nrf-disc-uri", uri.accepts, [], []⟩,
  ⟨"preferred-vendor-specific-features", isJsonMap isFilled fun j => !(entriesOf j).isEmpty && (entriesOf j).all fun (k, l) => isEnterpriseCode k && isVendorFeatures l, [], []⟩,
  ⟨"preferred-vendor-specific-nf-features", isJsonMap isFilled isVendorFeatures, [], []⟩, ⟨"required-pfcp-features", isFeatureMask, [], []⟩, ⟨"home-pub-key-id", isDigitText 1 10, ["AUSF", "UDM"], ["routing-indicator"]⟩, ⟨"prose-support-ind", isFlag, [], []⟩,
  ⟨"analytics-aggregation-ind", isFlag, ["NWDAF"], []⟩, ⟨"analytics-metadata-prov-ind", isFlag, ["NWDAF"], []⟩, ⟨"serving-nf-set-id", isFilled, ["DCCF", "NWDAF", "MFAF"], []⟩, ⟨"serving-nf-type", isFilled, ["DCCF", "NWDAF", "MFAF"], []⟩,
  ⟨"ml-analytics-info-list", isJsonList Json.isObject, [], []⟩, ⟨"nsacf-capability", inJson Json.isObject, [], []⟩, ⟨"mbs-session-id-list", isJsonList Json.isObject, ["MB_SMF"], []⟩, ⟨"area-session-id", isCount 0 65535, ["MB_SMF"], ["mbs-session-id-list"]⟩,
  ⟨"gmlc-number", isDigitText 5 15, ["GMLC"], []⟩, ⟨"upf-n6-ip", inJson Json.isObject, ["EASDF"], []⟩, ⟨"tai-list", isJsonList isTai, [], []⟩, ⟨"nf-tai-list-ind", isOnlyTrue, [], ["tai-list"]⟩,
  ⟨"preferences-precedence", isTextList 2 fun s => startsWithText s "preferred-" || startsWithText s "ext-preferred-", [], []⟩, ⟨"support-onboarding-capability", isFlag, [], []⟩, ⟨"uas-nf-functionality-ind", isFlag, ["NEF"], []⟩,
  ⟨"multi-mem-af-sess-qos-ind", isOnlyTrue, ["NEF"], []⟩, ⟨"member-ue-sel-assist-ind", isOnlyTrue, ["NEF"], []⟩, ⟨"v2x-capability", inJson Json.isObject, [], []⟩, ⟨"prose-capability", inJson Json.isObject, [], []⟩, ⟨"shared-data-id", isFilled, ["UDR"], []⟩,
  ⟨"target-hni", fqdn.accepts, [], []⟩, ⟨"target-nw-resolution", isFlag, [], []⟩, ⟨"exclude-nfinst-list", isTextList 1 uuid.accepts, [], []⟩, ⟨"exclude-nfservinst-list", isJsonList fun j => j.has "serviceInstanceId", [], []⟩,
  ⟨"exclude-nfserviceset-list", isTextList 1 isFilled, [], []⟩, ⟨"exclude-nfset-list", isTextList 1 isFilled, [], []⟩, ⟨"preferred-analytics-delays", isJsonMap isFilled Json.isInteger, [], []⟩, ⟨"high-latency-com", isOnlyTrue, [], []⟩,
  ⟨"nsac-sai", isFilled, ["NSACF"], []⟩, ⟨"complete-profile", isOnlyTrue, [], []⟩, ⟨"n32-purposes", isTextList 1 n32Purposes.contains, ["SEPP"], []⟩, ⟨"preferred-features", isJsonMap isFilled (textThat isFeatureMask), [], []⟩,
  ⟨"remote-plmn-id-roaming", inJson isPlmnObject, ["SMSF", "SMF"], []⟩, ⟨"pru-tai", inJson isTai, ["LMF"], []⟩, ⟨"pru-support-ind", isFlag, ["LMF"], []⟩, ⟨"preferred-up-positioning-ind", isOnlyTrue, ["LMF"], []⟩, ⟨"af-data", inJson Json.isObject, [], []⟩,
  ⟨"ml-accuracy-checking-ind", isOnlyTrue, [], []⟩, ⟨"analytics-accuracy-checking-ind", isOnlyTrue, [], []⟩, ⟨"ml-model-storage-ind", isOnlyTrue, [], []⟩, ⟨"data-storage-ind", isOnlyTrue, [], []⟩, ⟨"data-subscription-relocation-support-ind", isOnlyTrue, [], []⟩,
  ⟨"roaming-exchange-ind", isOnlyTrue, ["NWDAF"], []⟩, ⟨"media-capability-list", isTextList 1 isFilled, [], []⟩, ⟨"a2x-support-ind", isOnlyTrue, [], []⟩, ⟨"a2x-capability", inJson Json.isObject, [], []⟩, ⟨"ranging-sl-pos-support-ind", isOnlyTrue, [], []⟩,
  ⟨"complete-search-result", isOnlyTrue, [], []⟩, ⟨"ursp-delivery-eps-support-ind", isOnlyTrue, [], []⟩, ⟨"dns-sec-protoc", isTextList 1 isFilled, ["EASDF"], []⟩, ⟨"ind-com-with-del-disc", isOnlyTrue, [], []⟩, ⟨"ind-com-wo-del-disc", isOnlyTrue, [], []⟩,
  ⟨"vendor-ids", isTextList 1 isEnterpriseCode, ["NWDAF"], []⟩, ⟨"operator-config-capabilities", isTextList 1 isFilled, [], []⟩, ⟨"preferred-operator-config-capabilities", isTextList 1 isFilled, [], []⟩, ⟨"upf-packet-inspection-func", isTextList 1 isFilled, [], []⟩,
  ⟨"preferred-upf-packet-inspection-func", isTextList 1 isFilled, [], []⟩, ⟨"support-serving-plmn", inJson isPlmnObject, ["PCSCF"], []⟩, ⟨"2g3g-location-area", inJson Json.isObject, ["UPF"], []⟩, ⟨"vfl-caps", isJsonList Json.isObject, [], []⟩,
  ⟨"lom-tai-list", isJsonList isTai, [], []⟩, ⟨"aiml-positioning-ind", isOnlyTrue, ["LMF"], []⟩, ⟨"pra-id-list", isTextList 1 isCorePra, ["AMF"], []⟩, ⟨"aiot-area-ids", isTextList 1 isFilled, [], []⟩, ⟨"aiot-device-id", isFilled, [], []⟩,
  ⟨"any-ue-ind", isFlag, ["UDR", "UDM"], []⟩, ⟨"mac-addr", isFilled, ["BSF"], []⟩]

/-! ## Reading a discovery request and its answer -/

/-- The value that the query gives to a parameter. -/
def paramOf {a : String} (x : NrfSent a) (name : String) : Option String := (x.asked name).head?
def hasParam {a : String} (x : NrfSent a) (name : String) : Bool := !(x.asked name).isEmpty
def itemsAsked {a : String} (x : NrfSent a) (name : String) : List Json := (x.asked name).flatMap itemsOf
/-- How many items the query gives to a list. -/
def countAsked {a : String} (x : NrfSent a) (name : String) : Nat := (itemsAsked x name).length
/-- The target NF type of the request is one of these. -/
def targetIs {a : String} (x : NrfSent a) (types : List String) : Bool := (x.asked "target-nf-type").any types.contains
/-- The request comes from the NF that invokes the service, and is not one that an NRF or an SCP carries on. -/
def fromRequester {a : String} (x : NrfSent a) : Bool := x.asksFor [.discover] && x.relays.isNone && x.sent.sender.kind == .nf && !x.byNrf
/-- Two JSON values, or texts, are the same. -/
def sameValue (a b : String) : Bool := a == b || (isJsonText a && isJsonText b && Json.same (valueOf a) (valueOf b))
def holdsOne (l : List Json) (j : Json) : Bool := l.any (Json.same j)

/-- The identities of the NF instances that an answer returns, with a profile or only in the map. -/
def returnedIds (j : Json) : List String := (profilesFound j).filterMap (textAt · "nfInstanceId") ++ (j.values "nfInstanceList").flatMap fun m => (entriesOf m).map (·.1)
/-- The profiles registered at the NRF, as it knows them when it answers. -/
def registered {a : String} (x : NrfSent a) : List Json := (x.known "registered profile").map valueOf
def idOf (r : Json) : String := (textAt r "nfInstanceId").getD ""
/-- The registered profiles that the answer returns. -/
def returnedOnes {a : String} (x : NrfSent a) : List Json := (registered x).filter fun r => (returnedIds x.json).contains (idOf r)
/-- The profile of this instance as the answer gives it. -/
def returnedProfile {a : String} (x : NrfSent a) (r : Json) : List Json := (profilesFound x.json).filter fun p => textAt p "nfInstanceId" == some (idOf r)
/-- A successful answer of an NRF to a discovery request. -/
def findsProfiles {a : String} (x : NrfSent a) : Bool := x.byNrf && x.answersTo [.discover] && x.status == 200
/-- The parameters that the NRF takes into account: those of the query that it is not known not to support. -/
def considers {a : String} (x : NrfSent a) (name : String) : Bool := hasParam x name && !(x.known "query parameter that the NRF does not support").contains name

/-! ## Examples -/

/-- A text with quotation marks for its apostrophes: JSON is easier to read so. -/
def quotes (s : String) : String := String.ofList (s.toList.map fun c => if c = '\'' then '\x22' else c)
/-- The query of an AMF, or of another type of NF, that looks for an NF of the type `target`. -/
def discoveryQuery (target : String) (more : List (String × String)) (requester : String := "AMF") : String :=
  ([("target-nf-type", target), ("requester-nf-type", requester)] ++ more).foldl (fun s (n, v) => (if s == "" then "" else s ++ "&") ++ n ++ "=" ++ Nssf.percentEncode (quotes v)) ""
/-- A request of `sender` for NF instances of the type `target`. -/
def seeks (target : String) (more : List (String × String) := []) (facts : List SbiFact := []) (sender : SbiNode := aConsumer) (to : SbiNode := anNrf) : SbiSent :=
  nrfAsk .discover (query := some (discoveryQuery target more sender.nfType)) (facts := facts) (sender := sender) (to := to)
/-- The answer with these profiles to such a request; `held` are the profiles registered at the NRF. -/
def finds (target : String) (more : List (String × String)) (held : List String) (profiles : String) (facts : List SbiFact := []) (to : SbiNode := aConsumer) (rest : String := "") : SbiSent :=
  nrfReply .discover 200 (quotes ("{'validityPeriod':60,'nfInstances':[" ++ profiles ++ "]" ++ rest ++ "}")) [("cache-control", "max-age=60")] ((held.map fun p => .known "registered profile" (quotes p)) ++ facts) (to := to)
    (request := nrfRequest .discover (query := some (discoveryQuery target more to.nfType)))
/-- The answer with this error to such a request. -/
def refuses (target : String) (more : List (String × String)) (status : Nat) (problem : String) (facts : List SbiFact := []) : SbiSent :=
  nrfReply .discover status (quotes problem) [] facts (request := nrfRequest .discover (query := some (discoveryQuery target more)))
def instanceOne : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b71"
def instanceTwo : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b72"
/-- The profile of the instance `id` with these other attributes. -/
def profileText (id type : String) (more : String := "") : String := "{'nfInstanceId':'" ++ id ++ "','nfType':'" ++ type ++ "','nfStatus':'REGISTERED'" ++ (if more == "" then "" else "," ++ more) ++ "}"

end FiveG.Nrf
