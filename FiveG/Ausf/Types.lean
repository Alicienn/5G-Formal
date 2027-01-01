import FiveG.Ausf.Node
import FiveG.Nrf.TokenApi

/-! The data types of the AUSF services: which attributes each has, of which type and how many (29.509 6.1.6, 6.2.6, 6.3.6), and the messages that carry them (6.1.3, 6.2.3, 6.3.3). When a conditional attribute is there is said in the other files. -/
namespace FiveG.Ausf
open FiveG.Sbi

/-! ## The tables -/

/-- What the value of an attribute has to be.
From: 29.509 6.1.6, 29.509 6.2.6, 29.509 6.3.6
Differs: FiveG.Nssf.NssfForm, the forms of the types of another service -/
inductive AusfForm where
  | text
  | flag
  /-- A bit mask of features in hexadecimal digits. -/
  | features
  /-- Octets in base64. -/
  | octets
  /-- So many hexadecimal digits, one of the counts. -/
  | hexadecimal (counts : List Nat)
  /-- From `least` to `most` decimal digits. -/
  | decimalDigits (least most : Nat)
  /-- An integer from 0 up to `most`. -/
  | number (most : Nat)
  | among (values : List String)
  /-- This form, or the JSON value null. -/
  | nullable (form : AusfForm)
  /-- One of these forms. -/
  | oneOf (forms : List AusfForm)
  /-- An object of a type of `ausfTypes`. -/
  | object (type : String)
  /-- An array of so many elements at least. -/
  | list (least : Nat) (item : AusfForm)
  /-- A map of at least one entry, with texts as keys and values of this form. -/
  | table (item : AusfForm)

/-- An attribute of a data type: `mandatory` if it is always there; it is never there twice.
From: 29.509 6.1.6.2, 29.509 6.2.6.2, 29.509 6.3.6.2
Differs: FiveG.Nssf.NssfAttribute, with the forms of another service -/
structure AusfAttribute where
  name : String
  form : AusfForm
  mandatory : Bool := false

def authTypes : List String := ["5G_AKA", "EAP_AKA_PRIME", "EAP_TLS", "EAP_TTLS"]
def authResults : List String := ["AUTHENTICATION_SUCCESS", "AUTHENTICATION_FAILURE", "AUTHENTICATION_ONGOING"]
def accessTechs : List String := ["NR", "EUTRAN_IN_WBS1_MODE_AND_NBS1_MODE", "EUTRAN_IN_NBS1_MODE_ONLY", "EUTRAN_IN_WBS1_MODE_ONLY", "UTRAN", "GSM_AND_ECGSM_IoT", "GSM_WITHOUT_ECGSM_IoT",
  "ECGSM_IoT_ONLY", "CDMA_1xRTT", "CDMA_HRPD", "GSM_COMPACT", "SATELLITE_NG_RAN", "SATELLITE_EUTRAN_IN_NBS1_MODE", "SATELLITE_EUTRAN_IN_WBS1_MODE"]
/-- The data types of the three services, and, for the types that they take from 29.571 and 29.503, what is needed to recognize them. A link of `_links` is one object with `href`, or an array of them. -/
def ausfTypes : List (String × List AusfAttribute) :=
  let hex32 := AusfForm.hexadecimal [32]; let key := AusfForm.hexadecimal [64]; let links := AusfForm.table (.oneOf [.object "Link", .list 1 (.object "Link")])
  let servers := AusfForm.list 1 (.object "ServerAddressingInfo"); let result := AusfForm.among authResults; [
  ("AuthenticationInfo", [⟨"supiOrSuci", .text, true⟩, ⟨"servingNetworkName", .text, true⟩, ⟨"resynchronizationInfo", .object "ResynchronizationInfo", false⟩, ⟨"pei", .text, false⟩,
    ⟨"traceData", .object "TraceData", false⟩, ⟨"udmGroupId", .text, false⟩, ⟨"routingIndicator", .decimalDigits 1 4, false⟩, ⟨"cellCagInfo", .list 1 (.hexadecimal [8]), false⟩, ⟨"n5gcInd", .flag, false⟩,
    ⟨"supportedFeatures", .features, false⟩, ⟨"nswoInd", .flag, false⟩, ⟨"disasterRoamingInd", .flag, false⟩, ⟨"onboardingInd", .flag, false⟩, ⟨"aun3Ind", .flag, false⟩]),
  ("ResynchronizationInfo", [⟨"rand", hex32, true⟩, ⟨"auts", .hexadecimal [28], true⟩]),
  ("UEAuthenticationCtx", [⟨"authType", .among authTypes, true⟩, ⟨"_links", links, true⟩, ⟨"5gAuthData", .oneOf [.object "Av5gAka", .octets], true⟩, ⟨"servingNetworkName", .text, false⟩]),
  ("Av5gAka", [⟨"rand", hex32, true⟩, ⟨"autn", hex32, true⟩, ⟨"hxresStar", hex32, true⟩]),
  ("ConfirmationData", [⟨"resStar", .nullable hex32, true⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("EapSession", [⟨"eapPayload", .nullable .octets, true⟩, ⟨"kSeaf", key, false⟩, ⟨"_links", links, false⟩, ⟨"authResult", result, false⟩, ⟨"supi", .text, false⟩, ⟨"supportedFeatures", .features, false⟩,
    ⟨"pvsInfo", servers, false⟩, ⟨"msk", .hexadecimal [128], false⟩]),
  ("ConfirmationDataResponse", [⟨"authResult", result, true⟩, ⟨"supi", .text, false⟩, ⟨"kseaf", key, false⟩, ⟨"pvsInfo", servers, false⟩]),
  ("RgAuthenticationInfo", [⟨"suci", .text, true⟩, ⟨"authenticatedInd", .flag, true⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("RgAuthCtx", [⟨"authResult", result, true⟩, ⟨"supi", .text, false⟩, ⟨"authInd", .flag, false⟩]),
  ("DeregistrationInfo", [⟨"supi", .text, true⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("ProSeAuthenticationInfo", [⟨"supiOrSuci", .text, false⟩, ⟨"5gPrukId", .text, false⟩, ⟨"relayServiceCode", .number 16777215, true⟩, ⟨"nonce1", .octets, true⟩, ⟨"servingNetworkName", .text, true⟩,
    ⟨"supportedFeatures", .features, false⟩]),
  ("ProSeAuthenticationCtx", [⟨"authType", .among authTypes, true⟩, ⟨"_links", links, true⟩, ⟨"proSeAuthData", .octets, true⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("ProSeEapSession", [⟨"eapPayload", .nullable .octets, true⟩, ⟨"knrProSe", key, false⟩, ⟨"_links", links, false⟩, ⟨"authResult", result, false⟩, ⟨"nonce2", .octets, false⟩, ⟨"5gPrukId", .text, false⟩,
    ⟨"supportedFeatures", .features, false⟩]),
  ("ProSeAuthenticationResult", [⟨"knrProSe", key, false⟩, ⟨"nonce2", .octets, false⟩, ⟨"supportedFeatures", .features, false⟩]),
  ("SorInfo", [⟨"ackInd", .flag, true⟩, ⟨"steeringContainer", .oneOf [.list 1 (.object "SteeringInfo"), .octets], false⟩, ⟨"sorHeader", .octets, false⟩, ⟨"sorTransparentInfo", .octets, false⟩,
    ⟨"supportedFeatures", .features, false⟩]),
  ("SorSecurityInfo", [⟨"sorMacIausf", hex32, true⟩, ⟨"counterSor", .hexadecimal [4], true⟩, ⟨"sorXmacIue", hex32, false⟩]),
  ("SteeringInfo", [⟨"plmnId", .object "PlmnId", true⟩, ⟨"accessTechList", .list 1 (.among accessTechs), false⟩]),
  ("UpuInfo", [⟨"upuDataList", .list 1 (.object "UpuData"), true⟩, ⟨"upuHeader", .hexadecimal [2], false⟩, ⟨"upuAckInd", .flag, true⟩, ⟨"supportedFeatures", .features, false⟩, ⟨"upuTransparentInfo", .octets, false⟩]),
  ("UpuSecurityInfo", [⟨"upuMacIausf", hex32, true⟩, ⟨"counterUpu", .hexadecimal [4], true⟩, ⟨"upuXmacIue", hex32, false⟩]),
  ("UpuData", [⟨"secPacket", .octets, false⟩, ⟨"defaultConfNssai", .list 1 (.object "Snssai"), false⟩, ⟨"routingId", .text, false⟩, ⟨"drei", .flag, false⟩, ⟨"dreiEps", .flag, false⟩, ⟨"aol", .flag, false⟩,
    ⟨"disasterCondPlmnIds", .list 1 (.object "PlmnId"), false⟩]),
  ("Snssai", [⟨"sst", .number 255, true⟩, ⟨"sd", .hexadecimal [6], false⟩]), ("PlmnId", [⟨"mcc", .decimalDigits 3 3, true⟩, ⟨"mnc", .decimalDigits 2 3, true⟩]),
  ("Link", [⟨"href", .text, true⟩]), ("TraceData", []), ("ServerAddressingInfo", [])]

/-! ## Comparing a value with the tables -/

/-- A value has this form. `fuel` bounds the depth. -/
def fitsAusfForm : (fuel : Nat) → AusfForm → Json → Bool
  | 0, _, _ => false
  | _ + 1, .text, j => j.isString
  | _ + 1, .flag, .bool _ => true
  | _ + 1, .features, .string s => s.toList.all isHex
  | _ + 1, .octets, .string s => Nrf.isBase64Text s
  | _ + 1, .hexadecimal l, .string s => s.toList.all isHex && l.contains s.toList.length
  | _ + 1, .decimalDigits least most, .string s => s.toList.all Char.isDigit && least ≤ s.toList.length && s.toList.length ≤ most
  | _ + 1, .number most, .integer n => 0 ≤ n && n ≤ (most : Int)
  | _ + 1, .among l, j => j.isOneOf l
  | _ + 1, .nullable _, .null => true
  | fuel + 1, .nullable f, j => fitsAusfForm fuel f j
  | fuel + 1, .oneOf l, j => l.any fun f => fitsAusfForm fuel f j
  | fuel + 1, .object type, .object l => match ausfTypes.find? (·.1 == type) with
    | some (_, attributes) => attributes.all fun a => (if a.mandatory then Json.one else Json.atMostOne) (.object l) a.name (fitsAusfForm fuel a.form)
    | none => false
  | fuel + 1, .list least item, .array l => least ≤ l.length && l.all (fitsAusfForm fuel item)
  | fuel + 1, .table item, .object l => !l.isEmpty && l.all fun (_, v) => fitsAusfForm fuel item v
  | _ + 1, _, _ => false

/-- The type that the body of a message has, from the tables of its method and of its status code. A response without entry in the tables, such as 204, has none. -/
def ausfTypeOf {a : String} (x : AusfSent a) : Option String := match x.op with
  | some .authenticate => if x.isRequest then some "AuthenticationInfo" else if x.status == 201 then some "UEAuthenticationCtx" else none
  | some .deregister => if x.isRequest then some "DeregistrationInfo" else none
  | some .confirmAka => if x.isRequest then some "ConfirmationData" else if x.status == 200 then some "ConfirmationDataResponse" else none
  | some .continueEap => if x.isRequest || x.status == 200 then some "EapSession" else none
  | some .authenticateRg => if x.isRequest then some "RgAuthenticationInfo" else if x.status == 201 then some "RgAuthCtx" else none
  | some .authenticateProse => if x.isRequest then some "ProSeAuthenticationInfo" else if x.status == 201 then some "ProSeAuthenticationCtx" else if x.status == 200 then some "ProSeAuthenticationResult" else none
  | some .continueProse => if x.isRequest || x.status == 200 then some "ProSeEapSession" else none
  | some .protectSor => if x.isRequest then some "SorInfo" else if x.status == 200 then some "SorSecurityInfo" else none
  | some .protectUpu => if x.isRequest then some "UpuInfo" else if x.status == 200 then some "UpuSecurityInfo" else none
  | _ => none
def hasAusfType {a : String} (x : AusfSent a) : Bool := (ausfTypeOf x).isSome
def ausfContentFits {a : String} (x : AusfSent a) : Bool := (ausfTypeOf x).all fun t => fitsAusfForm 12 (.object t) x.json

/-! ## Rules -/

/-- The body of a request of the UEAuthentication API has the type of its operation: AuthenticationInfo to start the authentication of a UE, with its SUPI or SUCI and the serving network name; DeregistrationInfo, with the SUPI, to clear a context; ConfirmationData, with the RES* or null, to confirm 5G AKA; EapSession, with an EAP packet in base64 or null, in an EAP session; RgAuthenticationInfo, with the SUCI and the indication of the W-AGF, for an FN-RG; ProSeAuthenticationInfo, with the Relay Service Code, Nonce_1 and the serving network name, for a 5G ProSe UE, and ProSeEapSession in its EAP session. It and the objects in it have their mandatory attributes, each attribute at most once and of its data type, and no empty array: the routing indicator has one to four digits, a CAG identifier eight hexadecimal digits, the Relay Service Code is below 2 to the 24 (`ausfTypes`). -/
abbrev authenticationRequestHasItsTypes : Rule (AusfSent "types of an authentication request") where
  sources := [⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩,
    ⟨"29.509", "6.1.3.2.4.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.2"⟩,
    ⟨"29.509", "6.1.6.2.6"⟩, ⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.9"⟩, ⟨"29.509", "6.1.6.2.11"⟩, ⟨"29.509", "6.1.6.2.12"⟩, ⟨"29.509", "6.1.6.2.14"⟩, ⟨"29.509", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.authenticate, .deregister, .confirmAka, .continueEap, .authenticateRg, .authenticateProse, .continueProse] = true
  demands x := ausfContentFits x = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0000-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"routingIndicator\":\"0000\"}" }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0000-0-0-0000000001\",\"routingIndicator\":\"00000\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationRequestHasItsTypes.watch : Watch authenticationRequestHasItsTypes where read := ausfMessages "types of an authentication request"

/-- The body of a successful answer of the AUSF in the UEAuthentication API has the type of its case: 201 to the start of an authentication, UEAuthenticationCtx, with the method among those of AuthType, the links and either a 5G AKA vector (RAND, AUTN and HXRES*) or an EAP packet; 200 to the confirmation of 5G AKA, ConfirmationDataResponse with the result; 200 in an EAP session, EapSession; 201 for an FN-RG, RgAuthCtx with the result; for a 5G ProSe UE, 201 ProSeAuthenticationCtx, 200 ProSeAuthenticationResult, and 200 ProSeEapSession in its EAP session. It and the objects in it have their mandatory attributes, each attribute at most once and of its data type, no empty array or map: K_SEAF and KNR_ProSe have 64 hexadecimal digits, the MSK 128, RAND, AUTN and HXRES* 32; a result is one of AuthResult (`ausfTypes`). -/
abbrev authenticationAnswerHasItsTypes : Rule (AusfSent "types of an authentication answer") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩,
    ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.3"⟩, ⟨"29.509", "6.1.6.2.4"⟩, ⟨"29.509", "6.1.6.2.5"⟩, ⟨"29.509", "6.1.6.2.7"⟩,
    ⟨"29.509", "6.1.6.2.8"⟩, ⟨"29.509", "6.1.6.2.10"⟩, ⟨"29.509", "6.1.6.2.13"⟩, ⟨"29.509", "6.1.6.2.14"⟩, ⟨"29.509", "6.1.6.2.15"⟩, ⟨"29.509", "6.1.6.2.16"⟩, ⟨"29.509", "6.1.6.3.2"⟩,
    ⟨"29.509", "6.1.6.3.3"⟩, ⟨"29.509", "6.1.6.3.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.answersTo [.authenticate, .confirmAka, .continueEap, .authenticateRg, .authenticateProse, .continueProse] = true ∧ x.byAusf = true ∧ hasAusfType x = true
  demands x := ausfContentFits x = true
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 "{\"authResult\":\"AUTHENTICATION_FAILURE\"}" }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 "{\"authResult\":\"FAILED\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationAnswerHasItsTypes.watch : Watch authenticationAnswerHasItsTypes where read := ausfMessages "types of an authentication answer"

/-- The body of a request for SoR protection is a SorInfo, with the indication of acknowledgement; its steering container is an array of at least one SteeringInfo, each with a PLMN and access technologies of AccessTech, or a secured packet in base64; the SoR Header and the transparent container are in base64. That of a request for UPU protection is a UpuInfo, with at least one UpuData and the indication of acknowledgement; the UPU Header has two hexadecimal digits. Each attribute is there at most once and of its data type, and no array is empty (`ausfTypes`). -/
abbrev protectionRequestHasItsTypes : Rule (AusfSent "types of a protection request") where
  sources := [⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.2.6.2.2"⟩, ⟨"29.509", "6.2.6.2.4"⟩, ⟨"29.509", "6.2.6.2.5"⟩, ⟨"29.509", "6.2.6.3.2"⟩,
    ⟨"29.509", "6.2.6.3.3"⟩, ⟨"29.509", "6.3.3.2.4.2.2"⟩, ⟨"29.509", "6.3.6.2.2"⟩, ⟨"29.509", "6.3.6.2.4"⟩, ⟨"29.509", "6.3.6.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor, .protectUpu] = true
  demands x := ausfContentFits x = true
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":true,\"steeringContainer\":[{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"accessTechList\":[\"NR\"]}]}" }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":true,\"steeringContainer\":[{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"accessTechList\":[\"WLAN\"]}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionRequestHasItsTypes.watch : Watch protectionRequestHasItsTypes where read := ausfMessages "types of a protection request"

/-- The answer 200 to a request for SoR protection is a SorSecurityInfo, and to one for UPU protection a UpuSecurityInfo: a MAC of 32 hexadecimal digits and a counter of 4, with an expected MAC of 32 digits if it is there (`ausfTypes`). -/
abbrev protectionAnswerHasItsTypes : Rule (AusfSent "types of a protection answer") where
  sources := [⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.2.3.2.4.2.2"⟩, ⟨"29.509", "6.2.6.2.3"⟩, ⟨"29.509", "6.2.6.3.2"⟩, ⟨"29.509", "6.3.3.2.4.2.2"⟩, ⟨"29.509", "6.3.6.2.3"⟩,
    ⟨"29.509", "6.3.6.3.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.answersTo [.protectSor, .protectUpu] = true ∧ x.byAusf = true ∧ hasAusfType x = true
  demands x := ausfContentFits x = true
  respected := { sent := ausfAnswer (ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false}") 200 "{\"upuMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterUpu\":\"0001\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false}") 200 "{\"upuMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterUpu\":\"1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionAnswerHasItsTypes.watch : Watch protectionAnswerHasItsTypes where read := ausfMessages "types of a protection answer"

end FiveG.Ausf
