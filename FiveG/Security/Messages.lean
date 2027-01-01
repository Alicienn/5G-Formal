import FiveG.Ausf.Authentication
import FiveG.Nssf.Availability

/-! What the messages between the SEAF, the AUSF and the UDM show of a primary authentication (33.501 6.1.1.4 to 6.1.4.1a).
The messages are those of 29.509 and 29.503, read as `FiveG/Ausf/Node.lean` reads them: what 33.501 calls Nausf_UEAuthentication_Authenticate is a request for the operation `authenticate`, or `confirmAka` for the confirmation of 5G AKA; the two operations of the UDM are found by the path of the request. The names of the attributes come from these two specifications. -/
namespace FiveG.Security
open FiveG.Ausf FiveG.Sbi
open FiveG.Nrf (textAt isTrue)

/-- A request to the UDM for this resource under the name of a UE: the last segment of its path. -/
def udmResource (r : Http.Request) (last : String) : Bool := r.method == "POST" && r.path.contains "nudm-ueau" && r.path.getLast? == some last
/-- The name of the UE in the path of a request to the UDM: the segment after the version. -/
def udmUser (r : Http.Request) : String := ((r.path.dropWhile (· != "nudm-ueau")).drop 2).headD ""
/-- It names a UE by its SUCI, or by its SUPI: an IMSI, a network access identifier or an identifier of a wireline access. -/
def namesUe (s : String) : Bool := s.startsWith "suci-" || ["imsi-", "nai-", "gci-", "gli-"].any fun p => s.startsWith p
/-- "mnc" and three digits, ".mcc" and three digits, then ".3gppnetwork.org", as 24.501 9.12.1 builds the identifier of a PLMN. -/
def isPlmnNetwork (s : List Char) : Bool := let d (i : Nat) : Bool := ((s.drop i).take 3).length == 3 && ((s.drop i).take 3).all Char.isDigit
  s.take 3 == "mnc".toList && d 3 && (s.drop 6).take 4 == ".mcc".toList && d 10 && s.drop 13 == ".3gppnetwork.org".toList
/-- The text is the service code "5G", a colon and the identifier of a PLMN, or of an SNPN, which adds a colon and an NID of eleven digits. -/
def isServingNetworkName (s : String) : Bool := let l := s.toList
  l.take 3 == "5G:".toList && (isPlmnNetwork (l.drop 3) || isPlmnNetwork ((l.drop 3).take 29) && (l.drop 32).length == 12 && l[32]? == some ':' && (l.drop 33).all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F'))
/-- The separation bit of an AUTN written in hexadecimal: the first bit of the AMF field, which comes after the six octets of SQN. -/
def separationBit (autn : String) : Bool := match autn.toList[12]? with | some c => "89abcdefABCDEF".toList.contains c | none => false
/-- What one kind of authentication vector of the UDM is made of. -/
def vectorParts (method : String) : List String := if method == "5G_AKA" then ["rand", "autn", "xresStar", "kausf"] else ["rand", "autn", "xres", "ckPrime", "ikPrime"]

/-! ## Examples -/

def anotherUdm : SbiNode := { ausfUdm with judged := true }
/-- A request of the AUSF to the UDM for this resource of this UE. -/
def udmAsk (user last body : String) : SbiSent :=
  { sender := anAusf, next := some anotherUdm, request := { method := "POST", path := ["nudm-ueau", "v1", user] ++ (if last == "auth-events" then [last] else ["security-information", last]), body := ascii body, headers := [("host", ausfUdm.fqdn), ("content-type", "application/json")] } }
def exampleName : String := "5G:mnc045.mcc123.3gppnetwork.org"
def exampleSuci : String := "suci-0-123-45-0-0-0-0000000001"
/-- The answer of the UDM with a vector for 5G AKA, made of these further members. -/
def udmVectorAnswer (autn more : String) : SbiSent :=
  ausfAnswer (udmAsk exampleSuci "generate-auth-data" ("{\"servingNetworkName\":\"" ++ exampleName ++ "\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}")) 200
    ("{\"authType\":\"5G_AKA\",\"authenticationVector\":{\"avType\":\"5G_HE_AKA\",\"rand\":\"00112233445566778899aabbccddeeff\",\"autn\":\"" ++ autn ++ "\",\"xresStar\":\"0123456789abcdef0123456789abcdef\"" ++ more) (sender := anotherUdm)

/-! ## Rules -/

/-- The request of the SEAF for an authentication names the UE by its SUCI or its SUPI, and gives a serving network name. -/
abbrev authenticateNamesUeAndNetwork : Rule (AusfSent "33.501: identity and network of an authentication") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.asksFor [.authenticate] = true ∧ x.sent.sender.nfType = "AMF"
  demands x := (textAt x.json "supiOrSuci").any namesUe = true ∧ (textAt x.json "servingNetworkName").isSome = true
  respected := { sent := ausfAsk .authenticate ("{\"supiOrSuci\":\"" ++ exampleSuci ++ "\",\"servingNetworkName\":\"" ++ exampleName ++ "\"}") }
  broken := { sent := ausfAsk .authenticate ("{\"supiOrSuci\":\"" ++ exampleSuci ++ "\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticateNamesUeAndNetwork.watch : Watch authenticateNamesUeAndNetwork where read := ausfMessages "33.501: identity and network of an authentication"

/-- The serving network name that the SEAF gives is the service code "5G", a colon and the identifier of the serving network, in the form of 24.501 for a PLMN, and with the NID behind it for an SNPN. -/
abbrev servingNetworkNameHasItsForm : Rule (AusfSent "33.501: form of the serving network name") where
  sources := [⟨"33.501", "6.1.1.4.1"⟩, ⟨"33.501", "6.1.1.4.3"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.asksFor [.authenticate] = true ∧ x.sent.sender.nfType = "AMF" ∧ (textAt x.json "servingNetworkName").isSome = true
  demands x := (textAt x.json "servingNetworkName").all isServingNetworkName = true
  respected := authenticateNamesUeAndNetwork.respected.sent |> fun s => { sent := s }
  broken := { sent := ausfAsk .authenticate ("{\"supiOrSuci\":\"" ++ exampleSuci ++ "\",\"servingNetworkName\":\"mnc045.mcc123.3gppnetwork.org\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNetworkNameHasItsForm.watch : Watch servingNetworkNameHasItsForm where read := ausfMessages "33.501: form of the serving network name"

/-- For 5G AKA, the answer of the AUSF to the first request holds RAND, AUTN and HXRES*. -/
abbrev servingVectorIsGiven : Rule (AusfSent "33.501: 5G SE AV") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate] 201 = true ∧ textAt x.json "authType" = some "5G_AKA"
  demands x := ∀ n ∈ ["rand", "autn", "hxresStar"], (Nssf.within x.json "5gAuthData").has n = true
  respected := { sent := ausfAnswer authenticateNamesUeAndNetwork.respected.sent 201 "{\"authType\":\"5G_AKA\",\"5gAuthData\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"autn\":\"001122334455800066778899aabbccdd\",\"hxresStar\":\"0123456789abcdef0123456789abcdef\"}}" }
  broken := { sent := ausfAnswer authenticateNamesUeAndNetwork.respected.sent 201 "{\"authType\":\"5G_AKA\",\"5gAuthData\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"hxresStar\":\"0123456789abcdef0123456789abcdef\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingVectorIsGiven.watch : Watch servingVectorIsGiven where read := ausfMessages "33.501: 5G SE AV"

/-- This answer holds neither KSEAF, which the AUSF keeps until the UE has answered, nor XRES* and KAUSF, which were replaced. -/
abbrev servingVectorHidesTheKeys : Rule (AusfSent "33.501: keys in the first answer") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate] 201 = true ∧ textAt x.json "authType" = some "5G_AKA"
  demands x := ∀ n ∈ ["kseaf", "kausf", "xresStar"], x.json.has n = false ∧ (Nssf.within x.json "5gAuthData").has n = false
  respected := { sent := servingVectorIsGiven.respected.sent }
  broken := { sent := ausfAnswer authenticateNamesUeAndNetwork.respected.sent 201 "{\"authType\":\"5G_AKA\",\"5gAuthData\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"autn\":\"001122334455800066778899aabbccdd\",\"hxresStar\":\"0123456789abcdef0123456789abcdef\"},\"kseaf\":\"00\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingVectorHidesTheKeys.watch : Watch servingVectorHidesTheKeys where read := ausfMessages "33.501: keys in the first answer"

/-- The answer of the AUSF to the confirmation of 5G AKA tells the result; it holds KSEAF after a success, and only then. -/
abbrev confirmationAnswerGivesTheKey : Rule (AusfSent "33.501: KSEAF after the confirmation") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.confirmAka] 200 = true
  demands x := (textAt x.json "authResult").isSome = true ∧ x.json.has "kseaf" = (textAt x.json "authResult" == some "AUTHENTICATION_SUCCESS")
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"supi\":\"imsi-123450000000001\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_FAILURE\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmationAnswerGivesTheKey.watch : Watch confirmationAnswerGivesTheKey where read := ausfMessages "33.501: KSEAF after the confirmation"

/-- The request of the AUSF to the UDM for authentication data names the UE by its SUCI or its SUPI, in the path, and gives the serving network name. -/
abbrev udmRequestNamesUeAndNetwork : Rule (AusfSent "33.501: request for authentication data") where
  sources := [⟨"33.501", "6.1.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ x.byAusf = true ∧ udmResource x.request "generate-auth-data" = true
  demands x := namesUe (udmUser x.request) = true ∧ (textAt x.json "servingNetworkName").isSome = true
  respected := { sent := udmAsk exampleSuci "generate-auth-data" ("{\"servingNetworkName\":\"" ++ exampleName ++ "\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") }
  broken := { sent := udmAsk exampleSuci "generate-auth-data" "{\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmRequestNamesUeAndNetwork.watch : Watch udmRequestNamesUeAndNetwork where read := ausfMessages "33.501: request for authentication data"

/-- It is the answer of a UDM with authentication data. -/
def givesAuthenticationData {a : String} (x : AusfSent a) : Bool := !x.isRequest && x.sent.sender.nfType == "UDM" && udmResource x.request "generate-auth-data" && x.status == 200
/-- The methods whose vector the UDM makes itself. -/
def akaMethods : List String := ["5G_AKA", "EAP_AKA_PRIME"]

/-- The answer of the UDM says for which method the vector is, and holds the whole vector: RAND, AUTN, XRES* and KAUSF for 5G AKA; RAND, AUTN, XRES, CK' and IK' for EAP-AKA'. -/
abbrev udmGivesTheWholeVector : Rule (AusfSent "33.501: vector of the UDM") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true ∧ (x.json.has "authenticationVector" = true ∨ (textAt x.json "authType").any akaMethods.contains = true)
  demands x := (textAt x.json "authType").any akaMethods.contains = true ∧ ∀ n ∈ vectorParts ((textAt x.json "authType").getD ""), (Nssf.within x.json "authenticationVector").has n = true
  respected := { sent := udmVectorAnswer "001122334455800066778899aabbccdd" ",\"kausf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"},\"supi\":\"imsi-123450000000001\"}" }
  broken := { sent := udmVectorAnswer "001122334455800066778899aabbccdd" "},\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmGivesTheWholeVector.watch : Watch udmGivesTheWholeVector where read := ausfMessages "33.501: vector of the UDM"

/-- The AUTN of this vector has its separation bit at 1. -/
abbrev udmVectorIsForFiveG : Rule (AusfSent "33.501: separation bit") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := givesAuthenticationData x = true ∧ (textAt (Nssf.within x.json "authenticationVector") "autn").isSome = true
  demands x := (textAt (Nssf.within x.json "authenticationVector") "autn").all separationBit = true
  respected := { sent := udmGivesTheWholeVector.respected.sent }
  broken := { sent := udmVectorAnswer "001122334455000066778899aabbccdd" "}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmVectorIsForFiveG.watch : Watch udmVectorIsForFiveG where read := ausfMessages "33.501: separation bit"

/-- When the AUSF named the UE by its SUCI, the answer of the UDM with a vector holds the SUPI. -/
abbrev udmAnswersASuciWithTheSupi : Rule (AusfSent "33.501: SUPI for a SUCI") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true ∧ (textAt x.json "authType").any akaMethods.contains = true ∧ (udmUser x.request).startsWith "suci-" = true
  demands x := (textAt x.json "supi").isSome = true
  respected := { sent := udmGivesTheWholeVector.respected.sent }
  broken := { sent := udmVectorAnswer "001122334455800066778899aabbccdd" "}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAnswersASuciWithTheSupi.watch : Watch udmAnswersASuciWithTheSupi where read := ausfMessages "33.501: SUPI for a SUCI"

/-- The message in which the AUSF tells the UDM of an authentication holds the SUPI, in its path, the result, the time, the type of the authentication and the serving network name. -/
abbrev resultConfirmationIsComplete : Rule (AusfSent "33.501: result told to the UDM") where
  sources := [⟨"33.501", "6.1.4.1a"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ x.byAusf = true ∧ udmResource x.request "auth-events" = true
  demands x := (namesUe (udmUser x.request) = true ∧ (udmUser x.request).startsWith "suci-" = false) ∧ ∀ n ∈ ["success", "timeStamp", "authType", "servingNetworkName"], x.json.has n = true
  respected := { sent := udmAsk "imsi-123450000000001" "auth-events" ("{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"timeStamp\":\"2026-12-29T23:11:47Z\",\"authType\":\"5G_AKA\",\"servingNetworkName\":\"" ++ exampleName ++ "\"}") }
  broken := { sent := udmAsk "imsi-123450000000001" "auth-events" "{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"authType\":\"5G_AKA\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultConfirmationIsComplete.watch : Watch resultConfirmationIsComplete where read := ausfMessages "33.501: result told to the UDM"

/-! Names of serving networks: a PLMN, an SNPN, and three that are none. -/
example : ["5G:mnc015.mcc234.3gppnetwork.org", "5G:mnc015.mcc234.3gppnetwork.org:123456ABCDE", "mnc015.mcc234.3gppnetwork.org", "5G:mnc15.mcc234.3gppnetwork.org", "5G:"].map isServingNetworkName = [true, true, false, false, false] := by decide +kernel

/-- Each rule on these messages meets its good example once. The courses of `FiveG/Ausf/Node.lean` carry them. -/
def authenticationMessagesSubject : Subject where
  title := "5G security: the messages of an authentication between SEAF, AUSF and UDM (33.501 6.1)"
  members := [⟨authenticateNamesUeAndNetwork.watch⟩, ⟨servingNetworkNameHasItsForm.watch⟩, ⟨servingVectorIsGiven.watch⟩, ⟨servingVectorHidesTheKeys.watch⟩, ⟨confirmationAnswerGivesTheKey.watch⟩, ⟨udmRequestNamesUeAndNetwork.watch⟩, ⟨udmGivesTheWholeVector.watch⟩, ⟨udmVectorIsForFiveG.watch⟩, ⟨udmAnswersASuciWithTheSupi.watch⟩, ⟨resultConfirmationIsComplete.watch⟩]
  scenario := ausfCourseOfMessage 1 authenticateNamesUeAndNetwork.respected ++
    ausfCourseOfMessage 2 servingNetworkNameHasItsForm.respected ++
    ausfCourseOfMessage 3 servingVectorIsGiven.respected ++
    ausfCourseOfMessage 4 servingVectorHidesTheKeys.respected ++
    ausfCourseOfMessage 5 confirmationAnswerGivesTheKey.respected ++
    ausfCourseOfMessage 6 udmRequestNamesUeAndNetwork.respected ++
    ausfCourseOfMessage 7 udmGivesTheWholeVector.respected ++
    ausfCourseOfMessage 8 udmVectorIsForFiveG.respected ++
    ausfCourseOfMessage 9 udmAnswersASuciWithTheSupi.respected ++
    ausfCourseOfMessage 10 resultConfirmationIsComplete.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
