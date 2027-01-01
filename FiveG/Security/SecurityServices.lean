import FiveG.Security.HomeUpdateMessages
import FiveG.Ausf.Exclusions
import FiveG.Nrf.Answers

/-! The inputs and outputs of the services of security that the AUSF, the UDM and the NRF offer, as their messages show them (33.501 14.1 to 14.3).
The messages are those of 29.509, 29.503 and 29.510, read as `FiveG/Ausf/Node.lean`, `FiveG/Security/Messages.lean` and `FiveG/Nrf/Node.lean` read them; the names of the attributes come from there. Several of these inputs are asked for in clause 6 too: the rules there are of the procedure, those here of the service, for every consumer.
The requester ID of 14.1.3 and 14.1.4 is in no attribute of 29.509: no rule asks for it. What no message shows, the NSSAAF among it, is in `ServiceOperations.lean`. -/
namespace FiveG.Security
open FiveG.Ausf FiveG.Sbi FiveG.Nrf

/-! ## The AUSF: authentication (33.501 14.1.2) -/

/-- The first request for an authentication names the UE by its SUPI or SUCI, and gives the serving network name. -/
abbrev firstRequestHasItsInputs : Rule (AusfSent "33.501 14: first request for an authentication") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF", "NSWOF"]
  applies x := x.asksFor [.authenticate] = true
  demands x := (textAt x.json "supiOrSuci").any namesUe = true ∧ (textAt x.json "servingNetworkName").isSome = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  broken := { sent := ausfAsk .authenticate "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstRequestHasItsInputs.watch : Watch firstRequestHasItsInputs where read := ausfMessages "33.501 14: first request for an authentication"

/-- This request may have the indication of the disaster roaming service, or the NSWO indicator. -/
abbrev firstRequestHasOptions : Rule (AusfSent "33.501 14: options of a request for an authentication") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .may
  actors := ["SEAF", "AMF", "NSWOF"]
  applies x := x.asksFor [.authenticate] = true
  demands x := x.json.has "disasterRoamingInd" = true ∨ x.json.has "nswoInd" = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"disasterRoamingInd\":true}" }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstRequestHasOptions.watch : Watch firstRequestHasOptions where read := ausfMessages "33.501 14: options of a request for an authentication"

/-- A request that tells a synchronisation failure gives RAND and AUTS. In 29.509 it is a new request for the authentication. -/
abbrev synchronizationFailureHasItsData : Rule (AusfSent "33.501 14: synchronisation failure told to the AUSF") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.asksFor [.authenticate] = true ∧ x.json.has "resynchronizationInfo" = true
  demands x := ∀ n ∈ ["rand", "auts"], (Nssf.within x.json "resynchronizationInfo").has n = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"resynchronizationInfo\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"auts\":\"00112233445566778899aabbccdd\"}}" }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"resynchronizationInfo\":{\"rand\":\"00112233445566778899aabbccddeeff\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronizationFailureHasItsData.watch : Watch synchronizationFailureHasItsData where read := ausfMessages "33.501 14: synchronisation failure told to the AUSF"

/-- A later request has the RES* for 5G AKA, and an EAP packet for EAP-AKA'. -/
abbrev laterRequestHasItsInput : Rule (AusfSent "33.501 14: later request of an authentication") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF", "NSWOF"]
  applies x := x.asksFor [.confirmAka, .continueEap] = true
  demands x := x.json.has (if x.opIn [.confirmAka] then "resStar" else "eapPayload") = true
  respected := { sent := ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAsk .confirmAka "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRequestHasItsInput.watch : Watch laterRequestHasItsInput where read := ausfMessages "33.501 14: later request of an authentication"

/-- The first answer has the vector for 5G AKA, which is RAND, AUTN and HXRES*, and an EAP packet for EAP-AKA'. -/
abbrev firstAnswerHasItsData : Rule (AusfSent "33.501 14: first answer of an authentication") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate] 201 = true ∧ (textAt x.json "authType").any akaMethods.contains = true
  demands x := if textAt x.json "authType" = some "5G_AKA" then ∀ n ∈ ["rand", "autn", "hxresStar"], (Nssf.within x.json "5gAuthData").has n = true else x.json.has "5gAuthData" = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}") 201 "{\"authType\":\"5G_AKA\",\"5gAuthData\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"autn\":\"001122334455800066778899aabbccdd\",\"hxresStar\":\"0123456789abcdef0123456789abcdef\"}}" }
  broken := { sent := ausfAnswer (ausfAsk .authenticate "{\"supiOrSuci\":\"suci-0-123-45-0-0-0-0000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}") 201 "{\"authType\":\"EAP_AKA_PRIME\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstAnswerHasItsData.watch : Watch firstAnswerHasItsData where read := ausfMessages "33.501 14: first answer of an authentication"

/-- The answer that ends an authentication tells the result, and after a success it has the master key: KSEAF, or the MSK where this takes its place. -/
abbrev lastAnswerHasItsResult : Rule (AusfSent "33.501 14: last answer of an authentication") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := (x.givesStatus [.confirmAka] 200 = true ∨ x.givesStatus [.continueEap] 200 = true ∧ Nssf.keysAt x.json "_links" = []) ∧ x.is .n5gcDevice = false
  demands x := x.json.has "authResult" = true ∧ (resultOf x = some "AUTHENTICATION_SUCCESS" → ∃ n ∈ ["kseaf", "kSeaf", "msk"], x.json.has n = true)
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastAnswerHasItsResult.watch : Watch lastAnswerHasItsResult where read := ausfMessages "33.501 14: last answer of an authentication"

/-- If the authentication began with a SUCI, the answer after a success may have the SUPI. -/
abbrev lastAnswerMayHaveTheSupi : Rule (AusfSent "33.501 14: SUPI in the answer of the AUSF") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.givesStatus [.confirmAka, .continueEap] 200 = true ∧ resultOf x = some "AUTHENTICATION_SUCCESS" ∧ x.is .suciGiven = true
  demands x := x.json.has "supi" = true
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"supi\":\"imsi-123450000000001\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.suciGiven, true)] }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.suciGiven, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastAnswerMayHaveTheSupi.watch : Watch lastAnswerMayHaveTheSupi where read := ausfMessages "33.501 14: SUPI in the answer of the AUSF"

/-- If the authentication began with a SUPI, the answer does not repeat it. -/
abbrev supiNeedsASuci : Rule (AusfSent "33.501 14: SUPI without SUCI") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.confirmAka, .continueEap] 200 = true ∧ x.isNot .suciGiven = true
  demands x := x.json.has "supi" = false
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.suciGiven, false)] }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"supi\":\"imsi-123450000000001\",\"kseaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.suciGiven, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiNeedsASuci.watch : Watch supiNeedsASuci where read := ausfMessages "33.501 14: SUPI without SUCI"

/-- The answer may have the MSK if the NSWO indicator came in the request, or the MSK indicator from the UDM. -/
abbrev answerMayHaveAnMsk : Rule (AusfSent "33.501 14: MSK in the answer of the AUSF") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.givesStatus [.continueEap] 200 = true ∧ resultOf x = some "AUTHENTICATION_SUCCESS" ∧ (x.is .nswoApplied = true ∨ x.is .mskIndicated = true)
  demands x := x.json.has "msk" = true
  respected := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AisACDIMAAA=\"}") 200 "{\"eapPayload\":\"AywABA==\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"msk\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.mskIndicated, true)] }
  broken := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AisACDIMAAA=\"}") 200 "{\"eapPayload\":\"AywABA==\",\"authResult\":\"AUTHENTICATION_SUCCESS\"}", told := [(.mskIndicated, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayHaveAnMsk.watch : Watch answerMayHaveAnMsk where read := ausfMessages "33.501 14: MSK in the answer of the AUSF"

/-- With neither of these two indicators, there is no MSK in the answer. -/
abbrev mskNeedsAnIndicator : Rule (AusfSent "33.501 14: MSK without indicator") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.confirmAka, .continueEap] 200 = true ∧ x.isNot .nswoApplied = true ∧ x.isNot .mskIndicated = true
  demands x := x.json.has "msk" = false
  respected := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AisACDIMAAA=\"}") 200 "{\"eapPayload\":\"AywABA==\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.nswoApplied, false), (.mskIndicated, false)] }
  broken := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AisACDIMAAA=\"}") 200 "{\"eapPayload\":\"AywABA==\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\",\"msk\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}", told := [(.nswoApplied, false), (.mskIndicated, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mskNeedsAnIndicator.watch : Watch mskNeedsAnIndicator where read := ausfMessages "33.501 14: MSK without indicator"

/-- The request to clear the stale security parameters of a UE has its SUPI. -/
abbrev deregistrationNamesTheSupi : Rule (AusfSent "33.501 14: request to clear the security parameters") where
  sources := [⟨"33.501", "14.1.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.asksFor [.deregister] = true
  demands x := (textAt x.json "supi").isSome = true
  respected := { sent := ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}" }
  broken := { sent := ausfAsk .deregister "{\"supportedFeatures\":\"0\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationNamesTheSupi.watch : Watch deregistrationNamesTheSupi where read := ausfMessages "33.501 14: request to clear the security parameters"

/-- The answer to this request, when it is accepted, gives nothing back. -/
abbrev deregistrationReturnsNothing : Rule (AusfSent "33.501 14: answer to a request to clear the security parameters") where
  sources := [⟨"33.501", "14.1.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.answersTo [.deregister] = true ∧ x.byAusf = true ∧ x.succeeds = true
  demands x := x.sent.body = []
  respected := { sent := ausfAnswer (ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}") 204 }
  broken := { sent := ausfAnswer (ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}") 200 "{\"supi\":\"imsi-123450000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationReturnsNothing.watch : Watch deregistrationReturnsNothing where read := ausfMessages "33.501 14: answer to a request to clear the security parameters"

/-! ## The AUSF: protection of what the home network sends (33.501 14.1.3, 14.1.4) -/

/-- The request to protect steering information has the SUPI and the ACK indication, and the one for an update of the UE parameters has the SUPI and the data of the update. The SUPI is in the path, and so is the name of the service. -/
abbrev protectionRequestHasItsInputs : Rule (AusfSent "33.501 14: inputs of a protection request") where
  sources := [⟨"33.501", "14.1.3"⟩, ⟨"33.501", "14.1.4"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.asksFor [.protectSor, .protectUpu] = true
  demands x := (∃ s ∈ x.request.path, namesUe s = true ∧ s.startsWith "suci-" = false) ∧ if x.opIn [.protectSor] then x.json.has "ackInd" = true else x.json.has "upuDataList" = true ∨ x.json.has "upuTransparentInfo" = true
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false}" }
  broken := { sent := ausfAsk .protectSor "{\"sorHeader\":\"AQ==\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionRequestHasItsInputs.watch : Watch protectionRequestHasItsInputs where read := ausfMessages "33.501 14: inputs of a protection request"

/-- The request about steering may have the list of preferred networks or a secured packet, or a transparent container. -/
abbrev steeringRequestMayHaveData : Rule (AusfSent "33.501 14: steering data of a protection request") where
  sources := [⟨"33.501", "14.1.3"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.asksFor [.protectSor] = true
  demands x := x.json.has "steeringContainer" = true ∨ x.json.has "sorTransparentInfo" = true
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"steeringContainer\":\"AQID\"}" }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringRequestMayHaveData.watch : Watch steeringRequestMayHaveData where read := ausfMessages "33.501 14: steering data of a protection request"

/-- The request about an update may have an ACK indication. -/
abbrev updateRequestMayAskForAck : Rule (AusfSent "33.501 14: ACK indication of an update") where
  sources := [⟨"33.501", "14.1.4"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.asksFor [.protectUpu] = true
  demands x := x.json.has "upuAckInd" = true
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":true}" }
  broken := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateRequestMayAskForAck.watch : Watch updateRequestMayAskForAck where read := ausfMessages "33.501 14: ACK indication of an update"

/-- The AUSF answers with the code that it calculated and the counter. -/
abbrev protectionGivesCodeAndCounter : Rule (AusfSent "33.501 14: output of a protection") where
  sources := [⟨"33.501", "14.1.3"⟩, ⟨"33.501", "14.1.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.protectSor, .protectUpu] 200 = true
  demands x := ∀ n ∈ codeAndCounter x, x.json.has n = true
  respected := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionGivesCodeAndCounter.watch : Watch protectionGivesCodeAndCounter where read := ausfMessages "33.501 14: output of a protection"

/-- When the acknowledgement is asked for, the AUSF also computes the code that it expects from the UE and returns it. -/
abbrev protectionGivesTheExpectedCode : Rule (AusfSent "33.501 14: expected code of a protection") where
  sources := [⟨"33.501", "14.1.3"⟩, ⟨"33.501", "14.1.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.protectSor, .protectUpu] 200 = true ∧ ackAsked x = true
  demands x := x.json.has (if x.opIn [.protectSor] then "sorXmacIue" else "upuXmacIue") = true
  respected := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":true}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\",\"sorXmacIue\":\"0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":true}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionGivesTheExpectedCode.watch : Watch protectionGivesTheExpectedCode where read := ausfMessages "33.501 14: expected code of a protection"

/-! ## The UDM (33.501 14.2) -/

/-- The request for authentication data names the UE by SUPI or SUCI and gives the serving network name. -/
abbrev udmRequestHasItsInputs : Rule (AusfSent "33.501 14: request for authentication data") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ udmResource x.request "generate-auth-data" = true
  demands x := namesUe (udmUser x.request) = true ∧ (textAt x.json "servingNetworkName").isSome = true
  respected := { sent := udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}" }
  broken := { sent := udmAsk exampleSuci "generate-auth-data" "{\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmRequestHasItsInputs.watch : Watch udmRequestHasItsInputs where read := ausfMessages "33.501 14: request for authentication data"

/-- It may tell a synchronisation failure, disaster roaming, or NSWO. -/
abbrev udmRequestHasOptions : Rule (AusfSent "33.501 14: options of a request for authentication data") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ udmResource x.request "generate-auth-data" = true
  demands x := ∃ n ∈ ["resynchronizationInfo", "disasterRoamingInd", "nswoInd"], x.json.has n = true
  respected := { sent := udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"nswoInd\":true}" }
  broken := { sent := udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmRequestHasOptions.watch : Watch udmRequestHasOptions where read := ausfMessages "33.501 14: options of a request for authentication data"

/-- With a synchronisation failure, it gives RAND and AUTS. -/
abbrev failureToldToTheUdmHasItsData : Rule (AusfSent "33.501 14: synchronisation failure told to the UDM") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ udmResource x.request "generate-auth-data" = true ∧ x.json.has "resynchronizationInfo" = true
  demands x := ∀ n ∈ ["rand", "auts"], (Nssf.within x.json "resynchronizationInfo").has n = true
  respected := { sent := udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"resynchronizationInfo\":{\"rand\":\"00112233445566778899aabbccddeeff\",\"auts\":\"00112233445566778899aabbccdd\"}}" }
  broken := { sent := udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"resynchronizationInfo\":{\"auts\":\"00112233445566778899aabbccdd\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureToldToTheUdmHasItsData.watch : Watch failureToldToTheUdmHasItsData where read := ausfMessages "33.501 14: synchronisation failure told to the UDM"

/-- The answer of the UDM with authentication data names the method. -/
abbrev udmNamesTheMethod : Rule (AusfSent "33.501 14: method in the answer of the UDM") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true
  demands x := (textAt x.json "authType").isSome = true
  respected := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\",\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  broken := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNamesTheMethod.watch : Watch udmNamesTheMethod where read := ausfMessages "33.501 14: method in the answer of the UDM"

/-- To a request with a SUCI, the UDM returns the SUPI, whatever the method. -/
abbrev udmReturnsTheSupi : Rule (AusfSent "33.501 14: SUPI in the answer of the UDM") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true ∧ (udmUser x.request).startsWith "suci-" = true
  demands x := (textAt x.json "supi").isSome = true
  respected := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\",\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  broken := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\"}" (sender := anotherUdm) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmReturnsTheSupi.watch : Watch udmReturnsTheSupi where read := ausfMessages "33.501 14: SUPI in the answer of the UDM"

/-- The answer may have the data of the method, such as a vector, and the MSK indicator. -/
abbrev udmMayGiveData : Rule (AusfSent "33.501 14: options in the answer of the UDM") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true
  demands x := x.json.has "authenticationVector" = true ∨ x.json.has "mskInd" = true
  respected := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_AKA_PRIME\",\"mskInd\":true,\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  broken := { sent := ausfAnswer (udmAsk exampleSuci "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\",\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayGiveData.watch : Watch udmMayGiveData where read := ausfMessages "33.501 14: options in the answer of the UDM"

/-- The message that tells the UDM the result of an authentication has the SUPI, the time, the type of the authentication and the serving network name. The result itself is not in this list of the text. -/
abbrev confirmationHasItsInputs : Rule (AusfSent "33.501 14: confirmation of a result to the UDM") where
  sources := [⟨"33.501", "14.2.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ udmResource x.request "auth-events" = true
  demands x := (namesUe (udmUser x.request) = true ∧ (udmUser x.request).startsWith "suci-" = false) ∧ ∀ n ∈ ["timeStamp", "authType", "servingNetworkName"], x.json.has n = true
  respected := { sent := udmAsk "imsi-123450000000001" "auth-events" "{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"timeStamp\":\"2026-12-29T23:11:47Z\",\"authType\":\"5G_AKA\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  broken := { sent := udmAsk "imsi-123450000000001" "auth-events" "{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"authType\":\"5G_AKA\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmationHasItsInputs.watch : Watch confirmationHasItsInputs where read := ausfMessages "33.501 14: confirmation of a result to the UDM"

/-- It may have the NSWO indicator. -/
abbrev confirmationMayTellNswo : Rule (AusfSent "33.501 14: NSWO in the confirmation of a result") where
  sources := [⟨"33.501", "14.2.3"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.isRequest = true ∧ udmResource x.request "auth-events" = true
  demands x := x.json.has "nswoInd" = true
  respected := { sent := udmAsk "imsi-123450000000001" "auth-events" "{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"timeStamp\":\"2026-12-29T23:11:47Z\",\"authType\":\"5G_AKA\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"nswoInd\":true}" }
  broken := { sent := udmAsk "imsi-123450000000001" "auth-events" "{\"nfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\",\"success\":true,\"timeStamp\":\"2026-12-29T23:11:47Z\",\"authType\":\"5G_AKA\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmationMayTellNswo.watch : Watch confirmationMayTellNswo where read := ausfMessages "33.501 14: NSWO in the confirmation of a result"

/-! ## The NRF: access tokens (33.501 14.3) -/

/-- A token request has the NF instance ID of the consumer and the scope, in which the services are. -/
abbrev tokenRequestHasItsInputs : Rule (NrfSent "33.501 14: inputs of a token request") where
  sources := [⟨"33.501", "14.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := formHas x "nfInstanceId" = true ∧ (scopeAsked x).any (· != "") = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestHasItsInputs.watch : Watch tokenRequestHasItsInputs where read := nrfMessages "33.501 14: inputs of a token request"

/-- The optional inputs of a token request, by their names in 29.510. The additional scope has no name of its own: it is in the scope. -/
def tokenRequestOptions : List String := ["requesterPlmn", "requesterPlmnList", "requesterSnpnList", "targetPlmn", "targetSnpn", "targetNfInstanceId", "targetNfType", "nfType", "targetSnssaiList", "targetNsiList", "targetNfSetId", "requesterSnssaiList"]

/-- It may have the networks of the consumer and of the producer, the instances, type, set and slices of the producer, and the type and slices of the consumer. -/
abbrev tokenRequestHasOptions : Rule (NrfSent "33.501 14: options of a token request") where
  sources := [⟨"33.501", "14.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := ∃ n ∈ tokenRequestOptions, formHas x n = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm&targetNfType=UDM" }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestHasOptions.watch : Watch tokenRequestHasOptions where read := nrfMessages "33.501 14: options of a token request"

/-- The NRF answers with a token whose claims are the NRF as issuer, the consumer as subject, the type or the instances of the producer as audience, the services as scope, and the time at which it expires. -/
abbrev tokenHasItsClaims : Rule (NrfSent "33.501 14: claims that every token has") where
  sources := [⟨"33.501", "14.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.status = 200
  demands x := ["iss", "sub", "aud", "scope"].all (claimsOf x).has = true ∧ claimsTrue x = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJleHAiOjE3NjcyMjU2MDB9.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenHasItsClaims.watch : Watch tokenHasItsClaims where read := nrfMessages "33.501 14: claims that every token has"

/-- The time of issue is optional; so are the slices, the NSI IDs and the NF set of the producer. -/
abbrev tokenMayHaveMoreClaims : Rule (NrfSent "33.501 14: claims that a token can have") where
  sources := [⟨"33.501", "14.3.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.status = 200
  demands x := ["iat", "producerSnssaiList", "producerNsiList", "producerNfSetId"].any (claimsOf x).has = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJpYXQiOjE3NjcyMjIwMDB9.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenMayHaveMoreClaims.watch : Watch tokenMayHaveMoreClaims where read := nrfMessages "33.501 14: claims that a token can have"

/-- An NRF that supports PLMN IDs in tokens puts in that of the consumer and that of the producer. -/
abbrev tokenHasItsNetworks : Rule (NrfSent "33.501 14: networks in a token") where
  sources := [⟨"33.501", "14.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.byNrf = true ∧ x.status = 200 ∧ provides x "consumerPlmnId" = true ∧ provides x "producerPlmnId" = true
  demands x := ["consumerPlmnId", "producerPlmnId"].all (claimsOf x).has = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJjb25zdW1lclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9LCJwcm9kdWNlclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9fQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") (facts := [.known "claim that the NRF provides" "consumerPlmnId", .known "claim that the NRF provides" "producerPlmnId"]) }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJjb25zdW1lclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9fQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") (facts := [.known "claim that the NRF provides" "consumerPlmnId", .known "claim that the NRF provides" "producerPlmnId"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenHasItsNetworks.watch : Watch tokenHasItsNetworks where read := nrfMessages "33.501 14: networks in a token"

/-- The request for the key that validates a token names the NRF that issued it and gives the header parameter that identifies the key. -/
abbrev keyRequestHasItsInputs : Rule (NrfSent "33.501 14: inputs of a key request") where
  sources := [⟨"33.501", "14.3.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.asksFor [.retrieveKey] = true
  demands x := (textAt x.json "issuer").isSome = true ∧ headerParametersOk x.json = true
  respected := { sent := nrfAsk .retrieveKey "{\"issuer\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b67\",\"headerParameters\":{\"kid\":\"k1\"}}" }
  broken := { sent := nrfAsk .retrieveKey "{\"issuer\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b67\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyRequestHasItsInputs.watch : Watch keyRequestHasItsInputs where read := nrfMessages "33.501 14: inputs of a key request"

/-- The NRF gives the key as a raw public key, a certificate or a chain of certificates. -/
abbrev keyAnswerHasTheKey : Rule (NrfSent "33.501 14: output of a key request") where
  sources := [⟨"33.501", "14.3.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.retrieveKey] = true ∧ x.byNrf = true ∧ x.status = 200
  demands x := ∃ n ∈ ["rawPubKey", "x509Cert", "certChain"], (rootJson x.sent.headers x.sent.body).has n = true
  respected := { sent := nrfReply .retrieveKey 200 "{\"rawPubKey\":\"MFkwEwYHKoZIzj0CAQ==\"}" }
  broken := { sent := nrfReply .retrieveKey 200 "{\"kid\":\"k1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyAnswerHasTheKey.watch : Watch keyAnswerHasTheKey where read := nrfMessages "33.501 14: output of a key request"

def serviceMessagesSubject1 : Subject where
  title := "5G security: the messages of the services of the AUSF: authentication (33.501 14.1.2)"
  members := [⟨firstRequestHasItsInputs.watch⟩, ⟨firstRequestHasOptions.watch⟩, ⟨synchronizationFailureHasItsData.watch⟩, ⟨laterRequestHasItsInput.watch⟩, ⟨firstAnswerHasItsData.watch⟩, ⟨lastAnswerHasItsResult.watch⟩, ⟨lastAnswerMayHaveTheSupi.watch⟩, ⟨supiNeedsASuci.watch⟩, ⟨answerMayHaveAnMsk.watch⟩, ⟨mskNeedsAnIndicator.watch⟩, ⟨deregistrationNamesTheSupi.watch⟩, ⟨deregistrationReturnsNothing.watch⟩]
  scenario := ausfCourseOfMessage 1 firstRequestHasItsInputs.respected ++
    ausfCourseOfMessage 2 firstRequestHasOptions.respected ++
    ausfCourseOfMessage 3 synchronizationFailureHasItsData.respected ++
    ausfCourseOfMessage 4 laterRequestHasItsInput.respected ++
    ausfCourseOfMessage 5 firstAnswerHasItsData.respected ++
    ausfCourseOfMessage 6 lastAnswerHasItsResult.respected ++
    ausfCourseOfMessage 7 lastAnswerMayHaveTheSupi.respected ++
    ausfCourseOfMessage 8 supiNeedsASuci.respected ++
    ausfCourseOfMessage 9 answerMayHaveAnMsk.respected ++
    ausfCourseOfMessage 10 mskNeedsAnIndicator.respected ++
    ausfCourseOfMessage 11 deregistrationNamesTheSupi.respected ++
    ausfCourseOfMessage 12 deregistrationReturnsNothing.respected
  together := Or.inr (by decide +kernel)

def serviceMessagesSubject2 : Subject where
  title := "5G security: the messages of the services of the AUSF: protection of what the home network sends (33.501 14.1.3, 14.1.4)"
  members := [⟨protectionRequestHasItsInputs.watch⟩, ⟨steeringRequestMayHaveData.watch⟩, ⟨updateRequestMayAskForAck.watch⟩, ⟨protectionGivesCodeAndCounter.watch⟩, ⟨protectionGivesTheExpectedCode.watch⟩]
  scenario := ausfCourseOfMessage 1 protectionRequestHasItsInputs.respected ++
    ausfCourseOfMessage 2 steeringRequestMayHaveData.respected ++
    ausfCourseOfMessage 3 updateRequestMayAskForAck.respected ++
    ausfCourseOfMessage 4 protectionGivesCodeAndCounter.respected ++
    ausfCourseOfMessage 5 protectionGivesTheExpectedCode.respected
  together := Or.inr (by decide +kernel)

def serviceMessagesSubject3 : Subject where
  title := "5G security: the messages of the services of the UDM (33.501 14.2)"
  members := [⟨udmRequestHasItsInputs.watch⟩, ⟨udmRequestHasOptions.watch⟩, ⟨failureToldToTheUdmHasItsData.watch⟩, ⟨udmNamesTheMethod.watch⟩, ⟨udmReturnsTheSupi.watch⟩, ⟨udmMayGiveData.watch⟩, ⟨confirmationHasItsInputs.watch⟩, ⟨confirmationMayTellNswo.watch⟩]
  scenario := ausfCourseOfMessage 1 udmRequestHasItsInputs.respected ++
    ausfCourseOfMessage 2 udmRequestHasOptions.respected ++
    ausfCourseOfMessage 3 failureToldToTheUdmHasItsData.respected ++
    ausfCourseOfMessage 4 udmNamesTheMethod.respected ++
    ausfCourseOfMessage 5 udmReturnsTheSupi.respected ++
    ausfCourseOfMessage 6 udmMayGiveData.respected ++
    ausfCourseOfMessage 7 confirmationHasItsInputs.respected ++
    ausfCourseOfMessage 8 confirmationMayTellNswo.respected
  together := Or.inr (by decide +kernel)

def serviceMessagesSubject4 : Subject where
  title := "5G security: the messages of the services of the NRF: access tokens (33.501 14.3)"
  members := [⟨tokenRequestHasItsInputs.watch⟩, ⟨tokenRequestHasOptions.watch⟩, ⟨tokenHasItsClaims.watch⟩, ⟨tokenMayHaveMoreClaims.watch⟩, ⟨tokenHasItsNetworks.watch⟩, ⟨keyRequestHasItsInputs.watch⟩, ⟨keyAnswerHasTheKey.watch⟩]
  scenario := nrfCourseOfMessage 1 tokenRequestHasItsInputs.respected ++
    nrfCourseOfMessage 2 tokenRequestHasOptions.respected ++
    nrfCourseOfMessage 3 tokenHasItsClaims.respected ++
    nrfCourseOfMessage 4 tokenMayHaveMoreClaims.respected ++
    nrfCourseOfMessage 5 tokenHasItsNetworks.respected ++
    nrfCourseOfMessage 6 keyRequestHasItsInputs.respected ++
    nrfCourseOfMessage 7 keyAnswerHasTheKey.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
