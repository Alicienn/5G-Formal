import FiveG.Ausf.Types

/-! What the messages of the authentication of a UE, of an FN-RG and of a 5G ProSe UE hold, and how they follow each other (29.509 5.2.2.2, 5.2.2.4, 6.1.3, 6.1.6). -/
namespace FiveG.Ausf
open FiveG.Sbi
open FiveG.Nrf (NrfTurn textAt isTrue)

/-! ## Examples -/

def sampleSuci : String := "suci-0-123-45-0000-0-0-0000000001"
def authenticationBody : String := "{\"supiOrSuci\":\"" ++ sampleSuci ++ "\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}"
def contextUri : String := "https://ausf1.example.com/nausf-auth/v1/ue-authentications/ctx-7"
def akaVector : String := "{\"rand\":\"0123456789abcdef0123456789abcdef\",\"autn\":\"0123456789abcdef0123456789abcdef\",\"hxresStar\":\"0123456789abcdef0123456789abcdef\"}"
/-- The answer 201 that starts 5G AKA. -/
def akaContext : String := "{\"authType\":\"5G_AKA\",\"_links\":{\"5g-aka\":{\"href\":\"" ++ contextUri ++ "/5g-aka-confirmation\"}},\"5gAuthData\":" ++ akaVector ++ "}"
/-- The answer 201 that starts EAP-AKA', with the EAP-Request/AKA'-Challenge. -/
def eapContext : String := "{\"authType\":\"EAP_AKA_PRIME\",\"_links\":{\"eap-session\":{\"href\":\"" ++ contextUri ++ "/eap-session\"}},\"5gAuthData\":\"ASoARDIBAAA=\"}"
/-- EAP packets in base64: the response of the UE to the challenge, a request with a notification, a Success. -/
def challengeAnswer : String := "AioAHDIBAAA="
def notificationRequest : String := "ASsADDIMAAA="
def eapSuccess : String := "AywABA=="
def sampleKey : String := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
/-- The exchange that started an authentication, with this answer 201. -/
def startedWith (answer : String) : NrfTurn := ausfTurn .authenticate authenticationBody 201 answer [("location", contextUri)]

/-! ## Start of an authentication -/

/-- The NSWOF asks for an authentication with `nswoInd` set to true. -/
abbrev nswofGivesItsIndicator : Rule (AusfSent "indicator of the NSWOF") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩]
  strength := .must
  actors := ["NSWOF"]
  applies x := x.asksFor [.authenticate] = true ∧ x.sent.sender.nfType = "NSWOF"
  demands x := isTrue x.json "nswoInd" = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-123450000000001\",\"servingNetworkName\":\"5G:NSWO\",\"nswoInd\":true}" (sender := anNswof) }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-123450000000001\",\"servingNetworkName\":\"5G:NSWO\"}" (sender := anNswof) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nswofGivesItsIndicator.watch : Watch nswofGivesItsIndicator where read := ausfMessages "indicator of the NSWOF"

/-- The MCC and MNC of a PLMN written "999-01" as they stand in a serving network name: "mnc001.mcc999". -/
def plmnInName (plmn : String) : String :=
  let mcc := String.ofList (plmn.toList.takeWhile (· != '-')); let mnc := (plmn.toList.dropWhile (· != '-')).drop 1
  "mnc" ++ String.ofList (if mnc.length == 2 then '0' :: mnc else mnc) ++ ".mcc" ++ mcc

/-- With Indirect Network Sharing, the serving AMF in the network of the hosting operator puts in the serving network name the PLMN that the UE selected. -/
abbrev servingNameHasTheSelectedPlmn : Rule (AusfSent "serving network name with sharing") where
  sources := [⟨"29.509", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.authenticate] = true ∧ x.is .indirectSharing = true ∧ x.known "PLMN selected by the UE" ≠ []
  demands x := ∀ p ∈ x.known "PLMN selected by the UE", ((textAt x.json "servingNetworkName").any fun n => mentions n (plmnInName p)) = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-999010000000001\",\"servingNetworkName\":\"5G:mnc001.mcc999.3gppnetwork.org\"}" [.known "PLMN selected by the UE" "999-01"], told := [(.indirectSharing, true)] }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-999010000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" [.known "PLMN selected by the UE" "999-01"], told := [(.indirectSharing, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNameHasTheSelectedPlmn.watch : Watch servingNameHasTheSelectedPlmn where read := ausfMessages "serving network name with sharing"

/-- The indicators of a request, and the circumstance that each tells when it is there: for the start of an authentication, N5GC device, NSWO, Disaster Roaming, onboarding and AUN3 device; for an FN-RG, the authentication by the W-AGF. -/
def requestIndicators : List (AusfOp × String × AusfCondition) := [
  (.authenticate, "n5gcInd", .n5gcDevice), (.authenticate, "nswoInd", .nswoApplied), (.authenticate, "disasterRoamingInd", .disasterRoaming), (.authenticate, "onboardingInd", .onboarding),
  (.authenticate, "aun3Ind", .aun3Device), (.authenticateRg, "authenticatedInd", .authenticatedByWagf)]
/-- The indicator, when it is there, has the value of its circumstance, where the sender knows it. -/
def indicatorIsTrue {a : String} (x : AusfSent a) (row : AusfOp × String × AusfCondition) : Bool :=
  !x.opIn [row.1] || (x.json.values row.2.1).all fun v => match ausfSays x.told row.2.2 with | some b => flagIs v b | none => true

/-- The indicators of a request tell the truth, as far as the consumer knows it (`requestIndicators`): `n5gcInd`, `nswoInd`, `disasterRoamingInd`, `onboardingInd` and `aun3Ind` are true when the authentication is for an N5GC device, applies NSWO or Disaster Roaming, is for an onboarding or for an AUN3 device, and false otherwise; `authenticatedInd` is true when the W-AGF authenticated the FN-RG. `routingIndicator` is the Routing Indicator of the UE. -/
abbrev requestIndicatorsAreTrue : Rule (AusfSent "indicators of a request") where
  sources := [⟨"29.509", "6.1.6.2.2"⟩, ⟨"29.509", "6.1.6.2.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.authenticate, .authenticateRg] = true
  demands x := (∀ r ∈ requestIndicators, indicatorIsTrue x r = true) ∧ ∀ i ∈ x.known "routing indicator of the UE", (textAt x.json "routingIndicator").all (· == i) = true
  respected := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-123450000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"onboardingInd\":true}", told := [(.onboarding, true)] }
  broken := { sent := ausfAsk .authenticate "{\"supiOrSuci\":\"imsi-123450000000001\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"n5gcInd\":true}", told := [(.n5gcDevice, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestIndicatorsAreTrue.watch : Watch requestIndicatorsAreTrue where read := ausfMessages "indicators of a request"

/-- A request to authenticate a 5G ProSe UE has the SUCI when the UE gave one, and the CP-PRUK ID when the UE gave one, each as received; it has one of them at least. -/
abbrev proseRequestNamesTheUe : Rule (AusfSent "identity of a ProSe UE") where
  sources := [⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.6.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.authenticateProse] = true
  demands x := (x.json.has "supiOrSuci" = true ∨ x.json.has "5gPrukId" = true) ∧ (∀ s ∈ x.known "SUCI received from the UE", textAt x.json "supiOrSuci" = some s) ∧
    ∀ p ∈ x.known "CP-PRUK ID received from the UE", textAt x.json "5gPrukId" = some p
  respected := { sent := ausfAsk .authenticateProse "{\"5gPrukId\":\"pruk-7@example.com\",\"relayServiceCode\":7,\"nonce1\":\"AQID\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" [.known "CP-PRUK ID received from the UE" "pruk-7@example.com"] }
  broken := { sent := ausfAsk .authenticateProse "{\"relayServiceCode\":7,\"nonce1\":\"AQID\",\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\"}" [.known "CP-PRUK ID received from the UE" "pruk-7@example.com"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proseRequestNamesTheUe.watch : Watch proseRequestNamesTheUe where read := ausfMessages "identity of a ProSe UE"

/-! ## The resource created -/

/-- The collection in which an operation creates a resource. -/
def collectionOf (o : AusfOp) : String := if o == .authenticateRg then "rg-authentications" else if o == .authenticateProse then "prose-authentications" else "ue-authentications"
/-- The URI of the Location header is the one of a resource of the collection of the operation. -/
def locatesTheResource {a : String} (x : AusfSent a) : Bool := (x.header "location").any fun l => (pathOf l).any fun p => x.op.any fun o => (AusfRow.mk o "" "nausf-auth" "v1" [collectionOf o, "*"]).hasPath p

/-- An answer 201 of the AUSF, to the start of the authentication of a UE, of an FN-RG or of a 5G ProSe UE, has a Location header with the URI of the resource created: the collection of the operation followed by the identity of the context. -/
abbrev createdContextIsLocated : Rule (AusfSent "location of a created context") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.2.4"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩,
    ⟨"29.509", "6.1.3.6.3.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate, .authenticateRg, .authenticateProse] 201 = true
  demands x := locatesTheResource x = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 akaContext [("location", contextUri)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 akaContext [("location", "https://ausf1.example.com/nausf-auth/v1/rg-authentications/ctx-7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdContextIsLocated.watch : Watch createdContextIsLocated where read := ausfMessages "location of a created context"

/-- The link that an answer 201 gives: "5g-aka" for 5G AKA, "prose-auth" for a 5G ProSe UE, "eap-session" for the other methods. -/
def linkOfMethod {a : String} (x : AusfSent a) : String :=
  if x.opIn [.authenticateProse] then "prose-auth" else if textAt x.json "authType" == some "5G_AKA" then "5g-aka" else "eap-session"

/-- The answer 201 to the start of the authentication of a UE, or of a 5G ProSe UE, has in `_links` one link, with its `href`: named "5g-aka" when 5G AKA is selected, for the PUT of the confirmation; "eap-session" for an EAP-based method, for the POST of the EAP packets; "prose-auth" for a 5G ProSe UE. -/
abbrev contextLinksItsSubresource : Rule (AusfSent "link of a created context") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.6.2.3"⟩, ⟨"29.509", "6.1.6.2.13"⟩, ⟨"29.509", "6.1.6.3.5.1"⟩,
    ⟨"29.509", "6.1.6.3.5.2"⟩, ⟨"29.509", "6.1.6.3.5.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate, .authenticateProse] 201 = true
  demands x := Nssf.keysAt x.json "_links" = [linkOfMethod x] ∧ (hrefOf x.json (linkOfMethod x)).isSome = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 eapContext [("location", contextUri)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 ("{\"authType\":\"EAP_AKA_PRIME\",\"_links\":{\"5g-aka\":{\"href\":\"" ++ contextUri ++ "/eap-session\"}},\"5gAuthData\":\"ASoARDIBAAA=\"}") [("location", contextUri)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextLinksItsSubresource.watch : Watch contextLinksItsSubresource where read := ausfMessages "link of a created context"

/-- The answer 201 to the start of the authentication of a UE has in `5gAuthData` what its method needs: an authentication vector of 5G AKA, as an object, when 5G AKA is selected; an EAP packet, as text, when an EAP-based method is. -/
abbrev authDataFitsTheMethod : Rule (AusfSent "data of the method") where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩, ⟨"29.509", "6.1.6.2.3"⟩, ⟨"29.509", "6.1.6.2.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate] 201 = true ∧ x.json.has "authType" = true
  demands x := (x.json.values "5gAuthData").all (fun v => v.isString = (textAt x.json "authType" != some "5G_AKA")) = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 akaContext [("location", contextUri)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 ("{\"authType\":\"5G_AKA\",\"_links\":{\"5g-aka\":{\"href\":\"" ++ contextUri ++ "/5g-aka-confirmation\"}},\"5gAuthData\":\"ASoARDIBAAA=\"}") [("location", contextUri)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authDataFitsTheMethod.watch : Watch authDataFitsTheMethod where read := ausfMessages "data of the method"

/-- The method that the answer 201 gives is the one that fits what the UDM returned for the UE. -/
abbrev methodIsTheOneOfTheUdm : Rule (AusfSent "method of the UDM") where
  sources := [⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate, .authenticateProse] 201 = true ∧ x.known "authentication method from the UDM" ≠ []
  demands x := ∃ m ∈ x.known "authentication method from the UDM", textAt x.json "authType" = some m
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 akaContext [("location", contextUri)] [.known "authentication method from the UDM" "5G_AKA"] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 eapContext [("location", contextUri)] [.known "authentication method from the UDM" "5G_AKA"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def methodIsTheOneOfTheUdm.watch : Watch methodIsTheOneOfTheUdm where read := ausfMessages "method of the UDM"

/-- The EAP packet of an answer 201. -/
def firstPacket {a : String} (x : AusfSent a) : List Nat := eapHead ((x.json.values (if x.opIn [.authenticateProse] then "proSeAuthData" else "5gAuthData")).headD .null)

/-- The answer 201 that starts EAP-AKA' for a UE, and the one that starts the authentication of a 5G ProSe UE with a SUCI, carry an EAP-Request/AKA'-Challenge. -/
abbrev firstPacketIsTheChallenge : Rule (AusfSent "first EAP packet") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticate, .authenticateProse] 201 = true ∧ (x.opIn [.authenticateProse] = true ∨ textAt x.json "authType" = some "EAP_AKA_PRIME")
  demands x := isAkaPrime (firstPacket x) 1 1 = true
  respected := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 eapContext [("location", contextUri)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticate authenticationBody) 201 ("{\"authType\":\"EAP_AKA_PRIME\",\"_links\":{\"eap-session\":{\"href\":\"" ++ contextUri ++ "/eap-session\"}},\"5gAuthData\":\"" ++ notificationRequest ++ "\"}") [("location", contextUri)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstPacketIsTheChallenge.watch : Watch firstPacketIsTheChallenge where read := ausfMessages "first EAP packet"

/-! ## The requests that go on -/

/-- The last segment of the path of the subresource that a link names. -/
def segmentOfLink (name : String) : String := if name == "5g-aka" then "5g-aka-confirmation" else name
/-- The request follows this link of an earlier answer: a PUT for "5g-aka" and a POST for the others, to the URI of `href` or to the one of the Location header followed by the subresource. -/
def followsLinkOf {a : String} (x : AusfSent a) (r : Http.Response) (name : String) : Bool :=
  x.request.method == (if name == "5g-aka" then "PUT" else "POST") &&
  ((hrefOf r.json name).bind pathOf == some x.request.path || ((Http.header r.headers "location").bind pathOf).map (· ++ [segmentOfLink name]) == some x.request.path)
/-- The names of the links of the answer of the earlier exchange. -/
def linksBefore {a : String} (x : AusfSent a) : List (Http.Response × String) := (x.follows.bind (·.response)).toList.flatMap fun r => (Nssf.keysAt r.json "_links").map (r, ·)

/-- A consumer that goes on from an answer with a link deduces from the name of the link what to send: a PUT with the RES* for "5g-aka", a POST with the EAP packet for "eap-session" and "prose-auth". It sends it to the URI that the link gives, or to the one that it derives from the Location header and the name of the subresource. -/
abbrev consumerFollowsTheLink : Rule (AusfSent "use of a link") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.6.3.5.2"⟩, ⟨"29.509", "6.1.6.3.5.3"⟩]
  strength := .must
  actors := ["AMF", "NSWOF"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ linksBefore x ≠ []
  demands x := ∀ p ∈ linksBefore x, followsLinkOf x p.1 p.2 = true
  respected := { sent := ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}", follows := some (startedWith akaContext) }
  broken := { sent := ausfAsk .continueEap ("{\"eapPayload\":\"" ++ challengeAnswer ++ "\"}"), follows := some (startedWith akaContext) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerFollowsTheLink.watch : Watch consumerFollowsTheLink where read := ausfMessages "use of a link"

/-- The AMF is in one of the cases where the confirmation carries null: the UE was not reached, HRES* differs from HXRES*, or the UE told of a failure. -/
def akaFailedAtAmf {a : String} (x : AusfSent a) : Bool := x.is .ueNotReached || x.is .hresMismatch || x.is .failureFromUe

/-- The PUT of the confirmation has in `resStar` the RES* that the UE gave to the AMF. It has null if the UE was not reached and no RES* came, if the comparison of HRES* with HXRES* failed in the AMF, or if the UE told of an authentication failure, such as of synchronization or of MAC. -/
abbrev confirmationCarriesTheResponse : Rule (AusfSent "RES* of a confirmation") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.confirmAka] = true ∧ (akaFailedAtAmf x = true ∨ x.known "RES* received from the UE" ≠ [])
  demands x := if akaFailedAtAmf x then isNull x.json "resStar" = true else ∀ r ∈ x.known "RES* received from the UE", ((textAt x.json "resStar").any fun s => sameText s r) = true
  respected := { sent := ausfAsk .confirmAka "{\"resStar\":null}", told := [(.hresMismatch, true)] }
  broken := { sent := ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}", told := [(.hresMismatch, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confirmationCarriesTheResponse.watch : Watch confirmationCarriesTheResponse where read := ausfMessages "RES* of a confirmation"

/-- A POST in an EAP session, of a UE or of a 5G ProSe UE, has in `eapPayload` the EAP packet that the UE gave to the consumer, such as its answer to the challenge or to the notification; null if the UE gave none. -/
abbrev eapPacketIsTheOneOfTheUe : Rule (AusfSent "EAP packet of the UE") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["AMF", "NSWOF"]
  applies x := x.asksFor [.continueEap, .continueProse] = true ∧ (x.is .noEapPacketFromUe = true ∨ x.known "EAP packet received from the UE" ≠ [])
  demands x := if x.is .noEapPacketFromUe then isNull x.json "eapPayload" = true else ∀ p ∈ x.known "EAP packet received from the UE", textAt x.json "eapPayload" = some p
  respected := { sent := ausfAsk .continueEap ("{\"eapPayload\":\"" ++ challengeAnswer ++ "\"}") [.known "EAP packet received from the UE" challengeAnswer] }
  broken := { sent := ausfAsk .continueEap "{\"eapPayload\":null}" [.known "EAP packet received from the UE" challengeAnswer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapPacketIsTheOneOfTheUe.watch : Watch eapPacketIsTheOneOfTheUe where read := ausfMessages "EAP packet of the UE"

/-! ## The answers in an EAP session -/

/-- The link of the EAP session of the operation. -/
def sessionLink {a : String} (x : AusfSent a) : String := if x.opIn [.continueProse] then "prose-auth" else "eap-session"
/-- An answer 200 of the AUSF in an EAP session. -/
def inSession {a : String} (x : AusfSent a) : Bool := x.givesStatus [.continueEap, .continueProse] 200

/-- When the AUSF and the UE indicated protected results of success, the answer 200 to the POST with the EAP-Response/AKA'-Challenge carries an EAP-Request/AKA'-Notification. -/
abbrev notificationFollowsTheChallenge : Rule (AusfSent "notification of a result") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := inSession x = true ∧ x.is .protectedResults = true ∧ isAkaPrime (eapHead x.askedJson) 2 1 = true
  demands x := isAkaPrime (eapHead x.json) 1 12 = true
  respected := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"" ++ challengeAnswer ++ "\"}")) 200 ("{\"eapPayload\":\"" ++ notificationRequest ++ "\",\"authResult\":\"AUTHENTICATION_ONGOING\",\"_links\":{\"eap-session\":{\"href\":\"" ++ contextUri ++ "/eap-session\"}}}"), told := [(.protectedResults, true)] }
  broken := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"" ++ challengeAnswer ++ "\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"" ++ sampleKey ++ "\"}"), told := [(.protectedResults, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationFollowsTheChallenge.watch : Watch notificationFollowsTheChallenge where read := ausfMessages "notification of a result"

/-- An answer 200 in an EAP session has at most one link, named after the session, "eap-session" or "prose-auth", with its `href`. While the session goes on, that is when its EAP packet is neither a Success nor a Failure, it has this link. -/
abbrev sessionKeepsItsLink : Rule (AusfSent "link of an EAP session") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := inSession x = true
  demands x := (Nssf.keysAt x.json "_links" = [] ∨ Nssf.keysAt x.json "_links" = [sessionLink x] ∧ (hrefOf x.json (sessionLink x)).isSome = true) ∧ (endsEap (eapHead x.json) = false → Nssf.keysAt x.json "_links" ≠ [])
  respected := { sent := notificationFollowsTheChallenge.respected.sent, told := notificationFollowsTheChallenge.respected.told }
  broken := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"" ++ challengeAnswer ++ "\"}")) 200 ("{\"eapPayload\":\"" ++ notificationRequest ++ "\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionKeepsItsLink.watch : Watch sessionKeepsItsLink where read := ausfMessages "link of an EAP session"

/-- The answer 200 that ends an EAP session, without link, has the result of the authentication and an EAP Success or Failure. For a 5G ProSe UE, an answer to a POST without EAP packet has the result too. -/
abbrev sessionEndsWithAResult : Rule (AusfSent "end of an EAP session") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.14"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := inSession x = true ∧ (Nssf.keysAt x.json "_links" = [] ∨ x.opIn [.continueProse] = true ∧ isNull x.askedJson "eapPayload" = true)
  demands x := x.json.has "authResult" = true ∧ (Nssf.keysAt x.json "_links" = [] → endsEap (eapHead x.json) = true)
  respected := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"AisACDIMAAA=\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"" ++ sampleKey ++ "\"}") }
  broken := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"AisACDIMAAA=\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"kSeaf\":\"" ++ sampleKey ++ "\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionEndsWithAResult.watch : Watch sessionEndsWithAResult where read := ausfMessages "end of an EAP session"

/-! ## Results and keys -/

/-- The result of the authentication that an answer of the AUSF gives. -/
def resultOf {a : String} (x : AusfSent a) : Option String := textAt x.json "authResult"

/-- The result in an answer of the AUSF means what it says: AUTHENTICATION_FAILURE when the AUSF did not authenticate the UE, and not when it did; AUTHENTICATION_ONGOING only in an EAP session that goes on, with its link. -/
abbrev resultMeansWhatItSays : Rule (AusfSent "meaning of a result") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.6.3.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.answersTo [.confirmAka, .continueEap, .authenticateRg, .continueProse] = true ∧ x.byAusf = true ∧ x.json.has "authResult" = true
  demands x := (x.isNot .ueAuthenticated = true → resultOf x = some "AUTHENTICATION_FAILURE") ∧ (x.is .ueAuthenticated = true → resultOf x ≠ some "AUTHENTICATION_FAILURE") ∧
    (resultOf x = some "AUTHENTICATION_ONGOING" → x.opIn [.continueEap, .continueProse] = true ∧ Nssf.keysAt x.json "_links" ≠ [])
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 "{\"authResult\":\"AUTHENTICATION_FAILURE\"}", told := [(.ueAuthenticated, false)] }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":null}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\"}", told := [(.ueAuthenticated, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultMeansWhatItSays.watch : Watch resultMeansWhatItSays where read := ausfMessages "meaning of a result"

/-- The answer tells that the authentication succeeded, or the AUSF knows it. -/
def tellsSuccess {a : String} (x : AusfSent a) : Bool := x.is .ueAuthenticated || resultOf x == some "AUTHENTICATION_SUCCESS"
/-- The attributes that a successful answer has to have. Confirmation of 5G AKA: `kseaf`, and `supi` if a SUCI was given. End of an EAP session of a UE: `kSeaf` for an AMF when the device is not an N5GC device, `msk` for an NSWOF or when the UDM asked for it, and `supi` if a SUCI was given. FN-RG: `supi`. Answer 200 to a 5G ProSe UE with a CP-PRUK ID: `knrProSe` and `nonce2`; end of the EAP session of a 5G ProSe UE, or the answer to a POST of it without EAP packet: these and `5gPrukId`. -/
def keysDue {a : String} (x : AusfSent a) : List String :=
  let final := Nssf.keysAt x.json "_links" = []; let supi := if x.is .suciGiven then ["supi"] else []
  if !x.byAusf || x.isRequest then []
  else if x.opIn [.confirmAka] && x.status == 200 && tellsSuccess x then "kseaf" :: supi
  else if x.opIn [.continueEap] && x.status == 200 && final && tellsSuccess x then
    (if x.isNot .nswoApplied && !x.is .n5gcDevice then ["kSeaf"] else []) ++ (if x.is .nswoApplied || x.is .mskIndicated then ["msk"] else []) ++ supi
  else if x.opIn [.authenticateRg] && x.status == 201 && tellsSuccess x then ["supi"]
  else if x.opIn [.authenticateProse] && x.status == 200 then ["knrProSe", "nonce2"]
  else if x.opIn [.continueProse] && x.status == 200 && (final || isNull x.askedJson "eapPayload") && tellsSuccess x then ["knrProSe", "nonce2", "5gPrukId"]
  else []

/-- A successful answer has the keys and identities that the consumer needs (`keysDue`): after the confirmation of 5G AKA, K_SEAF, and the SUPI when the consumer gave a SUCI; at the end of an EAP session, K_SEAF when the consumer is an AMF and the device is not an N5GC device, the MSK when the consumer is an NSWOF or when the UDM indicated the MSK, and the SUPI when a SUCI was given; for an FN-RG, the SUPI; for a 5G ProSe UE, KNR_ProSe and Nonce_2 in the answer 200 to a request with a CP-PRUK ID, and these with the CP-PRUK ID at the end of its EAP session and in the answer to a POST of its session without EAP packet. -/
abbrev successGivesTheKeys : Rule (AusfSent "keys of a success") where
  sources := [⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.3.3.1"⟩, ⟨"29.509", "6.1.3.4.3.1"⟩, ⟨"29.509", "6.1.3.6.3.1"⟩, ⟨"29.509", "6.1.3.7.3.1"⟩, ⟨"29.509", "6.1.6.2.7"⟩,
    ⟨"29.509", "6.1.6.2.8"⟩, ⟨"29.509", "6.1.6.2.10"⟩, ⟨"29.509", "6.1.6.2.14"⟩, ⟨"29.509", "6.1.6.2.16"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := keysDue x ≠ []
  demands x := ∀ n ∈ keysDue x, x.json.has n = true
  respected := { sent := sessionEndsWithAResult.respected.sent, told := [(.nswoApplied, false)] }
  broken := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"AisACDIMAAA=\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"authResult\":\"AUTHENTICATION_SUCCESS\"}"), told := [(.nswoApplied, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successGivesTheKeys.watch : Watch successGivesTheKeys where read := ausfMessages "keys of a success"

/-- The answer in an EAP session of an N5GC device has no K_SEAF. -/
abbrev noKseafForAnN5gcDevice : Rule (AusfSent "K_SEAF of an N5GC device") where
  sources := [⟨"29.509", "6.1.6.2.7"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := inSession x = true ∧ x.opIn [.continueEap] = true ∧ x.is .n5gcDevice = true
  demands x := x.json.has "kSeaf" = false
  respected := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"AisACDIMAAA=\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"authResult\":\"AUTHENTICATION_SUCCESS\"}"), told := [(.n5gcDevice, true)] }
  broken := { sent := ausfAnswer (ausfAsk .continueEap ("{\"eapPayload\":\"AisACDIMAAA=\"}")) 200 ("{\"eapPayload\":\"" ++ eapSuccess ++ "\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"" ++ sampleKey ++ "\"}"), told := [(.n5gcDevice, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noKseafForAnN5gcDevice.watch : Watch noKseafForAnN5gcDevice where read := ausfMessages "K_SEAF of an N5GC device"

/-- In the onboarding of a UE in an SNPN, the answer that tells the success of the authentication, after the confirmation of 5G AKA or at the end of an EAP session, may give the addresses of the Provisioning Servers in `pvsInfo`. -/
abbrev provisioningServersMayBeGiven : Rule (AusfSent "servers for onboarding") where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "6.1.6.2.7"⟩, ⟨"29.509", "6.1.6.2.8"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := (x.givesStatus [.confirmAka] 200 = true ∨ inSession x = true ∧ x.opIn [.continueEap] = true ∧ Nssf.keysAt x.json "_links" = []) ∧ x.is .snpnOnboarding = true ∧ tellsSuccess x = true
  demands x := x.json.has "pvsInfo" = true
  respected := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 ("{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kseaf\":\"" ++ sampleKey ++ "\",\"pvsInfo\":[{\"fqdn\":\"pvs.example.com\"}]}"), told := [(.snpnOnboarding, true)] }
  broken := { sent := ausfAnswer (ausfAsk .confirmAka "{\"resStar\":\"0123456789abcdef0123456789abcdef\"}") 200 ("{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kseaf\":\"" ++ sampleKey ++ "\"}"), told := [(.snpnOnboarding, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisioningServersMayBeGiven.watch : Watch provisioningServersMayBeGiven where read := ausfMessages "servers for onboarding"

/-- The answer 201 for an FN-RG tells in `authInd`, when it has it, whether the FN-RG needs no authentication. -/
abbrev rgIndicationIsTrue : Rule (AusfSent "indication for an FN-RG") where
  sources := [⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "6.1.3.5.3.1"⟩, ⟨"29.509", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.authenticateRg] 201 = true ∧ x.json.has "authInd" = true ∧ (ausfSays x.told .authNotRequired).isSome = true
  demands x := ∀ b ∈ ausfSays x.told .authNotRequired, (x.json.values "authInd").all (flagIs · b) = true
  respected := { sent := ausfAnswer (ausfAsk .authenticateRg "{\"suci\":\"suci-0-123-45-0000-0-0-0000000001\",\"authenticatedInd\":true}") 201 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"supi\":\"imsi-123450000000001\",\"authInd\":true}" [("location", "https://ausf1.example.com/nausf-auth/v1/rg-authentications/ctx-7")], told := [(.authNotRequired, true)] }
  broken := { sent := ausfAnswer (ausfAsk .authenticateRg "{\"suci\":\"suci-0-123-45-0000-0-0-0000000001\",\"authenticatedInd\":true}") 201 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"supi\":\"imsi-123450000000001\",\"authInd\":false}" [("location", "https://ausf1.example.com/nausf-auth/v1/rg-authentications/ctx-7")], told := [(.authNotRequired, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgIndicationIsTrue.watch : Watch rgIndicationIsTrue where read := ausfMessages "indication for an FN-RG"

end FiveG.Ausf
