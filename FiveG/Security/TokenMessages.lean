import FiveG.Security.Events
import FiveG.Nrf.Answers
import FiveG.Nrf.TokenApi
import FiveG.Sbi.Information

/-! What the token requests, the access tokens and the client credentials assertions show of 33.501 13.3.8 and 13.4.1. The names of the parameters and of the claims are those of 29.510 and 29.500, whose own rules ask more of them. What a node decides beside its messages is in `TokenGrants.lean` and `IndirectAccess.lean`. -/
namespace FiveG.Security
open FiveG.Nrf
open FiveG.Sbi

/-! ## The token request -/

/-- The grant type is that of the client credentials. -/
abbrev tokenRequestUsesClientCredentials : Rule (NrfSent "grant type of a token") where
  sources := [⟨"33.501", "13.4.1.0"⟩]
  strength := .must
  actors := ["NF", "NF service consumer"]
  applies x := x.asksFor [.getToken] = true
  demands x := formValues x "grant_type" = ["client_credentials"]
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" }
  broken := { sent := nrfAsk .getToken "grant_type=password&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenRequestUsesClientCredentials.watch : Watch tokenRequestUsesClientCredentials where read := nrfMessages "grant type of a token"

/-- A request for producers of an NF type has the instance and the type of the consumer, the services as scope, and the type of the producers. -/
abbrev requestForATypeIsComplete : Rule (NrfSent "token request for an NF type") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF", "NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ x.is .tokenForNfType = true
  demands x := ∀ p ∈ ["nfInstanceId", "nfType", "targetNfType", "scope"], formHas x p = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm", told := [(.tokenForNfType, true)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&scope=nudm-sdm", told := [(.tokenForNfType, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestForATypeIsComplete.watch : Watch requestForATypeIsComplete where read := nrfMessages "token request for an NF type"

/-- A request for one given producer has the instances of the producer and of the consumer, and the services as scope. -/
abbrev requestForAnInstanceIsComplete : Rule (NrfSent "token request for an instance") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF", "NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ x.isNot .tokenForNfType = true
  demands x := ∀ p ∈ ["nfInstanceId", "targetNfInstanceId", "scope"], formHas x p = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&targetNfInstanceId=4947a69a-f61b-4bc1-b9da-47c9c5d14b70&scope=nudm-sdm", told := [(.tokenForNfType, false)] }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=nudm-sdm", told := [(.tokenForNfType, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestForAnInstanceIsComplete.watch : Watch requestForAnInstanceIsComplete where read := nrfMessages "token request for an instance"

/-- The parameters that name the two networks: a PLMN, or an SNPN in its place. The network of the consumer counts where it is known. -/
def networkParameters {a : String} (x : NrfSent a) : List String :=
  (if isPlmn x.sent.sender.network then ["requesterPlmn"] else []) ++ (if isSnpn x.sent.sender.network then ["requesterSnpnList"] else []) ++
  (if (otherTargets x).any isPlmn then ["targetPlmn"] else []) ++ (if (otherTargets x).any isSnpn then ["targetSnpn"] else [])

/-- A request of a consumer for a producer of another network names both networks. For an SNPN whose UEs a credentials holder authenticates, it is the SNPN ID that names the serving network. -/
abbrev requestAcrossNetworksNamesThem : Rule (NrfSent "networks of a token request") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NF", "NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ x.sent.originates = true ∧ otherTargets x ≠ []
  demands x := ∀ p ∈ networkParameters x, formHas x p = true
  respected := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D&requesterPlmn=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D" (facts := [.known "target network" "999-01"]) }
  broken := { sent := nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D" (facts := [.known "target network" "999-01"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestAcrossNetworksNamesThem.watch : Watch requestAcrossNetworksNamesThem where read := nrfMessages "networks of a token request"

/-! ## The token -/

/-- An access token is a JSON Web Token protected by JWS, with a signature or a MAC. -/
abbrev accessTokenIsASignedJwt : Rule (NrfSent "protection of an access token") where
  sources := [⟨"33.501", "13.4.1.0"⟩, ⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true
  demands x := ∀ t ∈ textAt x.json "access_token", isSignedToken t = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessTokenIsASignedJwt.watch : Watch accessTokenIsASignedJwt where read := nrfMessages "protection of an access token"

/-- The NRF that makes the token writes in it itself as issuer, the consumer as subject, the type or the instance of the producer as audience, the services as scope, and the time of expiration. -/
abbrev accessTokenNamesItsParties : Rule (NrfSent "parties of an access token") where
  sources := [⟨"33.501", "13.4.1.1.2"⟩, ⟨"33.501", "13.4.1.2.2"⟩, ⟨"33.501", "13.4.1.3.1.2"⟩, ⟨"33.501", "13.4.1.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true ∧ x.sent.originates = true
  demands x := claimsTrue x = true ∧ (claimsOf x).has "scope" = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwfQ.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJleHAiOjE3NjcyMjU2MDB9.c2ln\",\"token_type\":\"Bearer\"}" (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessTokenNamesItsParties.watch : Watch accessTokenNamesItsParties where read := nrfMessages "parties of an access token"

/-- The claims on networks that this token has to have: those that the NRF is able to give, the producer being in a PLMN or an SNPN. -/
def networkClaims {a : String} (x : NrfSent a) : List String := (neededClaims x).filter ["consumerPlmnId", "consumerSnpnId", "producerPlmnId", "producerSnpnId"].contains

/-- A token for another network has the PLMN IDs of the consumer and of the producer, when the NRF supports giving them. For an SNPN it is its SNPN ID. -/
abbrev accessTokenNamesTheNetworks : Rule (NrfSent "networks of an access token") where
  sources := [⟨"33.501", "13.4.1.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.getToken] = true ∧ x.status = 200 ∧ x.byNrf = true ∧ x.json.has "access_token" = true ∧ x.sent.originates = true ∧ (formHas x "targetPlmn" || formHas x "targetSnpn") = true ∧ networkClaims x ≠ []
  demands x := ∀ n ∈ networkClaims x, (claimsOf x).has n = true
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJjb25zdW1lclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9LCJwcm9kdWNlclBsbW5JZCI6eyJtY2MiOiI5OTkiLCJtbmMiOiIwMSJ9fQ.c2ln\",\"token_type\":\"Bearer\"}" [] [.known "claim that the NRF provides" "consumerPlmnId", .known "claim that the NRF provides" "producerPlmnId", .known "network of the producer" "999-01"] (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D") }
  broken := { sent := nrfReply .getToken 200 "{\"access_token\":\"eyJhbGciOiJFUzI1NiJ9.eyJpc3MiOiI0OTQ3YTY5YS1mNjFiLTRiYzEtYjlkYS00N2M5YzVkMTRiNjciLCJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJhdWQiOiJVRE0iLCJzY29wZSI6Im51ZG0tc2RtIiwiZXhwIjoxNzY3MjI1NjAwLCJjb25zdW1lclBsbW5JZCI6eyJtY2MiOiIxMjMiLCJtbmMiOiI0NSJ9fQ.c2ln\",\"token_type\":\"Bearer\"}" [] [.known "claim that the NRF provides" "consumerPlmnId", .known "claim that the NRF provides" "producerPlmnId", .known "network of the producer" "999-01"] (request := nrfRequest .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&nfType=AMF&targetNfType=UDM&scope=nudm-sdm&targetPlmn=%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessTokenNamesTheNetworks.watch : Watch accessTokenNamesTheNetworks where read := nrfMessages "networks of an access token"

/-! ## The client credentials assertion -/

/-- A client credentials assertion is a JSON Web Token with a signature. Its subject is the NF instance ID of the consumer that sends it, so not that of another NF. It has the times of issue and of expiration as numbers. Its audience is one type at least, and only types that the assertion is meant for: NRF, the type of the producer, or both. The header has x5u or x5c for the certificate that signs. What the consumer is and whom it means are known from the course of events; where they are not, the form alone is looked at. -/
abbrev assertionShowsItsContents : Rule AssertionSent where
  sources := [⟨"33.501", "13.3.8.2"⟩]
  strength := .must
  actors := ["NF", "NF service consumer"]
  applies x := x.forSource = false
  demands x := jwt.accepts x.token = true ∧ (textAt x.head "alg").any (· != "none") = true ∧ x.claims.one "sub" (fun j => j.string?.any fun s => uuid.accepts s && (x.subject.isEmpty || x.subject.contains s)) = true ∧ x.claims.one "iat" Json.isInteger = true ∧ x.claims.one "exp" Json.isInteger = true ∧
    x.claims.one "aud" (fun j => !j.items.isEmpty && j.items.all fun v => v.string?.any fun s => x.audience.isEmpty || x.audience.contains s) = true ∧ (x.head.has "x5u" || x.head.has "x5c") = true
  respected := { token := anAssertion, subject := [instanceA], audience := ["NRF", "UDM"] }
  broken := { token := anAssertion, subject := [instanceB], audience := ["NRF", "UDM"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionShowsItsContents.watch : Watch assertionShowsItsContents where read := inMessages assertionsSent

/-- The course in which a consumer, the `i`th, sends this assertion to an NRF. -/
def assertionCourse (i : Nat) (x : AssertionSent) : List Event :=
  nrfCourseOfMessage i ({ sent := nrfAsk .discover "" (some "target-nf-type=UDM&requester-nf-type=AMF") [("3gpp-sbi-client-credentials", x.token)] } : NrfSent "an assertion")

/-! ## The rules together -/

def tokenMessagesSubject : Subject where
  title := "5G security: what the token requests, tokens and assertions show (33.501 13.3.8, 13.4.1)"
  members := [⟨tokenRequestUsesClientCredentials.watch⟩, ⟨requestForATypeIsComplete.watch⟩, ⟨requestForAnInstanceIsComplete.watch⟩, ⟨requestAcrossNetworksNamesThem.watch⟩, ⟨accessTokenIsASignedJwt.watch⟩, ⟨accessTokenNamesItsParties.watch⟩, ⟨accessTokenNamesTheNetworks.watch⟩, ⟨assertionShowsItsContents.watch⟩]
  scenario := nrfCourseOfMessage 1 tokenRequestUsesClientCredentials.respected ++
    nrfCourseOfMessage 2 requestForATypeIsComplete.respected ++
    nrfCourseOfMessage 3 requestForAnInstanceIsComplete.respected ++
    nrfCourseOfMessage 4 requestAcrossNetworksNamesThem.respected ++
    nrfCourseOfMessage 5 accessTokenIsASignedJwt.respected ++
    nrfCourseOfMessage 6 accessTokenNamesItsParties.respected ++
    nrfCourseOfMessage 7 accessTokenNamesTheNetworks.respected ++
    assertionCourse 8 assertionShowsItsContents.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
