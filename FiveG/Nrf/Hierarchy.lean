import FiveG.Nrf.Answers
import FiveG.Sbi.Routing

/-! Requests that pass through several NRFs, of one PLMN or of two: how they are sent on, and how the answers and the identities of subscriptions come back (29.510 5.2.2.5.3 to 5.2.2.5.7, 5.2.2.7.3, 5.3.2.2.3 to 5.3.2.2.6, 5.4.2.2.2, 5.4.2.2.3). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## From NRF to NRF -/

/-- An NRF that does not have the information to satisfy a subscription, a discovery request or a token request sends it on to the NRF of its PLMN that is configured for this. -/
abbrev unservedRequestsGoToAnotherNrf : Rule (NrfDecided .asksAnotherNrf) where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["subscription", "discovery", "token"] ∧ x.is .lacksInformation = true ∧ x.isNot .targetInOtherNetwork = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "subscription", told := [(.lacksInformation, true), (.targetInOtherNetwork, false)], done := true }
  broken := { nfType := "NRF", about := "subscription", told := [(.lacksInformation, true), (.targetInOtherNetwork, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unservedRequestsGoToAnotherNrf.watch : Watch unservedRequestsGoToAnotherNrf where read := nrfDecided .asksAnotherNrf

/-- An intermediate NRF that receives a subscription, a discovery request or a token request finds the next NRF with the content of the request and the information that it has stored, and forwards the request to it, or redirects the request there. -/
abbrev intermediateNrfHandsOver : Rule (NrfDecided .handsOver) where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["subscription", "discovery", "token"] ∧ x.is .nextHopFound = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "subscription", told := [(.nextHopFound, true)], done := true }
  broken := { nfType := "NRF", about := "subscription", told := [(.nextHopFound, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateNrfHandsOver.watch : Watch intermediateNrfHandsOver where read := nrfDecided .handsOver

/-- An intermediate NRF that does not have enough information to find the next NRF for a discovery request or a token request does not hand it on: the procedure ends with its answer. -/
abbrev unknownNextHopEndsTheRequest : Rule (NrfDecided .handsOver) where
  sources := [⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["discovery", "token"] ∧ x.isNot .nextHopFound = true
  demands x := x.done = false
  respected := { nfType := "NRF", about := "discovery", told := [(.nextHopFound, false)], done := false }
  broken := { nfType := "NRF", about := "discovery", told := [(.nextHopFound, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownNextHopEndsTheRequest.watch : Watch unknownNextHopEndsTheRequest where read := nrfDecided .handsOver

/-- What an intermediate NRF knows of the next ones may come from configuration, or from the registrations of these NRFs. -/
abbrev nextHopsMayBeConfiguredOrRegistered : Rule (NrfDecided .learnsNextHop) where
  sources := [⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["configuration", "registration of the NRF"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "configuration", done := true }
  broken := { nfType := "NRF", about := "configuration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextHopsMayBeConfiguredOrRegistered.watch : Watch nextHopsMayBeConfiguredOrRegistered where read := nrfDecided .learnsNextHop

/-- A subscription, a discovery request or a token request that an NRF sends on goes to the NRF that it identified as the next one, or that is configured in it for this. -/
abbrev forwardedRequestGoesToTheNextHop : Rule (NrfSent "next hop of a request") where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.subscribe, .updateSubscription, .unsubscribe, .discover, .getToken] = true ∧ x.byNrf = true ∧ x.relays ≠ none ∧ isIndirect x.sent.facts = false ∧ x.sent.nextIs .sepp = false ∧ x.known "authority of the next hop NRF" ≠ []
  demands x := ∃ a ∈ x.known "authority of the next hop NRF", sameText a x.request.uri.authority = true
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM") (facts := [.known "authority of the next hop NRF" "nrf2.example.com"]) (sender := anNrf) (to := nrfTwo), relays := some ⟨nrfRequest .discover "", none⟩ }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM") (facts := [.known "authority of the next hop NRF" "nrf2.example.com"]) (sender := anNrf), relays := some ⟨nrfRequest .discover "", none⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardedRequestGoesToTheNextHop.watch : Watch forwardedRequestGoesToTheNextHop where read := nrfMessages "next hop of a request"

/-- The authority in the Location header of a message. -/
def locationAuthority {a : String} (x : NrfSent a) : Option String := ((x.header "location").bind Http.Uri.read).map (·.authority)

/-- An intermediate NRF that redirects a subscription, a discovery request or a token request answers 307, with a Location header whose host is the next NRF. -/
abbrev redirectionToTheNextHopIs307 : Rule (NrfSent "redirection to the next NRF") where
  sources := [⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe, .discover, .getToken] = true ∧ x.byNrf = true ∧ x.is .redirectsToNextHop = true
  demands x := x.status = 307 ∧ (locationAuthority x).isSome = true ∧ ∀ a ∈ x.known "authority of the next hop NRF", (locationAuthority x).any (sameText a) = true
  respected := { sent := nrfReply .getToken 307 "" [("location", "https://nrf2.example.com/oauth2/token")] [.known "authority of the next hop NRF" "nrf2.example.com"], told := [(.redirectsToNextHop, true)] }
  broken := { sent := nrfReply .getToken 307 "" [("location", "https://nrf1.example.com/oauth2/token")] [.known "authority of the next hop NRF" "nrf2.example.com"], told := [(.redirectsToNextHop, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionToTheNextHopIs307.watch : Watch redirectionToTheNextHopIs307 where read := nrfMessages "redirection to the next NRF"

/-- After an answer 307 to a subscription, a discovery request or a token request, the NRF sends it to the URI of the Location header. -/
abbrev redirectedRequestGoesToTheLocation : Rule (NrfSent "request after a redirection") where
  sources := [⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.subscribe, .discover, .getToken] = true ∧ x.byNrf = true ∧ (x.follows.any fun t => t.response.any (·.status == 307)) = true ∧ isIndirect x.sent.facts = false
  demands x := ∃ l ∈ locationFollowed x, goesTo x.request l = true
  respected := { sent := nrfAsk .getToken "a=b" (sender := anNrf) (to := nrfTwo), follows := some ⟨nrfRequest .getToken "a=b", some (nrfResponse 307 "" [("location", "https://nrf2.example.com/oauth2/token")])⟩ }
  broken := { sent := nrfAsk .getToken "a=b" (sender := anNrf) (to := nrfTwo), follows := some ⟨nrfRequest .getToken "a=b", some (nrfResponse 307 "" [("location", "https://nrf3.example.com/oauth2/token")])⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedRequestGoesToTheLocation.watch : Watch redirectedRequestGoesToTheLocation where read := nrfMessages "request after a redirection"

/-! ## Answers on their way back -/

/-- An NRF that sent a request on gives the result to its own client: a success as a success, with the same status code, and a failure with the same status code. This is so for subscriptions, their updates and removals, for discovery and for tokens, within a PLMN and between two. -/
abbrev statusIsPassedOn : Rule (NrfSent "status from another NRF") where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩, ⟨"29.510", "5.3.2.2.3"⟩, ⟨"29.510", "5.3.2.2.4"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.3.2.2.6"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe, .updateSubscription, .unsubscribe, .discover, .getToken] = true ∧ x.byNrf = true ∧ (x.relays.any fun t => t.response.any fun r => r.status < 300 || 400 ≤ r.status) = true
  demands x := ∀ t ∈ x.relays, ∀ r ∈ t.response, x.status = r.status
  respected := { sent := nrfReply .unsubscribe 404 "{\"status\":404,\"detail\":\"no\"}", relays := some ⟨nrfRequest .unsubscribe, some (nrfResponse 404 "{\"status\":404,\"detail\":\"no\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfReply .unsubscribe 204, relays := some ⟨nrfRequest .unsubscribe, some (nrfResponse 404 "{\"status\":404,\"detail\":\"no\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusIsPassedOn.watch : Watch statusIsPassedOn where read := nrfMessages "status from another NRF"

/-- Between NRFs of one PLMN, the answer to a subscription, a discovery request or a token request, a success or an error, is forwarded with its content. -/
abbrev contentIsPassedOn : Rule (NrfSent "content from another NRF") where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩, ⟨"29.510", "5.3.2.2.5"⟩, ⟨"29.510", "5.4.2.2.2"⟩, ⟨"29.510", "5.4.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe, .discover, .getToken] = true ∧ x.byNrf = true ∧ x.isNot .targetInOtherNetwork = true ∧ (x.relays.any fun t => t.response.any fun r => r.status < 300 || 400 ≤ r.status) = true
  demands x := ∀ t ∈ x.relays, ∀ r ∈ t.response, x.sent.body = r.body
  respected := { sent := nrfReply .getToken 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}", relays := some ⟨nrfRequest .getToken, some (nrfResponse 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}")⟩, told := [(.targetInOtherNetwork, false)] }
  broken := { sent := nrfReply .getToken 200 "{}", relays := some ⟨nrfRequest .getToken, some (nrfResponse 200 "{\"access_token\":\"a.b.c\",\"token_type\":\"Bearer\"}")⟩, told := [(.targetInOtherNetwork, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentIsPassedOn.watch : Watch contentIsPassedOn where read := nrfMessages "content from another NRF"

/-- The URI of a subscription that another NRF of the PLMN created may have another authority, or another string of the deployment in its apiRoot, than the URI to which the consumer sent its request. -/
abbrev createdElsewhereMayHaveAnotherRoot : Rule (NrfSent "apiRoot of a subscription created by another NRF") where
  sources := [⟨"29.510", "5.2.2.5.4"⟩, ⟨"29.510", "5.2.2.5.5"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe] = true ∧ x.byNrf = true ∧ x.status = 201 ∧ x.relays ≠ none ∧ x.isNot .targetInOtherNetwork = true ∧ (locationAuthority x).isSome = true
  demands x := (locationAuthority x).any (sameText · x.request.uri.authority) = false
  respected := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"2a58bf47\"}" [("location", "https://nrf2.example.com/nnrf-nfm/v1/subscriptions/2a58bf47")], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"2a58bf47\"}")⟩, told := [(.targetInOtherNetwork, false)] }
  broken := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"2a58bf47\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/2a58bf47")], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"2a58bf47\"}")⟩, told := [(.targetInOtherNetwork, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdElsewhereMayHaveAnotherRoot.watch : Watch createdElsewhereMayHaveAnotherRoot where read := nrfMessages "apiRoot of a subscription created by another NRF"

/-! ## Subscriptions in another PLMN -/

/-- Subscription data without the identity of the target network, which the serving NRF may pass on or leave out. -/
def withoutTheNetwork : Json → Json
  | .object l => .object (l.filter fun (n, _) => !["plmnId", "nid"].contains n)
  | j => j

/-- The NRF of the serving PLMN sends to the NRF of the home PLMN the subscription data as it received them from the consumer, the type of the notifications and the callback URI included. The identity of the home network may be there or not. -/
abbrev subscriptionDataArePassedOn : Rule (NrfSent "subscription data for another PLMN") where
  sources := [⟨"29.510", "5.2.2.5.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.subscribe] = true ∧ x.byNrf = true ∧ x.is .targetInOtherNetwork = true ∧ x.relays ≠ none
  demands x := ∀ t ∈ x.relays, Json.same (withoutTheNetwork x.json) (withoutTheNetwork t.request.json) = true
  respected := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}}" (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}}", none⟩, told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfAsk .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}}" (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .subscribe "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"},\"reqNotifEvents\":[\"NF_DEREGISTERED\"]}", none⟩, told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionDataArePassedOn.watch : Watch subscriptionDataArePassedOn where read := nrfMessages "subscription data for another PLMN"

/-- The identity that the other NRF gave to the subscription. -/
def identityGiven {a : String} (x : NrfSent a) : Option String := (x.relays.bind (·.response)).bind fun r => textAt r.json "subscriptionId"

/-- To its consumer, the NRF of the serving PLMN gives, in the Location header and in the body, a subscription identity made of the MCC and the MNC of the home PLMN, a hyphen and the identity that the home NRF gave. If the home network is an SNPN, the text `x3Lf57A:nid=`, the NID and a colon stand before the original identity. -/
abbrev identityHasTheHomeNetwork : Rule (NrfSent "identity of a subscription in another PLMN") where
  sources := [⟨"29.510", "5.2.2.5.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe] = true ∧ x.byNrf = true ∧ x.status = 201 ∧ x.is .targetInOtherNetwork = true ∧ x.known "target network" ≠ [] ∧ identityGiven x ≠ none
  demands x := ∀ n ∈ x.known "target network", ∀ i ∈ identityGiven x, textAt x.json "subscriptionId" = some (subscriptionPrefix n ++ i) ∧ (x.header "location").any (fun l => percentDecode (lastSegment l) == subscriptionPrefix n ++ i) = true
  respected := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"321654-x3Lf57A:nid=023f245ac42:subs987654\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/321654-x3Lf57A:nid=023f245ac42:subs987654")] [.known "target network" "321-654-023f245ac42"], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"subs987654\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"321654-subs987654\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/321654-subs987654")] [.known "target network" "321-654-023f245ac42"], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"subs987654\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityHasTheHomeNetwork.watch : Watch identityHasTheHomeNetwork where read := nrfMessages "identity of a subscription in another PLMN"

/-- When the Location header that the NRF of the serving PLMN gives for a subscription in another PLMN is an absolute URI, its apiRoot is that of this NRF. -/
abbrev locationHasTheOwnRoot : Rule (NrfSent "apiRoot of a subscription in another PLMN") where
  sources := [⟨"29.510", "5.2.2.5.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.subscribe] = true ∧ x.byNrf = true ∧ x.status = 201 ∧ x.is .targetInOtherNetwork = true ∧ x.relays ≠ none ∧ x.sent.sender.fqdn ≠ "" ∧ (locationAuthority x).isSome = true
  demands x := (locationAuthority x).any (fun l => sameText (hostIn l) x.sent.sender.fqdn) = true
  respected := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"321654-x3Lf57A:nid=023f245ac42:subs987654\"}" [("location", "https://nrf1.example.com/nnrf-nfm/v1/subscriptions/321654-x3Lf57A:nid=023f245ac42:subs987654")] [.known "target network" "321-654-023f245ac42"], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"subs987654\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfReply .subscribe 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"321654-x3Lf57A:nid=023f245ac42:subs987654\"}" [("location", "https://nrf.example.org/nnrf-nfm/v1/subscriptions/321654-x3Lf57A:nid=023f245ac42:subs987654")] [.known "target network" "321-654-023f245ac42"], relays := some ⟨nrfRequest .subscribe, some (nrfResponse 201 "{\"nfStatusNotificationUri\":\"https://amf1.example.com/notify/7\",\"validityTime\":\"2026-12-30T23:20:50Z\",\"subscriptionId\":\"subs987654\"}")⟩, told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationHasTheOwnRoot.watch : Watch locationHasTheOwnRoot where read := nrfMessages "apiRoot of a subscription in another PLMN"

/-- The identity without what the NRF of the serving PLMN put before it: MCC, MNC and hyphen and, for an SNPN, its NID with the fixed text. -/
def originalIdentity (id : String) : String :=
  let rest := (id.toList.dropWhile (· != '-')).drop 1
  if rest.take 12 == "x3Lf57A:nid=".toList then String.ofList (((rest.drop 12).dropWhile (· != ':')).drop 1) else String.ofList rest
example : originalIdentity "123456-subs987654" = "subs987654" ∧ originalIdentity "321654-x3Lf57A:nid=023f245ac42:subs987654" = "subs987654" := by decide +kernel

/-- When the NRF of the serving PLMN sends an update or a removal of a subscription to the home PLMN, the identity in the URI is the one that the home NRF gave, without the identity of the network. -/
abbrev homeNrfGetsItsOwnIdentity : Rule (NrfSent "identity sent to the home PLMN") where
  sources := [⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.updateSubscription, .unsubscribe] = true ∧ x.byNrf = true ∧ x.is .targetInOtherNetwork = true ∧ x.relays ≠ none
  demands x := ∀ t ∈ x.relays, percentDecode x.resource = originalIdentity (percentDecode (t.request.path.getLast?.getD ""))
  respected := { sent := nrfAsk .unsubscribe (id := "subs987654") (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .unsubscribe (id := "99901-subs987654"), none⟩, told := [(.targetInOtherNetwork, true)] }
  broken := { sent := nrfAsk .unsubscribe (id := "99901-subs987654") (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .unsubscribe (id := "99901-subs987654"), none⟩, told := [(.targetInOtherNetwork, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNrfGetsItsOwnIdentity.watch : Watch homeNrfGetsItsOwnIdentity where read := nrfMessages "identity sent to the home PLMN"

/-- When the NRF of the home PLMN that receives the update or the removal of a subscription forwards it to the NRF that holds the subscription, the identity in the URI is the one that this other NRF had given. -/
abbrev holdingNrfGetsItsOwnIdentity : Rule (NrfSent "identity sent within the home PLMN") where
  sources := [⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.updateSubscription, .unsubscribe] = true ∧ x.byNrf = true ∧ x.relays ≠ none ∧ x.known "identity given by the holding NRF" ≠ []
  demands x := percentDecode x.resource ∈ x.known "identity given by the holding NRF"
  respected := { sent := nrfAsk .unsubscribe (id := "7") (facts := [.known "identity given by the holding NRF" "7"]) (sender := homeNrf), relays := some ⟨nrfRequest .unsubscribe (id := "nrf8.7"), none⟩ }
  broken := { sent := nrfAsk .unsubscribe (id := "nrf8.7") (facts := [.known "identity given by the holding NRF" "7"]) (sender := homeNrf), relays := some ⟨nrfRequest .unsubscribe (id := "nrf8.7"), none⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdingNrfGetsItsOwnIdentity.watch : Watch holdingNrfGetsItsOwnIdentity where read := nrfMessages "identity sent within the home PLMN"

/-- The NRF of the serving PLMN keeps no state for a subscription that it had created in another PLMN. -/
abbrev servingNrfKeepsNoState : Rule (NrfDecided .keepsState) where
  sources := [⟨"29.510", "5.2.2.5.3"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .targetInOtherNetwork = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.targetInOtherNetwork, true)], done := false }
  broken := { nfType := "NRF", told := [(.targetInOtherNetwork, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingNrfKeepsNoState.watch : Watch servingNrfKeepsNoState where read := nrfDecided .keepsState

/-- When another NRF of the home PLMN creates the subscription, the NRF that received the request puts into the identity what it needs to forward a later update or removal to that NRF. -/
abbrev identityLeadsToTheHolder : Rule (NrfDecided .putsRoutingInTheIdentity) where
  sources := [⟨"29.510", "5.2.2.5.3"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .subscriptionHeldElsewhere = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.subscriptionHeldElsewhere, true)], done := true }
  broken := { nfType := "NRF", told := [(.subscriptionHeldElsewhere, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityLeadsToTheHolder.watch : Watch identityLeadsToTheHolder where read := nrfDecided .putsRoutingInTheIdentity

/-- The NRF of the home PLMN that receives an update or a removal of a subscription that another NRF holds forwards it to that NRF, which it finds from the subscription identity. -/
abbrev homeNrfForwardsToTheHolder : Rule (NrfDecided .forwardsToTheHolder) where
  sources := [⟨"29.510", "5.2.2.5.7"⟩, ⟨"29.510", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["update", "removal"] ∧ x.is .subscriptionHeldElsewhere = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "update", told := [(.subscriptionHeldElsewhere, true)], done := true }
  broken := { nfType := "NRF", about := "update", told := [(.subscriptionHeldElsewhere, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNrfForwardsToTheHolder.watch : Watch homeNrfForwardsToTheHolder where read := nrfDecided .forwardsToTheHolder

/-! ## Discovery in another PLMN -/

/-- The query parameters that bound the size of a discovery result. -/
def sizeLimits : List String := ["limit", "max-payload-size", "max-payload-size-ext"]
def numberIn (s : String) : Option Nat := decimalNumber s.toList

/-- An NRF that supports the selection in the target domain, and caches what the NRF of the other PLMN answers, lowers the limits on the number of instances and on the size in the request that it forwards to what it can handle itself. -/
abbrev limitsFitTheCachingNrf : Rule (NrfSent "limits of a result to cache") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ x.relays ≠ none ∧ x.is .targetInOtherNetwork = true ∧ x.is .selectionAtTargetSupported = true ∧ x.is .cachesForLater = true
  demands x := ∀ p ∈ sizeLimits, ∀ m ∈ (x.known ("greatest " ++ p)).filterMap numberIn, ∀ v ∈ (x.asked p).filterMap numberIn, v ≤ m
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&limit=10") (facts := [.known "greatest limit" "20"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover, none⟩, told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true), (.cachesForLater, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&limit=50") (facts := [.known "greatest limit" "20"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover, none⟩, told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true), (.cachesForLater, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitsFitTheCachingNrf.watch : Watch limitsFitTheCachingNrf where read := nrfMessages "limits of a result to cache"

/-- An NRF that supports the selection in the target domain, and caches what the NRF of the other PLMN answers, clears in the request that it forwards the features that it does not support and that change the form of the result, such as Service-Map, Enh-NF-Discovery or Shared-Data. -/
abbrev featuresFitTheCachingNrf : Rule (NrfSent "features of a result to cache") where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ x.relays ≠ none ∧ x.is .targetInOtherNetwork = true ∧ x.is .selectionAtTargetSupported = true ∧ x.is .cachesForLater = true
  demands x := ∀ n ∈ (x.known "number of an unsupported format feature").filterMap numberIn, ∀ f ∈ x.asked "supported-features", hasFeature f n = false
  respected := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&supported-features=20") (facts := [.known "number of an unsupported format feature" "10"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover, none⟩, told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true), (.cachesForLater, true)] }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=UDM&supported-features=220") (facts := [.known "number of an unsupported format feature" "10"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover, none⟩, told := [(.targetInOtherNetwork, true), (.selectionAtTargetSupported, true), (.cachesForLater, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresFitTheCachingNrf.watch : Watch featuresFitTheCachingNrf where read := nrfMessages "features of a result to cache"

end FiveG.Nrf
