import FiveG.Nrf.DiscoveryParameters
import FiveG.Nrf.QueryCriteria
import FiveG.CommonData.Forms
import FiveG.Sbi.Confined

/-! Rules on single sentences of 29.510 that the other files of this folder do not state: who is notified, some query parameters of a discovery with what they select, the kind of a redirection, and the bootstrapping information. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Patterns

The profile gives some ranges as a regular expression. This file reads those made of characters, "." and sets in brackets, with the signs of repetition. Another one, with a group or an alternative for instance, is not judged. -/

/-- The characters that one place of a pattern admits: between two characters, or any.
From: none, a way to read a regular expression -/
abbrev PatternSet := List (Char × Char)
/-- A set in brackets, up to its end. -/
def bracketSet : List Char → PatternSet → Option (PatternSet × List Char)
  | ']' :: r, l => some (l, r)
  | '\\' :: _, _ => none
  | '^' :: _, [] => none
  | a :: '-' :: ']' :: r, l => some ((a, a) :: ('-', '-') :: l, r)
  | a :: '-' :: b :: r, l => bracketSet r ((a, b) :: l)
  | a :: r, l => bracketSet r ((a, a) :: l)
  | [], _ => none
/-- How often a place may be repeated: at least, and at most (`none`: without end). -/
def repetition (cs : List Char) : Option ((Nat × Option Nat) × List Char) := match cs with
  | '*' :: r => some ((0, none), r)
  | '+' :: r => some ((1, none), r)
  | '?' :: r => some ((0, some 1), r)
  | '{' :: r => match Http.pieces ',' (r.takeWhile (· != '}')) [] with
    | [n] => (decimalNumber n.toList).map fun n => ((n, some n), (r.dropWhile (· != '}')).drop 1)
    | [n, m] => match decimalNumber n.toList, decimalNumber m.toList with | some n, some m => some ((n, some m), (r.dropWhile (· != '}')).drop 1) | _, _ => none
    | _ => none
  | r => some ((1, some 1), r)
/-- The places of a pattern with their repetitions; `none` if it has another construct. -/
def patternPlaces : (fuel : Nat) → List Char → Option (List (PatternSet × Nat × Option Nat))
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, c :: r =>
    let place : Option (PatternSet × List Char) := if c == '.' then some ([('\x00', '\uFFFF')], r) else if c == '[' then bracketSet r [] else
      if c == '\\' then (match r with | 'd' :: r => some ([('0', '9')], r) | e :: r => if e.isAlphanum then none else some ([(e, e)], r) | [] => none)
      else if "^$()|*+?{}]".toList.contains c then none else some ([(c, c)], r)
    place.bind fun (s, r) => (repetition r).bind fun (n, r) => (patternPlaces fuel r).map ((s, n) :: ·)
def patternAdmits (s : PatternSet) (c : Char) : Bool := s.any fun (a, b) => a ≤ c && c ≤ b
/-- What may be left of a text when its beginning fits a place. -/
def leftAfter (s : PatternSet) (least : Nat) (most : Option Nat) (t : List Char) : List (List Char) :=
  (List.range ((t.takeWhile (patternAdmits s)).length + 1)).filterMap fun n => if least ≤ n && most.all (n ≤ ·) then some (t.drop n) else none
/-- The whole text fits the places. -/
def fitsPlaces (places : List (PatternSet × Nat × Option Nat)) (t : List Char) : Bool :=
  (places.foldl (fun left (s, least, most) => (left.flatMap (leftAfter s least most)).foldr (fun t l => if l.contains t then l else t :: l) []) [t]).contains []
/-- Whether a text fits a pattern from its start to its end. -/
def fitsPattern (pattern text : String) : Judgement :=
  let cs := pattern.toList
  let cs := if cs.head? == some '^' then cs.drop 1 else cs
  let cs := if cs.getLast? == some '$' then cs.dropLast else cs
  (patternPlaces (cs.length + 1) cs).map (fitsPlaces · text.toList)

/-! ## Criteria -/

/-- The identity is in a range, given by its ends, which are numbers, or by a pattern. An identity that does not end with a number is not judged against two ends. -/
def identityInRange (value : String) (range : Json) : Judgement := match textAt range "pattern" with
  | some p => fitsPattern p value
  | none => if (identityNumber value).isSome then inRange identityNumber value range else none
/-- The Internal Group Identifier is in a range: between the ends, all three with the same service, MCC and MNC, by their last part, a hexadecimal number; or it fits the pattern. -/
def groupInRange (value : String) (range : Json) : Judgement :=
  let parts (s : String) : List String × Option Nat := let l := Http.pieces '-' s.toList []; ((l.dropLast).map fun p => String.ofList (Http.lower p.toList), (l.getLast?).bind fun p => hexNumber p.toList)
  match textAt range "pattern", textAt range "start", textAt range "end" with
  | some p, _, _ => fitsPattern p value
  | none, some s, some e => match parts value, parts s, parts e with
    | (v, some n), (a, some first), (b, some last) => if a == b then some (v == a && first ≤ n && n ≤ last) else none
    | _, _, _ => none
  | _, _, _ => none
/-- An IPv6 prefix: the number of its address and its length. -/
def prefixParts (s : String) : Option (Nat × Nat) := match Http.pieces '/' s.toList [] with
  | [a, n] => (CommonData.readIpv6 false a).bind fun g => (decimalNumber n.toList).map (g.1.foldl (fun t w => t * 65536 + w) 0, ·)
  | _ => none
/-- The prefix is between the ends of a range. Prefixes of different lengths are not compared. -/
def prefixInRange (value : String) (range : Json) : Judgement := match prefixParts value, (textAt range "start").bind prefixParts, (textAt range "end").bind prefixParts with
  | some v, some a, some b => if v.2 == a.2 && v.2 == b.2 then some (a.1 ≤ v.1 && v.1 ≤ b.1) else none
  | _, _, _ => none
/-- The first prefix is a part of the second one. -/
def prefixInside (value whole : String) : Judgement := match prefixParts value, prefixParts whole with
  | some v, some w => some (w.2 ≤ v.2 && v.1 / 2 ^ (128 - w.2) == w.1 / 2 ^ (128 - w.2))
  | _, _ => none
/-- The MAC address fits a pattern, as it is written in the query or without its separators, in upper or in lower case: the type of the query has hyphens, and the example of a pattern has none. -/
def macFits (value pattern : String) : Judgement :=
  let plain := String.ofList (value.toList.filter fun c => c != '-' && c != ':')
  oneOf ([value, plain].flatMap fun t => [t, String.ofList (Http.lower t.toList), String.ofList (t.toList.map Char.toUpper)].map (fitsPattern pattern))
/-- One of the values at these paths fits. Without any, the profile is not judged. -/
def oneFits (paths : List (List String)) (fits : Json → Judgement) (p : Json) : Judgement := if (reachedBy paths p).isEmpty then none else oneOf ((reachedBy paths p).map fits)
def holders (names : List String) (last : String) : List (List String) := names.map ([·, last])

/-- Query parameters that select by a user, a group, an address, or shared data, with the attributes of the profile that they are compared with. `queryCriteria` has the others. An HSS without ranges of external groups serves none of them; the absence of the other attributes is not judged.
From: 29.510 6.2.3.2.3.1, 29.510 6.1.6.2 -/
def userCriteria : List QueryCriterion := [
  ⟨"ue-ipv6-prefix", fun _ v => oneFits ([["upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList", "ipv6PrefixRanges"], ["upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList", "natedIpv6PrefixRanges"], ["bsfInfo", "ipv6PrefixRanges"], ["pcscfInfo", "servedIpv6PrefixRanges"]]) (prefixInRange v)⟩,
  ⟨"external-group-identity", fun _ v p => if p.has "hssInfo" && (reached ["hssInfo", "externalGroupIdentifiersRanges"] p).isEmpty then some false else oneFits (holders ["udmInfo", "udrInfo", "hssInfo", "tsctsfInfo"] "externalGroupIdentifiersRanges") (identityInRange v) p⟩,
  ⟨"internal-group-identity", fun _ v => oneFits (holders ["udmInfo", "nssaafInfo", "tsctsfInfo"] "internalGroupIdentifiersRanges") (groupInRange v)⟩,
  ⟨"ims-private-identity", fun _ v => oneFits (holders ["hssInfo", "dcsfInfo"] "imsPrivateIdentityRanges") (identityInRange v)⟩, ⟨"ims-public-identity", fun _ v => oneFits (holders ["hssInfo", "dcsfInfo"] "imsPublicIdentityRanges") (identityInRange v)⟩,
  ⟨"address-domain", fun _ v => oneFits [["scpInfo", "addressDomains"]] fun j => j.string?.bind (fitsPattern · v)⟩,
  ⟨"ipv6-prefix", fun _ v p => if (reachedBy (holders ["scpInfo"] "ipv6Prefixes" ++ holders ["scpInfo"] "ipv6PrefixRanges") p).isEmpty then none else
    oneOf (((reached ["scpInfo", "ipv6Prefixes"] p).map fun j => j.string?.bind (prefixInside v)) ++ (reached ["scpInfo", "ipv6PrefixRanges"] p).map (prefixInRange v))⟩,
  ⟨"shared-data-id", fun _ v => oneFits [["udrInfo", "sharedDataIdRanges"]] fun j => (textAt j "pattern").bind (fitsPattern · v)⟩,
  ⟨"mac-addr", fun _ v => oneFits [["bsfInfo", "macAddrPatterns"]] fun j => j.string?.bind (macFits v)⟩]

/-- The services that an NRF offers, by their names in the API.
From: 29.510 6.1.6.3.11 -/
def nrfServiceNames : List String := ["nnrf-nfm", "nnrf-disc", "nnrf-oauth2"]

/-- The judgements of the profiles returned that are surely no match for a parameter of `userCriteria`. -/
def strangersReturned {a : String} (x : NrfSent a) : List (String × String) := (returnedOnes x).flatMap fun p => (countedQuery x).filterMap fun (n, v) =>
  if userCriteria.any fun c => c.name == n && c.judge (countedQuery x) v p == some false then some (n, idOf p) else none
def theCallback : SbiFact := .callback "Nnrf_NFManagement_NFStatusNotify" 1
def aDeregistration : String := "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}"
def bootstrapText (more : String) : String := quotes ("{'_links':{'self':{'href':'https://nrf1.example.com/bootstrapping'}}," ++ more ++ "}")
def scpElsewhere : SbiNode := { nrfScp with fqdn := "scp.example.org", network := "999-01" }

/-- An NRF sends no notification of the status of an instance to an SCP of another PLMN, whatever instance it is about. -/
abbrev statusStaysFromForeignScps : Rule (NrfSent "status notification to an SCP of another PLMN") where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.asksFor [.notifyStatus] = true ∧ isPlmn x.sent.sender.network = true
  demands x := ∀ n ∈ x.sent.next, n.kind = .scp → n.network = x.sent.sender.network ∨ isPlmn n.network = false
  respected := { sent := nrfAsk .notifyStatus aDeregistration (facts := [theCallback]) (sender := anNrf) (to := nrfScp) }
  broken := { sent := nrfAsk .notifyStatus aDeregistration (facts := [theCallback]) (sender := anNrf) (to := scpElsewhere) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusStaysFromForeignScps.watch : Watch statusStaysFromForeignScps where read := nrfMessages "status notification to an SCP of another PLMN"

/-- Notifications of the status of instances are for those that subscribed to them. An NRF that knows that the receiver has no such subscription sends it none. -/
abbrev onlySubscribersGetStatus : Rule (NrfSent "subscription behind a status notification") where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.sent.denies "the receiver has a subscription to the status" = true
  demands x := x.asksFor [.notifyStatus] = false
  respected := { sent := seeks "UDM" [] [.known "the receiver has a subscription to the status" "false"] anNrf nrfTwo }
  broken := { sent := nrfAsk .notifyStatus aDeregistration (facts := [theCallback, .known "the receiver has a subscription to the status" "false"]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySubscribersGetStatus.watch : Watch onlySubscribersGetStatus where read := nrfMessages "subscription behind a status notification"

/-- The NRF notifies changes of the SCP domain routing information to consumers that subscribed to them before, and to no other. -/
abbrev onlySubscribersGetRoutingInfo : Rule (NrfSent "subscription behind the SCP domain routing information") where
  sources := [⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.sent.denies "the receiver has a subscription to the SCP domain routing information" = true
  demands x := x.asksFor [.notifyRoutingInfo] = false
  respected := { sent := seeks "UDM" [] [.known "the receiver has a subscription to the SCP domain routing information" "false"] anNrf nrfTwo }
  broken := { sent := nrfAsk .notifyRoutingInfo "{\"routingInfo\":{\"scpDomainList\":{}}}" (facts := [.known "the receiver has a subscription to the SCP domain routing information" "false"]) (sender := anNrf) (to := nrfScp), intent := some .notifyRoutingInfo }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySubscribersGetRoutingInfo.watch : Watch onlySubscribersGetRoutingInfo where read := nrfMessages "subscription behind the SCP domain routing information"

/-- `tai-list` is a parameter for a few types of NF only: NEF, MB-SMF, AMF, NWDAF, DCCF and MFAF. -/
abbrev trackingAreasSuitTheTarget : Rule (NrfSent "target of a discovery by a list of tracking areas") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "tai-list" = true ∧ x.asked "target-nf-type" ≠ []
  demands x := targetIs x ["NEF", "MB-SMF", "AMF", "NWDAF", "DCCF", "MFAF"] = true
  respected := { sent := seeks "AMF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'000001'}]")] }
  broken := { sent := seeks "UDM" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'000001'}]")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trackingAreasSuitTheTarget.watch : Watch trackingAreasSuitTheTarget where read := nrfMessages "target of a discovery by a list of tracking areas"

/-- A discovery that an NRF sends to the NRF of another PLMN names one target PLMN at most; `targetPlmnMayBeLeftOutBetweenNrfs` lets it name none. -/
abbrev oneTargetPlmnBetweenNrfs : Rule (NrfSent "number of target PLMNs between two NRFs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ ∃ n ∈ x.sent.next, n.nfType = "NRF" ∧ n.network ≠ x.sent.sender.network ∧ isPlmn n.network = true
  demands x := countAsked x "target-plmn-list" ≤ 1
  respected := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]")] (sender := anNrf) (to := homeNrf) }
  broken := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'},{'mcc':'999','mnc':'02'}]")] (sender := anNrf) (to := homeNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTargetPlmnBetweenNrfs.watch : Watch oneTargetPlmnBetweenNrfs where read := nrfMessages "number of target PLMNs between two NRFs"

/-- When a Credentials Holder or a Default Credentials Server does the primary authentication, with an AAA server or with an AUSF and a UDM, the AMF or the AUSF that looks for the next NF puts its identity in `target-hni`. The fact is told for the discoveries that serve this authentication. -/
abbrev holderOfTheSubscriptionIsNamed : Rule (NrfSent "Home Network Identifier in a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.sent.sender.nfType ∈ ["AMF", "AUSF"] ∧ x.known "CH or DCS that authenticates with an AAA server or with its AUSF and UDM" ≠ []
  demands x := ∃ h ∈ x.known "CH or DCS that authenticates with an AAA server or with its AUSF and UDM", ∃ v ∈ x.asked "target-hni", sameText v h = true
  respected := { sent := seeks "AUSF" [("target-hni", "ch1.example.org")] [.known "CH or DCS that authenticates with an AAA server or with its AUSF and UDM" "ch1.example.org"] }
  broken := { sent := seeks "AUSF" [] [.known "CH or DCS that authenticates with an AAA server or with its AUSF and UDM" "ch1.example.org"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holderOfTheSubscriptionIsNamed.watch : Watch holderOfTheSubscriptionIsNamed where read := nrfMessages "Home Network Identifier in a discovery"

/-- An NRF that redirects a discovery request answers 307 when this is for a time and 308 when it is for good. -/
abbrev discoveryRedirectionTellsItsKind : Rule (NrfSent "kind of a discovery redirection") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.discover] = true ∧ x.byNrf = true ∧ (x.status = 307 ∨ x.status = 308) ∧ nrfSays x.told .permanentRedirection ≠ none
  demands x := x.status = (if x.is .permanentRedirection then 308 else 307)
  respected := { sent := nrfReply .discover 308 "" [("location", "https://nrf2.example.com/nnrf-disc/v1/nf-instances")], told := [(.permanentRedirection, true)] }
  broken := { sent := nrfReply .discover 307 "" [("location", "https://nrf2.example.com/nnrf-disc/v1/nf-instances")], told := [(.permanentRedirection, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryRedirectionTellsItsKind.watch : Watch discoveryRedirectionTellsItsKind where read := nrfMessages "kind of a discovery redirection"

/-- Every profile returned matches the parameters of the query on a group, an IMS identity, an IPv6 prefix, a MAC address, a domain of addresses or shared data (`userCriteria`), as `returnedProfilesMatchTheQuery` says for the others. -/
abbrev returnedProfilesSuitTheUser : Rule (NrfSent "profiles that match the user of a query") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ ∃ q ∈ countedQuery x, ∃ c ∈ userCriteria, c.name = q.1
  demands x := strangersReturned x = []
  respected := { sent := finds "UDM" [("internal-group-identity", "0000000a-123-45-2a")] [(profileText instanceOne "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-10','end':'0000000a-123-45-1f'}]}"), (profileText instanceTwo "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-20','end':'0000000a-123-45-2f'}]}")] (profileText instanceTwo "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-20','end':'0000000a-123-45-2f'}]}") }
  broken := { sent := finds "UDM" [("internal-group-identity", "0000000a-123-45-2a")] [(profileText instanceOne "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-10','end':'0000000a-123-45-1f'}]}"), (profileText instanceTwo "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-20','end':'0000000a-123-45-2f'}]}")] (profileText instanceOne "UDM" "'udmInfo':{'internalGroupIdentifiersRanges':[{'start':'0000000a-123-45-10','end':'0000000a-123-45-1f'}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedProfilesSuitTheUser.watch : Watch returnedProfilesSuitTheUser where read := nrfMessages "profiles that match the user of a query"

/-- The keys of `oauth2Required` and of `nrfFeatures` in the bootstrapping information are names of services of the NRF. -/
abbrev bootstrapMapsNameNrfServices : Rule (NrfSent "services named in bootstrapping") where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.answersTo [.bootstrap] = true ∧ x.byNrf = true ∧ x.status = 200 ∧ (x.json.has "oauth2Required" = true ∨ x.json.has "nrfFeatures" = true)
  demands x := ∀ m ∈ x.json.values "oauth2Required" ++ x.json.values "nrfFeatures", ∀ e ∈ entriesOf m, e.1 ∈ nrfServiceNames
  respected := { sent := nrfReply .bootstrap 200 (bootstrapText "'nrfFeatures':{'nnrf-nfm':'1'},'oauth2Required':{'nnrf-disc':true}") [("cache-control", "max-age=3600")] }
  broken := { sent := nrfReply .bootstrap 200 (bootstrapText "'nrfFeatures':{'nudm-sdm':'1'},'oauth2Required':{'nnrf-disc':true}") [("cache-control", "max-age=3600")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrapMapsNameNrfServices.watch : Watch bootstrapMapsNameNrfServices where read := nrfMessages "services named in bootstrapping"

/-- When the bootstrapping information has no `oauth2Required`, the NRF has not said whether its services need OAuth 2.0. A consumer that then asks the NRF for something does not take it for a yes nor for a no: what it has learnt there is "not told", and not "required" or "not required". -/
abbrev absentOauth2TellsNothing : Rule (NrfSent "OAuth 2.0 without indication in bootstrapping") where
  sources := [⟨"29.510", "6.4.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNrf = false ∧ x.sent.denies "oauth2Required in the bootstrapping information" = true ∧ x.known "need of OAuth 2.0 according to the bootstrapping information" ≠ []
  demands x := ∀ v ∈ x.known "need of OAuth 2.0 according to the bootstrapping information", v = "not told"
  respected := { sent := seeks "UDM" [] [.known "oauth2Required in the bootstrapping information" "false", .known "need of OAuth 2.0 according to the bootstrapping information" "not told"] }
  broken := { sent := seeks "UDM" [] [.known "oauth2Required in the bootstrapping information" "false", .known "need of OAuth 2.0 according to the bootstrapping information" "not required"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentOauth2TellsNothing.watch : Watch absentOauth2TellsNothing where read := nrfMessages "OAuth 2.0 without indication in bootstrapping"

/-! The criteria on examples: a value that matches the profile, and one that does not. -/

example : ((userCriteria.find? (·.name == "ue-ipv6-prefix")).map fun c => ["2001:db8:abcd:12::/64", "2001:db8:abcd:22::/64"].map fun v => c.judge [] v (valueOf (quotes "{'bsfInfo':{'ipv6PrefixRanges':[{'start':'2001:db8:abcd:10::/64','end':'2001:db8:abcd:1f::/64'}]}}"))) = some [some true, some false] := by decide +kernel
example : ((userCriteria.find? (·.name == "mac-addr")).map fun c => ["01-ab-cd-00-00-01", "01-ab-ce-00-00-01"].map fun v => c.judge [] v (valueOf (quotes "{'bsfInfo':{'macAddrPatterns':['^01ABCD[0-9a-fA-F]{6}$']}}"))) = some [some true, some false] := by decide +kernel
example : ((userCriteria.find? (·.name == "address-domain")).map fun c => ["smf1.example.com", "smf1.example.org"].map fun v => c.judge [] v (valueOf (quotes "{'scpInfo':{'addressDomains':['^.+\\\\.example\\\\.com$']}}"))) = some [some true, some false] := by decide +kernel

def clauseNrfSubject : Subject where
  title := "NRF: what single sentences of 29.510 add on notifications, discovery and bootstrapping"
  members := [⟨statusStaysFromForeignScps.watch⟩, ⟨onlySubscribersGetStatus.watch⟩, ⟨onlySubscribersGetRoutingInfo.watch⟩, ⟨trackingAreasSuitTheTarget.watch⟩, ⟨oneTargetPlmnBetweenNrfs.watch⟩, ⟨holderOfTheSubscriptionIsNamed.watch⟩, ⟨discoveryRedirectionTellsItsKind.watch⟩, ⟨returnedProfilesSuitTheUser.watch⟩, ⟨bootstrapMapsNameNrfServices.watch⟩, ⟨absentOauth2TellsNothing.watch⟩]
  scenario := nrfCourseOfMessage 1 statusStaysFromForeignScps.respected ++
    nrfCourseOfMessage 2 onlySubscribersGetStatus.respected ++
    nrfCourseOfMessage 3 onlySubscribersGetRoutingInfo.respected ++
    nrfCourseOfMessage 4 trackingAreasSuitTheTarget.respected ++
    nrfCourseOfMessage 5 oneTargetPlmnBetweenNrfs.respected ++
    nrfCourseOfMessage 6 holderOfTheSubscriptionIsNamed.respected ++
    nrfCourseOfMessage 7 discoveryRedirectionTellsItsKind.respected ++
    nrfCourseOfMessage 8 returnedProfilesSuitTheUser.respected ++
    nrfCourseOfMessage 9 bootstrapMapsNameNrfServices.respected ++
    nrfCourseOfMessage 10 absentOauth2TellsNothing.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
