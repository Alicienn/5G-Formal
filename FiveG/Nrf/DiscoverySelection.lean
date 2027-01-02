import FiveG.Nrf.QueryCriteria

/-! The profiles that the NRF returns for a discovery request, and what it leaves in them (29.510 6.2.3.2.3.1). `QueryCriteria.lean` says when a profile matches a parameter.
What the NRF knows is in facts of its answer. "registered profile": the JSON of a profile that is registered, one fact for each. "query parameter that the NRF does not support": its name. Other things are said at their rule. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Which profiles are returned -/

/-- Every profile returned matches all the parameters that the NRF takes into account, except those that express a preference (`queryCriteria`): by default the parameters are related by AND. For example a DNN is served in the slices asked for, and an S-NSSAI matches only if SST and SD are both the same. -/
abbrev returnedProfilesMatchTheQuery : Rule (NrfSent "profiles that match a query") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true
  demands x := ∀ p ∈ returnedOnes x, ∀ j ∈ judgedBy (countedQuery x) p, j.2 ≠ some false
  respected := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1,'sd':'0000ab'}]"), (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]")] (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]") }
  broken := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1,'sd':'0000ab'}]"), (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]")] (profileText instanceOne "SMF" "'sNssais':[{'sst':1,'sd':'0000ab'}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedProfilesMatchTheQuery.watch : Watch returnedProfilesMatchTheQuery where read := nrfMessages "profiles that match a query"

/-- An answer without any NF instance means that none matches: when a registered profile matches the query and the requester may discover it, the answer has one at least, as a profile or in the map of instances, or says where the search is stored. The queries for which the clause itself asks for an empty answer in some cases are for other rules: `area-session-id` (`mbSmfServesTheAreaSession`) and feature IDs in `vfl-caps` (`vflClientsTogetherHaveTheFeatures`). -/
abbrev matchingProfilesAreFound : Rule (NrfSent "empty result of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ candidates x ≠ [] ∧ hasParam x "area-session-id" = false ∧ (itemsAsked x "vfl-caps").any (·.has "featureIds") = false
  demands x := returnedIds x.json ≠ [] ∨ x.json.has "searchId" = true
  respected := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1,'sd':'0000ab'}]"), (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]")] (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]") }
  broken := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1,'sd':'0000ab'}]"), (profileText instanceTwo "SMF" "'sNssais':[{'sst':1}]")] "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchingProfilesAreFound.watch : Watch matchingProfilesAreFound where read := nrfMessages "empty result of a discovery"

/-- Parameters that the NRF ignores do not make it leave out the profiles that match the others (`isIgnored`): a parameter that it does not support; `supported-features` without exactly one service name; the FQDN of a requester of another PLMN; `target-nw-resolution`, `vsmf-support-ind` and the others of `falseMeansAbsent` with the value false. -/
abbrev ignoredParametersExcludeNothing : Rule (NrfSent "query parameters that an NRF ignores") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ hasParam x "complex-query" = false ∧ x.status = 200 ∧ (∃ q ∈ x.query, isIgnored x q = true) ∧ candidates x ≠ []
  demands x := returnedIds x.json ≠ [] ∨ x.json.has "searchId" = true
  respected := { sent := finds "SMF" [("vsmf-support-ind", "false")] [(profileText instanceOne "SMF")] (profileText instanceOne "SMF") }
  broken := { sent := finds "SMF" [("vsmf-support-ind", "false")] [(profileText instanceOne "SMF")] "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoredParametersExcludeNothing.watch : Watch ignoredParametersExcludeNothing where read := nrfMessages "query parameters that an NRF ignores"

/-- The NRF does not answer that a query parameter is wrong because it does not support it, save for `complex-query`. -/
abbrev unsupportedParameterIsNoError : Rule (NrfSent "refusal of a parameter that is not supported") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ hasParam x "complex-query" = false ∧ ∃ q ∈ x.query, q.1 ∈ x.known "query parameter that the NRF does not support"
  demands x := ∀ n ∈ invalidParamNames x.json, n ∉ x.known "query parameter that the NRF does not support"
  respected := { sent := finds "SMF" [("lom-tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]")] [(profileText instanceOne "SMF")] (profileText instanceOne "SMF") [.known "query parameter that the NRF does not support" "lom-tai-list"] }
  broken := { sent := refuses "SMF" [("snssais", "[{'sst':1}]"), ("nsi-list", "n1")] 400 "{'cause':'INVALID_QUERY_PARAM','invalidParams':[{'param':'nsi-list'}]}" [.known "query parameter that the NRF does not support" "nsi-list"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedParameterIsNoError.watch : Watch unsupportedParameterIsNoError where read := nrfMessages "refusal of a parameter that is not supported"

/-- For a discovery between PLMNs with more than one PLMN ID in `target-plmn-list`, the NRF only considers the first: every profile returned that lists its PLMNs has this one. -/
abbrev onlyTheFirstPlmnCounts : Rule (NrfSent "first target PLMN") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ countAsked x "target-plmn-list" > 1 ∧ ∃ n ∈ x.sent.next, n.network ≠ "" ∧ n.network ≠ x.sent.sender.network
  demands x := ∀ p ∈ returnedOnes x, p.has "plmnList" = true → ∀ t ∈ (itemsAsked x "target-plmn-list").head?, (elementsAt p "plmnList").any t.same = true
  respected := { sent := finds "UDM" [("target-plmn-list", "[{'mcc':'123','mnc':'45'},{'mcc':'123','mnc':'46'}]")] [(profileText instanceOne "UDM" "'plmnList':[{'mcc':'123','mnc':'45'}]")] (profileText instanceOne "UDM") (to := { aConsumer with network := "999-01" }) }
  broken := { sent := finds "UDM" [("target-plmn-list", "[{'mcc':'123','mnc':'45'},{'mcc':'123','mnc':'46'}]")] [(profileText instanceOne "UDM" "'plmnList':[{'mcc':'123','mnc':'46'}]")] (profileText instanceOne "UDM") (to := { aConsumer with network := "999-01" }) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheFirstPlmnCounts.watch : Watch onlyTheFirstPlmnCounts where read := nrfMessages "first target PLMN"

/-- With `target-nf-instance-id-list`, the NRF returns each of the listed instances that it has and that the requester may discover. -/
abbrev everyListedInstanceIsReturned : Rule (NrfSent "instances listed in a query") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "target-nf-instance-id-list" = true ∧ ["limit", "max-payload-size", "max-payload-size-ext"].all (!hasParam x ·) = true
  demands x := ∀ p ∈ candidates x, idOf p ∈ returnedIds x.json
  respected := { sent := finds "SMF" [("target-nf-instance-id-list", "4947a69a-f61b-4bc1-b9da-47c9c5d14b71,4947a69a-f61b-4bc1-b9da-47c9c5d14b72")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] ((profileText instanceOne "SMF") ++ "," ++ (profileText instanceTwo "SMF")) }
  broken := { sent := finds "SMF" [("target-nf-instance-id-list", "4947a69a-f61b-4bc1-b9da-47c9c5d14b71,4947a69a-f61b-4bc1-b9da-47c9c5d14b72")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] (profileText instanceOne "SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyListedInstanceIsReturned.watch : Watch everyListedInstanceIsReturned where read := nrfMessages "instances listed in a query"

/-- The NRF returns an NF only if its authorization attributes admit the requester as the query describes it: its NF type, PLMNs, SNPNs, S-NSSAIs and domain are among those allowed by the profile, or by a service, whose own list prevails (`authorizationParameters`, `admits`). -/
abbrev onlyAdmittedRequestersFindAnNf : Rule (NrfSent "authorization of the requester of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ registered x ≠ []
  demands x := ∀ p ∈ returnedOnes x, admits x p ≠ some false
  respected := { sent := finds "UDM" [("requester-snssais", "[{'sst':1}]")] [(profileText instanceOne "UDM" "'allowedNssais':[{'sst':1}]")] (profileText instanceOne "UDM") }
  broken := { sent := finds "UDM" [("requester-snssais", "[{'sst':2}]")] [(profileText instanceOne "UDM" "'allowedNssais':[{'sst':1}]")] (profileText instanceOne "UDM") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyAdmittedRequestersFindAnNf.watch : Watch onlyAdmittedRequestersFindAnNf where read := nrfMessages "authorization of the requester of a discovery"

/-- Where the policy of the operator is to accept requests without the information that authorization needs, the NRF returns for them only NFs that admit every consumer. The fact "policy for requests without authorization information" is then "only NFs open to all"; "authorization information that is missing" names the attribute of the profile that cannot be checked. -/
abbrev silentRequesterFindsOpenNfs : Rule (NrfSent "discovery without authorization information") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ x.known "policy for requests without authorization information" = ["only NFs open to all"] ∧ x.known "authorization information that is missing" ≠ []
  demands x := ∀ p ∈ returnedOnes x, ∀ l ∈ x.known "authorization information that is missing", p.has l = false ∧ ∀ s ∈ servicesHeld p, s.has l = false
  respected := { sent := finds "UDM" [] [(profileText instanceOne "UDM")] (profileText instanceOne "UDM") [.known "policy for requests without authorization information" "only NFs open to all", .known "authorization information that is missing" "allowedNssais"] }
  broken := { sent := finds "UDM" [] [(profileText instanceOne "UDM" "'allowedNssais':[{'sst':1}]")] (profileText instanceOne "UDM") [.known "policy for requests without authorization information" "only NFs open to all", .known "authorization information that is missing" "allowedNssais"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentRequesterFindsOpenNfs.watch : Watch silentRequesterFindsOpenNfs where read := nrfMessages "discovery without authorization information"

/-! ## What a returned profile contains -/

/-- With `service-names`, each profile returned has one service at least, and no service whose name is not in the list. -/
abbrev onlyNamedServicesAreReturned : Rule (NrfSent "services in a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ hasParam x "service-names" = true ∧ profilesFound x.json ≠ []
  demands x := ∀ p ∈ profilesFound x.json, servicesIn p ≠ [] ∧ ∀ s ∈ servicesIn p, (itemsAsked x "service-names").any (·.string? == some s) = true
  respected := { sent := finds "UDM" [("service-names", "nudm-sdm")] [(profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]")] (profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'}]") }
  broken := { sent := finds "UDM" [("service-names", "nudm-sdm")] [(profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]")] (profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyNamedServicesAreReturned.watch : Watch onlyNamedServicesAreReturned where read := nrfMessages "services in a discovery result"

/-- The service has no status and no authorization attribute of its own. -/
def isUnrestricted (s : Json) : Bool := ["nfServiceStatus", "allowedNfTypes", "allowedPlmns", "allowedSnpns", "allowedNssais", "allowedNfDomains"].all (!s.has ·)

/-- A profile returned for `service-names`, or for a query without it, has all the services of the registered profile whose names are in the list, or all of them if there is no list, when nothing else in the query or in the services restricts them. -/
abbrev everyNamedServiceIsReturned : Rule (NrfSent "completeness of the services in a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ registered x ≠ [] ∧ (∀ q ∈ x.query, q.1 ∈ ["target-nf-type", "requester-nf-type", "requester-nf-instance-id", "service-names", "target-nf-instance-id"])
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r, 
    ∀ s ∈ (servicesHeld r).filter fun s => isUnrestricted s && (!hasParam x "service-names" || (itemsAsked x "service-names").any (·.string? == textAt s "serviceName")),
      ∀ n ∈ (textAt s "serviceName").toList, n ∈ servicesIn p
  respected := { sent := finds "UDM" [("service-names", "nudm-sdm,nudm-uecm")] [(profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]")] (profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]") }
  broken := { sent := finds "UDM" [("service-names", "nudm-sdm,nudm-uecm")] [(profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'},{'serviceInstanceId':'b','serviceName':'nudm-uecm'}]")] (profileText instanceOne "UDM" "'nfServices':[{'serviceInstanceId':'a','serviceName':'nudm-sdm'}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyNamedServiceIsReturned.watch : Watch everyNamedServiceIsReturned where read := nrfMessages "completeness of the services in a discovery result"

/-- The S-NSSAIs that the query lets a profile show: those of `snssais`, and of `additional-snssais` if the NRF supports it. -/
def slicesToShow {a : String} (x : NrfSent a) : List Json := itemsAsked x "snssais" ++ if considers x "additional-snssais" then itemsAsked x "additional-snssais" else []

/-- With `snssais`, the S-NSSAIs that a profile returned lists in `sNssais` and `perPlmnSnssaiList`, and those of its services, are the ones that the NF supports among those asked for, and no other; those of `additional-snssais` too. Where the NF lists them by PLMN, they are those of the target PLMNs of the query, if it has any. -/
abbrev returnedSlicesAreThoseAskedFor : Rule (NrfSent "S-NSSAIs of a returned profile") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "snssais" = true ∧ registered x ≠ []
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r,
    (∀ s ∈ slicesOf [] p ++ (servicesHeld p).flatMap (slicesOf []), (slicesToShow x).any (sameSlice s) = true ∧ ((slicesOf [] r ++ (servicesHeld r).flatMap (slicesOf [])).any (sameSlice s) = true)) ∧
    ∀ s ∈ slicesOf x.query r, (slicesToShow x).any (sameSlice s) = true → (slicesOf [] p).any (sameSlice s) = true
  respected := { sent := finds "SMF" [("snssais", "[{'sst':1}]"), ("additional-snssais", "[{'sst':3}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1},{'sst':2},{'sst':3}]")] (profileText instanceOne "SMF" "'sNssais':[{'sst':1},{'sst':3}]") }
  broken := { sent := finds "SMF" [("snssais", "[{'sst':1}]"), ("additional-snssais", "[{'sst':3}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1},{'sst':2},{'sst':3}]")] (profileText instanceOne "SMF" "'sNssais':[{'sst':1},{'sst':2},{'sst':3}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedSlicesAreThoseAskedFor.watch : Watch returnedSlicesAreThoseAskedFor where read := nrfMessages "S-NSSAIs of a returned profile"

/-- With `plmn-specific-snssai-list`, the list of S-NSSAIs for each PLMN in a profile returned has those that are both in the query and in the registered profile for this PLMN. -/
abbrev returnedPlmnSlicesAreThoseAskedFor : Rule (NrfSent "S-NSSAIs by PLMN of a returned profile") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "plmn-specific-snssai-list" = true ∧ hasParam x "snssais" = false ∧ registered x ≠ []
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r, ∀ q ∈ itemsAsked x "plmn-specific-snssai-list",
    let ofPlmn (h : Json) : List Json := ((elementsAt h "perPlmnSnssaiList").filter fun e => (e.values "plmnId").any fun m => (q.values "plmnId").any m.same).flatMap (elementsAt · "sNssaiList")
    (∀ s ∈ ofPlmn p, (elementsAt q "sNssaiList").any (sameSlice s) = true) ∧ ∀ s ∈ ofPlmn r, (elementsAt q "sNssaiList").any (sameSlice s) = true → (ofPlmn p).any (sameSlice s) = true
  respected := { sent := finds "SMF" [("plmn-specific-snssai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1}]}]")] [(profileText instanceOne "SMF" "'perPlmnSnssaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1},{'sst':2}]}]")] (profileText instanceOne "SMF" "'perPlmnSnssaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1}]}]") }
  broken := { sent := finds "SMF" [("plmn-specific-snssai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1}]}]")] [(profileText instanceOne "SMF" "'perPlmnSnssaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1},{'sst':2}]}]")] (profileText instanceOne "SMF" "'perPlmnSnssaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'sNssaiList':[{'sst':1},{'sst':2}]}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedPlmnSlicesAreThoseAskedFor.watch : Watch returnedPlmnSlicesAreThoseAskedFor where read := nrfMessages "S-NSSAIs by PLMN of a returned profile"

/-- The attributes for one NF type, such as `smfInfo` or `smfInfoList`. -/
def typeInformation (p : Json) : List (String × Json) := (entriesOf p).filter fun (n, _) => n.toList.drop (n.toList.length - 4) == "Info".toList || n.toList.drop (n.toList.length - 8) == "InfoList".toList
/-- All the S-NSSAIs in the entries `sNssai` of a value. -/
def slicesInside (j : Json) : List Json := (objectsIn 8 j).flatMap (·.values "sNssai")

/-- A profile returned for `snssais` that has information for its NF type, such as `smfInfo`, has there all the S-NSSAIs of the registered profile, not only those asked for. -/
abbrev typeInformationKeepsAllSlices : Rule (NrfSent "S-NSSAIs in the information for an NF type") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ hasParam x "snssais" = true ∧ registered x ≠ []
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r, ∀ i ∈ typeInformation p, ∀ k ∈ typeInformation r, i.1 = k.1 → ∀ s ∈ slicesInside k.2, (slicesInside i.2).any (sameSlice s) = true
  respected := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1}],'smfInfo':{'sNssaiSmfInfoList':[{'sNssai':{'sst':1},'dnnSmfInfoList':[{'dnn':'internet'}]},{'sNssai':{'sst':2},'dnnSmfInfoList':[{'dnn':'internet'}]}]}")] (profileText instanceOne "SMF" "'sNssais':[{'sst':1}],'smfInfo':{'sNssaiSmfInfoList':[{'sNssai':{'sst':1},'dnnSmfInfoList':[{'dnn':'internet'}]},{'sNssai':{'sst':2},'dnnSmfInfoList':[{'dnn':'internet'}]}]}") }
  broken := { sent := finds "SMF" [("snssais", "[{'sst':1}]")] [(profileText instanceOne "SMF" "'sNssais':[{'sst':1}],'smfInfo':{'sNssaiSmfInfoList':[{'sNssai':{'sst':1},'dnnSmfInfoList':[{'dnn':'internet'}]},{'sNssai':{'sst':2},'dnnSmfInfoList':[{'dnn':'internet'}]}]}")] (profileText instanceOne "SMF" "'sNssais':[{'sst':1}],'smfInfo':{'sNssaiSmfInfoList':[{'sNssai':{'sst':1},'dnnSmfInfoList':[{'dnn':'internet'}]}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeInformationKeepsAllSlices.watch : Watch typeInformationKeepsAllSlices where read := nrfMessages "S-NSSAIs in the information for an NF type"

/-- All the values of an array attribute in the registered profile, or in a service of it, are also in the one returned with the same identity. -/
def keepsAll (registered returned : Json) (name : String) : Bool :=
  (elementsAt registered name).all (fun v => (elementsAt returned name).any v.same) &&
    (servicesHeld returned).all fun s => ((servicesHeld registered).filter fun r => textAt r "serviceInstanceId" == textAt s "serviceInstanceId").all fun r => (elementsAt r name).all fun v => (elementsAt s name).any v.same

/-- A profile returned for `notification-type`, `n1-msg-class` or `n2-info-class` has all the default notification subscriptions of the registered profile and of its services, not only those asked for. -/
abbrev allDefaultSubscriptionsAreReturned : Rule (NrfSent "default notification subscriptions in a result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ (∃ p ∈ ["notification-type", "n1-msg-class", "n2-info-class"], hasParam x p = true) ∧ registered x ≠ []
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r, keepsAll r p "defaultNotificationSubscriptions" = true
  respected := { sent := finds "AMF" [("notification-type", "N1_MESSAGES"), ("n1-msg-class", "5GMM")] [(profileText instanceOne "AMF" "'defaultNotificationSubscriptions':[{'notificationType':'N1_MESSAGES','callbackUri':'https://amf1.example.com/n1','n1MessageClass':'5GMM'},{'notificationType':'LOCATION_NOTIFICATION','callbackUri':'https://amf1.example.com/loc'}]")] (profileText instanceOne "AMF" "'defaultNotificationSubscriptions':[{'notificationType':'N1_MESSAGES','callbackUri':'https://amf1.example.com/n1','n1MessageClass':'5GMM'},{'notificationType':'LOCATION_NOTIFICATION','callbackUri':'https://amf1.example.com/loc'}]") }
  broken := { sent := finds "AMF" [("notification-type", "N1_MESSAGES"), ("n1-msg-class", "5GMM")] [(profileText instanceOne "AMF" "'defaultNotificationSubscriptions':[{'notificationType':'N1_MESSAGES','callbackUri':'https://amf1.example.com/n1','n1MessageClass':'5GMM'},{'notificationType':'LOCATION_NOTIFICATION','callbackUri':'https://amf1.example.com/loc'}]")] (profileText instanceOne "AMF" "'defaultNotificationSubscriptions':[{'notificationType':'N1_MESSAGES','callbackUri':'https://amf1.example.com/n1','n1MessageClass':'5GMM'}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allDefaultSubscriptionsAreReturned.watch : Watch allDefaultSubscriptionsAreReturned where read := nrfMessages "default notification subscriptions in a result"

/-- A profile returned for a preference on features of a vendor lists all the features of vendors that the NF and its services have registered, not only the preferred ones. -/
abbrev allVendorFeaturesAreReturned : Rule (NrfSent "features of vendors in a result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ (∃ c ∈ vendorPreferences, considers x c.name = true) ∧ registered x ≠ []
  demands x := ∀ r ∈ returnedOnes x, ∀ p ∈ returnedProfile x r, ∀ v ∈ r.values "supportedVendorSpecificFeatures" ++ (servicesHeld r).flatMap (fun s => if (servicesHeld p).any (textAt · "serviceInstanceId" == textAt s "serviceInstanceId") then s.values "supportedVendorSpecificFeatures" else []),
    hasVendorFeatures v p = true ∨ (servicesHeld p).any (hasVendorFeatures v) = true
  respected := { sent := finds "UPF" [("preferred-vendor-specific-nf-features", "{'000532':[{'featureName':'f1','featureVersion':'1'}]}")] [(profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'},{'featureName':'f2','featureVersion':'1'}]}")] (profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'},{'featureName':'f2','featureVersion':'1'}]}") }
  broken := { sent := finds "UPF" [("preferred-vendor-specific-nf-features", "{'000532':[{'featureName':'f1','featureVersion':'1'}]}")] [(profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'},{'featureName':'f2','featureVersion':'1'}]}")] (profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allVendorFeaturesAreReturned.watch : Watch allVendorFeaturesAreReturned where read := nrfMessages "features of vendors in a result"

/-! ## Choices for one NF type -/

/-- When no AMF that has the GUAMI of the query is available, because one failed or is being removed as planned, the NRF returns AMFs that are backups for this case and this GUAMI. The fact "why no AMF has the GUAMI" is "failure" or "planned removal". -/
abbrev backupAmfsReplaceAnAmf : Rule (NrfSent "backup AMFs in a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "guami" = true ∧ (∃ w ∈ x.known "why no AMF has the GUAMI", w = "failure" ∨ w = "planned removal") ∧ candidates x ≠ []
  demands x := returnedOnes x ≠ [] ∧ ∀ p ∈ returnedOnes x, ∀ w ∈ x.known "why no AMF has the GUAMI", ∀ g ∈ itemsAsked x "guami",
    (reached ["amfInfo", if w == "failure" then "backupInfoAmfFailure" else "backupInfoAmfRemoval"] p).any g.same = true
  respected := { sent := finds "AMF" [("guami", "{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}")] [(profileText instanceOne "AMF" "'amfInfo':{'backupInfoAmfFailure':[{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}]}"), (profileText instanceTwo "AMF" "'amfInfo':{'backupInfoAmfRemoval':[{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}]}")] (profileText instanceOne "AMF") [.known "why no AMF has the GUAMI" "failure"] }
  broken := { sent := finds "AMF" [("guami", "{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}")] [(profileText instanceOne "AMF" "'amfInfo':{'backupInfoAmfFailure':[{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}]}"), (profileText instanceTwo "AMF" "'amfInfo':{'backupInfoAmfRemoval':[{'plmnId':{'mcc':'123','mnc':'45'},'amfId':'010041'}]}")] (profileText instanceTwo "AMF") [.known "why no AMF has the GUAMI" "failure"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backupAmfsReplaceAnAmf.watch : Watch backupAmfsReplaceAnAmf where read := nrfMessages "backup AMFs in a discovery result"

/-- For `mbs-session-id-list`, the NRF returns an MB-SMF for each MBS session that one serves, by a range of TMGIs or as a session of the moment, with the TAI of the query if it has one. With `area-session-id`, it is an MB-SMF that serves this area session now. When no MB-SMF serves a session, the result is empty (`mbsServed`). -/
abbrev mbSmfOfTheSessionIsReturned : Rule (NrfSent "MB-SMF of an MBS session") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "mbs-session-id-list" = true
  demands x := (∀ s ∈ itemsAsked x "mbs-session-id-list", (candidates x).any (fun p => mbsServed x.query p s == some true) = true → ∃ p ∈ returnedOnes x, mbsServed x.query p s ≠ some false) ∧
    ((registered x).all (fun p => (itemsAsked x "mbs-session-id-list").all fun s => mbsServed x.query p s == some false) = true → returnedIds x.json = [])
  respected := { sent := finds "MB_SMF" [("mbs-session-id-list", "[{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}}]"), ("area-session-id", "7")] [(profileText instanceOne "MB_SMF" "'mbSmfInfo':{'mbsSessionList':{'1':{'mbsSessionId':{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}},'mbsAreaSessions':{'7':{}}}}}")] (profileText instanceOne "MB_SMF") }
  broken := { sent := finds "MB_SMF" [("mbs-session-id-list", "[{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}}]"), ("area-session-id", "7")] [(profileText instanceOne "MB_SMF" "'mbSmfInfo':{'mbsSessionList':{'1':{'mbsSessionId':{'tmgi':{'mbsServiceId':'0000a1','plmnId':{'mcc':'123','mnc':'45'}}},'mbsAreaSessions':{'8':{}}}}}")] (profileText instanceOne "MB_SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfOfTheSessionIsReturned.watch : Watch mbSmfOfTheSessionIsReturned where read := nrfMessages "MB-SMF of an MBS session"

/-- The features of a VFL request that the offers of these profiles cover, from the offers that match it. -/
def vflCovers (asked : Json) (profiles : List Json) : Bool := (elementsAt asked "featureIds").all fun f => profiles.any fun p => (vflOffers p).any fun o => vflMatches asked o && (elementsAt o "featureIds").any (equalValues f)

/-- When `vfl-caps` asks for feature IDs, the NRF returns all the matching VFL clients if together they support all these features, each of them some at least; if they do not, it returns no profile. -/
abbrev vflClientsTogetherHaveTheFeatures : Rule (NrfSent "VFL clients for feature IDs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "vfl-caps" = true ∧ countAsked x "vfl-caps" = 1 ∧ (itemsAsked x "vfl-caps").any (·.has "featureIds") = true ∧ ["limit", "max-payload-size", "max-payload-size-ext"].all (!hasParam x ·) = true
  demands x := ∀ v ∈ itemsAsked x "vfl-caps", if vflCovers v (candidates x) = true then ∀ p ∈ candidates x, idOf p ∈ returnedIds x.json else vflCovers v (registered x) = false → returnedIds x.json = []
  respected := { sent := finds "NWDAF" [("vfl-caps", "[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_CLIENT','vflInterInfo':{'vendorList':['000001']},'featureIds':['A','C']}]")] [(profileText instanceOne "NWDAF" "'nwdafInfo':{'mlAnalyticsList':[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_CLIENT','vflInterInfo':{'vendorList':['000001']},'featureIds':['A','B']}]}"), (profileText instanceTwo "NWDAF" "'nwdafInfo':{'mlAnalyticsList':[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_SERVER_AND_CLIENT','vflInterInfo':{'vendorList':['000001']},'featureIds':['C','D']}]}")] ((profileText instanceOne "NWDAF") ++ "," ++ (profileText instanceTwo "NWDAF")) }
  broken := { sent := finds "NWDAF" [("vfl-caps", "[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_CLIENT','vflInterInfo':{'vendorList':['000001']},'featureIds':['A','C']}]")] [(profileText instanceOne "NWDAF" "'nwdafInfo':{'mlAnalyticsList':[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_CLIENT','vflInterInfo':{'vendorList':['000001']},'featureIds':['A','B']}]}"), (profileText instanceTwo "NWDAF" "'nwdafInfo':{'mlAnalyticsList':[{'mlAnalyticsIds':['SIGNALLING_STORM'],'vflCapabilityType':'VFL_SERVER','vflInterInfo':{'vendorList':['000001']},'featureIds':['C','D']}]}")] (profileText instanceOne "NWDAF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflClientsTogetherHaveTheFeatures.watch : Watch vflClientsTogetherHaveTheFeatures where read := nrfMessages "VFL clients for feature IDs"

/-- How well an SMSF or an SMF serves the roaming UEs of a PLMN: 0 if its profile names this PLMN, 1 if an SMSF serves those of any PLMN, or an SMF names no PLMN at all; 2 for an SMSF that says nothing of roaming. Nothing if it only serves other PLMNs, or if the profile does not tell. -/
def roamingRank (plmn profile : Json) : Option Nat :=
  let id := ((textAt plmn "mcc").getD "") ++ ((textAt plmn "mnc").getD "")
  let judged (path : List String) : Judgement := oneOf ((reached path profile).map (inRange identityNumber id))
  if textAt profile "nfType" == some "SMSF" then
    if !(reached ["smsfInfo", "remotePlmnRangeList"] profile).isEmpty then (if judged ["smsfInfo", "remotePlmnRangeList"] == some true then some 0 else none)
    else if isSet [["smsfInfo", "roamingUeInd"]] profile then some 1 else if (reached ["smsfInfo", "roamingUeInd"] profile).isEmpty then some 2 else none
  else if !(reached ["smfInfo", "sNssaiSmfInfoList", "dnnSmfInfoList", "uePlmnRangeList"] profile).isEmpty then (if judged ["smfInfo", "sNssaiSmfInfoList", "dnnSmfInfoList", "uePlmnRangeList"] == some true then some 0 else none)
  else some 1
/-- The registered profiles of the instances in the array of the answer, in its order. -/
def inOrder {a : String} (x : NrfSent a) : List Json := (elementsAt x.json "nfInstances").flatMap fun p => (registered x).filter fun r => textAt p "nfInstanceId" == some (idOf r)

/-- For `remote-plmn-id-roaming`, the NRF returns the SMSFs in this order: those that name the remote PLMN, then those for the roaming UEs of any PLMN, and only if there are none of these, those that say nothing of roaming. It returns the SMFs that name the remote PLMN for a DNN, otherwise those that name no PLMN (`roamingRank`). -/
abbrev roamingProducersAreInOrder : Rule (NrfSent "order of the NFs for roaming UEs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "remote-plmn-id-roaming" = true ∧ targetIs x ["SMSF", "SMF"] = true
  demands x := ∀ m ∈ itemsAsked x "remote-plmn-id-roaming", ((inOrder x).filterMap (roamingRank m)).Pairwise (· ≤ ·) ∧
    ∀ p ∈ returnedOnes x, ∀ c ∈ candidates x, ∀ r ∈ roamingRank m p, ∀ b ∈ roamingRank m c, (if targetIs x ["SMF"] then r ≤ b else r = 2 → b = 2)
  respected := { sent := finds "SMSF" [("remote-plmn-id-roaming", "{'mcc':'999','mnc':'01'}")] [(profileText instanceOne "SMSF" "'smsfInfo':{'roamingUeInd':true,'remotePlmnRangeList':[{'start':'99901','end':'99909'}]}"), (profileText instanceTwo "SMSF" "'smsfInfo':{'roamingUeInd':true}")] ((profileText instanceOne "SMSF") ++ "," ++ (profileText instanceTwo "SMSF")) }
  broken := { sent := finds "SMSF" [("remote-plmn-id-roaming", "{'mcc':'999','mnc':'01'}")] [(profileText instanceOne "SMSF" "'smsfInfo':{'roamingUeInd':true,'remotePlmnRangeList':[{'start':'99901','end':'99909'}]}"), (profileText instanceTwo "SMSF" "'smsfInfo':{'roamingUeInd':true}")] ((profileText instanceTwo "SMSF") ++ "," ++ (profileText instanceOne "SMSF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingProducersAreInOrder.watch : Watch roamingProducersAreInOrder where read := nrfMessages "order of the NFs for roaming UEs"

/-- When `target-hni` is that of a Credentials Holder, or of a Default Credentials Server, whose AAA Server is in another domain, the NRF returns the AUSFs or the NSSAAFs of its own SNPN. The fact "AAA Server of the Home Network Identifier" is then "in another domain". -/
abbrev ownSnpnServesAnExternalHolder : Rule (NrfSent "AUSF or NSSAAF for an external Credentials Holder") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "target-hni" = true ∧ targetIs x ["AUSF", "NSSAAF"] = true ∧ x.known "AAA Server of the Home Network Identifier" = ["in another domain"] ∧ registered x ≠ []
  demands x := ∀ p ∈ returnedOnes x, p.has "snpnList" = true → (elementsAt p "snpnList").any (namesNetwork · x.sent.sender.network) = true
  respected := { sent := { finds "AUSF" [("target-hni", "ch.example.org")] [(profileText instanceOne "AUSF" "'snpnList':[{'mcc':'123','mnc':'45','nid':'000007ed9d5'}]")] (profileText instanceOne "AUSF") [.known "AAA Server of the Home Network Identifier" "in another domain"] with sender := { anNrf with network := "123-45-000007ed9d5" } } }
  broken := { sent := { finds "AUSF" [("target-hni", "ch.example.org")] [(profileText instanceOne "AUSF" "'snpnList':[{'mcc':'999','mnc':'01','nid':'000007ed9d6'}]")] (profileText instanceOne "AUSF") [.known "AAA Server of the Home Network Identifier" "in another domain"] with sender := { anNrf with network := "123-45-000007ed9d5" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownSnpnServesAnExternalHolder.watch : Watch ownSnpnServesAnExternalHolder where read := nrfMessages "AUSF or NSSAAF for an external Credentials Holder"

/-! ## What should not be returned, and what may be -/

/-- The NRF leaves out of its answer the NF instances and the NF sets, the service instances and the service sets, that the query asks to exclude. -/
abbrev excludedInstancesAreLeftOut : Rule (NrfSent "NFs excluded by a query") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ ∃ p ∈ ["exclude-nfinst-list", "exclude-nfservinst-list", "exclude-nfserviceset-list", "exclude-nfset-list"], considers x p = true
  demands x := (∀ i ∈ returnedIds x.json, (itemsAsked x "exclude-nfinst-list").any (·.string? == some i) = false) ∧ ∀ p ∈ profilesFound x.json ++ returnedOnes x, isExcluded x p = false ∧
    ∀ s ∈ (returnedProfile x p).flatMap servicesHeld, (itemsAsked x "exclude-nfserviceset-list").any (fun e => (elementsAt s "nfServiceSetIdList").any (equalValues e)) = false ∧
      (itemsAsked x "exclude-nfservinst-list").any (fun e => textAt e "serviceInstanceId" == textAt s "serviceInstanceId" && textAt e "nfInstanceId" == some (idOf p)) = false
  respected := { sent := finds "SMF" [("exclude-nfinst-list", "4947a69a-f61b-4bc1-b9da-47c9c5d14b71")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] (profileText instanceTwo "SMF") }
  broken := { sent := finds "SMF" [("exclude-nfinst-list", "4947a69a-f61b-4bc1-b9da-47c9c5d14b71")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] (profileText instanceOne "SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedInstancesAreLeftOut.watch : Watch excludedInstancesAreLeftOut where read := nrfMessages "NFs excluded by a query"

/-- With `target-nf-service-set-id` and `target-nf-set-id`, the NRF returns service instances of the service set asked for, when it has any. -/
abbrev serviceSetIsReturned : Rule (NrfSent "service set of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "target-nf-service-set-id" = true ∧ considers x "target-nf-set-id" = true ∧ (registered x).any (fun p => admits x p == some true && matchesQuery ((countedQuery x).filter (·.1 != "target-nf-service-set-id")) p == some true && (servicesHeld p).any fun s => (itemsAsked x "target-nf-service-set-id").any fun t => (elementsAt s "nfServiceSetIdList").any (equalValues t)) = true
  demands x := ∃ p ∈ profilesFound x.json, ∃ s ∈ servicesHeld p, ∃ t ∈ itemsAsked x "target-nf-service-set-id", (elementsAt s "nfServiceSetIdList").any (equalValues t) = true
  respected := { sent := finds "SMF" [("target-nf-set-id", "set1"), ("target-nf-service-set-id", "sset1")] [(profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]"), (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]")] (profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]") }
  broken := { sent := finds "SMF" [("target-nf-set-id", "set1"), ("target-nf-service-set-id", "sset1")] [(profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]"), (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]")] (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceSetIsReturned.watch : Watch serviceSetIsReturned where read := nrfMessages "service set of a discovery"

/-- With both parameters, the NRF also returns service instances of the sets that are equivalent to the one asked for. The fact "equivalent service set" names one that has an instance registered. -/
abbrev equivalentServiceSetsAreAdded : Rule (NrfSent "equivalent service sets of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "target-nf-service-set-id" = true ∧ considers x "target-nf-set-id" = true ∧ x.known "equivalent service set" ≠ []
  demands x := ∀ e ∈ x.known "equivalent service set", ∃ p ∈ profilesFound x.json, ∃ s ∈ servicesHeld p, (elementsAt s "nfServiceSetIdList").any (·.string? == some e) = true
  respected := { sent := finds "SMF" [("target-nf-set-id", "set1"), ("target-nf-service-set-id", "sset1")] [(profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]"), (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]")] ((profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]") ++ "," ++ (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]")) [.known "equivalent service set" "sset2"] }
  broken := { sent := finds "SMF" [("target-nf-set-id", "set1"), ("target-nf-service-set-id", "sset1")] [(profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]"), (profileText instanceTwo "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset2']}]")] (profileText instanceOne "SMF" "'nfSetIdList':['set1'],'nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','nfServiceSetIdList':['sset1']}]") [.known "equivalent service set" "sset2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentServiceSetsAreAdded.watch : Watch equivalentServiceSetsAreAdded where read := nrfMessages "equivalent service sets of a discovery"

/-- The TAI is surely served by one of these profiles; or may be. -/
def servedByOne (profiles : List Json) (tai : Json) : Bool := profiles.any fun p => taiServed taiHolders tai p == some true
def perhapsServedByOne (profiles : List Json) (tai : Json) : Bool := profiles.any fun p => taiServed taiHolders tai p != some false

/-- When no NF serves all the TAIs of `tai-list`, and the query has `nf-tai-list-ind`, the NRF may return NFs that each serve one TAI at least. -/
abbrev partOfTheTaisMayBeServed : Rule (NrfSent "NFs that serve some TAIs of a list") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "tai-list" = true ∧ considers x "nf-tai-list-ind" = true ∧ (registered x).all (fun p => allOf ((itemsAsked x "tai-list").map (taiServed taiHolders · p)) == some false) = true ∧ candidates x ≠ []
  demands x := ∃ p ∈ returnedOnes x, perhapsServedByOne [p] ((itemsAsked x "tai-list").find? (servedByOne [p]) |>.getD .null) = true
  respected := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] ((profileText instanceOne "NEF") ++ "," ++ (profileText instanceTwo "NEF")) (rest := ", 'searchResultInfo':{'unsatisfiedTaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]}") }
  broken := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partOfTheTaisMayBeServed.watch : Watch partOfTheTaisMayBeServed where read := nrfMessages "NFs that serve some TAIs of a list"

/-- NFs returned for part of a `tai-list` serve together as many of its TAIs as the NFs registered can. -/
abbrev asManyTaisAsPossibleAreServed : Rule (NrfSent "TAIs served by the NFs together") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "tai-list" = true ∧ considers x "nf-tai-list-ind" = true ∧ (registered x).all (fun p => allOf ((itemsAsked x "tai-list").map (taiServed taiHolders · p)) == some false) = true ∧ candidates x ≠ [] ∧ returnedOnes x ≠ [] ∧ ["limit", "max-payload-size", "max-payload-size-ext"].all (!hasParam x ·) = true
  demands x := ∀ t ∈ itemsAsked x "tai-list", servedByOne (candidates x) t = true → perhapsServedByOne (returnedOnes x) t = true
  respected := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] ((profileText instanceOne "NEF") ++ "," ++ (profileText instanceTwo "NEF")) (rest := ", 'searchResultInfo':{'unsatisfiedTaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]}") }
  broken := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] (profileText instanceOne "NEF") (rest := ", 'searchResultInfo':{'unsatisfiedTaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asManyTaisAsPossibleAreServed.watch : Watch asManyTaisAsPossibleAreServed where read := nrfMessages "TAIs served by the NFs together"

/-- When the NFs returned serve only part of a `tai-list`, `searchResultInfo` lists the TAIs that none of them serves, and no other. -/
abbrev unservedTaisAreListed : Rule (NrfSent "TAIs without NF in a result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "tai-list" = true ∧ considers x "nf-tai-list-ind" = true ∧ (registered x).all (fun p => allOf ((itemsAsked x "tai-list").map (taiServed taiHolders · p)) == some false) = true ∧ candidates x ≠ [] ∧ returnedOnes x ≠ []
  demands x := let told := ((x.json.values "searchResultInfo").flatMap (elementsAt · "unsatisfiedTaiList"))
    (∀ t ∈ itemsAsked x "tai-list", perhapsServedByOne (returnedOnes x) t = false → told.any t.same = true) ∧ ∀ t ∈ told, servedByOne (returnedOnes x) t = false
  respected := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] ((profileText instanceOne "NEF") ++ "," ++ (profileText instanceTwo "NEF")) (rest := ", 'searchResultInfo':{'unsatisfiedTaiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]}") }
  broken := { sent := finds "NEF" [("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'},{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0003'}]"), ("nf-tai-list-ind", "true")] [(profileText instanceOne "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "NEF" "'nefInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] ((profileText instanceOne "NEF") ++ "," ++ (profileText instanceTwo "NEF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unservedTaisAreListed.watch : Watch unservedTaisAreListed where read := nrfMessages "TAIs without NF in a result"

/-- For `required-pfcp-features`, the NRF may also return a UPF whose profile does not say which PFCP features it has, if it matches the rest. -/
abbrev silentUpfsMayBeReturned : Rule (NrfSent "UPFs without PFCP features in their profile") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "required-pfcp-features" = true ∧ (candidates x).any (fun p => (reachedBy [["upfInfo", "supportedPfcpFeatures"], ["mbUpfInfo", "supportedPfcpFeatures"]] p).isEmpty) = true
  demands x := ∃ p ∈ returnedOnes x, reachedBy [["upfInfo", "supportedPfcpFeatures"], ["mbUpfInfo", "supportedPfcpFeatures"]] p = []
  respected := { sent := finds "UPF" [("required-pfcp-features", "000004"), ("upf-ue-ip-addr-ind", "false")] [(profileText instanceOne "UPF" "'upfInfo':{'supportedPfcpFeatures':'000004'}"), (profileText instanceTwo "UPF" "'upfInfo':{}")] ((profileText instanceOne "UPF") ++ "," ++ (profileText instanceTwo "UPF")) }
  broken := { sent := finds "UPF" [("required-pfcp-features", "000004"), ("upf-ue-ip-addr-ind", "false")] [(profileText instanceOne "UPF" "'upfInfo':{'supportedPfcpFeatures':'000004'}"), (profileText instanceTwo "UPF" "'upfInfo':{}")] (profileText instanceOne "UPF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentUpfsMayBeReturned.watch : Watch silentUpfsMayBeReturned where read := nrfMessages "UPFs without PFCP features in their profile"

end FiveG.Nrf
