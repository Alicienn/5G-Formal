import FiveG.Nrf.QueryCriteria

/-! How the NRF follows the preferences of a discovery request, how large its answer is, and what it answers when it does not serve the request (29.510 6.2.3.2.3.1, tables 1, 3, 5, 6 and 8).
What the NRF knows is in facts of its answer, as in `DiscoverySelection.lean`. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Preferences -/

/-- The NRF returns the profiles that match a first choice of the query, and others only if none does (`firstChoices`): a preferred instance, TAI, serving scope or full PLMN; combined or standalone SMFs as `preferred-pgw-ind` says; an AMF that has the GUAMI rather than a backup; a V-SMF or an I-SMF that says it is one; a UPF located with the W-AGF, the TNGF or the TWIF rather than a preferred one; a DNS security protocol; a client type. Every profile also matches the rest of the query. -/
abbrev firstChoicesComeFirst : Rule (NrfSent "first choices of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ ∃ c ∈ firstChoices, considers x c.name = true
  demands x := ∀ q ∈ returnedOnes x, ∀ p ∈ candidates x, isPreferred (countedQuery x) firstChoices p q = false
  respected := { sent := finds "SMF" [("preferred-tai", "{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}")] [(profileText instanceOne "SMF" "'smfInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "SMF" "'smfInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] (profileText instanceOne "SMF") }
  broken := { sent := finds "SMF" [("preferred-tai", "{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}")] [(profileText instanceOne "SMF" "'smfInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]}"), (profileText instanceTwo "SMF" "'smfInfo':{'taiList':[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0002'}]}")] (profileText instanceTwo "SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstChoicesComeFirst.watch : Watch firstChoicesComeFirst where read := nrfMessages "first choices of a discovery"

/-- The NRF prefers the profiles that match the other preferences of the query (`preferenceCriteria`): locality, collocated NF types, API versions, features, delay of the analytics, capabilities that the operator configures, packet inspection, positioning over the user plane. It does not return a profile and leave out one that matches more of them and is as good otherwise. -/
abbrev preferredProfilesAreReturned : Rule (NrfSent "preferences of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ ∃ c ∈ preferenceCriteria, considers x c.name = true
  demands x := ∀ q ∈ returnedOnes x, ∀ p ∈ candidates x, isPreferred (countedQuery x) (firstChoices ++ preferenceCriteria) p q = true → idOf p ∈ returnedIds x.json
  respected := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] (profileText instanceOne "UDM") }
  broken := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] (profileText instanceTwo "UDM") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preferredProfilesAreReturned.watch : Watch preferredProfilesAreReturned where read := nrfMessages "preferences of a discovery"

/-- The NRF returns by preference the profiles that support all the preferred features of vendors, of the NF, or of a service at least (`vendorPreferences`). -/
abbrev vendorFeaturesArePreferred : Rule (NrfSent "preference for features of vendors") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ ∃ c ∈ vendorPreferences, considers x c.name = true
  demands x := ∀ q ∈ returnedOnes x, ∀ p ∈ candidates x, isPreferred (countedQuery x) (firstChoices ++ preferenceCriteria ++ vendorPreferences) p q = true → idOf p ∈ returnedIds x.json
  respected := { sent := finds "UPF" [("preferred-vendor-specific-nf-features", "{'000532':[{'featureName':'f1','featureVersion':'1'}]}")] [(profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'}]}"), (profileText instanceTwo "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f2','featureVersion':'1'}]}")] (profileText instanceOne "UPF") }
  broken := { sent := finds "UPF" [("preferred-vendor-specific-nf-features", "{'000532':[{'featureName':'f1','featureVersion':'1'}]}")] [(profileText instanceOne "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f1','featureVersion':'1'}]}"), (profileText instanceTwo "UPF" "'supportedVendorSpecificFeatures':{'000532':[{'featureName':'f2','featureVersion':'1'}]}")] (profileText instanceTwo "UPF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorFeaturesArePreferred.watch : Watch vendorFeaturesArePreferred where read := nrfMessages "preference for features of vendors"

/-- For `ext-preferred-locality`, `p` has a locality of a better rank than every one of `q`. -/
def isBetterPlaced {a : String} (x : NrfSent a) (p q : Json) : Bool := (x.asked "ext-preferred-locality").any fun v => match localityRank v p, localityRank v q with | some m, some n => m < n | some _, none => true | _, _ => false
/-- The priority that the answer gives to an instance: the lower the number, the higher the priority. -/
def priorityGiven {a : String} (x : NrfSent a) (r : Json) : Option Int := ((returnedProfile x r).flatMap (·.values "priority")).filterMap Json.integer? |>.head?
/-- In the answer, `p` has a higher priority than `q`, unless one of them has none. -/
def ranksBefore {a : String} (x : NrfSent a) (p q : Json) : Bool := match priorityGiven x p, priorityGiven x q with | some m, some n => m < n | _, _ => true

/-- The parameters of the query, among those that the NRF takes into account, that express a preference. -/
def preferencesOf {a : String} (x : NrfSent a) : List String := ((countedQuery x).map (·.1)).filter fun n => startsWithText n "preferred-" || startsWithText n "ext-preferred-"

/-- With `ext-preferred-locality`, the NRF prefers the profiles whose locality has the best rank: it does not leave one out and return another that is placed worse, when the query has no other preference. -/
abbrev bestLocalityIsPreferred : Rule (NrfSent "rank of the localities of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "ext-preferred-locality" = true ∧ (preferencesOf x).length = 1
  demands x := ∀ q ∈ returnedOnes x, ∀ p ∈ candidates x, isBetterPlaced x p q = true → idOf p ∈ returnedIds x.json
  respected := { sent := finds "UDM" [("ext-preferred-locality", "{'1':[{'localityType':'DATA_CENTER','localityValue':'dc-123'}],'2':[{'localityType':'CITY','localityValue':'Bath'}]}")] [(profileText instanceOne "UDM" "'extLocality':{'DATA_CENTER':'dc-123'}"), (profileText instanceTwo "UDM" "'extLocality':{'CITY':'Bath'}")] (profileText instanceOne "UDM") }
  broken := { sent := finds "UDM" [("ext-preferred-locality", "{'1':[{'localityType':'DATA_CENTER','localityValue':'dc-123'}],'2':[{'localityType':'CITY','localityValue':'Bath'}]}")] [(profileText instanceOne "UDM" "'extLocality':{'DATA_CENTER':'dc-123'}"), (profileText instanceTwo "UDM" "'extLocality':{'CITY':'Bath'}")] (profileText instanceTwo "UDM") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bestLocalityIsPreferred.watch : Watch bestLocalityIsPreferred where read := nrfMessages "rank of the localities of a discovery"

/-- Among the profiles that the NRF returns with a priority, those that do not match `preferred-locality` or `ext-preferred-locality` have a lower priority than those that do; for the latter parameter, the priorities follow the ranks of the localities. -/
abbrev otherLocalitiesHaveLowerPriority : Rule (NrfSent "priority by locality") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ (considers x "preferred-locality" = true ∨ considers x "ext-preferred-locality" = true) ∧ (preferencesOf x).length = 1
  demands x := ∀ p ∈ returnedOnes x, ∀ q ∈ returnedOnes x, isPreferred (countedQuery x) preferenceCriteria p q = true ∨ isBetterPlaced x p q = true → ranksBefore x p q = true
  respected := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] ((profileText instanceOne "UDM" "'locality':'dc-123','priority':1") ++ "," ++ (profileText instanceTwo "UDM" "'locality':'dc-456','priority':2")) }
  broken := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] ((profileText instanceOne "UDM" "'locality':'dc-123','priority':2") ++ "," ++ (profileText instanceTwo "UDM" "'locality':'dc-456','priority':2")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherLocalitiesHaveLowerPriority.watch : Watch otherLocalitiesHaveLowerPriority where read := nrfMessages "priority by locality"

/-- By the policy of the operator, the NRF may give different priorities to the profiles according to their localities. The fact "policy of priorities by locality" is then "true". -/
abbrev prioritiesMayFollowTheLocality : Rule (NrfSent "priorities by the policy of the operator") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ (considers x "preferred-locality" = true ∨ considers x "ext-preferred-locality" = true) ∧ x.known "policy of priorities by locality" = ["true"] ∧ ∃ p ∈ returnedOnes x, ∃ q ∈ returnedOnes x, textAt p "locality" ≠ textAt q "locality"
  demands x := ∃ p ∈ returnedOnes x, ∃ q ∈ returnedOnes x, textAt p "locality" ≠ textAt q "locality" ∧ priorityGiven x p ≠ priorityGiven x q
  respected := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] ((profileText instanceOne "UDM" "'locality':'dc-123','priority':1") ++ "," ++ (profileText instanceTwo "UDM" "'locality':'dc-456','priority':2")) [.known "policy of priorities by locality" "true"] }
  broken := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-123'"), (profileText instanceTwo "UDM" "'locality':'dc-456'")] ((profileText instanceOne "UDM" "'locality':'dc-123','priority':2") ++ "," ++ (profileText instanceTwo "UDM" "'locality':'dc-456','priority':2")) [.known "policy of priorities by locality" "true"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritiesMayFollowTheLocality.watch : Watch prioritiesMayFollowTheLocality where read := nrfMessages "priorities by the policy of the operator"

/-- The first preference, in the order of `preferences-precedence`, that one of the two profiles surely matches and the other surely not: whether it is `p` that matches it. -/
def winsByPrecedence {a : String} (x : NrfSent a) (p q : Json) : Bool :=
  let judged := (itemsAsked x "preferences-precedence").filterMap fun i => i.string?.bind fun n => ((firstChoices ++ preferenceCriteria ++ vendorPreferences).find? (·.name == n)).bind fun c => (paramOf x n).map fun v => (c.judge x.query v p, c.judge x.query v q)
  judged.find? (fun (a, b) => a != b) == some (some true, some false)

/-- In the answer, `p` has a lower priority than `q`: a greater number. -/
def ranksWorse {a : String} (x : NrfSent a) (p q : Json) : Bool := match priorityGiven x p, priorityGiven x q with | some m, some n => n < m | _, _ => false

/-- With `preferences-precedence`, the NRF puts the candidates that it returns in order by this precedence: between two of them, the first preference of the list that only one matches decides, and the NRF does not give that one the lower priority. That it has a higher priority is only recommended (`precedenceGivesThePriority`), and nothing is said of a candidate that is left out. First choices that the list does not have (`firstChoices`) are then not in the query. -/
abbrev precedenceOfPreferencesIsUsed : Rule (NrfSent "candidates by precedence of the preferences") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "preferences-precedence" = true ∧ (∀ c ∈ firstChoices, hasParam x c.name = true → (itemsAsked x "preferences-precedence").any (·.string? == some c.name) = true)
  demands x := ∀ q ∈ returnedOnes x, ∀ p ∈ returnedOnes x, winsByPrecedence x p q = true → ranksWorse x p q = false
  respected := { sent := finds "SMF" [("preferred-locality", "dc-123"), ("preferred-features", "{'nsmf-pdusession':'1'}"), ("preferences-precedence", "preferred-locality,preferred-features")] [(profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}]"), (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}]")] ((profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}],'priority':1") ++ "," ++ (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}],'priority':2")) }
  broken := { sent := finds "SMF" [("preferred-locality", "dc-123"), ("preferred-features", "{'nsmf-pdusession':'1'}"), ("preferences-precedence", "preferred-locality,preferred-features")] [(profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}]"), (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}]")] ((profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}],'priority':2") ++ "," ++ (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}],'priority':1")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceOfPreferencesIsUsed.watch : Watch precedenceOfPreferencesIsUsed where read := nrfMessages "candidates by precedence of the preferences"

/-- Of two profiles returned with a priority, the one that matches the preference of higher precedence has the higher priority. -/
abbrev precedenceGivesThePriority : Rule (NrfSent "priority by precedence of the preferences") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "preferences-precedence" = true
  demands x := ∀ p ∈ returnedOnes x, ∀ q ∈ returnedOnes x, winsByPrecedence x p q = true → ranksBefore x p q = true
  respected := { sent := finds "SMF" [("preferred-locality", "dc-123"), ("preferred-features", "{'nsmf-pdusession':'1'}"), ("preferences-precedence", "preferred-locality,preferred-features")] [(profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}]"), (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}]")] ((profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}],'priority':1") ++ "," ++ (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}],'priority':2")) }
  broken := { sent := finds "SMF" [("preferred-locality", "dc-123"), ("preferred-features", "{'nsmf-pdusession':'1'}"), ("preferences-precedence", "preferred-locality,preferred-features")] [(profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}]"), (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}]")] ((profileText instanceOne "SMF" "'locality':'dc-123','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'0'}],'priority':2") ++ "," ++ (profileText instanceTwo "SMF" "'locality':'dc-456','nfServices':[{'serviceInstanceId':'a','serviceName':'nsmf-pdusession','supportedFeatures':'1'}],'priority':1")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceGivesThePriority.watch : Watch precedenceGivesThePriority where read := nrfMessages "priority by precedence of the preferences"

/-- The NRF may also return profiles that do not match a preference (`preferenceCriteria`, `vendorPreferences`), for example when none matches it. -/
abbrev otherProfilesMayBeReturned : Rule (NrfSent "profiles beside the preferred ones") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ ∃ p ∈ candidates x, ∃ c ∈ preferenceCriteria ++ vendorPreferences, ∃ v ∈ (countedQuery x).filter (·.1 == c.name), c.judge x.query v.2 p = some false
  demands x := ∃ p ∈ returnedOnes x, ∃ c ∈ preferenceCriteria ++ vendorPreferences, ∃ v ∈ (countedQuery x).filter (·.1 == c.name), c.judge x.query v.2 p = some false
  respected := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-456'")] (profileText instanceOne "UDM") }
  broken := { sent := finds "UDM" [("preferred-locality", "dc-123")] [(profileText instanceOne "UDM" "'locality':'dc-456'")] "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherProfilesMayBeReturned.watch : Watch otherProfilesMayBeReturned where read := nrfMessages "profiles beside the preferred ones"

/-- When no NF is dedicated to the client type asked for, the NRF may return NFs that are not. -/
abbrev otherClientTypesMayBeServed : Rule (NrfSent "NFs not dedicated to a client type") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "client-type" = true ∧ candidates x ≠ [] ∧ (candidates x).all (fun p => (reachedBy [["lmfInfo", "servingClientTypes"], ["gmlcInfo", "servingClientTypes"]] p).isEmpty) = true
  demands x := returnedIds x.json ≠ []
  respected := { sent := finds "LMF" [("client-type", "EMERGENCY_SERVICES")] [(profileText instanceOne "LMF" "'lmfInfo':{'lmfId':'l1'}")] (profileText instanceOne "LMF") }
  broken := { sent := finds "LMF" [("client-type", "EMERGENCY_SERVICES")] [(profileText instanceOne "LMF" "'lmfInfo':{'lmfId':'l1'}")] "" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherClientTypesMayBeServed.watch : Watch otherClientTypesMayBeServed where read := nrfMessages "NFs not dedicated to a client type"

/-! ## Complex queries -/

/-- One condition of a complex query: a parameter with a value, which a profile must not match if `negative` is true. A value that is an object is not judged. -/
def judgeAtom (query : List (String × String)) (p atom : Json) : Judgement :=
  let text : Option String := ((atom.values "value").filterMap fun | .string s => some s | .integer n => some (toString n) | .bool b => some (toString b) | _ => none).head?
  let plain := match textAt atom "attr", text with | some n, some v => (queryCriteria.find? (·.name == n)).bind fun c => c.judge query v p | _, _ => none
  if isTrue atom "negative" then plain.map (!·) else plain
/-- `cnfUnits`: each unit has a condition that holds. `dnfUnits`: the conditions of one unit all hold. -/
def judgeComplex (query : List (String × String)) (p q : Json) : Judgement :=
  if q.has "cnfUnits" then allOf ((elementsAt q "cnfUnits").map fun u => oneOf ((elementsAt u "cnfUnit").map (judgeAtom query p)))
  else if q.has "dnfUnits" then oneOf ((elementsAt q "dnfUnits").map fun u => allOf ((elementsAt u "dnfUnit").map (judgeAtom query p))) else none

/-- An NRF that answers a query with `complex-query` returns only profiles that satisfy it: its conditions are related as it says, in conjunctive or disjunctive normal form, and not all by AND. -/
abbrev complexQueryRelatesTheParameters : Rule (NrfSent "profiles that match a complex query") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "complex-query" = true ∧ registered x ≠ []
  demands x := ∀ p ∈ returnedOnes x, ∀ q ∈ x.asked "complex-query", judgeComplex x.query p (valueOf q) ≠ some false
  respected := { sent := finds "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] [(profileText instanceOne "SMF")] (profileText instanceOne "SMF") }
  broken := { sent := finds "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] [(profileText instanceTwo "SMF")] (profileText instanceTwo "SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def complexQueryRelatesTheParameters.watch : Watch complexQueryRelatesTheParameters where read := nrfMessages "profiles that match a complex query"

/-- An NRF may support complex queries, and then serves them. -/
abbrev complexQueryMayBeSupported : Rule (NrfSent "support of complex queries") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ hasParam x "complex-query" = true
  demands x := x.status = 200
  respected := { sent := finds "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] [] (profileText instanceOne "SMF") }
  broken := { sent := refuses "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] 400 "{'cause':'INVALID_QUERY_PARAM','invalidParams':[{'param':'complexQuery'}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def complexQueryMayBeSupported.watch : Watch complexQueryMayBeSupported where read := nrfMessages "support of complex queries"

/-- An NRF that does not support complex queries rejects a request that has one with ProblemDetails: the cause is INVALID_QUERY_PARAM, and `invalidParams` names this parameter. -/
abbrev unsupportedComplexQueryIsRejected : Rule (NrfSent "complex query that is not supported") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ hasParam x "complex-query" = true ∧ "complex-query" ∈ x.known "query parameter that the NRF does not support"
  demands x := x.isError = true ∧ x.hasProblemDetails = true ∧ textAt x.json "cause" = some "INVALID_QUERY_PARAM" ∧ ∃ n ∈ invalidParamNames x.json, n ∈ ["complexQuery", "complex-query"]
  respected := { sent := refuses "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] 400 "{'cause':'INVALID_QUERY_PARAM','invalidParams':[{'param':'complexQuery'}]}" [.known "query parameter that the NRF does not support" "complex-query"] }
  broken := { sent := refuses "SMF" [("complex-query", "{'cnfUnits':[{'cnfUnit':[{'attr':'target-nf-instance-id','value':'4947a69a-f61b-4bc1-b9da-47c9c5d14b71'},{'attr':'target-nf-set-id','value':'set1'}]}]}")] 400 "{'cause':'INVALID_QUERY_PARAM'}" [.known "query parameter that the NRF does not support" "complex-query"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedComplexQueryIsRejected.watch : Watch unsupportedComplexQueryIsRejected where read := nrfMessages "complex query that is not supported"

/-! ## How much is returned -/

/-- The NRF returns no more profiles than `limit` says. -/
abbrev limitIsKept : Rule (NrfSent "number of profiles returned") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "limit" = true
  demands x := ∀ v ∈ x.asked "limit", ∀ n ∈ decimalNumber v.toList, (profilesFound x.json).length ≤ n
  respected := { sent := finds "SMF" [("limit", "1")] [] (profileText instanceOne "SMF") }
  broken := { sent := finds "SMF" [("limit", "1")] [] ((profileText instanceOne "SMF") ++ "," ++ (profileText instanceTwo "SMF")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitIsKept.watch : Watch limitIsKept where read := nrfMessages "number of profiles returned"

/-- The largest content of the answer, in thousands of octets: that of `max-payload-size-ext`, otherwise of `max-payload-size`, otherwise 124. -/
def largestPayload {a : String} (x : NrfSent a) : Nat := (((if considers x "max-payload-size-ext" then x.asked "max-payload-size-ext" else []) ++ (if considers x "max-payload-size" then x.asked "max-payload-size" else [])).filterMap fun v => decimalNumber v.toList).headD 124

/-- The NRF returns only so many profiles that the content of its answer, before compression, is no larger than the query allows (`largestPayload`). -/
abbrev payloadStaysWithinTheLimit : Rule (NrfSent "size of a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ x.header "content-encoding" = none
  demands x := x.sent.body.length ≤ 1000 * largestPayload x
  respected := { sent := finds "SMF" [("max-payload-size", "1")] [] (profileText instanceOne "SMF") }
  broken := { sent := finds "SMF" [("max-payload-size", "1")] [] (profileText instanceOne "SMF" ("'locality':'" ++ String.ofList (List.replicate 1000 'x') ++ "'")) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def payloadStaysWithinTheLimit.watch : Watch payloadStaysWithinTheLimit where read := nrfMessages "size of a discovery result"

/-- With `complete-search-result`, the NRF returns as many of the matching NFs as it can: every one is in the answer, as a profile or as an identity, unless the query sets a limit or the NRF knows that they do not all fit. The fact "profiles do not all fit in the answer" is then "true", and what the NRF may do is in `completeResultMayBeStoredOrShortened`. -/
abbrev completeResultIsReturned : Rule (NrfSent "complete result of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NRF"]
  applies x := answersPlainQuery x = true ∧ considers x "complete-search-result" = true ∧ ["limit", "max-payload-size", "max-payload-size-ext"].all (!hasParam x ·) = true ∧ "true" ∉ x.known "profiles do not all fit in the answer"
  demands x := ∀ p ∈ candidates x, idOf p ∈ returnedIds x.json
  respected := { sent := finds "SMF" [("complete-search-result", "true")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] (profileText instanceOne "SMF") (rest := ",'nfInstanceList':{'" ++ instanceTwo ++ "':{}}") }
  broken := { sent := finds "SMF" [("complete-search-result", "true")] [(profileText instanceOne "SMF"), (profileText instanceTwo "SMF")] (profileText instanceOne "SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeResultIsReturned.watch : Watch completeResultIsReturned where read := nrfMessages "complete result of a discovery"

/-- When not all the profiles fit in the answer to a query with `complete-search-result`, the NRF may store the complete result and give its `searchId`, or give the identities of the instances in `nfInstanceList`. The fact "profiles do not all fit in the answer" is then "true". -/
abbrev completeResultMayBeStoredOrShortened : Rule (NrfSent "complete result that does not fit") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := findsProfiles x = true ∧ considers x "complete-search-result" = true ∧ x.known "profiles do not all fit in the answer" = ["true"]
  demands x := x.json.has "searchId" = true ∨ x.json.has "nfInstanceList" = true
  respected := { sent := finds "SMF" [("complete-search-result", "true")] [] (profileText instanceOne "SMF") [.known "profiles do not all fit in the answer" "true"] (rest := ",'searchId':'s7'") }
  broken := { sent := finds "SMF" [("complete-search-result", "true")] [] (profileText instanceOne "SMF") [.known "profiles do not all fit in the answer" "true"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeResultMayBeStoredOrShortened.watch : Watch completeResultMayBeStoredOrShortened where read := nrfMessages "complete result that does not fit"

/-! ## Another NRF -/

/-- For an AUSF or a UDM that is in the PLMN of a partner, the NRF may go on with the NRF of this PLMN, which its configuration gives for the Routing Indicator or the range of the SUPI. -/
abbrev partnerNrfMayGetTheDiscovery : Rule (NrfSent "discovery in the PLMN of a partner") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ (x.asksFor [.discover] = true ∨ x.answersTo [.discover] = true) ∧ targetIs x ["AUSF", "UDM"] = true ∧ x.known "network configured for the SUPI or the Routing Indicator" ≠ []
  demands x := x.isRequest = true ∧ ∃ n ∈ x.sent.next, n.nfType = "NRF" ∧ n.network ∈ x.known "network configured for the SUPI or the Routing Indicator"
  respected := { sent := nrfAsk .discover (query := some (discoveryQuery "UDM" [("routing-indicator", "0012")])) (facts := [.known "network configured for the SUPI or the Routing Indicator" "999-01"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover (query := some (discoveryQuery "UDM" [("routing-indicator", "0012")])), none⟩ }
  broken := { sent := finds "UDM" [("routing-indicator", "0012")] [] "" [.known "network configured for the SUPI or the Routing Indicator" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnerNrfMayGetTheDiscovery.watch : Watch partnerNrfMayGetTheDiscovery where read := nrfMessages "discovery in the PLMN of a partner"

/-- With `target-nw-resolution` set to true, the NRF finds the PLMN of the MSISDN in `gpsi`, and sends the discovery to it: the request names this PLMN or goes to its NRF. -/
abbrev targetPlmnIsResolved : Rule (NrfSent "target PLMN found from the GPSI") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.asksFor [.discover] = true ∧ x.asked "target-nw-resolution" = ["true"] ∧ hasParam x "gpsi" = true ∧ x.known "PLMN of the GPSI" ≠ []
  demands x := ∃ n ∈ x.known "PLMN of the GPSI", (∃ h ∈ x.sent.next, h.network = n) ∨ (x.asked "target-plmn-list").any (fun v => namesNetwork (valueOf v) n) = true
  respected := { sent := nrfAsk .discover (query := some (discoveryQuery "UDM" [("target-nw-resolution", "true"), ("gpsi", "msisdn-999010000001")])) (facts := [.known "PLMN of the GPSI" "999-01"]) (sender := anNrf) (to := homeNrf), relays := some ⟨nrfRequest .discover (query := some (discoveryQuery "UDM" [("target-nw-resolution", "true"), ("gpsi", "msisdn-999010000001")])), none⟩ }
  broken := { sent := nrfAsk .discover (query := some (discoveryQuery "UDM" [("target-nw-resolution", "true"), ("gpsi", "msisdn-999010000001")])) (facts := [.known "PLMN of the GPSI" "999-01"]) (sender := anNrf) (to := nrfTwo), relays := some ⟨nrfRequest .discover (query := some (discoveryQuery "UDM" [("target-nw-resolution", "true"), ("gpsi", "msisdn-999010000001")])), none⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetPlmnIsResolved.watch : Watch targetPlmnIsResolved where read := nrfMessages "target PLMN found from the GPSI"

/-! ## Status codes, bodies and headers -/

/-- A successful answer to a discovery request has the status 200 and a SearchResult: its period of validity, and the array of the profiles, which may be empty. -/
abbrev discoveryResultIsASearchResult : Rule (NrfSent "body of a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.succeeds = true ∧ x.status ≠ 304
  demands x := x.status = 200 ∧ x.json.isObject = true ∧ x.json.has "validityPeriod" = true ∧ (x.json.values "nfInstances").all (fun | .array _ => true | _ => false) = true ∧ x.json.has "nfInstances" = true
  respected := { sent := finds "SMF" [] [] "" }
  broken := { sent := nrfReply .discover 200 "{\"nfInstances\":{}}" (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryResultIsASearchResult.watch : Watch discoveryResultIsASearchResult where read := nrfMessages "body of a discovery result"

/-- When the NRF refuses with 400 because a query parameter that it needs to check an authorization parameter is missing, the cause is MANDATORY_QUERY_PARAM_MISSING and the answer names the parameter in `invalidParams`. -/
abbrev missingParameterIsNamed : Rule (NrfSent "query parameter missing for authorization") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.status = 400 ∧ x.known "query parameter needed for authorization and missing" ≠ []
  demands x := textAt x.json "cause" = some "MANDATORY_QUERY_PARAM_MISSING" ∧ ∃ n ∈ invalidParamNames x.json, n ∈ x.known "query parameter needed for authorization and missing"
  respected := { sent := refuses "SMF" [] 400 "{'cause':'MANDATORY_QUERY_PARAM_MISSING','invalidParams':[{'param':'requester-snssais'}]}" [.known "query parameter needed for authorization and missing" "requester-snssais"] }
  broken := { sent := refuses "SMF" [] 400 "{'cause':'MANDATORY_QUERY_PARAM_MISSING'}" [.known "query parameter needed for authorization and missing" "requester-snssais"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingParameterIsNamed.watch : Watch missingParameterIsNamed where read := nrfMessages "query parameter missing for authorization"

/-- By the policy of the operator, the NRF may reject a request without the information about the requester that authorization needs. The fact "policy for requests without authorization information" is then "rejection". -/
abbrev silentRequesterMayBeRejected : Rule (NrfSent "rejection for missing authorization information") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.known "policy for requests without authorization information" = ["rejection"] ∧ x.known "query parameter needed for authorization and missing" ≠ []
  demands x := x.isError = true
  respected := { sent := refuses "SMF" [] 400 "{'cause':'MANDATORY_QUERY_PARAM_MISSING','invalidParams':[{'param':'requester-snssais'}]}" [.known "policy for requests without authorization information" "rejection", .known "query parameter needed for authorization and missing" "requester-snssais"] }
  broken := { sent := finds "SMF" [] [] "" [.known "policy for requests without authorization information" "rejection", .known "query parameter needed for authorization and missing" "requester-snssais"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentRequesterMayBeRejected.watch : Watch silentRequesterMayBeRejected where read := nrfMessages "rejection for missing authorization information"

/-- When the attributes of the requester in the query do not match what the NRF knows of it, from its certificate for example, the answer 400 has the cause INVALID_CLIENT. -/
abbrev falseRequesterIsAnInvalidClient : Rule (NrfSent "requester that does not match its certificate") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.status = 400 ∧ x.known "attribute of the requester that does not match its certificate" ≠ []
  demands x := textAt x.json "cause" = some "INVALID_CLIENT"
  respected := { sent := refuses "SMF" [] 400 "{'cause':'INVALID_CLIENT'}" [.known "attribute of the requester that does not match its certificate" "requester-nf-type"] }
  broken := { sent := refuses "SMF" [] 400 "{'cause':'INVALID_QUERY_PARAM'}" [.known "attribute of the requester that does not match its certificate" "requester-nf-type"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def falseRequesterIsAnInvalidClient.watch : Watch falseRequesterIsAnInvalidClient where read := nrfMessages "requester that does not match its certificate"

/-- A requester that is not allowed to discover the services that it asks for gets 403. The fact "requester may discover the services" is then "false". -/
abbrev forbiddenDiscoveryGets403 : Rule (NrfSent "discovery that is not allowed") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.known "requester may discover the services" = ["false"]
  demands x := x.status = 403
  respected := { sent := refuses "SMF" [] 403 "{'status':403}" [.known "requester may discover the services" "false"] }
  broken := { sent := finds "SMF" [] [] "" [.known "requester may discover the services" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenDiscoveryGets403.watch : Watch forbiddenDiscoveryGets403 where read := nrfMessages "discovery that is not allowed"

/-- The NRF answers 404 to a discovery request when it does not have the resource of its URI, the query apart, and when the next NRF answered 404. The facts "resource of the request URI" and "status from the next NRF" say so. -/
abbrev unknownSearchGets404 : Rule (NrfSent "discovery answered with 404") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ (x.known "resource of the request URI" = ["not found"] ∨ x.known "status from the next NRF" = ["404"])
  demands x := x.status = 404
  respected := { sent := refuses "SMF" [] 404 "{'status':404}" [.known "status from the next NRF" "404"] }
  broken := { sent := refuses "SMF" [] 500 "{'status':500}" [.known "status from the next NRF" "404"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownSearchGets404.watch : Watch unknownSearchGets404 where read := nrfMessages "discovery answered with 404"

/-- With several levels of NRFs, an NRF that has to forward or redirect a request, but lacks the information for it, may answer 404. The fact "information to choose the next NRF" is then "missing". -/
abbrev unroutableDiscoveryMayGet404 : Rule (NrfSent "discovery that cannot be forwarded") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.known "information to choose the next NRF" = ["missing"]
  demands x := x.status = 404
  respected := { sent := refuses "SMF" [] 404 "{'status':404}" [.known "information to choose the next NRF" "missing"] }
  broken := { sent := refuses "SMF" [] 400 "{'status':400}" [.known "information to choose the next NRF" "missing"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unroutableDiscoveryMayGet404.watch : Watch unroutableDiscoveryMayGet404 where read := nrfMessages "discovery that cannot be forwarded"

/-- The body of an error 400, 403, 404 or 500, if there is one, is a ProblemDetails. -/
abbrev discoveryErrorsGiveTheReason : Rule (NrfSent "body of a discovery error") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.status ∈ [400, 403, 404, 500] ∧ x.sent.body ≠ []
  demands x := x.hasProblemDetails = true
  respected := { sent := refuses "SMF" [] 500 "{'status':500}" }
  broken := { sent := nrfReply .discover 500 "\"failed\"" [] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryErrorsGiveTheReason.watch : Watch discoveryErrorsGiveTheReason where read := nrfMessages "body of a discovery error"

/-- A redirection, 307 or 308, of a discovery request has a Location header. From an NRF, its URI is that of the NF instances at another NRF. -/
abbrev redirectionNamesTheResource : Rule (NrfSent "redirection of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF", "SCP"]
  applies x := x.answersTo [.discover] = true ∧ x.status ∈ [307, 308]
  demands x := ∃ l ∈ x.header "location", (Http.Uri.read l).isSome = true ∧ (x.byNrf = true → ∀ u ∈ Http.Uri.read l, u.path.getLast? = some "nf-instances" ∧ sameText u.authority x.request.uri.authority = false)
  respected := { sent := nrfReply .discover 307 "" [("location", "https://nrf2.example.com/nnrf-disc/v1/nf-instances")] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) (sender := anNrf) }
  broken := { sent := nrfReply .discover 307 "" [] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) (sender := anNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionNamesTheResource.watch : Watch redirectionNamesTheResource where read := nrfMessages "redirection of a discovery"

/-- An NRF may redirect a discovery request to another NRF, for a time with 307 or for good with 308. The fact "NRF that is to serve the request" gives its name. -/
abbrev discoveryResultMayBeRedirected : Rule (NrfSent "discovery for another NRF") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.known "NRF that is to serve the request" ≠ []
  demands x := x.status = 307 ∨ x.status = 308
  respected := { sent := nrfReply .discover 307 "" [("location", "https://nrf2.example.com/nnrf-disc/v1/nf-instances")] [.known "NRF that is to serve the request" "nrf2.example.com"] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) (sender := anNrf) }
  broken := { sent := finds "SMF" [] [] "" [.known "NRF that is to serve the request" "nrf2.example.com"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryResultMayBeRedirected.watch : Watch discoveryResultMayBeRedirected where read := nrfMessages "discovery for another NRF"

/-- In the answer 200, the header Cache-Control, if it is there, gives a max-age, and ETag, if it is there, is a strong validator. -/
abbrev discoveryHeadersAreUsable : Rule (NrfSent "headers of a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.status = 200 ∧ (x.header "cache-control" ≠ none ∨ x.header "etag" ≠ none)
  demands x := (∀ c ∈ x.header "cache-control", (Http.pieces ',' c.toList []).any (fun d => startsWithText (String.ofList (d.toList.filter (· != ' '))) "max-age=") = true) ∧ ∀ t ∈ x.header "etag", isStrongTag t = true
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":60,\"nfInstances\":[]}" [("cache-control", "max-age=60"), ("etag", "\"v1\"")] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":60,\"nfInstances\":[]}" [("cache-control", "max-age=60"), ("etag", "W/\"v1\"")] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" []))) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryHeadersAreUsable.watch : Watch discoveryHeadersAreUsable where read := nrfMessages "headers of a discovery result"

/-- To a consumer that sent Accept-Encoding, the NRF may send the result with a Content-Encoding. -/
abbrev discoveryResultMayBeEncoded : Rule (NrfSent "encoding of a discovery result") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.answersTo [.discover] = true ∧ x.status = 200 ∧ headerIn x.request.headers "accept-encoding" ≠ none
  demands x := x.header "content-encoding" ≠ none
  respected := { sent := nrfReply .discover 200 "{\"validityPeriod\":60,\"nfInstances\":[]}" [("content-encoding", "gzip")] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" [])) (headers := [("accept-encoding", "gzip")])) }
  broken := { sent := nrfReply .discover 200 "{\"validityPeriod\":60,\"nfInstances\":[]}" [] [] (request := nrfRequest .discover (query := some (discoveryQuery "SMF" [])) (headers := [("accept-encoding", "gzip")])) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryResultMayBeEncoded.watch : Watch discoveryResultMayBeEncoded where read := nrfMessages "encoding of a discovery result"

end FiveG.Nrf
