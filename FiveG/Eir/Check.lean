import FiveG.Eir.Node
import FiveG.Sbi.Statuses
import FiveG.Sbi.Notifications
import FiveG.Sbi.IndirectAnswers
import FiveG.Nrf.TokenApi
import FiveG.Nssf.Api

/-! The messages of the check of a PEI at a 5G-EIR: the request, its answers, redirections, media types, scopes and the way to another PLMN (29.511 5.2.2.2, 6.1). -/
namespace FiveG.Eir
open FiveG.Sbi
open FiveG.Nrf (textAt)

/-! ## The request -/

/-- A request on the API of the 5G-EIR is a GET on the resource `equipment-status`, the only one of the API. -/
abbrev checkIsAGetOfTheStatus : Rule (EirSent "method and URI of the check") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.1"⟩, ⟨"29.511", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ x.ofApi = true
  demands x := x.isOfCheck = true
  respected := { sent := eirAsk }
  broken := { sent := { eirAsk with request := { eirRequest with method := "POST" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checkIsAGetOfTheStatus.watch : Watch checkIsAGetOfTheStatus where read := eirMessages "method and URI of the check"

/-- In the URI of a request, the name of the API "n5g-eir-eic" is followed by its version "v1". -/
abbrev eirApiVersionIsV1 : Rule (EirSent "version in the URI") where
  sources := [⟨"29.511", "6.1.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.ofApi = true
  demands x := (eirPathAfterApi x.request.path).bind (·.head?) = some "v1"
  respected := { sent := eirAsk }
  broken := { sent := { eirAsk with request := { eirRequest with path := [eirApi, "v2", "equipment-status"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirApiVersionIsV1.watch : Watch eirApiVersionIsV1 where read := eirMessages "version in the URI"

/-- The check of a PEI has the PEI once in the query parameter `pei`, `supi` and `gpsi` each at most once, and no body. -/
abbrev checkGivesThePei : Rule (EirSent "parameters of the check") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksCheck = true
  demands x := (x.parameter "pei").length = 1 ∧ (x.parameter "supi").length ≤ 1 ∧ (x.parameter "gpsi").length ≤ 1 ∧ x.sent.body = []
  respected := { sent := eirAsk ("pei=" ++ samplePei ++ "&supi=imsi-123450000000001") }
  broken := { sent := eirAsk "supi=imsi-123450000000001" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checkGivesThePei.watch : Watch checkGivesThePei where read := eirMessages "parameters of the check"

/-- The check of a PEI may have the SUPI, the GPSI, or both, of the UE. -/
abbrev checkMayNameTheSubscriber : Rule (EirSent "subscriber in the check") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksCheck = true
  demands x := x.parameter "supi" ≠ [] ∨ x.parameter "gpsi" ≠ []
  respected := { sent := eirAsk ("pei=" ++ samplePei ++ "&gpsi=msisdn-491711234567") }
  broken := { sent := eirAsk }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checkMayNameTheSubscriber.watch : Watch checkMayNameTheSubscriber where read := eirMessages "subscriber in the check"

/-- A consumer that supports at least one feature of the API gives its supported features in the query parameter `supported-features` of the check. -/
abbrev eirFeaturesAreTold : Rule (EirSent "features told") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksCheck = true ∧ x.is .supportsSomeFeature = true
  demands x := x.parameter "supported-features" ≠ []
  respected := { sent := eirAsk ("pei=" ++ samplePei ++ "&supported-features=1"), told := [(.supportsSomeFeature, true)] }
  broken := { sent := eirAsk, told := [(.supportsSomeFeature, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirFeaturesAreTold.watch : Watch eirFeaturesAreTold where read := eirMessages "features told"

/-! ## The answers -/

/-- The names of the attributes of an object. -/
def attributesOf (j : Json) : List String := match j with | .object l => l.map (·.1) | _ => []
def equipmentStatuses : List String := ["WHITELISTED", "BLACKLISTED", "GREYLISTED"]

/-- When the 5G-EIR knows the PEI, the check succeeds: the answer is 200, whose body EirResponseData has `status`, one value of EquipmentStatus, with no other attribute, and this value is the list on which the 5G-EIR has the PEI. -/
abbrev answerGivesTheStatus : Rule (EirSent "status of the equipment") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩, ⟨"29.511", "6.1.4.2.2"⟩, ⟨"29.511", "6.1.4.3.3"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ (x.status = 200 ∨ x.known "status of the equipment" ≠ [])
  demands x := x.status = 200 ∧ attributesOf x.json = ["status"] ∧ ((textAt x.json "status").any (· ∈ equipmentStatuses)) = true ∧
    ∀ s ∈ x.known "status of the equipment", textAt x.json "status" = some s
  respected := { sent := eirAnswer eirAsk 200 "{\"status\":\"WHITELISTED\"}" [] [.known "status of the equipment" "WHITELISTED"] }
  broken := { sent := eirAnswer eirAsk 200 "{\"status\":\"WHITELISTED\"}" [] [.known "status of the equipment" "BLACKLISTED"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerGivesTheStatus.watch : Watch answerGivesTheStatus where read := eirMessages "status of the equipment"

/-- When the 5G-EIR does not know the PEI, it answers 404 with a body of Problem Details. -/
abbrev unknownPeiGets404 : Rule (EirSent "unknown PEI") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩, ⟨"29.511", "6.1.5.3"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.is .peiUnknown = true ∧ ¬(300 ≤ x.status ∧ x.status < 400)
  demands x := x.status = 404 ∧ x.sent.body ≠ []
  respected := { sent := eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}", told := [(.peiUnknown, true)] }
  broken := { sent := eirAnswer eirAsk 200 "{\"status\":\"GREYLISTED\"}", told := [(.peiUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownPeiGets404.watch : Watch unknownPeiGets404 where read := eirMessages "unknown PEI"

/-- The answer 404 for an unknown PEI may give the application error ERROR_EQUIPMENT_UNKNOWN as `cause`. -/
abbrev unknownEquipmentMayBeSaid : Rule (EirSent "cause of an unknown PEI") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .may
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.is .peiUnknown = true ∧ x.status = 404
  demands x := textAt x.json "cause" = some "ERROR_EQUIPMENT_UNKNOWN"
  respected := { sent := unknownPeiGets404.respected.sent, told := [(.peiUnknown, true)] }
  broken := { sent := eirAnswer eirAsk 404 "{\"title\":\"not found\"}", told := [(.peiUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownEquipmentMayBeSaid.watch : Watch unknownEquipmentMayBeSaid where read := eirMessages "cause of an unknown PEI"

/-- An answer with the application error ERROR_EQUIPMENT_UNKNOWN has the status code 404, and the 5G-EIR gives it only for a PEI that it does not know. -/
abbrev unknownEquipmentMeansWhatItSays : Rule (EirSent "application error of the check") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩, ⟨"29.511", "6.1.5.3"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ textAt x.json "cause" = some "ERROR_EQUIPMENT_UNKNOWN"
  demands x := x.status = 404 ∧ x.isNot .peiUnknown = false
  respected := { sent := eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" }
  broken := { sent := eirAnswer eirAsk 403 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownEquipmentMeansWhatItSays.watch : Watch unknownEquipmentMeansWhatItSays where read := eirMessages "application error of the check"

/-- An error answer of the 5G-EIR may give as `cause` one of the errors that all services share, those of Table 5.2.7.2-1 of 29.500. -/
abbrev eirCommonErrorsMayBeUsed : Rule (EirSent "common application errors") where
  sources := [⟨"29.511", "6.1.5.3"⟩]
  strength := .may
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.sent.isError = true
  demands x := ((textAt x.json "cause").bind (causeRow .nf)).isSome = true
  respected := { sent := eirAnswer eirAsk 400 "{\"cause\":\"MANDATORY_QUERY_PARAM_MISSING\"}" }
  broken := { sent := eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirCommonErrorsMayBeUsed.watch : Watch eirCommonErrorsMayBeUsed where read := eirMessages "common application errors"

/-- The 5G-EIR answers the check with a code of its table, 200, 307, 308 or 404, or with an error code that 29.500 makes mandatory for GET. -/
abbrev eirAnswerHasAListedCode : Rule (EirSent "listed codes") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩, ⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true
  demands x := x.status ∈ [200, 307, 308, 404] ∨ (400 ≤ x.status ∧ supportOf x.status "GET" = some .mandatory)
  respected := { sent := eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" }
  broken := { sent := eirAnswer eirAsk 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirAnswerHasAListedCode.watch : Watch eirAnswerHasAListedCode where read := eirMessages "listed codes"

/-- A body of the check answers has the Content-Type "application/json", and the problem details of an error "application/problem+json"; a redirection is left to 29.500. -/
abbrev eirBodiesHaveTheirMediaType : Rule (EirSent "media type of a body") where
  sources := [⟨"29.511", "6.1.2.2.2"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.sent.body ≠ [] ∧ ¬(300 ≤ x.status ∧ x.status < 400)
  demands x := (x.header "content-type").map Nssf.mediaTypeOf = some (if 400 ≤ x.status then "application/problem+json" else "application/json")
  respected := answerGivesTheStatus.respected |> fun r => { sent := r.sent }
  broken := { sent := { eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" with response := some { status := 404, headers := [("content-type", "application/json")], body := ascii "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\"}" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirBodiesHaveTheirMediaType.watch : Watch eirBodiesHaveTheirMediaType where read := eirMessages "media type of a body"

/-! ## Redirections -/

/-- The answer of the 5G-EIR that sends its client elsewhere. -/
def eirSendsElsewhere {a : String} (x : EirSent a) : Bool := x.answersCheck && (x.status == 307 || x.status == 308)
def otherEir : String := "https://eir2.example.com/n5g-eir-eic/v1/equipment-status?pei=" ++ samplePei

/-- The 5G-EIR may redirect a check, with 307 or 308, to another service instance of the same 5G-EIR, or to another 5G-EIR of its set. -/
abbrev eirRedirectionMayBeUsed : Rule (EirSent "use of redirections") where
  sources := [⟨"29.511", "6.1.8"⟩]
  strength := .may
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.is .redirects = true
  demands x := x.status = 307 ∨ x.status = 308
  respected := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)], told := [(.redirects, true)] }
  broken := { sent := eirAnswer eirAsk 500 "", told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirRedirectionMayBeUsed.watch : Watch eirRedirectionMayBeUsed where read := eirMessages "use of redirections"

/-- An answer 307 or 308 of the 5G-EIR has a Location header with a URI of the resource `equipment-status` at another service instance, not the URI of the request. The same URI, given by an SCP that redirects to the same resource through another SCP, is left to 29.500. -/
abbrev eirRedirectionGivesAnotherUri : Rule (EirSent "URI of a redirected check") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := eirSendsElsewhere x = true
  demands x := ((x.header "location").any fun l => (Http.Uri.read l).any fun u =>
    !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && isCheck { x.request with path := u.path }) = true
  respected := { sent := eirAnswer eirAsk 308 "" [("location", otherEir)] }
  broken := { sent := eirAnswer eirAsk 307 "" [("location", "https://eir1.example.com/n5g-eir-eic/v1/equipment-status")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirRedirectionGivesAnotherUri.watch : Watch eirRedirectionGivesAnotherUri where read := eirMessages "URI of a redirected check"

/-- When a 5G-EIR of a set redirects a check to another 5G-EIR of the set, with 307 or 308, the header 3gpp-Sbi-Target-Nf-Id gives the identity of this other 5G-EIR. -/
abbrev newEirIsNamed : Rule (EirSent "new 5G-EIR of a redirected check") where
  sources := [⟨"29.511", "6.1.8"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := eirSendsElsewhere x = true ∧ x.is .toAnotherOfTheSet = true
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := eirAnswer eirAsk 307 "" [("location", otherEir), ("3gpp-sbi-target-nf-id", "nfinst=7c1d2e3f-3333-4bc1-b9da-47c9c5d14b02")], told := [(.toAnotherOfTheSet, true)] }
  broken := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)], told := [(.toAnotherOfTheSet, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEirIsNamed.watch : Watch newEirIsNamed where read := eirMessages "new 5G-EIR of a redirected check"

/-- Any other answer 307 or 308 of the 5G-EIR may have the header 3gpp-Sbi-Target-Nf-Id, with the NF instance or the service instance to which the check is redirected. -/
abbrev eirTargetMayBeNamed : Rule (EirSent "new target of a redirected check") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .may
  actors := ["5G-EIR"]
  applies x := eirSendsElsewhere x = true ∧ x.is .toAnotherOfTheSet = false
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome = true
  respected := { sent := newEirIsNamed.respected.sent }
  broken := { sent := eirRedirectionMayBeUsed.respected.sent }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirTargetMayBeNamed.watch : Watch eirTargetMayBeNamed where read := eirMessages "new target of a redirected check"

/-- An SCP may answer a check with 307 or 308 and a RedirectResponse of its own, which leads to another SCP. -/
abbrev scpMayRedirectTheCheck : Rule (EirSent "redirection by an SCP") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.isRequest = false ∧ x.isOfCheck = true ∧ x.sent.originates = true ∧ x.is .redirects = true ∧ x.sent.sender.kind = .scp
  demands x := (x.status = 307 ∨ x.status = 308) ∧ x.json.has "targetScp" = true
  respected := { sent := eirAnswer eirAsk 307 "{\"cause\":\"SCP_REDIRECTION\",\"targetScp\":\"https://scp2.example.com\"}" [("location", "https://scp2.example.com/")] [] Nrf.nrfScp, told := [(.redirects, true)] }
  broken := { sent := eirAnswer eirAsk 504 "" [] [] Nrf.nrfScp, told := [(.redirects, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMayRedirectTheCheck.watch : Watch scpMayRedirectTheCheck where read := eirMessages "redirection by an SCP"

/-- An SCP that selected or reselected the 5G-EIR for a check names the new 5G-EIR in 3gpp-Sbi-Producer-Id of the response that it forwards, as 29.500 6.10.3.4 says: with its NF Instance ID, and without delegated discovery with its NF Service Instance ID too; the response is a success or an error with the context transferred, and does not have the header yet. -/
abbrev scpNamesTheNewEir : Rule (About "5G-EIR named by an SCP") where
  sources := [⟨"29.511", "6.1.8"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := isCheck x.sent.request = true ∧ x.sent.afterSelection = true ∧ x.sent.isServiceResponse = true ∧ x.sent.servedByTarget = true ∧ x.sent.receivedHeader "3gpp-sbi-producer-id" = none ∧
    isIndirect x.sent.asked = true
  demands x := producerIds x.sent "nfinst" ≠ [] ∧ (routeOf x.sent.asked = some .indirect → producerIds x.sent "nfservinst" ≠ [])
  respected := { sent := { reply anScp 200 (named "; nfservinst=xyz") [.selected] (some []) .indirect with request := eirRequest } }
  broken := { sent := { reply anScp 200 (named) [.selected] (some []) .indirect with request := eirRequest } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheNewEir.watch : Watch scpNamesTheNewEir where read := about "5G-EIR named by an SCP"

/-! ## Security -/

/-- A check of a PEI sent to a 5G-EIR of another PLMN goes to the SEPP, which is the proxy between PLMNs; with indirect communication, it goes through an SCP on its way to the SEPP. -/
abbrev otherPlmnCheckGoesThroughTheSepp : Rule (EirSent "next hop of a check") where
  sources := [⟨"29.511", "6.1.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksCheck = true ∧ x.sent.toOtherNetwork = true ∧ x.sent.next.isSome = true
  demands x := x.sent.nextIs .sepp = true ∨ x.sent.nextIs .scp = true ∧ (isIndirect x.sent.facts = true ∨ x.sent.sender.kind = .scp)
  respected := { sent := { eirAsk ("pei=" ++ samplePei) [.known "target network" "999-01"] with next := some Sbi.aSepp } }
  broken := { sent := eirAsk ("pei=" ++ samplePei) [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPlmnCheckGoesThroughTheSepp.watch : Watch otherPlmnCheckGoesThroughTheSepp where read := eirMessages "next hop of a check"

/-- A token request that asks for a scope of the API of the 5G-EIR names the only one that it defines: "n5g-eir-eic", the name of the service. -/
abbrev eirScopeIsTheServiceName : Rule (Nrf.NrfSent "scope of the 5G-EIR") where
  sources := [⟨"29.511", "6.1.7.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getToken] = true ∧ (Nrf.scopesAsked x).any (Nrf.startsWithText · "n5g-eir") = true
  demands x := ∀ s ∈ Nrf.scopesAsked x, Nrf.startsWithText s "n5g-eir" = true → s = "n5g-eir-eic"
  respected := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=n5g-eir-eic" }
  broken := { sent := Nrf.nrfAsk .getToken "grant_type=client_credentials&nfInstanceId=54804518-4191-46b3-955c-ac631f953ed8&scope=n5g-eir-eic:equipment-status" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirScopeIsTheServiceName.watch : Watch eirScopeIsTheServiceName where read := Nrf.nrfMessages "scope of the 5G-EIR"

end FiveG.Eir
