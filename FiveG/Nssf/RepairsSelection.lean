import FiveG.Nssf.SelectionAnswers
import FiveG.Nssf.Api

/-! What the first readings of 29.531 left open: the least content of two requests, the body of a failure or a redirection, and conditional attributes of the answer without their condition. -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue)

/-- The request for slice information at the establishment of a PDU session, or in a UE configuration update, says who asks: it has the NF type and the NF instance ID of the consumer, `nf-type` and `nf-id`. That they are those of the sender is in `requestNamesItsConsumer`. -/
abbrev sliceRequestSaysWhoAsks : Rule (NssfSent "consumer in two procedures") where
  sources := [⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ (x.is .duringPduSession = true ∨ x.is .duringConfigurationUpdate = true ∨ x.query.has "slice-info-request-for-pdu-session" = true ∨ x.query.has "slice-info-request-for-ue-cu" = true)
  demands x := ∀ n ∈ ["nf-type", "nf-id"], ∃ v ∈ textAt x.query n, v ≠ ""
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")] }
  broken := { sent := nssfAsk .getSliceInformation "" (some "nf-type=AMF&slice-info-request-for-pdu-session=%7B%22sNssai%22%3A%7B%22sst%22%3A1%7D%2C%22roamingIndication%22%3A%22NON_ROAMING%22%7D") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceRequestSaysWhoAsks.watch : Watch sliceRequestSaysWhoAsks where read := nssfMessages "consumer in two procedures"

/-- The request for slice information at the establishment of a PDU session has the S-NSSAI of this session: `sNssai` in `slice-info-request-for-pdu-session`. -/
abbrev sessionRequestHasItsSlice : Rule (NssfSent "slice of a PDU session") where
  sources := [⟨"29.531", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ (x.is .duringPduSession = true ∨ x.query.has "slice-info-request-for-pdu-session" = true)
  demands x := (sessionInfo x).one "sNssai" Json.isObject = true
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")] }
  broken := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"roamingIndication\":\"NON_ROAMING\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRequestHasItsSlice.watch : Watch sessionRequestHasItsSlice where read := nssfMessages "slice of a PDU session"

/-- The body that the table of the GET lists for a code other than 200: RedirectResponse for 307 and 308, which is ordinary JSON, and ProblemDetails for an error. -/
def listedBody (status : Nat) : String := if status == 307 || status == 308 then "application/json" else "application/problem+json"

/-- When the NSSF refuses or redirects a request for slice information at the establishment of a PDU session or in a UE configuration update, the body of its answer is the one that the table of the GET lists for the code (`listedBody`): a RedirectResponse with 307 or 308, ProblemDetails with an error, each an object in its own media type. The table leaves both bodies optional, so an answer without body is not judged (problem 29.531/23); the refusal because no slice is found needs its ProblemDetails by `causeOfARefusalIsGiven`. -/
abbrev failureHasTheListedBody : Rule (NssfSent "body of a refusal or a redirection") where
  sources := [⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.answersTo [.getSliceInformation] = true ∧ x.byNssf = true ∧ 300 ≤ x.status ∧ x.sent.body ≠ [] ∧ (x.query.has "slice-info-request-for-pdu-session" = true ∨ x.query.has "slice-info-request-for-ue-cu" = true)
  demands x := x.json.isObject = true ∧ (x.header "content-type").map mediaTypeOf = some (listedBody x.status)
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "{\"cause\":\"NOT_AUTHORIZED\"}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 403 "\"NOT_AUTHORIZED\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureHasTheListedBody.watch : Watch failureHasTheListedBody where read := nssfMessages "body of a refusal or a redirection"

/-- The conditional attributes of the answer of which the NSSF knows that no condition for them holds, from what the request had and what it knows.
* `allowedNssaiList`: the request was for no selection and no mapping of slices; or, for a registration, it did not have both the Requested NSSAI and the subscribed S-NSSAIs, and either some of the requested S-NSSAIs are permitted or no default subscribed S-NSSAI is available.
* `configuredNssai`: the request was for no selection of slices; or, for a registration, it had a Requested NSSAI that is valid in the serving PLMN, and did not say that the default Configured NSSAI is in use.
* `nsiInformation`: the request was not for a PDU session. -/
def outOfCase {a : String} (x : NssfSent a) : List String :=
  let info := registrationInfo x; let update := x.query.has "slice-info-request-for-ue-cu"; let registration := x.query.has "slice-info-request-for-registration"
  (if update || mappingAsked x then [] else if !registration then ["allowedNssaiList"] else if slicesAsked x then [] else if (info.has "requestedNssai" && x.isNot .noneRequestedPermitted) || x.isNot .defaultAvailable then ["allowedNssaiList"] else []) ++
  (if update then [] else if !registration then ["configuredNssai"] else if info.has "requestedNssai" && x.isNot .requestedNotValid && !isTrue info "defaultConfiguredSnssaiInd" then ["configuredNssai"] else []) ++
  if x.query.has "slice-info-request-for-pdu-session" then [] else ["nsiInformation"]

/-- The answer 200 to a request for slice information has `allowedNssaiList`, `configuredNssai` and `nsiInformation` only when one of their conditions holds (`outOfCase`): no Allowed or Configured NSSAI at the establishment of a PDU session, and no information on a slice instance outside it. As in `conditionalAttributesOfTheAnswerAreGiven`, the absence of a Requested NSSAI counts only where slices are to be selected (problem 29.531/6). -/
abbrev conditionalAttributesStayInTheirCase : Rule (NssfSent "conditional attributes of an answer out of their case") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true ∧ outOfCase x ≠ []
  demands x := ∀ n ∈ outOfCase x, x.json.has n = false
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")]) 200 "{\"configuredNssai\":[{\"configuredSnssai\":{\"sst\":1}}],\"nsiInformation\":{\"nrfId\":\"https://nrf1.example.com/nnrf-disc/v1\",\"nrfNfMgtUri\":\"https://nrf1.example.com/nnrf-nfm/v1\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalAttributesStayInTheirCase.watch : Watch conditionalAttributesStayInTheirCase where read := nssfMessages "conditional attributes of an answer out of their case"

def selectionRepairSubject : Subject where
  title := "5G NSSF: least content of a request, refusals and conditional attributes"
  members := [⟨sliceRequestSaysWhoAsks.watch⟩, ⟨sessionRequestHasItsSlice.watch⟩, ⟨failureHasTheListedBody.watch⟩, ⟨conditionalAttributesStayInTheirCase.watch⟩]
  scenario := nssfCourseOfMessage 1 sliceRequestSaysWhoAsks.respected ++
    nssfCourseOfMessage 2 sessionRequestHasItsSlice.respected ++
    nssfCourseOfMessage 3 failureHasTheListedBody.respected ++
    nssfCourseOfMessage 4 conditionalAttributesStayInTheirCase.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nssf
