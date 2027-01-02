import FiveG.Sbi.Information

/-! HTTP status codes: which ones a node supports and uses, what a server answers, and what a client does with an answer (29.500 5.2.7, 5.2.9), and which headers a node supports (5.2.2, 5.2.3). -/
namespace FiveG.Sbi

/-! ## The table of status codes -/

/-- An entry of Table 5.2.7.1-1: mandatory (M), service specific (SS), or not applicable (N/A).
From: 29.500 5.2.7.1 -/
inductive StatusSupport where
  | mandatory
  | serviceSpecific
  | notApplicable
deriving DecidableEq

open StatusSupport in
/-- Table 5.2.7.1-1. For each code: DELETE, GET, PATCH, POST, PUT, OPTIONS. -/
def statusTable : List (Nat × List StatusSupport) :=
  let M := mandatory; let SS := serviceSpecific; let NA := notApplicable; [
  (100, [NA, NA, NA, NA, NA, NA]),
  (200, [SS, M, SS, SS, SS, M]),
  (201, [NA, NA, NA, SS, SS, NA]),
  (202, [SS, NA, SS, SS, SS, NA]),
  (204, [M, NA, SS, SS, SS, SS]),
  (300, [NA, NA, NA, NA, NA, NA]),
  (303, [SS, SS, NA, SS, SS, NA]),
  (307, [SS, SS, SS, SS, SS, SS]),
  (308, [SS, SS, SS, SS, SS, SS]),
  (400, [M, M, M, M, M, M]),
  (401, [M, M, M, M, M, M]),
  (403, [M, M, M, M, M, M]),
  (404, [M, M, M, M, M, M]),
  (405, [SS, SS, SS, SS, SS, SS]),
  (406, [NA, M, NA, NA, NA, SS]),
  (408, [SS, SS, SS, SS, SS, SS]),
  (409, [NA, SS, SS, SS, SS, NA]),
  (410, [SS, SS, SS, SS, SS, SS]),
  (411, [NA, NA, M, M, M, SS]),
  (412, [SS, SS, SS, SS, SS, NA]),
  (413, [NA, NA, M, M, M, SS]),
  (414, [NA, SS, NA, NA, SS, NA]),
  (415, [NA, NA, M, M, M, SS]),
  (422, [NA, NA, SS, NA, NA, NA]),
  (429, [M, M, M, M, M, M]),
  (500, [M, M, M, M, M, M]),
  (501, [SS, SS, SS, SS, SS, SS]),
  (502, [M, M, M, M, M, M]),
  (503, [M, M, M, M, M, M]),
  (504, [SS, SS, SS, SS, SS, SS])]
def placeOfMethod : String → Option Nat
  | "DELETE" => some 0
  | "GET" => some 1
  | "PATCH" => some 2
  | "POST" => some 3
  | "PUT" => some 4
  | "OPTIONS" => some 5
  | _ => none
def supportOf (code : Nat) (method : String) : Option StatusSupport := (statusTable.find? (·.1 == code)).bind fun r => (placeOfMethod method).bind (r.2[·]?)
def isListed (code : Nat) : Bool := statusTable.any (·.1 == code)

/-! ## What a node supports -/

/-- What a node says that it can do, or cannot do.
From: 29.500 5.2.2.2, 29.500 5.2.7.1 -/
structure CapabilityTold where
  node : SbiNodeKind
  capability : SbiCapability
  has : Bool
deriving DecidableEq
/-! What each capability is about, if it is one of this sort. -/
def SbiCapability.header? : SbiCapability → Option (String × Bool) | .processesHeader n r => some (n, r) | _ => none
def SbiCapability.directive? : SbiCapability → Option String | .cacheDirective n => some n | _ => none
def SbiCapability.processed? : SbiCapability → Option StatusUse | .processesStatus u => some u | _ => none
def SbiCapability.detailed? : SbiCapability → Option StatusUse | .processesDetails u => some u | _ => none
def SbiCapability.generated? : SbiCapability → Option StatusUse | .generatesStatus u => some u | _ => none
def SbiCapability.forwarded? : SbiCapability → Option Nat | .forwardsStatus n => some n | _ => none
/-- A header of tables 5.2.2.2-1, 5.2.2.2-2 and 5.2.3.2.1-1, in the messages for which the table is. -/
def isMandatoryHeader (name : String) (inRequest : Bool) : Bool := (if inRequest then standardRequestHeaders else standardResponseHeaders).contains name || mandatoryCustomHeaders.contains name || isDiscovery name

/-- An NF can process the standard headers of Table 5.2.2.2-1 in requests and those of Table 5.2.2.2-2 in responses, and the custom headers of Table 5.2.3.2.1-1. -/
abbrev mandatoryHeadersAreProcessed : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.2.1"⟩, ⟨"29.500", "5.2.2.2"⟩, ⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ h ∈ x.capability.header?, isMandatoryHeader h.1 h.2 = true
  demands x := x.has = true
  respected := ⟨.nf, .processesHeader "3gpp-sbi-oci" false, true⟩
  broken := ⟨.nf, .processesHeader "via" true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryHeadersAreProcessed.watch : Watch mandatoryHeadersAreProcessed where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- An NF may support other standard headers that IETF RFCs define, and the custom headers of Table 5.2.3.3-1. -/
abbrev otherHeadersMayBeProcessed : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.2.1"⟩, ⟨"29.500", "5.2.3.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ h ∈ x.capability.header?, isMandatoryHeader h.1 h.2 = false ∧ (isCustom h.1 = true → h.1 ∈ optionalCustomHeaders)
  demands x := x.has = true
  respected := ⟨.nf, .processesHeader "3gpp-sbi-retry-info" true, true⟩
  broken := ⟨.nf, .processesHeader "expect" true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherHeadersMayBeProcessed.watch : Watch otherHeadersMayBeProcessed where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- The directives "no-cache", "no-store", "max-age" and "must-revalidate" of Cache-Control in responses are supported. -/
abbrev cacheDirectivesAreSupported : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ n ∈ x.capability.directive?, n ∈ ["no-cache", "no-store", "max-age", "must-revalidate"]
  demands x := x.has = true
  respected := ⟨.nf, .cacheDirective "max-age", true⟩
  broken := ⟨.nf, .cacheDirective "no-store", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheDirectivesAreSupported.watch : Watch cacheDirectivesAreSupported where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- An NF has to process this status code: the table says M; or it says SS and the API requires it; or it is 414 for a GET with a query parameter; or 504 with indirect communication. -/
def hasToBeProcessed (u : StatusUse) : Bool := match supportOf u.code u.method with
  | some .mandatory => true
  | some .serviceSpecific => u.needed || u.code == 414 && u.method == "GET" && u.query || u.code == 504 && u.indirect
  | _ => false
/-- An NF can process, for each method, the status codes marked M in Table 5.2.7.1-1, and those marked SS that the API requires. It can process 414 for GET if it sends query parameters, and 504 if it supports indirect communication. -/
abbrev statusCodesAreProcessed : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ u ∈ x.capability.processed?, hasToBeProcessed u = true
  demands x := x.has = true
  respected := ⟨.nf, .processesStatus { code := 404, method := "GET" }, true⟩
  broken := ⟨.nf, .processesStatus { code := 414, method := "GET", query := true }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusCodesAreProcessed.watch : Watch statusCodesAreProcessed where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- With a code 4xx or 5xx marked M in Table 5.2.7.1-1, an NF can process a ProblemDetails object of type "application/problem+json", unless the API specifies another body. It can with 504 too, if it supports indirect communication. -/
abbrev problemDetailsAreProcessed : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ u ∈ x.capability.detailed?, 400 ≤ u.code ∧ u.code < 600 ∧ supportOf u.code u.method = some .mandatory ∧ u.otherBody = false ∨ u.code = 504 ∧ u.indirect = true
  demands x := x.has = true
  respected := ⟨.nf, .processesDetails { code := 404, method := "GET" }, true⟩
  broken := ⟨.nf, .processesDetails { code := 504, method := "GET", indirect := true }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemDetailsAreProcessed.watch : Watch problemDetailsAreProcessed where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- An NF acting as an HTTP server can generate, for each method, the status codes of Table 5.2.7.1-1 marked M, and those marked SS that the API requires. -/
abbrev serversGenerateStatusCodes : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ u ∈ x.capability.generated?, supportOf u.code u.method = some .mandatory ∨ supportOf u.code u.method = some .serviceSpecific ∧ u.needed = true
  demands x := x.has = true
  respected := ⟨.nf, .generatesStatus { code := 404, method := "GET" }, true⟩
  broken := ⟨.nf, .generatesStatus { code := 500, method := "GET" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serversGenerateStatusCodes.watch : Watch serversGenerateStatusCodes where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- Beside the codes that the API defines, an NF acting as an HTTP client can handle the 1xx, 3xx, 4xx and 5xx codes of Table 5.2.7.1-1. -/
abbrev clientsHandleTheOtherClasses : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ ∃ u ∈ x.capability.processed?, isListed u.code = true ∧ u.code / 100 ≠ 2
  demands x := x.has = true
  respected := ⟨.nf, .processesStatus { code := 404, method := "GET" }, true⟩
  broken := ⟨.nf, .processesStatus { code := 409, method := "PUT" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientsHandleTheOtherClasses.watch : Watch clientsHandleTheOtherClasses where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- A sender can safely include in a message a new optional information element, also of a new type. -/
abbrev newOptionalElementsAreSafe : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.capability = .sendsNewOptional
  demands x := x.has = true
  respected := ⟨.nf, .sendsNewOptional, true⟩
  broken := ⟨.nf, .sendsNewOptional, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newOptionalElementsAreSafe.watch : Watch newOptionalElementsAreSafe where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-! ## Causes -/

/-- An error or a redirection of tables 5.2.7.2-1, 5.2.7.4-1 and 5.2.7.4-2: its name, its status codes, and whether the response has to have `invalidParams`.
From: 29.500 5.2.7.2, 29.500 5.2.7.4 -/
structure CauseRow where
  cause : String
  codes : List Nat
  givesInvalid : Bool := false
/-- The rows that the tables of servers and of SCPs and SEPPs have in common. -/
def commonCauses : List CauseRow := [
  ⟨"INVALID_API", [400], false⟩, ⟨"INVALID_MSG_FORMAT", [400], false⟩, ⟨"INVALID_QUERY_PARAM", [400], true⟩, ⟨"MANDATORY_QUERY_PARAM_INCORRECT", [400], true⟩, ⟨"OPTIONAL_QUERY_PARAM_INCORRECT", [400], true⟩, ⟨"MANDATORY_QUERY_PARAM_MISSING", [400], true⟩,
  ⟨"MANDATORY_IE_INCORRECT", [400], true⟩, ⟨"OPTIONAL_IE_INCORRECT", [400], true⟩, ⟨"MANDATORY_IE_MISSING", [400], true⟩, ⟨"UNSPECIFIED_MSG_FAILURE", [400], false⟩, ⟨"INCORRECT_LENGTH", [411], false⟩, ⟨"MAX_JSON_SIZE_EXCEEDED", [413], false⟩,
  ⟨"NF_CONGESTION_RISK", [429], false⟩, ⟨"INSUFFICIENT_RESOURCES", [500], false⟩, ⟨"UNSPECIFIED_NF_FAILURE", [500], false⟩, ⟨"SYSTEM_FAILURE", [500], false⟩, ⟨"NF_FAILOVER", [500], false⟩, ⟨"NF_SERVICE_FAILOVER", [500], false⟩,
  ⟨"NF_CONGESTION", [503], false⟩, ⟨"TARGET_NF_NOT_REACHABLE", [504], false⟩, ⟨"TIMED_OUT_REQUEST", [504], false⟩]
/-- Table 5.2.7.2-1. -/
def serverCauses : List CauseRow := commonCauses ++ [
  ⟨"ACCESS_TOKEN_CLAIM_MISSING", [401], false⟩, ⟨"RESOURCE_CONTEXT_NOT_FOUND", [400], false⟩, ⟨"ACCESS_TOKEN_CLAIM_MISMATCH", [403], false⟩, ⟨"CCA_VERIFICATION_FAILURE", [403], false⟩, ⟨"SOURCE_NF_CCA_VERIFICATION_FAILURE", [403], false⟩,
  ⟨"TOKEN_CCA_MISMATCH", [403], false⟩, ⟨"TOKEN_SOURCE_NF_CCA_MISMATCH", [403], false⟩, ⟨"MODIFICATION_NOT_ALLOWED", [403], false⟩, ⟨"MISSING_PARAMETER", [403], true⟩, ⟨"SUBSCRIPTION_NOT_FOUND", [404], false⟩,
  ⟨"RESOURCE_URI_STRUCTURE_NOT_FOUND", [404], false⟩, ⟨"NF_SERVICE_CONGESTION_RISK", [429], false⟩, ⟨"INBOUND_SERVER_ERROR", [502], false⟩, ⟨"NF_SERVICE_CONGESTION", [503], false⟩]
/-- Tables 5.2.7.4-1 and 5.2.7.4-2. -/
def relayCauses : List CauseRow := commonCauses ++ [
  ⟨"NF_DISCOVERY_FAILURE", [400], false⟩, ⟨"INVALID_DISCOVERY_PARAM", [400], true⟩, ⟨"MSG_LOOP_DETECTED", [400], false⟩, ⟨"MISSING_ACCESS_TOKEN_INFO", [400], false⟩, ⟨"ACCESS_TOKEN_DENIED", [403], false⟩, ⟨"PLMNID_MISMATCH", [403], false⟩,
  ⟨"REQUESTED_PURPOSE_NOT_ALLOWED", [403], false⟩, ⟨"ORIGINATING_NETWORK_ID_MISMATCH", [403], false⟩, ⟨"MAX_SCP_HOPS_REACHED", [502], false⟩, ⟨"NF_DISCOVERY_ERROR", [502], false⟩, ⟨"NRF_NOT_REACHABLE", [504], false⟩, ⟨"TARGET_PLMN_NOT_REACHABLE", [504], false⟩,
  ⟨"SCP_REDIRECTION", [307, 308], false⟩, ⟨"SEPP_REDIRECTION", [307, 308], false⟩, ⟨"SEPP_REDIRECTION_WITH_DISCOVERY", [307, 308], false⟩]
def causesOf (k : SbiNodeKind) : List CauseRow := if k == .nf then serverCauses else relayCauses
def causeRow (k : SbiNodeKind) (cause : String) : Option CauseRow := (causesOf k).find? (·.cause == cause)

/-! ## Answers -/

/-- What a node does with a request that it received: it answers it, or relays it (`answer` is then `none`). `found`: what it found in the request before.
From: 29.500 5.2.7.2, 29.500 5.2.7.4, 29.500 5.2.9
Also: rejection of a request -/
structure RequestOutcome where
  node : SbiNodeKind
  method : String
  found : List SbiFinding := []
  answer : Option Http.Response := none
  facts : List SbiFact := []
deriving DecidableEq
/-- The final responses that a node originates, and the requests that it relays. -/
def outcomes (x : SbiSent) : List RequestOutcome := if x.sender.kind == .httpProxy then [] else match x.response with
  | some r => if x.originates then [⟨x.sender.kind, x.request.method, x.found, some r, x.facts⟩] else []
  | none => if x.relayed then [⟨x.sender.kind, x.request.method, x.found, none, x.facts⟩] else []
def RequestOutcome.status (x : RequestOutcome) : Nat := match x.answer with | some r => r.status | none => 0
/-- The cause in the content of a response that is not a success. -/
def RequestOutcome.cause (x : RequestOutcome) : Option String := if x.status < 300 then none else x.answer.bind causeOf
def RequestOutcome.header (x : RequestOutcome) (name : String) : Option String := x.answer.bind fun r => headerIn r.headers name
/-- The values of a header that is a list are these ones, in any order. -/
def listsExactly (value : Option String) (l : List String) : Bool := match value with
  | some v => let vs := (Http.pieces ',' v.toList []).map fun p => String.ofList (Http.trim p.toList); vs.all l.contains && l.all vs.contains
  | none => false
/-- The parameters that the ProblemDetails calls invalid. -/
def invalidParams (r : Http.Response) : List String := ((r.json.values "invalidParams").flatMap Json.items).flatMap fun j => (j.values "param").filterMap Json.string?

def errorAnswer (status : Nat) (cause : String) (headers : List (String × String) := []) (more : String := "") : Option Http.Response := some (aResponse status headers ("{\"cause\":\"" ++ cause ++ "\"" ++ more ++ "}"))

/-- The status code and the header with which an NF rejects a request, for what it found: the code, and the header with its values. Case by case:
no resource of the API supports the method, 501; the resource does not exist, 404; the resource does not support the method, 405 with Allow; unsupported content format, 415; unsupported patch document, 415 with Accept-Patch; content too large, 413; a POST that would create what exists, 303 with Location. -/
def rejection (f : SbiFinding) : Option (Nat × Option (String × List String)) := match f with
  | .methodUnknownToApi => some (501, none)
  | .noSuchResource => some (404, none)
  | .methodNotForResource l => some (405, some ("allow", l))
  | .unsupportedFormat => some (415, none)
  | .unsupportedPatch l => some (415, some ("accept-patch", l))
  | .tooLarge => some (413, none)
  | .alreadyExists u => some (303, some ("location", [u]))
  | _ => none
/-- The rejection that 5.2.9 asks for, for these query parameters. `features`: those that the producer supports, if any. -/
def rejectsQuery (x : RequestOutcome) (names features : List String) : Bool := match x.answer with
  | some r => r.status == 400 && causeOf r == some "INVALID_QUERY_PARAM" && names.all (fun n => (invalidParams r).contains ("query: " ++ n)) && (features == [] || (r.json.values "supportedFeatures").any fun j => j.string?.any features.contains)
  | none => false
/-- What the node found is a reason to reject the request. -/
def isReason : SbiFinding → Bool
  | .unknownElements | .bothPatchDocuments _ | .patchHasUnknown _ | .noCodeApplies _ | .duplicate | .unsupportedQuery _ true => false
  | _ => true
/-- The answer is the one that the text asks for when the node finds this. -/
def answersFor (x : RequestOutcome) (f : SbiFinding) : Bool := match f, x.node with
  | .loop, .scp | .loop, .sepp => x.status == 400 && x.cause == some "MSG_LOOP_DETECTED"
  | .excessiveTraffic, .scp | .excessiveTraffic, .sepp => x.status == 429 && x.cause == some "NF_CONGESTION_RISK"
  | .tooLarge, _ => x.status == 413
  | .notCompliant, .nf => 400 ≤ x.status && x.status < 500
  | .unsupportedQuery l false, .nf => rejectsQuery x l (truths x.facts "supported features")
  | .failure c _, k => (causeRow k c).any fun r => x.cause == some c && r.codes.contains x.status
  | f, .nf => (rejection f).any fun r => x.status == r.1 && match r.2 with | some (h, vs) => listsExactly (x.header h) vs | none => true
  | _, _ => false
/-- The answer is the one asked for one of the things that the node found. When a request has several faults, the text does not say which one comes first. -/
def RequestOutcome.fits (x : RequestOutcome) : Bool := x.found.any (answersFor x)
/-- The node found a reason to reject the request. -/
def RequestOutcome.faulty (x : RequestOutcome) : Bool := x.found.any isReason

/-- An NF and an SCP that found several faults in a request, and answer one of them. -/
def faultyForNf : RequestOutcome :=
  { node := .nf, method := "PUT", found := [.unsupportedQuery ["x"] false, .notCompliant, .tooLarge, .noSuchResource, .failure "INVALID_QUERY_PARAM" ["query: x"]],
    answer := errorAnswer 400 "INVALID_QUERY_PARAM" [] ",\"invalidParams\":[{\"param\":\"query: x\"}],\"supportedFeatures\":\"1F\"", facts := [.known "supported features" "1F"] }
def congestedNf : RequestOutcome :=
  { node := .nf, method := "PUT", found := [.unsupportedQuery ["x"] false, .notCompliant, .noSuchResource, .failure "NF_CONGESTION" []], answer := errorAnswer 503 "NF_CONGESTION" [("retry-after", "10")] }
def faultyForScp : RequestOutcome :=
  { node := .scp, method := "POST", found := [.loop, .excessiveTraffic, .tooLarge, .failure "INVALID_DISCOVERY_PARAM" ["header: x"]], answer := errorAnswer 400 "INVALID_DISCOVERY_PARAM" [] ",\"invalidParams\":[{\"param\":\"header: x\"}]" }
def congestedScp : RequestOutcome :=
  { node := .scp, method := "POST", found := [.loop, .excessiveTraffic, .tooLarge, .failure "NF_CONGESTION" []], answer := errorAnswer 503 "NF_CONGESTION" [("retry-after", "10")] }

/-- An NF that finds that it cannot serve a request for one of these reasons rejects it with the status code and the header of the reason (`rejection`). If it finds several faults, the answer is the one for any of them. -/
abbrev nfRejectsWithTheRightCode : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ x.found.filterMap rejection ≠ []
  demands x := x.fits = true
  respected := faultyForNf
  broken := { node := .nf, method := "PUT", found := [.methodNotForResource ["GET", "PATCH"]], answer := errorAnswer 405 "" [("allow", "GET")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfRejectsWithTheRightCode.watch : Watch nfRejectsWithTheRightCode where read := inMessages outcomes

/-- An SCP or a SEPP that receives a request with more content than it can process rejects it with 413. If it finds several faults, the answer is the one for any of them. -/
abbrev relayRejectsTooLarge : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ .tooLarge ∈ x.found
  demands x := x.fits = true
  respected := congestedScp
  broken := { node := .scp, method := "POST", found := [.tooLarge] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRejectsTooLarge.watch : Watch relayRejectsTooLarge where read := inMessages outcomes

/-- An SCP or a SEPP that detects a loop in the path of a request rejects it with 400 and the cause MSG_LOOP_DETECTED. If it finds several faults, the answer is the one for any of them. -/
abbrev loopIsRejected : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .should
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ .loop ∈ x.found
  demands x := x.fits = true
  respected := congestedScp
  broken := { node := .scp, method := "POST", found := [.loop] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loopIsRejected.watch : Watch loopIsRejected where read := inMessages outcomes

/-- When an SCP or a SEPP detects that an NF service consumer sends so much traffic that this may lead to an overload of the SCP or SEPP, and it rejects a request for it, it sends 429 with the cause NF_CONGESTION_RISK. It may also serve the request, or redirect it. If it finds several faults, the answer is the one for any of them. -/
abbrev excessiveTrafficIsRejected : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ .excessiveTraffic ∈ x.found ∧ 400 ≤ x.status
  demands x := x.fits = true
  respected := congestedScp
  broken := { node := .scp, method := "POST", found := [.excessiveTraffic], answer := errorAnswer 503 "NF_CONGESTION" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excessiveTrafficIsRejected.watch : Watch excessiveTrafficIsRejected where read := inMessages outcomes

/-- An NF rejects a request with information elements or query parameters that break the OpenAPI schema, even optional ones, with a suitable error code, for example 400 with INVALID_MSG_FORMAT. If it finds several faults, the answer is the one for any of them. -/
abbrev nonCompliantRequestIsRejected : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ .notCompliant ∈ x.found
  demands x := x.fits = true
  respected := faultyForNf
  broken := { node := .nf, method := "PATCH", found := [.notCompliant], answer := some (aResponse 204) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonCompliantRequestIsRejected.watch : Watch nonCompliantRequestIsRejected where read := inMessages outcomes

/-- The causes of the failures that the node found and that are in its table. -/
def RequestOutcome.failures (x : RequestOutcome) : List String := x.found.filterMap fun | .failure c _ => if (causeRow x.node c).isSome then some c else none | _ => none
/-- A response to a request that fails because of an error of Table 5.2.7.2-1, or for an SCP or a SEPP of Table 5.2.7.4-1, has the attribute "cause" with this error in its content, and the status code of the error. An error in the URI before its first variable part is not concerned. If it finds several faults, the answer is the one for any of them. -/
abbrev failureIsTold : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩, ⟨"29.500", "6.7.5.1"⟩, ⟨"29.500", "6.7.5.2"⟩, ⟨"29.500", "6.7.5.3"⟩, ⟨"29.500", "6.11.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.answer.isSome = true ∧ x.failures ≠ [] ∧ .wrongFixedPath ∉ x.found
  demands x := x.fits = true
  respected := faultyForNf
  broken := { node := .nf, method := "POST", found := [.failure "SUBSCRIPTION_NOT_FOUND" []], answer := errorAnswer 404 "RESOURCE_CONTEXT_NOT_FOUND" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsTold.watch : Watch failureIsTold where read := inMessages outcomes

/-- A cause of Table 5.2.7.2-1 in the response of a server, or of tables 5.2.7.4-1 and 5.2.7.4-2 in that of an SCP or a SEPP, comes with the status code of the table. -/
abbrev causeGoesWithItsCode : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ c ∈ x.cause, (causeRow x.node c).isSome = true
  demands x := ∀ c ∈ x.cause, ∀ r ∈ causeRow x.node c, x.status ∈ r.codes
  respected := faultyForScp
  broken := { node := .scp, method := "POST", answer := errorAnswer 500 "NF_CONGESTION" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeGoesWithItsCode.watch : Watch causeGoesWithItsCode where read := inMessages outcomes

/-- What the node found to be unsupported, missing or incorrect, for the failure whose cause it gives. -/
def RequestOutcome.wrongElements (x : RequestOutcome) : List String := x.found.flatMap fun | .failure c l => if x.cause == some c then l else [] | _ => []
/-- With the causes that a note of the tables marks so (`givesInvalid`), the ProblemDetails has invalidParams, which gives the unsupported, missing or incorrect information elements, query parameters or discovery headers. -/
abbrev invalidParametersAreListed : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ c ∈ x.cause, ∃ r ∈ causeRow x.node c, r.givesInvalid = true ∧ x.status ∈ r.codes
  demands x := ∀ r ∈ x.answer, invalidParams r ≠ [] ∧ ∀ p ∈ x.wrongElements, p ∈ invalidParams r
  respected := faultyForScp
  broken := { node := .nf, method := "POST", answer := errorAnswer 400 "MANDATORY_IE_MISSING" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidParametersAreListed.watch : Watch invalidParametersAreListed where read := inMessages outcomes

/-- A response with NF_CONGESTION, or with NF_SERVICE_CONGESTION from a server, may have Retry-After, if the overload is temporary. -/
abbrev congestionMayHaveRetryAfter : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.status = 503 ∧ (x.cause = some "NF_CONGESTION" ∨ x.node = .nf ∧ x.cause = some "NF_SERVICE_CONGESTION")
  demands x := (x.header "retry-after").isSome = true
  respected := congestedNf
  broken := { node := .scp, method := "POST", answer := errorAnswer 503 "NF_CONGESTION" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionMayHaveRetryAfter.watch : Watch congestionMayHaveRetryAfter where read := inMessages outcomes

/-- The rejection with 404 of a request whose URI has an error before its first variable part.
From: 29.500 5.2.7.2 -/
structure PathRefused where
  hasDetails : Bool
deriving DecidableEq
/-- If the error is in the URI before its first variable part, 404 may be sent without ProblemDetails. -/
abbrev wrongFixedPathMayBeBare : Rule PathRefused where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.hasDetails = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongFixedPathMayBeBare.watch : Watch wrongFixedPathMayBeBare where read := inMessages fun x => (outcomes x).filterMap fun o => if o.node == .nf && o.found.contains .wrongFixedPath && o.status == 404 then some ⟨o.cause.isSome⟩ else none

/-- The codes of tables 5.2.7.4-1 and 5.2.7.4-2. -/
def relayCodes : List Nat := relayCauses.flatMap (·.codes)
/-- A request that cannot be fulfilled is answered with a 3xx, 4xx or 5xx code of Table 5.2.7.1-1 by an NF, and of tables 5.2.7.4-1 and 5.2.7.4-2 by an SCP or a SEPP, the most similar one. If none applies, the code is 400 for an error of the client side and 500 for one of the server side. -/
abbrev statusIsOfTheTables : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.answer.isSome = true ∧ 300 ≤ x.status
  demands x := (if x.node = .nf then isListed x.status = true else x.status ∈ relayCodes) ∧ (.noCodeApplies true ∈ x.found → x.status = 400) ∧ (.noCodeApplies false ∈ x.found → x.status = 500)
  respected := { node := .nf, method := "POST", found := [.noCodeApplies true], answer := some (aResponse 400) }
  broken := { node := .scp, method := "POST", found := [.noCodeApplies false], answer := some (aResponse 502) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusIsOfTheTables.watch : Watch statusIsOfTheTables where read := inMessages outcomes

/-- An SCP or a SEPP that decides to redirect requests to another, less loaded SCP or SEPP may answer 307 or 308 with the cause SCP_REDIRECTION or SEPP_REDIRECTION. -/
abbrev relayMayRedirect : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.4"⟩, ⟨"29.500", "6.10.9.1"⟩]
  strength := .may
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ x.status / 100 = 3 ∧ (.redirectsTo .scp ∈ x.facts ∨ .redirectsTo .sepp ∈ x.facts) ∧ x.faulty = false
  demands x := (x.status = 307 ∨ x.status = 308) ∧ (.redirectsTo .scp ∈ x.facts ∧ x.cause = some "SCP_REDIRECTION" ∨ .redirectsTo .sepp ∈ x.facts ∧ x.cause = some "SEPP_REDIRECTION")
  respected := { node := .scp, method := "POST", answer := errorAnswer 307 "SCP_REDIRECTION", facts := [.redirectsTo .scp] }
  broken := { node := .scp, method := "POST", answer := errorAnswer 303 "SCP_REDIRECTION", facts := [.redirectsTo .scp] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayMayRedirect.watch : Watch relayMayRedirect where read := inMessages outcomes

/-- When a PATCH request modifies unknown attributes that the API does not tell to implement, the response may say with a PatchResult object which modifications are implemented or discarded. -/
abbrev patchResultMayBeGiven : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.node = .nf ∧ x.method = "PATCH" ∧ .patchHasUnknown false ∈ x.found ∧ x.faulty = false ∧ x.status / 100 = 2
  demands x := ∃ r ∈ x.answer, r.json.has "report" = true
  respected := { node := .nf, method := "PATCH", found := [.patchHasUnknown false], answer := some (aResponse 200 [] "{\"report\":[{\"path\":\"/x\",\"reason\":\"unknown\"}]}") }
  broken := { node := .nf, method := "PATCH", found := [.patchHasUnknown false], answer := some (aResponse 204) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchResultMayBeGiven.watch : Watch patchResultMayBeGiven where read := inMessages outcomes

/-- An HTTP method that is safe (RFC 9110 9.2.1). -/
def isSafe (method : String) : Bool := ["GET", "HEAD", "OPTIONS", "TRACE"].contains method
/-- The query parameters that the producer does not support, when the API says nothing else about them. -/
def RequestOutcome.unsupportedQuery (x : RequestOutcome) : List String := x.found.flatMap fun | .unsupportedQuery l false => l | _ => []
/-- Unless the API says otherwise, an NF service producer that receives unsupported query parameters rejects the request, if its method is not safe, with 400 and a ProblemDetails with the cause INVALID_QUERY_PARAM, invalidParams with the unsupported query parameters, and supportedFeatures with the features that it supports, if any. If the method is safe, it does the same, or ignores these parameters and answers on the basis of the rest. If the request has other faults, the answer may be the one for any of them. -/
abbrev unsupportedQueryIsHandled : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.9"⟩, ⟨"29.500", "6.6.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.node = .nf ∧ x.answer.isSome = true ∧ x.unsupportedQuery ≠ []
  demands x := x.fits = true ∨ isSafe x.method = true ∧ x.cause ≠ some "INVALID_QUERY_PARAM"
  respected := congestedNf
  broken := { node := .nf, method := "PUT", found := [.unsupportedQuery ["x"] false], answer := some (aResponse 204) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedQueryIsHandled.watch : Watch unsupportedQueryIsHandled where read := inMessages outcomes

/-- A final response between NFs.
From: 29.500 5.2.7.1 -/
structure CodeUsed where
  method : String
  status : Nat
  hasBody : Bool
deriving DecidableEq

/-- A status code marked N/A for a method in Table 5.2.7.1-1 is not used for this method. -/
abbrev notApplicableCodesAreNotUsed : Rule CodeUsed where
  sources := [⟨"29.500", "5.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := (supportOf x.status x.method).isSome = true
  demands x := supportOf x.status x.method ≠ some .notApplicable
  respected := ⟨"GET", 200, true⟩
  broken := ⟨"GET", 201, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notApplicableCodesAreNotUsed.watch : Watch notApplicableCodesAreNotUsed where read := inMessages fun x => match x.response with | some r => [⟨x.request.method, r.status, !r.body.isEmpty⟩] | none => []

/-- A response 200 has a body. -/
abbrev okHasABody : Rule CodeUsed where
  sources := [⟨"29.500", "5.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.status = 200
  demands x := x.hasBody = true
  respected := ⟨"GET", 200, true⟩
  broken := ⟨"PUT", 200, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def okHasABody.watch : Watch okHasABody where read := inMessages fun x => match x.response with | some r => [⟨x.request.method, r.status, !r.body.isEmpty⟩] | none => []

/-! ## What is done with the elements of a message -/

/-- What an NF does with a message that has unknown information elements, or that breaks the schema. `isResponse`: a response. `deed`, `done`: it does this, or it does not.
From: 29.500 5.2.7.2, 29.500 5.2.7.3 -/
structure ElementsTreated where
  found : List SbiFinding
  deed : SbiDeed
  done : Bool
  isResponse : Bool := false
deriving DecidableEq

/-- An NF that receives a request or a response with unknown information elements in its JSON body processes the rest of the message, if the message complies with the schema. -/
abbrev restIsProcessed : Rule ElementsTreated where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := .unknownElements ∈ x.found ∧ .notCompliant ∉ x.found ∧ x.deed = .processesRest
  demands x := x.done = true
  respected := ⟨[.unknownElements], .processesRest, true, false⟩
  broken := ⟨[.unknownElements], .processesRest, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restIsProcessed.watch : Watch restIsProcessed where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.map fun x => ⟨s.found (some e), d, b, x.client == s.node⟩ | _ => []

/-- An NF may discard the unknown information elements of such a request or response. -/
abbrev unknownElementsMayBeDiscarded : Rule ElementsTreated where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := .unknownElements ∈ x.found ∧ .notCompliant ∉ x.found ∧ x.deed = .discardsUnknown
  demands x := x.done = true
  respected := ⟨[.unknownElements], .discardsUnknown, true, false⟩
  broken := ⟨[.unknownElements], .discardsUnknown, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownElementsMayBeDiscarded.watch : Watch unknownElementsMayBeDiscarded where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.map fun x => ⟨s.found (some e), d, b, x.client == s.node⟩ | _ => []

/-- An NF that receives a response with information elements that break the OpenAPI schema stops processing it and goes to its error handling. -/
abbrev nonCompliantResponseStops : Rule ElementsTreated where
  sources := [⟨"29.500", "5.2.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isResponse = true ∧ .notCompliant ∈ x.found ∧ (x.deed = .stopsWithError ∨ x.deed = .processesRest)
  demands x := x.done = decide (x.deed = .stopsWithError)
  respected := ⟨[.notCompliant], .stopsWithError, true, true⟩
  broken := ⟨[.notCompliant], .processesRest, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonCompliantResponseStops.watch : Watch nonCompliantResponseStops where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.map fun x => ⟨s.found (some e), d, b, x.client == s.node⟩ | _ => []

/-- What a node does with the modifications of a PATCH, if the API says that unknown attributes are implemented, or if it does not. -/
def patchDuty (specified : Bool) : SbiDeed → Option Bool
  | .modifiesKnown => some true
  | .modifiesUnknown => some specified
  | .skipsUnknown => some (!specified)
  | _ => none
/-- A PATCH request modifies unknown attributes beside known ones. The NF implements the modifications of the known ones. It implements those of the unknown ones if the specification of the API says so explicitly, and otherwise discards them. -/
abbrev unknownAttributesOfAPatch : Rule ElementsTreated where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isResponse = false ∧ ∃ b ∈ [true, false], .patchHasUnknown b ∈ x.found ∧ (patchDuty b x.deed).isSome = true
  demands x := ∀ b ∈ [true, false], .patchHasUnknown b ∈ x.found → patchDuty b x.deed = some x.done
  respected := ⟨[.patchHasUnknown false], .modifiesKnown, true, false⟩
  broken := ⟨[.patchHasUnknown false], .modifiesUnknown, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownAttributesOfAPatch.watch : Watch unknownAttributesOfAPatch where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.map fun x => ⟨s.found (some e), d, b, x.client == s.node⟩ | _ => []

/-- The finding that a PATCH has both documents and only one is supported. -/
def isBothPatches : SbiFinding → Bool | .bothPatchDocuments _ => true | _ => false
/-- If a PATCH request contains a JSON Merge Patch and a JSON Patch and the NF supports only one of them, it ignores the other one. -/
abbrev unsupportedPatchIsIgnored : Rule ElementsTreated where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isResponse = false ∧ x.found.any isBothPatches = true ∧ x.deed = .ignoresPatch
  demands x := x.done = true
  respected := ⟨[.bothPatchDocuments "application/json-patch+json"], .ignoresPatch, true, false⟩
  broken := ⟨[.bothPatchDocuments "application/json-patch+json"], .ignoresPatch, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedPatchIsIgnored.watch : Watch unsupportedPatchIsIgnored where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.map fun x => ⟨s.found (some e), d, b, x.client == s.node⟩ | _ => []

/-! ## What a client does with a response -/

/-- As which code a client treats a response. `recognized`: the client says that it recognizes the code; whether the code is recommended is whether Table 5.2.7.1-1 lists it (`isListed`).
From: 29.500 5.2.7.1, 29.500 5.2.7.3 -/
structure CodeTreated where
  received : Nat
  hasBody : Bool
  recognized : Bool
  treatedAs : Nat
deriving DecidableEq

/-- An NF acting as an HTTP client treats a 2xx code that is not in Table 5.2.7.1-1 as 200 if the response has a body, and as 204 if it has none. -/
abbrev unlistedSuccessIsTreatedAs200Or204 : Rule CodeTreated where
  sources := [⟨"29.500", "5.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.received / 100 = 2 ∧ isListed x.received = false
  demands x := x.treatedAs = if x.hasBody then 200 else 204
  respected := ⟨206, true, false, 200⟩
  broken := ⟨206, false, false, 200⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unlistedSuccessIsTreatedAs200Or204.watch : Watch unlistedSuccessIsTreatedAs200Or204 where read := inActs fun s a => match a with | .treatsAs e t b => (s.exchange? e).toList.map fun x => ⟨x.lastStatus, x.response.any (!·.body.isEmpty), b, t⟩ | _ => []

/-- An NF acting as an HTTP client treats a 1xx, 3xx, 4xx or 5xx code that is not recommended or that it does not recognize as the code x00 of its class. -/
abbrev unrecognizedCodeIsTheClass : Rule CodeTreated where
  sources := [⟨"29.500", "5.2.7.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := (x.recognized = false ∨ isListed x.received = false) ∧ x.received / 100 ∈ [1, 3, 4, 5]
  demands x := x.treatedAs = x.received / 100 * 100
  respected := ⟨418, true, false, 400⟩
  broken := ⟨418, true, false, 418⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unrecognizedCodeIsTheClass.watch : Watch unrecognizedCodeIsTheClass where read := inActs fun s a => match a with | .treatsAs e t b => (s.exchange? e).toList.map fun x => ⟨x.lastStatus, x.response.any (!·.body.isEmpty), b, t⟩ | _ => []

/-- What a client does with a response whose code the API does not define. `needsContent`: the procedure needs mandatory information from the content.
From: 29.500 5.2.7.3 -/
structure GuidelineFollowed where
  received : Nat
  needsContent : Option Bool
  deed : SbiDeed
  done : Bool
deriving DecidableEq
/-- The guidelines a to e. 1xx: wait for the final response. 2xx: the operation is successful if no mandatory information is expected from the content; if some is, parse the content, and take the operation as failed if this gives nothing. 3xx: retry at the Location with the same method. 4xx: correct the request and send it again, or go to the error handling. 5xx: go to the error handling. -/
def guideline (x : GuidelineFollowed) : List SbiDeed :=
  if x.received = 100 then [.waitsForFinal]
  else if x.received = 200 ∨ x.received = 204 then (if x.needsContent = some false then [.takesAsSuccess] else if x.needsContent = some true then [.parsesContent, .takesAsFailure] else [])
  else if x.received = 300 then [.retriesAtLocation] else if x.received = 400 then [.correctsAndResends, .goesToErrorHandling] else if x.received = 500 then [.goesToErrorHandling] else []
/-- If the API does not define the code 100, 200, 204, 300, 400 or 500, a client that receives it may do what the guidelines say (`guideline`). -/
abbrev clientMayFollowTheGuidelines : Rule GuidelineFollowed where
  sources := [⟨"29.500", "5.2.7.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.deed ∈ guideline x
  demands x := x.done = true
  respected := ⟨300, none, .retriesAtLocation, true⟩
  broken := ⟨500, none, .goesToErrorHandling, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientMayFollowTheGuidelines.watch : Watch clientMayFollowTheGuidelines where read := inActs fun s a => match a with | .does e d b => (s.exchange? e).toList.flatMap fun x => if x.client == s.node && x.lastStatus != 0 then [⟨x.lastStatus, ((truths x.facts "content needed").head?).map (· == "true"), d, b⟩] else [] | _ => []

/-! ## SCP and SEPP -/

/-- An SCP or a SEPP can forward the status codes of Table 5.2.7.1-1 and Table 5.2.7.2-1 from the server to the client. -/
abbrev relayForwardsStatusCodes : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ ∃ n ∈ x.capability.forwarded?, isListed n = true
  demands x := x.has = true
  respected := ⟨.scp, .forwardsStatus 404, true⟩
  broken := ⟨.sepp, .forwardsStatus 409, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayForwardsStatusCodes.watch : Watch relayForwardsStatusCodes where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-- An SCP or a SEPP can generate the status codes of tables 5.2.7.4-1 and 5.2.7.4-2. -/
abbrev relayGeneratesStatusCodes : Rule CapabilityTold where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ ∃ u ∈ x.capability.generated?, u.code ∈ relayCodes
  demands x := x.has = true
  respected := ⟨.scp, .generatesStatus { code := 504, method := "GET" }, true⟩
  broken := ⟨.sepp, .generatesStatus { code := 403, method := "GET" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayGeneratesStatusCodes.watch : Watch relayGeneratesStatusCodes where read := inActs fun s a => match a with | .can c b => [⟨s.config.kind, c, b⟩] | _ => []

/-! ## After an error -/

/-- What a node does after an error from the server of a request. `authority`, `callbackPrefix`: those of the callback URI, when the request is a notification; the prefix is the one of 3gpp-Sbi-Consumer-Info in the request that gave this URI. `identified`: whom it takes as the consumer concerned. `reselects`: whether it reselects an alternative NF.
From: 29.500 5.2.7.2 -/
structure AfterError where
  cause : String
  isCallback : Bool := false
  authority : String := ""
  callbackPrefix : Option String := none
  identified : Option String := none
  reselects : Option Bool := none
deriving DecidableEq
def afterErrors (s : SbiStep) (a : SbiAct) : List AfterError :=
  let about (e : Nat) (f : AfterError → AfterError) : List AfterError := match s.exchange? e with
    | none => []
    | some x => match x.response.bind causeOf with
      | none => []
      | some c =>
        let created := (x.facts.findSome? fun | .forSubscription e => some e | _ => none).bind s.exchange?
        [f { cause := c, isCallback := isCallback x.facts, authority := (Http.header x.request.headers "host").getD "", callbackPrefix := created.bind fun c => (valuesOf (parametersIn c.request.headers "3gpp-sbi-consumer-info") "callback-uri-prefix").head? }]
  match a with
  | .identifiesPeer e who => about e ({ · with identified := some who })
  | .does e .selectsAlternative b => about e ({ · with reselects := some b })
  | _ => []

/-- When an NF service producer receives NF_CONGESTION_RISK, NF_SERVICE_CONGESTION_RISK, NF_CONGESTION, NF_SERVICE_CONGESTION, NF_FAILOVER or NF_SERVICE_FAILOVER for a request to a callback URI, it identifies the consumer concerned by the authority of this URI, or by the authority and callback-uri-prefix if 3gpp-Sbi-Consumer-Info gave one. -/
abbrev congestedConsumerIsIdentified : Rule AfterError where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.isCallback = true ∧ x.identified.isSome = true ∧ x.cause ∈ ["NF_CONGESTION_RISK", "NF_SERVICE_CONGESTION_RISK", "NF_CONGESTION", "NF_SERVICE_CONGESTION", "NF_FAILOVER", "NF_SERVICE_FAILOVER"]
  demands x := x.identified = some x.authority ∨ ∃ p ∈ x.callbackPrefix, x.identified = some (x.authority ++ p)
  respected := { cause := "NF_FAILOVER", isCallback := true, authority := "a.example", callbackPrefix := some "/abc", identified := some "a.example/abc", reselects := some true }
  broken := { cause := "NF_CONGESTION", isCallback := true, authority := "a.example", identified := some "a.example/abc" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestedConsumerIsIdentified.watch : Watch congestedConsumerIsIdentified where read := inActs afterErrors

/-- After NF_FAILOVER or NF_SERVICE_FAILOVER, the sender of the request may reselect an alternative NF or NF service. After TARGET_NF_NOT_REACHABLE, an NF service consumer may. -/
abbrev failoverMayReselect : Rule AfterError where
  sources := [⟨"29.500", "5.2.7.2"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.reselects.isSome = true ∧ (x.cause ∈ ["NF_FAILOVER", "NF_SERVICE_FAILOVER"] ∨ x.cause = "TARGET_NF_NOT_REACHABLE" ∧ x.isCallback = false)
  demands x := x.reselects = some true
  respected := { cause := "NF_FAILOVER", isCallback := true, authority := "a.example", callbackPrefix := some "/abc", identified := some "a.example/abc", reselects := some true }
  broken := { cause := "NF_FAILOVER", reselects := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failoverMayReselect.watch : Watch failoverMayReselect where read := inActs afterErrors

/-- A request of a client that has received NF_FAILOVER or NF_SERVICE_FAILOVER. `toFailed`: it goes to the NF instance, or to the NF service instance, that this error was about, and that the client does not consider available again.
From: 29.500 5.2.7.2 -/
structure AfterFailover where
  toFailed : Bool
deriving DecidableEq
/-- After NF_FAILOVER or NF_SERVICE_FAILOVER, a client stops sending requests to this NF instance or NF service instance, until it considers it available again. -/
abbrev failedNfIsLeftAlone : Rule AfterFailover where
  sources := [⟨"29.500", "5.2.7.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.toFailed = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNfIsLeftAlone.watch : Watch failedNfIsLeftAlone where read := observe fun s => match s.message? with | some x => if x.isRequest && (s.before.failuresFor s.node).isSome then [⟨s.before.hasFailed s.node x.request x.facts⟩] else [] | none => []

end FiveG.Sbi
