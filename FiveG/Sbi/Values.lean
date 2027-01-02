import FiveG.Sbi.Presence

/-! What the headers contain (29.500 5.2.3): their grammar, percent-encoding, and that each parameter says what it is defined to say. -/
namespace FiveG.Sbi

/-! ## How a value is written -/

/-- A custom header of a message, with all its values in one text as RFC 9110 5.3 combines them.
From: 29.500 5.2.3.1 -/
structure CustomHeader where
  name : String
  value : String
deriving DecidableEq
def customHeaders (x : SbiSent) : List CustomHeader :=
  ((x.headers.map (·.1)).filter isCustom).eraseDups.filterMap fun n => (x.header n).map (⟨n, ·⟩)

/-- The values of this header that are a `token` or are made of `tchar`, as they are written. -/
def CustomHeader.tokens (x : CustomHeader) : List String := match tokenParameters.find? (·.1 == x.name) with
  | some (_, [""]) => [x.value]
  | some (_, names) => ((elementsOf x.value).flatten.filter fun p => names.contains p.1).map (·.2)
  | none => []
/-- A character that a token may have. The percent sign is one, and has to be encoded all the same. -/
def goesPlain (c : Char) : Bool := isTchar c && c != '%'

/-- The value of each custom header follows the ABNF of its clause (`customHeaderGrammars`). -/
abbrev customHeadersFollowTheirGrammar : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.2.2"⟩, ⟨"29.500", "5.2.3.2.3"⟩, ⟨"29.500", "5.2.3.2.4"⟩, ⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.2.7"⟩, ⟨"29.500", "5.2.3.2.8"⟩, ⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩, ⟨"29.500", "5.2.3.2.11"⟩, ⟨"29.500", "5.2.3.2.12"⟩, ⟨"29.500", "5.2.3.2.13"⟩, ⟨"29.500", "5.2.3.2.14"⟩, ⟨"29.500", "5.2.3.2.15"⟩, ⟨"29.500", "5.2.3.2.16"⟩, ⟨"29.500", "5.2.3.2.17"⟩, ⟨"29.500", "5.2.3.2.19"⟩, ⟨"29.500", "5.2.3.2.20"⟩, ⟨"29.500", "5.2.3.2.21"⟩, ⟨"29.500", "5.2.3.2.22"⟩, ⟨"29.500", "5.2.3.2.23"⟩, ⟨"29.500", "5.2.3.3.2"⟩, ⟨"29.500", "5.2.3.3.3"⟩, ⟨"29.500", "5.2.3.3.4"⟩, ⟨"29.500", "5.2.3.3.5"⟩, ⟨"29.500", "5.2.3.3.6"⟩, ⟨"29.500", "5.2.3.3.7"⟩, ⟨"29.500", "5.2.3.3.8"⟩, ⟨"29.500", "5.2.3.3.10"⟩, ⟨"29.500", "5.2.3.3.11"⟩, ⟨"29.500", "5.2.3.3.12"⟩, ⟨"29.500", "5.2.3.3.13"⟩, ⟨"29.500", "5.2.3.3.14"⟩, ⟨"29.500", "5.2.3.3.15"⟩, ⟨"29.500", "6.3.3.4.3"⟩, ⟨"29.500", "6.4.3.4.3"⟩, ⟨"29.500", "6.8.4"⟩, ⟨"29.500", "D.1"⟩, ⟨"29.500", "D.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (grammarOf x.name).isSome = true
  demands x := ∀ g ∈ grammarOf x.name, g.accepts x.value = true
  respected := ⟨"3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1%2C.smfset"⟩
  broken := ⟨"3gpp-sbi-message-priority", "32"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def customHeadersFollowTheirGrammar.watch : Watch customHeadersFollowTheirGrammar where read := inMessages customHeaders

/-- The value of a custom header does not start or end with white space. -/
abbrev customValuesHaveNoOuterSpace : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := isCustom x.name = true
  demands x := ∀ c ∈ x.value.toList.head?.toList ++ x.value.toList.getLast?.toList, c ≠ ' ' ∧ c ≠ '\t'
  respected := ⟨"3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1%2C.smfset"⟩
  broken := ⟨"3gpp-sbi-message-priority", "3 "⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def customValuesHaveNoOuterSpace.watch : Watch customValuesHaveNoOuterSpace where read := inMessages customHeaders

/-- In a value defined with `token` or `tchar`, a character that these do not allow is written "%" and two hexadecimal digits, and so is the percent sign. No other character is. -/
abbrev percentEncodingIsForOthers : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.tokens ≠ []
  demands x := ∀ t ∈ x.tokens, ∃ l ∈ decodeMarked t.toList, ∀ p ∈ l, p.2 = true → goesPlain p.1 = false
  respected := ⟨"3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1%2C.smfset"⟩
  broken := ⟨"3gpp-sbi-routing-binding", "bl=nf-set; nfset=set%31.smfset"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def percentEncodingIsForOthers.watch : Watch percentEncodingIsForOthers where read := inMessages customHeaders

/-! ## NF instance IDs -/

/-- The parameters whose value is an NF Instance ID, in each header. -/
def instanceParameters : List (String × List String) := [
  ("3gpp-sbi-routing-binding", ["nfinst", "backupamfinst"]),
  ("3gpp-sbi-binding", ["nfinst", "backupamfinst", "oldnfinst"]),
  ("3gpp-sbi-nf-peer-info", ["srcinst", "dstinst"]),
  ("3gpp-sbi-response-info", ["nfinst"]),
  ("3gpp-sbi-selection-info", ["not-select-nfinst"]),
  ("3gpp-sbi-request-info", ["nfinst"])]
def CustomHeader.instances (x : CustomHeader) : List String := match instanceParameters.find? (·.1 == x.name) with
  | some (_, names) => ((elementsOf x.value).flatten.filter fun p => names.contains p.1).map (·.2)
  | none => []

/-- A parameter that is an NF Instance ID has the form of one (`instanceParameters`). -/
abbrev instanceIdsAreUuids : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.2.8"⟩, ⟨"29.500", "5.2.3.2.21"⟩, ⟨"29.500", "5.2.3.3.8"⟩, ⟨"29.500", "5.2.3.3.10"⟩, ⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.instances ≠ []
  demands x := ∀ i ∈ x.instances, uuid.accepts i = true
  respected := ⟨"3gpp-sbi-routing-binding", "bl=nf-instance; nfinst=" ++ instanceA ++ "; nfset=set1%2C.smfset"⟩
  broken := ⟨"3gpp-sbi-response-info", "request-retransmitted=true; nfinst=smf1"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceIdsAreUuids.watch : Watch instanceIdsAreUuids where read := inMessages customHeaders

/-! ## Names of new headers -/

/-- A custom header that a specification defines: the name of its ABNF rule, and its own name.
From: 29.500 5.2.3.1 -/
structure HeaderDefinition where
  ruleName : String
  headerName : String
deriving DecidableEq

/-- The name of a custom header begins with "3gpp-Sbi-". The name of its ABNF rule is a letter followed by letters, digits and hyphens. -/
abbrev definedNamesAreWellFormed : Rule HeaderDefinition where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .must
  actors := ["3GPP specification"]
  applies _ := True
  demands x := isCustom x.headerName = true ∧ (exactly 1 isLetter ++ Abnf.run 0 none fun c => isLetter c || c.isDigit || c == '-').accepts x.ruleName = true
  respected := ⟨"Sbi-Oci-Header", "3gpp-Sbi-Oci"⟩
  broken := ⟨"3gpp-Sbi-Oci", "3gpp-Sbi-Oci"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def definedNamesAreWellFormed.watch : Watch definedNamesAreWellFormed where read := inActs fun _ a => match a with | .defines r h => [⟨r, h⟩] | _ => []

/-- The name of the ABNF rule of a custom header starts with "Sbi-" and ends with "-Header". -/
abbrev ruleNamesHaveTheUsualForm : Rule HeaderDefinition where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .should
  actors := ["3GPP specification"]
  applies _ := True
  demands x := startsWith x.ruleName "Sbi-" = true ∧ startsWith (String.ofList x.ruleName.toList.reverse) "redaeH-" = true
  respected := ⟨"Sbi-Oci-Header", "3gpp-Sbi-Oci"⟩
  broken := ⟨"Sbi-Access-Token", "3gpp-Sbi-Access-Token"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleNamesHaveTheUsualForm.watch : Watch ruleNamesHaveTheUsualForm where read := inActs fun _ a => match a with | .defines r h => [⟨r, h⟩] | _ => []

/-! ## What each parameter says -/

/-- A parameter of a header, and what it is defined to tell, in the words of the fact `known`.
`parameter`: `""` for the whole value of the header, `"*"` for what stands in the header without a name, otherwise the name.
From: 29.500 5.2.3.2.1, 29.500 5.2.3.3.1 -/
structure HeaderMeaning where
  header : String
  parameter : String
  thing : String
deriving DecidableEq

/-- The headers whose parameters may be lists separated by `&`. -/
def joinsWithAmpersands (header : String) : Bool := ["3gpp-sbi-oci", "3gpp-sbi-lci", "3gpp-sbi-nrf-uri"].contains header
/-- The values that these headers give for this meaning, percent-decoded where the grammar asks for a token. -/
def saidIn (headers : List (String × String)) (m : HeaderMeaning) : List String := match headerIn headers m.header with
  | none => []
  | some v =>
    if m.parameter == "" then [v] else
    let ps := (elementsOf v).flatten
    if m.parameter == "*" then (ps.filter (·.2 == "")).map (·.1) else
    let l := valuesOf ps m.parameter
    let l := if joinsWithAmpersands m.header then l.flatMap ampersands else l
    let l := if m.parameter == "apiversion" then l.flatMap fun s => ((Http.pieces ' ' (s.toList.filter fun c => c != '(' && c != ')') []).filter (· != "")) else l
    if (tokenParameters.find? (·.1 == m.header)).any (·.2.contains m.parameter) then l.map percentDecode else l

/-- Table 5.2.3.2.1-1, but for the bindings and the token assertions. -/
def mandatoryMeanings : List HeaderMeaning := [
  ⟨"3gpp-sbi-message-priority", "", "message priority"⟩,
  ⟨"3gpp-sbi-target-apiroot", "", "target apiRoot"⟩,
  ⟨"3gpp-sbi-scp-apiroot", "", "apiRoot of the SCP in the target PLMN"⟩,
  ⟨"3gpp-sbi-producer-id", "nfinst", "producer NF instance"⟩, ⟨"3gpp-sbi-producer-id", "nfservinst", "producer NF service instance"⟩,
  ⟨"3gpp-sbi-producer-id", "nfset", "producer NF set"⟩, ⟨"3gpp-sbi-producer-id", "nfserviceset", "producer NF service set"⟩,
  ⟨"3gpp-sbi-oci", "timestamp", "time of the overload information"⟩, ⟨"3gpp-sbi-oci", "overload-reduction-metric", "overload reduction"⟩, ⟨"3gpp-sbi-oci", "period-of-validity", "validity of the overload information"⟩,
  ⟨"3gpp-sbi-oci", "nf-instance", "overloaded NF instance"⟩, ⟨"3gpp-sbi-oci", "nf-set", "overloaded NF set"⟩, ⟨"3gpp-sbi-oci", "nf-service-instance", "overloaded NF service instance"⟩, ⟨"3gpp-sbi-oci", "nf-inst", "NF instance of the overloaded service instance"⟩,
  ⟨"3gpp-sbi-oci", "nf-service-set", "overloaded NF service set"⟩, ⟨"3gpp-sbi-oci", "s-nssai", "overloaded S-NSSAI"⟩, ⟨"3gpp-sbi-oci", "dnn", "overloaded DNN"⟩, ⟨"3gpp-sbi-oci", "extend-registration-timer", "registration timers to be extended"⟩,
  ⟨"3gpp-sbi-lci", "timestamp", "time of the load information"⟩, ⟨"3gpp-sbi-lci", "load-metric", "load"⟩, ⟨"3gpp-sbi-lci", "s-nssai", "loaded S-NSSAI"⟩, ⟨"3gpp-sbi-lci", "dnn", "loaded DNN"⟩, ⟨"3gpp-sbi-lci", "relative-capacity", "relative capacity"⟩,
  ⟨"3gpp-sbi-nrf-uri", "nnrf-disc", "NRF discovery URI"⟩, ⟨"3gpp-sbi-nrf-uri", "nnrf-nfm", "NRF management URI"⟩, ⟨"3gpp-sbi-nrf-uri", "nnrf-oauth2", "NRF access token URI"⟩, ⟨"3gpp-sbi-nrf-uri", "oauth2-requested-services", "NRF service that requires authorization"⟩,
  ⟨"3gpp-sbi-target-nf-id", "nfinst", "NF instance of the redirection"⟩, ⟨"3gpp-sbi-target-nf-id", "nfservinst", "NF service instance of the redirection"⟩,
  ⟨"3gpp-sbi-max-forward-hops", "*", "allowed SCP hops"⟩,
  ⟨"3gpp-sbi-originating-network-id", "*", "source network"⟩,
  ⟨"3gpp-sbi-access-token", "", "credentials for further requests"⟩,
  ⟨"3gpp-sbi-target-nf-group-id", "nfgid", "producer NF group"⟩,
  ⟨"3gpp-sbi-nrf-uri-callback", "nnrf-disc", "NRF URI to discover another consumer"⟩, ⟨"3gpp-sbi-nrf-uri-callback", "nnrf-nfm", "NRF URI to follow the consumer"⟩,
  ⟨"3gpp-sbi-nf-peer-info", "srcinst", "source NF instance"⟩, ⟨"3gpp-sbi-nf-peer-info", "srcservinst", "source NF service instance"⟩, ⟨"3gpp-sbi-nf-peer-info", "dstinst", "destination NF instance"⟩, ⟨"3gpp-sbi-nf-peer-info", "dstservinst", "destination NF service instance"⟩,
  ⟨"3gpp-sbi-nf-peer-info", "dstfqdn", "destination FQDN"⟩, ⟨"3gpp-sbi-nf-peer-info", "srcfqdn", "source FQDN"⟩]

/-- The parameters of the bindings. `preferred` entities are those of the binding level and below; `old` ones served the contexts until now. -/
def bindingMeanings : List HeaderMeaning := (["3gpp-sbi-routing-binding", "3gpp-sbi-binding"].flatMap fun h => [
    ⟨h, "bl", "binding level"⟩, ⟨h, "nfinst", "bound NF instance"⟩, ⟨h, "nfset", "bound NF set"⟩, ⟨h, "nfservinst", "bound NF service instance"⟩, ⟨h, "nfserviceset", "bound NF service set"⟩, ⟨h, "servname", "bound service"⟩,
    ⟨h, "backupamfinst", "backup AMF"⟩, ⟨h, "backupnf", "backup NF"⟩]) ++ [
  ⟨"3gpp-sbi-binding", "scope", "binding scope"⟩, ⟨"3gpp-sbi-binding", "recoverytime", "recovery time of the highest bound entity"⟩, ⟨"3gpp-sbi-binding", "nr", "notification endpoint"⟩, ⟨"3gpp-sbi-binding", "group", "binding for a group"⟩,
  ⟨"3gpp-sbi-binding", "groupid", "group of the contexts"⟩, ⟨"3gpp-sbi-binding", "oldgroupid", "old group of the contexts"⟩, ⟨"3gpp-sbi-binding", "uribase", "common part of the URIs"⟩, ⟨"3gpp-sbi-binding", "oldnfinst", "old NF instance"⟩,
  ⟨"3gpp-sbi-binding", "oldservset", "old NF service set"⟩, ⟨"3gpp-sbi-binding", "oldservinst", "old NF service instance"⟩, ⟨"3gpp-sbi-binding", "guami", "GUAMI of the contexts"⟩, ⟨"3gpp-sbi-binding", "no-redundancy", "exclusive binding"⟩]

/-- Table 5.2.3.3-1. -/
def optionalMeanings : List HeaderMeaning := [
  ⟨"3gpp-sbi-max-rsp-time", "", "milliseconds that the client waits"⟩,
  ⟨"3gpp-sbi-alternate-chf-id", "nfinst", "other CHF instance"⟩, ⟨"3gpp-sbi-alternate-chf-id", "*", "role of the other CHF instance"⟩,
  ⟨"3gpp-sbi-notif-accepted-encoding", "*", "content encoding for notifications"⟩,
  ⟨"3gpp-sbi-consumer-info", "service", "service supported as consumer"⟩, ⟨"3gpp-sbi-consumer-info", "apiversion", "API major version supported as consumer"⟩, ⟨"3gpp-sbi-consumer-info", "supportedfeatures", "features supported as consumer"⟩, ⟨"3gpp-sbi-consumer-info", "acceptencoding", "content encodings accepted as consumer"⟩,
  ⟨"3gpp-sbi-consumer-info", "intraplmncallbackroot", "callback root inside the PLMN"⟩, ⟨"3gpp-sbi-consumer-info", "interplmncallbackroot", "callback root between PLMNs"⟩, ⟨"3gpp-sbi-consumer-info", "intermediate-nf", "sent by an intermediate NF"⟩,
  ⟨"3gpp-sbi-response-info", "request-retransmitted", "SCP tried other servers"⟩, ⟨"3gpp-sbi-response-info", "nfinst", "NF instance tried"⟩, ⟨"3gpp-sbi-response-info", "nfset", "NF set tried"⟩, ⟨"3gpp-sbi-response-info", "nfservinst", "NF service instance tried"⟩,
  ⟨"3gpp-sbi-response-info", "nfserviceset", "NF service set tried"⟩, ⟨"3gpp-sbi-response-info", "context-transferred", "context is at this server"⟩, ⟨"3gpp-sbi-response-info", "no-retry", "no retry at other servers"⟩,
  ⟨"3gpp-sbi-request-info", "reason", "reason to send again"⟩, ⟨"3gpp-sbi-request-info", "receivedrejectioncause", "rejection cause received"⟩, ⟨"3gpp-sbi-request-info", "redirection-cause", "redirection cause received"⟩,
  ⟨"3gpp-sbi-request-info", "nfinst", "previous NF instance"⟩, ⟨"3gpp-sbi-request-info", "nfservinst", "previous NF service instance"⟩]

/-- The rows of the table that this message uses, and whose truth its sender knew. -/
def toldAndKnown (l : List HeaderMeaning) (x : SbiSent) : List HeaderMeaning := l.filter fun m => saidIn x.headers m != [] && x.knows m.thing != []
/-- Each value that the message gives for these is one that its sender knew to be true. -/
def tellsTheTruth (l : List HeaderMeaning) (x : SbiSent) : Bool := (toldAndKnown l x).all fun m => (saidIn x.headers m).all fun v => (x.knows m.thing).any (sameText v)

def bindingResponse : SbiSent :=
  { sender := aUdm, request := aGet, response := some (aResponse 200 [("3gpp-sbi-binding", "bl=nf-instance; nfinst=" ++ instanceB ++ "; nfset=set1.udmset")]), facts := [.known "bound NF instance" instanceB, .known "bound NF set" "set1.udmset"] }

/-- The parameters of the headers of Table 5.2.3.2.1-1 have the values that they are defined to indicate (`mandatoryMeanings`). -/
abbrev mandatoryHeadersTellTheTruth : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.3.2.2"⟩, ⟨"29.500", "5.2.3.2.4"⟩, ⟨"29.500", "5.2.3.2.8"⟩, ⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩, ⟨"29.500", "5.2.3.2.12"⟩, ⟨"29.500", "5.2.3.2.13"⟩, ⟨"29.500", "5.2.3.2.14"⟩, ⟨"29.500", "5.2.3.2.15"⟩, ⟨"29.500", "5.2.3.2.17"⟩, ⟨"29.500", "5.2.3.2.19"⟩, ⟨"29.500", "5.2.3.2.20"⟩, ⟨"29.500", "5.2.3.2.21"⟩, ⟨"29.500", "5.2.3.2.23"⟩, ⟨"29.500", "6.3.3.4.2"⟩, ⟨"29.500", "6.3.3.4.3"⟩, ⟨"29.500", "6.3.3.4.5"⟩, ⟨"29.500", "6.4.3.4.2"⟩, ⟨"29.500", "6.4.3.4.3"⟩, ⟨"29.500", "6.4.3.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := toldAndKnown mandatoryMeanings x ≠ []
  demands x := tellsTheTruth mandatoryMeanings x = true
  respected := fullNotification
  broken := { fullNotification with facts := [.known "message priority" "6"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryHeadersTellTheTruth.watch : Watch mandatoryHeadersTellTheTruth where read := inMessages fun x => [x]

/-- The parameters of a Routing Binding Indication and of a Binding Indication have the values that they are defined to indicate (`bindingMeanings`). -/
abbrev bindingsTellTheTruth : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := toldAndKnown bindingMeanings x ≠ []
  demands x := tellsTheTruth bindingMeanings x = true
  respected := fullSubscription
  broken := { bindingResponse with facts := [.known "bound NF instance" instanceA] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingsTellTheTruth.watch : Watch bindingsTellTheTruth where read := inMessages fun x => [x]

/-- The parameters of the headers of Table 5.2.3.3-1 have the values that they are defined to indicate (`optionalMeanings`). -/
abbrev optionalHeadersTellTheTruth : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.3"⟩, ⟨"29.500", "5.2.3.3.5"⟩, ⟨"29.500", "5.2.3.3.6"⟩, ⟨"29.500", "5.2.3.3.7"⟩, ⟨"29.500", "5.2.3.3.8"⟩, ⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := toldAndKnown optionalMeanings x ≠ []
  demands x := tellsTheTruth optionalMeanings x = true
  respected := full401
  broken := { sender := anAmf, request := aGet [("3gpp-sbi-max-rsp-time", "10")], facts := [.known "milliseconds that the client waits" "10000"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalHeadersTellTheTruth.watch : Watch optionalHeadersTellTheTruth where read := inMessages fun x => [x]

/-! ## Callback type, time and purpose -/

/-- The value of a header that names something, beside what its sender knew.
From: 29.500 5.2.3.2.3, 29.500 5.2.3.3.2, 29.500 5.2.3.3.11
Also: 3gpp-Sbi-Callback header, 3gpp-Sbi-Interplmn-Purpose header -/
structure CallbackSent where
  value : String
  operation : String
  version : Nat
deriving DecidableEq

/-- 3gpp-Sbi-Callback contains the type of the callback: the name that Annex B gives to the service operation, in any case. -/
abbrev callbackNamesTheOperation : Rule CallbackSent where
  sources := [⟨"29.500", "5.2.3.2.3"⟩, ⟨"29.500", "6.10.7"⟩, ⟨"29.500", "B"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := ((elementsOf x.value).flatten.head?.map (·.1)).any (sameText x.operation) = true
  respected := ⟨"Nudm_SDM_Notification; apiversion=2", "Nudm_SDM_Notification", 2⟩
  broken := ⟨"Nudm_SDM", "Nudm_SDM_Notification", 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackNamesTheOperation.watch : Watch callbackNamesTheOperation where read := inMessages fun x => match x.header "3gpp-sbi-callback", callbackOf x.asked with | some v, some (o, n) => if x.isRequest then [⟨v, o, n⟩] else [] | _, _ => []

/-- 3gpp-Sbi-Callback has the parameter apiversion if the major version is higher than 1. -/
abbrev callbackHasTheVersion : Rule CallbackSent where
  sources := [⟨"29.500", "5.2.3.2.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := 1 < x.version
  demands x := valuesOf (elementsOf x.value).flatten "apiversion" ≠ []
  respected := ⟨"Nudm_SDM_Notification; apiversion=2", "Nudm_SDM_Notification", 2⟩
  broken := ⟨"Nudm_SDM_Notification", "Nudm_SDM_Notification", 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackHasTheVersion.watch : Watch callbackHasTheVersion where read := inMessages fun x => match x.header "3gpp-sbi-callback", callbackOf x.asked with | some v, some (o, n) => if x.isRequest then [⟨v, o, n⟩] else [] | _, _ => []

/-- A header whose value its sender chose knowing the best value that it could have.
From: 29.500 5.2.3.3.2, 29.500 5.2.3.3.11 -/
structure ValueSent where
  value : String
  known : List String
deriving DecidableEq
def valueSent (header thing : String) (x : SbiSent) : List ValueSent := match x.header header with | some v => if x.knows thing == [] then [] else [⟨v, x.knows thing⟩] | none => []

/-- 3gpp-Sbi-Sender-Timestamp is the best available approximation of the date and time at which the message was generated. -/
abbrev timestampIsTheBestKnown : Rule ValueSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.value ∈ x.known
  respected := ⟨"Sun, 04 Aug 2019 08:49:37.845 GMT", ["Sun, 04 Aug 2019 08:49:37.845 GMT"]⟩
  broken := ⟨"Sun, 04 Aug 2019 08:49:30.000 GMT", ["Sun, 04 Aug 2019 08:49:37.845 GMT"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timestampIsTheBestKnown.watch : Watch timestampIsTheBestKnown where read := inMessages fun x => if x.originates then valueSent "3gpp-sbi-sender-timestamp" "time of generation" x else []

/-- The purpose in 3gpp-Sbi-Interplmn-Purpose, which stands before its colon. -/
def purposeIn (value : String) : String := String.ofList (value.toList.takeWhile (· != ':'))
/-- 3gpp-Sbi-Interplmn-Purpose gives the intended purpose of the request, one of the values of 29.573 6.1.5.3.9. -/
abbrev purposeIsTheIntendedOne : Rule ValueSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.11"⟩]
  strength := .must
  actors := ["HTTP client"]
  applies _ := True
  demands x := purposeIn x.value ∈ x.known
  respected := ⟨"ROAMING: usecaseA", ["ROAMING"]⟩
  broken := ⟨"ROAMING: usecaseA", ["ROAMING_TEST"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def purposeIsTheIntendedOne.watch : Watch purposeIsTheIntendedOne where read := inMessages fun x => if x.isRequest && x.originates then valueSent "3gpp-sbi-interplmn-purpose" "purpose between PLMNs" x else []

/-! ## Correlation information (29.500 5.2.3.3.4) -/

/-- `a` repeated this many times, with a hyphen between two. -/
def hyphenated : Nat → Abnf → Abnf
  | 0, a => a
  | n + 1, a => a ++ "-" ++ hyphenated n a
def anything : Abnf := .run 1 none fun _ => true
def someDigits (least most : Nat) : Abnf := .run least (some most) Char.isDigit
/-- One character or more, whatever they are; unlike `anything`, it can leave some of them to what follows. -/
def anyChars : Abnf := exactly 1 (fun _ => true) ++ .star (exactly 1 fun _ => true)
/-- A number from 1 to 255, written without leading zero. -/
def keyIdentifier : Abnf := exactly 1 (fun c => c.isDigit && c != '0') / (exactly 1 (fun c => c.isDigit && c != '0') ++ someDigits 1 1) / ("1" ++ someDigits 2 2)
  / ("2" ++ exactly 1 (fun c => '0' ≤ c && c ≤ '4') ++ someDigits 1 1) / ("25" ++ exactly 1 (fun c => '0' ≤ c && c ≤ '5'))
/-- A SUCI after "suci-": an IMSI or another SUPI, a routing indicator, a protection scheme, a home network public key identifier from 1 to 255 and the output of the scheme. -/
def suciFormat : Abnf := (("0-" ++ someDigits 3 3 ++ "-" ++ someDigits 2 3) / (exactly 1 (fun c => '1' ≤ c && c ≤ '7') ++ "-" ++ anyChars)) ++ "-" ++ someDigits 1 4 ++ "-"
  ++ (("0-0-" ++ .run 0 none fun _ => true) / (exactly 1 (fun c => isHex c && c != '0') ++ "-" ++ keyIdentifier ++ "-" ++ some1 isHex))
/-- `sip:user@domain`. -/
def sipIdentity : Abnf :=
  let label := exactly 1 (fun c => isLetter c || c.isDigit) ++ some1 (fun c => isLetter c || c.isDigit || c == '-') ++ "."
  "sip:" ++ some1 (fun c => isLetter c || c.isDigit || "_-.!~*()&=+$,;?/".toList.contains c) ++ "@" ++ label ++ .star label ++ .run 2 none fun c => 'a' ≤ c && c ≤ 'z'
/-- `cvalue` for each `ctype`. The formats are those of 29.571 5.2.2 and 5.3.2 and of 29.562 6.1.3.2.2. -/
def correlationFormats : List (String × Abnf) := [
  ("imsi", someDigits 5 15),
  ("impi", anything),
  ("suci", suciFormat),
  ("nai", anything),
  ("gci", anything),
  ("gli", anything),
  ("impu", sipIdentity / ("tel:+" ++ someDigits 5 15)),
  ("msisdn", someDigits 5 15),
  ("extid", some1 (· != '@') ++ "@" ++ some1 (· != '@')),
  ("imei", someDigits 15 15),
  ("imeisv", someDigits 16 16),
  ("mac", hyphenated 5 (exactly 2 isHex) ++ .opt "-untrusted"),
  ("eui", hyphenated 7 (exactly 2 isHex))]
/-- The type and the value of each piece of correlation information. -/
def correlations (value : String) : List (String × String) := (cutOutside ';' value.toList false []).map fun p =>
  let p := Http.trim p; let t := p.takeWhile (· != '-'); (String.ofList t, percentDecode (String.ofList (p.drop (t.length + 1))))

/-- Each value in 3gpp-Sbi-Correlation-Info has the format of its type (`correlationFormats`). -/
abbrev correlationValuesHaveTheirFormat : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.3.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.name = "3gpp-sbi-correlation-info" ∧ ∃ p ∈ correlations x.value, p.1 ∈ correlationFormats.map (·.1)
  demands x := ∀ p ∈ correlations x.value, ∀ f ∈ correlationFormats, f.1 = p.1 → f.2.accepts p.2 = true
  respected := ⟨"3gpp-sbi-correlation-info", "imsi-345012123123123; msisdn-1234567890"⟩
  broken := ⟨"3gpp-sbi-correlation-info", "imsi-34501212312312345"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationValuesHaveTheirFormat.watch : Watch correlationValuesHaveTheirFormat where read := inMessages customHeaders

end FiveG.Sbi
