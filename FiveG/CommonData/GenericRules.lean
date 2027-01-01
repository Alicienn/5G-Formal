import FiveG.CommonData.Readings

/-! The structured types for generic usage (29.571 5.2.4): their attributes, and what their values hold. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the types for generic usage is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `genericTypes`. An object may have more attributes than these. -/
abbrev genericObjectsHaveTheirAttributes : Rule (CommonValue "generic objects have their attributes") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.2"⟩, ⟨"29.571", "5.2.4.3"⟩, ⟨"29.571", "5.2.4.5"⟩, ⟨"29.571", "5.2.4.6"⟩, ⟨"29.571", "5.2.4.8"⟩, ⟨"29.571", "5.2.4.9"⟩, ⟨"29.571", "5.2.4.10"⟩,
    ⟨"29.571", "5.2.4.11"⟩, ⟨"29.571", "5.2.4.12"⟩, ⟨"29.571", "5.2.4.13"⟩, ⟨"29.571", "5.2.4.14"⟩, ⟨"29.571", "5.2.4.15"⟩, ⟨"29.571", "5.2.4.17"⟩, ⟨"29.571", "5.2.4.18"⟩, ⟨"29.571", "5.2.4.19"⟩,
    ⟨"29.571", "5.2.4.20"⟩, ⟨"29.571", "5.2.4.21"⟩, ⟨"29.571", "5.2.4.22"⟩, ⟨"29.571", "5.2.4.23"⟩, ⟨"29.571", "5.2.4.24"⟩, ⟨"29.571", "5.2.4.25"⟩, ⟨"29.571", "5.2.4.26"⟩, ⟨"29.571", "5.2.4.27"⟩,
    ⟨"29.571", "5.2.4.28"⟩, ⟨"29.571", "5.2.4.29"⟩, ⟨"29.571", "5.2.4.30"⟩, ⟨"29.571", "5.2.4.31"⟩, ⟨"29.571", "5.2.4.32"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes
  demands x := fitsType x.type x.value
  respected := { type := "ProblemDetails", value := readJson "{\"type\":\"https://a.org/p\",\"status\":404,\"cause\":\"X\"}" }
  broken := { type := "InvalidParam", value := readJson "{\"reason\":\"r\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericObjectsHaveTheirAttributes.watch : Watch genericObjectsHaveTheirAttributes where read := commonValues "generic objects have their attributes"

/-- In the types for generic usage, a conditional attribute is there in each case where its row calls for it (`needed` in `genericTypes`). -/
abbrev neededGenericAttributesAreGiven : Rule (CommonValue "needed generic attributes are given") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.21"⟩, ⟨"29.571", "5.2.4.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "RedirectResponse", value := readJson "{\"cause\":\"SCP_REDIRECTION\"}", told := [("an SCP redirects to another SCP", true)] }
  broken := { type := "RedirectResponse", value := readJson "{}", told := [("an SCP redirects to another SCP", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededGenericAttributesAreGiven.watch : Watch neededGenericAttributesAreGiven where read := commonValues "needed generic attributes are given"

/-- In the types for generic usage, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `genericTypes`). -/
abbrev genericAttributesStayInTheirCase : Rule (CommonValue "generic attributes stay in their case") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.23"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "ProblemDetails", value := readJson "{\"status\":403}", told := [("the NRF rejected a request of the SCP for an access token", false)] }
  broken := { type := "ProblemDetails", value := readJson "{\"status\":403,\"nrfId\":\"nrf.a.org\"}", told := [("the NRF rejected a request of the SCP for an access token", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericAttributesStayInTheirCase.watch : Watch genericAttributesStayInTheirCase where read := commonValues "generic attributes stay in their case"

/-- In the types for generic usage, an attribute with a case of its own may be given in this case (`offered` in `genericTypes`). -/
abbrev genericAttributesMayBeGivenInTheirCase : Rule (CommonValue "generic attributes may be given in their case") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "ProblemDetails", value := readJson "{\"status\":403,\"nrfId\":\"nrf.a.org\",\"accessTokenError\":{\"error\":\"invalid_scope\"}}", told := [("the NRF rejected a request of the SCP for an access token", true)] }
  broken := { type := "ProblemDetails", value := readJson "{\"status\":403,\"accessTokenError\":{\"error\":\"invalid_scope\"}}", told := [("the NRF rejected a request of the SCP for an access token", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericAttributesMayBeGivenInTheirCase.watch : Watch genericAttributesMayBeGivenInTheirCase where read := commonValues "generic attributes may be given in their case"

/-- In the types for generic usage, the sender may give each optional attribute to which the table ties no condition. -/
abbrev optionalGenericAttributesMayBeGiven : Rule (CommonValue "optional generic attributes may be given") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.6"⟩, ⟨"29.571", "5.2.4.8"⟩, ⟨"29.571", "5.2.4.15"⟩, ⟨"29.571", "5.2.4.18"⟩, ⟨"29.571", "5.2.4.19"⟩, ⟨"29.571", "5.2.4.20"⟩, ⟨"29.571", "5.2.4.21"⟩,
    ⟨"29.571", "5.2.4.29"⟩, ⟨"29.571", "5.2.4.31"⟩, ⟨"29.571", "5.2.4.32"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "InvalidParam", value := readJson "{\"param\":\"/a\",\"reason\":\"r\"}" }
  broken := { type := "InvalidParam", value := readJson "{\"param\":\"/a\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalGenericAttributesMayBeGiven.watch : Watch optionalGenericAttributesMayBeGiven where read := commonValues "optional generic attributes may be given"

/-- In the types for generic usage, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `genericTypes`). -/
abbrev genericAttributesAgree : Rule (CommonValue "generic attributes agree") where
  sources := [⟨"29.571", "5.2.4.3"⟩, ⟨"29.571", "5.2.4.8"⟩, ⟨"29.571", "5.2.4.10"⟩, ⟨"29.571", "5.2.4.22"⟩, ⟨"29.571", "5.2.4.23"⟩, ⟨"29.571", "5.2.4.25"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "PatchItem", value := readJson "{\"op\":\"move\",\"path\":\"/a\",\"from\":\"/b\"}" }
  broken := { type := "PatchItem", value := readJson "{\"op\":\"move\",\"path\":\"/a\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericAttributesAgree.watch : Watch genericAttributesAgree where read := commonValues "generic attributes agree"

/-- In the types for generic usage, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `genericTypes`). -/
abbrev genericAttributesSayWhatIsKnown : Rule (CommonValue "generic attributes say what is known") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.2"⟩, ⟨"29.571", "5.2.4.3"⟩, ⟨"29.571", "5.2.4.5"⟩, ⟨"29.571", "5.2.4.6"⟩, ⟨"29.571", "5.2.4.8"⟩, ⟨"29.571", "5.2.4.9"⟩, ⟨"29.571", "5.2.4.10"⟩,
    ⟨"29.571", "5.2.4.11"⟩, ⟨"29.571", "5.2.4.12"⟩, ⟨"29.571", "5.2.4.13"⟩, ⟨"29.571", "5.2.4.14"⟩, ⟨"29.571", "5.2.4.15"⟩, ⟨"29.571", "5.2.4.17"⟩, ⟨"29.571", "5.2.4.18"⟩, ⟨"29.571", "5.2.4.19"⟩,
    ⟨"29.571", "5.2.4.20"⟩, ⟨"29.571", "5.2.4.21"⟩, ⟨"29.571", "5.2.4.22"⟩, ⟨"29.571", "5.2.4.23"⟩, ⟨"29.571", "5.2.4.24"⟩, ⟨"29.571", "5.2.4.25"⟩, ⟨"29.571", "5.2.4.26"⟩, ⟨"29.571", "5.2.4.27"⟩,
    ⟨"29.571", "5.2.4.28"⟩, ⟨"29.571", "5.2.4.29"⟩, ⟨"29.571", "5.2.4.30"⟩, ⟨"29.571", "5.2.4.31"⟩, ⟨"29.571", "5.2.4.32"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf genericTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "ReportItem", value := readJson "{\"path\":\"/a\"}", known := [("place to modify", "\"/a\"")] }
  broken := { type := "ReportItem", value := readJson "{\"path\":\"/b\"}", known := [("place to modify", "\"/a\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericAttributesSayWhatIsKnown.watch : Watch genericAttributesSayWhatIsKnown where read := commonValues "generic attributes say what is known"

/-- A problem should have its application error when there is one, and the error that the NRF gave when it refused an access token to the SCP. -/
abbrev problemShouldNameItsCause : Rule (CommonValue "problem should name its cause") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ProblemDetails" && !(wantedRows x).isEmpty
  demands x := (wantedRows x).all fun r => x.value.has r.name
  respected := { type := "ProblemDetails", value := readJson "{\"cause\":\"X\"}", told := [("application error is available", true)] }
  broken := { type := "ProblemDetails", value := readJson "{\"status\":403}", told := [("application error is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemShouldNameItsCause.watch : Watch problemShouldNameItsCause where read := commonValues "problem should name its cause"

/-- The application error of a problem, and the error received from the NRF, should be those that the sender knows. -/
abbrev problemShouldPassOnTheErrors : Rule (CommonValue "problem should pass on the errors") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ProblemDetails" && (knownRows x).any (!·.wanted.isEmpty)
  demands x := ((knownRows x).filter (!·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "ProblemDetails", value := readJson "{\"accessTokenError\":{\"error\":\"invalid_scope\"}}", known := [("error received from the NRF", "{\"error\":\"invalid_scope\"}")] }
  broken := { type := "ProblemDetails", value := readJson "{\"accessTokenError\":{\"error\":\"other\"}}", known := [("error received from the NRF", "{\"error\":\"invalid_scope\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemShouldPassOnTheErrors.watch : Watch problemShouldPassOnTheErrors where read := commonValues "problem should pass on the errors"

/-- The title of a problem should be the one that the sender gave before for this type of problem. `known`: that title. -/
abbrev titleShouldStayTheSame : Rule (CommonValue "title should stay the same") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ProblemDetails" && x.value.has "title" && !(x.knows "title given before for this type").isEmpty
  demands x := (x.knows "title given before for this type").contains (x.text "title")
  respected := { type := "ProblemDetails", value := readJson "{\"title\":\"Not found\"}", known := [("title given before for this type", "Not found")] }
  broken := { type := "ProblemDetails", value := readJson "{\"title\":\"No user 4\"}", known := [("title given before for this type", "Not found")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def titleShouldStayTheSame.watch : Watch titleShouldStayTheSame where read := commonValues "title should stay the same"

/-- An API may add attributes of its own to the details of a problem. -/
abbrev problemMayHaveMoreAttributes : Rule (CommonValue "problem may have more attributes") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ProblemDetails"
  demands x := (membersOf x.value).any fun n => !x.rows.any (·.name == n)
  respected := { type := "ProblemDetails", value := readJson "{\"status\":404,\"userId\":\"4\"}" }
  broken := { type := "ProblemDetails", value := readJson "{\"status\":404}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemMayHaveMoreAttributes.watch : Watch problemMayHaveMoreAttributes where read := commonValues "problem may have more attributes"

/-- Each API version among those that an SCP gives as supported is written as in the path of a URI: a small v and the number of the major version. -/
abbrev majorVersionsAreWrittenAsInTheUri : Rule (CommonValue "major versions are written as in the uri") where
  sources := [⟨"29.571", "5.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ProblemDetails" && x.value.has "supportedApiVersions"
  demands x := (x.value.values "supportedApiVersions").all fun l => (textsIn l).all fun t => (after "v" t).any (charsIn Char.isDigit 1 5)
  respected := { type := "ProblemDetails", value := readJson "{\"supportedApiVersions\":[\"v1\",\"v2\"]}" }
  broken := { type := "ProblemDetails", value := readJson "{\"supportedApiVersions\":[\"1.0.2\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def majorVersionsAreWrittenAsInTheUri.watch : Watch majorVersionsAreWrittenAsInTheUri where read := commonValues "major versions are written as in the uri"

/-- What an attribute of a type for generic usage has to hold in some circumstances. -/
def genericCases : List CommonCase := [⟨"ProblemDetails", "supportedFeatures", ["the producer supports no feature", "the features of the producer are given"], ["0"]⟩, ⟨"RedirectResponse", "cause", ["an SCP redirects to another SCP"], ["SCP_REDIRECTION"]⟩,
  ⟨"RedirectResponse", "cause", ["a SEPP redirects to another SEPP, not over N32"], ["SEPP_REDIRECTION"]⟩]

/-- A producer without any feature gives 0 as its features in a problem. The cause of a redirection has the value made for an SCP that sends a request to another SCP, or for a SEPP that sends one to another SEPP elsewhere than over N32 (`genericCases`). -/
abbrev circumstancesSettleGenericValues : Rule (CommonValue "circumstances settle generic values") where
  sources := [⟨"29.571", "5.2.4.1"⟩, ⟨"29.571", "5.2.4.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := !(casesFor genericCases x).isEmpty
  demands x := (casesFor genericCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "RedirectResponse", value := readJson "{\"cause\":\"SEPP_REDIRECTION\"}", told := [("a SEPP redirects to another SEPP, not over N32", true)] }
  broken := { type := "RedirectResponse", value := readJson "{\"cause\":\"SCP_REDIRECTION\"}", told := [("a SEPP redirects to another SEPP, not over N32", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def circumstancesSettleGenericValues.watch : Watch circumstancesSettleGenericValues where read := commonValues "circumstances settle generic values"

/-- The name of an invalid parameter is written according to where it stands: a JSON pointer for a member of a JSON body; `header: `, `query: ` or `access-token-claim: ` before the name of a header, of a query parameter or of a claim that the token lacks; braces around the name of a variable part of the path. `known`: the kind and the name. -/
abbrev invalidParameterIsNamedByItsKind : Rule (CommonValue "invalid parameter is named by its kind") where
  sources := [⟨"29.571", "5.2.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "InvalidParam" && !(x.knows "kind of parameter").isEmpty && !(x.knows "name of the parameter").isEmpty
  demands x := (x.knows "kind of parameter").all fun k => (x.knows "name of the parameter").all fun n => parameterText k n = some (x.text "param") ∧ (k = "member of a JSON body" → isPointer n)
  respected := { type := "InvalidParam", value := readJson "{\"param\":\"query: nf-type\"}", known := [("kind of parameter", "query parameter"), ("name of the parameter", "nf-type")] }
  broken := { type := "InvalidParam", value := readJson "{\"param\":\"nf-type\"}", known := [("kind of parameter", "query parameter"), ("name of the parameter", "nf-type")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidParameterIsNamedByItsKind.watch : Watch invalidParameterIsNamedByItsKind where read := commonValues "invalid parameter is named by its kind"

/-- When operations of a PATCH failed, the reason given with an invalid parameter or in a report should have the index of the operation that failed. -/
abbrev failedOperationShouldBeNumbered : Rule (CommonValue "failed operation should be numbered") where
  sources := [⟨"29.571", "5.2.4.6"⟩, ⟨"29.571", "5.2.4.18"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["InvalidParam", "ReportItem"].contains x.type && x.value.has "reason" && !(x.knows "index of the failed operation").isEmpty
  demands x := (x.knows "index of the failed operation").all fun i => (numbersIn (x.text "reason")).contains i
  respected := { type := "ReportItem", value := readJson "{\"path\":\"/a\",\"reason\":\"invalid value [failed operation index: 4]\"}", known := [("index of the failed operation", "4")] }
  broken := { type := "ReportItem", value := readJson "{\"path\":\"/a\",\"reason\":\"invalid value\"}", known := [("index of the failed operation", "4")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedOperationShouldBeNumbered.watch : Watch failedOperationShouldBeNumbered where read := commonValues "failed operation should be numbered"

/-- The new value in a patch or in a notified change is null, or has the type of the element of the resource to which it goes. `known`: that type. -/
abbrev newValueHasTheTypeOfItsTarget : Rule (CommonValue "new value has the type of its target") where
  sources := [⟨"29.571", "5.2.4.3"⟩, ⟨"29.571", "5.2.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["PatchItem", "ChangeItem"].contains x.type && hasOneOf x.value ["value", "newValue"] && !(x.knows "type of the target").isEmpty
  demands x := (x.knows "type of the target").all fun t => (x.value.values "value" ++ x.value.values "newValue").all fun v => fitsType "NullValue" v || fitsType t v
  respected := { type := "PatchItem", value := readJson "{\"op\":\"replace\",\"path\":\"/tac\",\"value\":\"4305\"}", known := [("type of the target", "Tac")] }
  broken := { type := "PatchItem", value := readJson "{\"op\":\"replace\",\"path\":\"/tac\",\"value\":4305}", known := [("type of the target", "Tac")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newValueHasTheTypeOfItsTarget.watch : Watch newValueHasTheTypeOfItsTarget where read := commonValues "new value has the type of its target"

/-- A change that is notified leads from the resource as it was to the resource as it is, with the meaning of its operation: ADD puts a value in an object or in an array, or makes the whole resource when the path is empty; REMOVE takes it away, or the whole resource; REPLACE gives a new value to what was there; MOVE takes a value from one place to another that is not inside it. `known`: the resource before, and after as JSON or `no resource`. -/
abbrev changeDescribesWhatHappened : Rule (CommonValue "change describes what happened") where
  sources := [⟨"29.571", "5.2.3.3"⟩, ⟨"29.571", "5.2.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ChangeItem" && !(x.knows "resource after").isEmpty
  demands x := (x.knows "resource after").all fun r => saysResource r (afterChange (((x.knows "resource before").map readJson).head?) x.value)
  respected := { type := "ChangeItem", value := readJson "{\"op\":\"ADD\",\"path\":\"/a/b\",\"newValue\":2}", known := [("resource before", "{\"a\":{\"foo\":1}}"), ("resource after", "{\"a\":{\"foo\":1,\"b\":2}}")] }
  broken := { type := "ChangeItem", value := readJson "{\"op\":\"REPLACE\",\"path\":\"/a/b\",\"newValue\":2}", known := [("resource before", "{\"a\":{\"foo\":1}}"), ("resource after", "{\"a\":{\"foo\":1,\"b\":2}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeDescribesWhatHappened.watch : Watch changeDescribesWhatHappened where read := commonValues "change describes what happened"

/-- The original value in a change is the one that the element had before it was replaced or removed. `known`: the resource before. -/
abbrev originalValueIsTheOneBefore : Rule (CommonValue "original value is the one before") where
  sources := [⟨"29.571", "5.2.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "ChangeItem" && ["REPLACE", "REMOVE"].contains (x.text "op") && x.value.has "origValue" && !(x.knows "resource before").isEmpty
  demands x := (x.knows "resource before").all fun b => (x.value.values "origValue").all fun o => (takeOut (pointerParts (x.text "path")) (readJson b)).any fun p => Json.same p.1 o
  respected := { type := "ChangeItem", value := readJson "{\"op\":\"REPLACE\",\"path\":\"/a/foo\",\"origValue\":1,\"newValue\":2}", known := [("resource before", "{\"a\":{\"foo\":1}}")] }
  broken := { type := "ChangeItem", value := readJson "{\"op\":\"REPLACE\",\"path\":\"/a/foo\",\"origValue\":3,\"newValue\":2}", known := [("resource before", "{\"a\":{\"foo\":1}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originalValueIsTheOneBefore.watch : Watch originalValueIsTheOneBefore where read := commonValues "original value is the one before"

/-- The start of a range of IPv4 addresses, IPv6 addresses, IPv6 networks or SDs is its first value and the end its last one: the start does not come after the end. -/
abbrev rangeDoesNotEndBeforeItsStart : Rule (CommonValue "range does not end before its start") where
  sources := [⟨"29.571", "5.2.4.26"⟩, ⟨"29.571", "5.2.4.27"⟩, ⟨"29.571", "5.2.4.28"⟩, ⟨"29.571", "5.4.4.67"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["Ipv4AddressRange", "Ipv6AddressRange", "Ipv6PrefixRange", "SdRange"].contains x.type && (rangeSpan x.type x.value).isSome
  demands x := (rangeSpan x.type x.value).any fun r => r.1 ≤ r.2
  respected := { type := "SdRange", value := readJson "{\"start\":\"023400\",\"end\":\"023499\"}" }
  broken := { type := "SdRange", value := readJson "{\"start\":\"023499\",\"end\":\"023400\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangeDoesNotEndBeforeItsStart.watch : Watch rangeDoesNotEndBeforeItsStart where read := commonValues "range does not end before its start"

end FiveG.CommonData
