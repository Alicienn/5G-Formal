import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.Sbi.Statuses
import FiveG.Sbi.Notifications
import FiveG.Nssf.Api

/-! What all the messages of the session policy control service have in common: methods and URIs, bodies, status codes, redirections, headers, and what the service leaves to other specifications (29.512 5.1 to 5.5, 5.9). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.Nssf (mediaTypeOf)
open FiveG.CommonData

/-! ## Methods, URIs and bodies -/

/-- The path of a callback URI of the SMF with the segment of this notification behind it. -/
def callbackPath (uri : String) (o : PolicyOp) : Option (List String) := (Http.Uri.read uri).map fun u => u.path ++ [o.row.tail]
/-- The `notificationUri` that the SMF gave when it created the policy association. -/
def notificationUriOf {a : String} (x : PolicySent a) : Option String := x.follows.bind fun t => textAt t.request.json "notificationUri"
/-- The request has the method of its operation and the path of its resource; for a notification, the path of the `notificationUri` of the association, when it is known, with one more segment. -/
def fitsPolicyOp {a : String} (x : PolicySent a) (o : PolicyOp) : Bool := x.request.method == o.row.method && if o.isNotification then x.request.path.getLast? == some o.row.tail &&
  (notificationUriOf x).all fun u => callbackPath u o == some x.request.path else o.row.hasPath x.request.path
/-- What a node wants, and the operation for it.
From: 29.512 5.3.1, 29.512 5.3.3.4.1, 29.512 5.5.1 -/
def purposes : List (String × PolicyOp) := [("a policy association is wanted for a PDU session", .create), ("the policy of the PCF has to be read", .read), ("the SMF ends the policy association", .delete),
  ("a policy control request trigger is met", .update), ("policies of the PCF could not be enforced", .update), ("the PCF has to update the policies at the SMF", .notifyUpdate), ("the PCF asks to end the policy association", .notifyTermination)]
def purposesOf {a : String} (x : PolicySent a) : List (String × PolicyOp) := purposes.filter fun (c, _) => x.is c

/-- A request of the session policy control service is for the operation that serves what the node wants (`purposes`). The SMF creates a policy association for a PDU session, reads it, deletes it, and updates it when a policy control request trigger is met or when policies could not be enforced; the PCF notifies an update of the policies, or asks to end the association. -/
abbrev operationsServeTheirPurpose : Rule (PolicySent "operations serve their purpose") where
  sources := [⟨"29.512", "5.3.1"⟩, ⟨"29.512", "5.3.2.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.1"⟩, ⟨"29.512", "5.5.2.1"⟩,
    ⟨"29.512", "5.5.3.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isRequest && x.byNf && x.op.isSome && !(purposesOf x).isEmpty
  demands x := (purposesOf x).any fun (_, o) => x.opIn [o]
  respected := { sent := policyAsk .read, told := [("the policy of the PCF has to be read", true)] }
  broken := { sent := policyAsk .read, told := [("a policy control request trigger is met", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsServeTheirPurpose.watch : Watch operationsServeTheirPurpose where read := policyMessages "operations serve their purpose"

/-- A request of the session policy control service has the method and the URI of its operation (`policyRows`, `fitsPolicyOp`), behind `npcf-smpolicycontrol` and the version: POST on `sm-policies` to create a policy; GET on `sm-policies/{smPolicyId}` to read it; POST on the same URI with `/update` or `/delete` behind it to update or to delete it. A notification is a POST on the `notificationUri` that the SMF gave, with `/update` behind it for an update of the policies and `/terminate` for the request to end the association. -/
abbrev policyOperationsHaveTheirMethodAndUri : Rule (PolicySent "policy operations have their method and uri") where
  sources := [⟨"29.512", "5.1"⟩, ⟨"29.512", "5.3.1"⟩, ⟨"29.512", "5.3.2.2"⟩, ⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.2"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩,
    ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.1"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isRequest && x.byNf && x.intent.isSome
  demands x := x.intent.any (fitsPolicyOp x)
  respected := { sent := policyAsk .notifyUpdate "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"smPolicyDecision\":{}}", intent := some .notifyUpdate, follows := some (policyCreation "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}") }
  broken := { sent := policyAsk .notifyUpdate "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"smPolicyDecision\":{}}", intent := some .notifyTermination, follows := some (policyCreation "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyOperationsHaveTheirMethodAndUri.watch : Watch policyOperationsHaveTheirMethodAndUri where read := policyMessages "policy operations have their method and uri"

/-- In the URI of a request to the PCF, the name `npcf-smpolicycontrol` is followed by the version `v1`. -/
abbrev policyApiHasItsVersion : Rule (PolicySent "policy api has its version") where
  sources := [⟨"29.512", "5.1"⟩, ⟨"29.512", "5.3.2.2"⟩, ⟨"29.512", "5.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && (afterSegment policyApi x.request.path).isSome
  demands x := (afterSegment policyApi x.request.path).any fun r => r.head? == some "v1"
  respected := { sent := policyAsk .read }
  broken := { sent := { policyAsk .read with request := { policyRequest .read with path := ["npcf-smpolicycontrol", "v2", "sm-policies", "p7"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyApiHasItsVersion.watch : Watch policyApiHasItsVersion where read := policyMessages "policy api has its version"

/-- The identity of a policy in a path of the service. -/
def policyIdIn (path : List String) : Option String := match afterSegment policyApi path with | some (_ :: "sm-policies" :: i :: _) => some i | _ => none
/-- The identity that the PCF gave to the policy in the Location header of its creation. -/
def policyIdOf {a : String} (x : PolicySent a) : Option String := ((x.follows.bind (·.response)).bind fun r => (headerIn r.headers "location").bind Http.Uri.read).bind fun u => policyIdIn u.path

/-- A request to read, update or delete a policy has in its URI the `smPolicyId` that the PCF gave to this policy when it created it. -/
abbrev policyIsAddressedByItsId : Rule (PolicySent "policy is addressed by its id") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.1"⟩, ⟨"29.512", "5.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.read, .update, .delete] && (policyIdOf x).isSome
  demands x := policyIdIn x.request.path == policyIdOf x
  respected := { sent := policyAsk .update "{}", follows := some (policyCreation) }
  broken := { sent := { policyAsk .update with request := { policyRequest .update with path := ["npcf-smpolicycontrol", "v1", "sm-policies", "p8", "update"] } }, follows := some policyCreation }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyIsAddressedByItsId.watch : Watch policyIsAddressedByItsId where read := policyMessages "policy is addressed by its id"

/-- The identity that the PCF gives to a new policy belongs to no other policy of this PCF. -/
abbrev policyIdIsUnique : Rule (PolicyDeed "policy id is unique") where
  sources := [⟨"29.512", "5.3.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "gives a new policy an identity that another policy has"
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives a new policy an identity that another policy has", done := false }
  broken := { nfType := "PCF", deed := "gives a new policy an identity that another policy has", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyIdIsUnique.watch : Watch policyIdIsUnique where read := policyDeeds "policy id is unique"

/-- A request to create or to read a policy has no query parameters: the tables of the two methods have none. -/
abbrev policyRequestsHaveNoQuery : Rule (PolicySent "policy requests have no query") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.create, .read]
  demands x := x.request.query.isNone
  respected := { sent := policyAsk .read }
  broken := { sent := { policyAsk .read with request := { policyRequest .read with query := some "fields=policy" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyRequestsHaveNoQuery.watch : Watch policyRequestsHaveNoQuery where read := policyMessages "policy requests have no query"

/-- The body is one of the data types that the table of its operation has for it (`policyBodies`). -/
def hasItsBody {a : String} (x : PolicySent a) : Bool := match x.op with | some o => (Json.read x.sent.body).any fun j => (formsOfBody o x.status).any fun f => policyBookWithRemovals.fitsIn 24 f j | none => false
/-- The body has to be there: in the requests to create and to update a policy, in both notifications, in the answers that bring a policy, in an answer 200 to an update of the policies, and in the answer 400 to it. -/
def needsBody {a : String} (x : PolicySent a) : Bool := x.op.any fun o => !(formsOfBody o x.status).isEmpty && !(o == .delete)

/-- A message of the service has the body that the table of its operation asks for (`policyBodies`). Requests: SmPolicyContextData to create a policy, SmPolicyUpdateContextData to update it, SmPolicyNotification and TerminationNotification in the notifications. Answers: SmPolicyDecision with 201 to a creation and with 200 to an update, SmPolicyControl with 200 to a reading; to a policy update notification, with 200, a UeCampingRep, an array of PartialSuccessReport or an array of PolicyDecisionFailureCode, and with 400 an ErrorReport. -/
abbrev policyMessagesHaveTheirBody : Rule (PolicySent "policy messages have their body") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.byNf && needsBody x
  demands x := hasItsBody x
  respected := { sent := policyAsk .notifyTermination "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"cause\":\"UNSPECIFIED\"}" }
  broken := { sent := policyAsk .notifyTermination }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyMessagesHaveTheirBody.watch : Watch policyMessagesHaveTheirBody where read := policyMessages "policy messages have their body"

/-- The request to delete a policy may have a body, a SmPolicyDeleteData. -/
abbrev deletionMayHaveABody : Rule (PolicySent "deletion may have a body") where
  sources := [⟨"29.512", "5.3.3.4.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.asksFor [.delete]
  demands x := hasItsBody x
  respected := { sent := policyAsk .delete "{}" }
  broken := { sent := policyAsk .delete }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionMayHaveABody.watch : Watch deletionMayHaveABody where read := policyMessages "deletion may have a body"

/-- The body of a request to delete a policy, if there is one, is a SmPolicyDeleteData. -/
abbrev bodyOfADeletionHasItsType : Rule (PolicySent "body of a deletion has its type") where
  sources := [⟨"29.512", "5.3.3.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.delete] && !x.sent.body.isEmpty
  demands x := hasItsBody x
  respected := { sent := policyAsk .delete "{\"ueTimeZone\":\"+01:00\"}" }
  broken := { sent := policyAsk .delete "[]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfADeletionHasItsType.watch : Watch bodyOfADeletionHasItsType where read := policyMessages "body of a deletion has its type"

/-- There is no body in the request to read a policy, nor in an answer 204: to the deletion of a policy, to an update of the policies, to the request to end the association. -/
abbrev somePolicyMessagesHaveNoBody : Rule (PolicySent "some policy messages have no body") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.byNf && (x.asksFor [.read] || x.answersTo [.delete, .notifyUpdate, .notifyTermination] && x.status == 204)
  demands x := x.sent.body.isEmpty
  respected := { sent := policyAnswer .delete 204 }
  broken := { sent := policyAnswer .notifyUpdate 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def somePolicyMessagesHaveNoBody.watch : Watch somePolicyMessagesHaveNoBody where read := policyMessages "some policy messages have no body"

/-! ## Status codes -/

/-- The status codes of a success. -/
def PolicyOp.successCodes : PolicyOp → List Nat
  | .create => [201] | .read | .update => [200] | .delete | .notifyTermination => [204] | .notifyUpdate => [200, 204]

/-- A request that succeeds is answered with the code of its operation (`successCodes`): 201 to the creation of a policy, 200 to its reading and to its update, 204 to its deletion and to the request to end the association, 200 or 204 to an update of the policies. -/
abbrev policySuccessHasItsCode : Rule (PolicySent "policy success has its code") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && (x.succeeds || x.is "the request is fulfilled")
  demands x := x.op.any fun o => o.successCodes.contains x.status
  respected := { sent := policyAnswer .delete 204 }
  broken := { sent := policyAnswer .create 200 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policySuccessHasItsCode.watch : Watch policySuccessHasItsCode where read := policyMessages "policy success has its code"

/-- The answer 201 to the creation of a policy has a Location header with the URI of the new resource: `{apiRoot}/npcf-smpolicycontrol/v1/sm-policies/{smPolicyId}`. -/
abbrev createdPolicyIsAtItsUri : Rule (PolicySent "created policy is at its uri") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && x.status == 201
  demands x := ((x.header "location").bind Http.Uri.read).any fun u => match afterSegment policyApi u.path with | some ["v1", "sm-policies", i] => i != "" | _ => false
  respected := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  broken := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdPolicyIsAtItsUri.watch : Watch createdPolicyIsAtItsUri where read := policyMessages "created policy is at its uri"

/-- What becomes of the policies that a notification of the PCF brings, and the answer: its status and the form of its body. An empty list of forms: no body. -/
def outcomesOfUpdate : List (String × Nat × List CommonForm) := [
  ("the policies were updated, and there is nothing to report", 204, []), ("the policies were updated, and values for the triggers have to be reported", 200, [one "UeCampingRep"]),
  ("some of the rules were not installed or activated", 200, [many "PartialSuccessReport"]), ("some decisions or condition data to which a rule refers could not be stored", 200, [many "PartialSuccessReport"]),
  ("only decisions or condition data to which no rule refers failed, and not all", 200, [many "PartialSuccessReport", many "PolicyDecisionFailureCode"]), ("nothing of the policies was installed, activated or stored", 400, [one "ErrorReport"])]
def outcomesFor {a : String} (x : PolicySent a) : List (String × Nat × List CommonForm) := outcomesOfUpdate.filter fun (c, _) => x.is c

/-- The answer of the SMF to an update of the policies tells what came of it (`outcomesOfUpdate`). 204 when the policies are updated; 200 with a UeCampingRep to report the values that apply now for the policy control request triggers; 200 with an array of PartialSuccessReport when some rules are not installed or activated, or some decisions or condition data are not stored; 200 with an array of PolicyDecisionFailureCode, or with that of PartialSuccessReport, when what failed is referred to by no rule; 400 with an ErrorReport when nothing was installed, activated and stored. -/
abbrev answerTellsTheOutcomeOfTheUpdate : Rule (PolicySent "answer tells the outcome of the update") where
  sources := [⟨"29.512", "5.5.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && !(300 ≤ x.status && x.status < 400) && !(outcomesFor x).isEmpty
  demands x := (outcomesFor x).any fun (_, s, l) => x.status == s && (l.isEmpty && x.sent.body.isEmpty || (Json.read x.sent.body).any fun j => l.any fun f => policyBook.fitsIn 24 f j)
  respected := { sent := policyAnswer .notifyUpdate 200 "[\"QOS_DECS_ERR\"]", told := [("only decisions or condition data to which no rule refers failed, and not all", true)] }
  broken := { sent := policyAnswer .notifyUpdate 204, told := [("nothing of the policies was installed, activated or stored", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerTellsTheOutcomeOfTheUpdate.watch : Watch answerTellsTheOutcomeOfTheUpdate where read := policyMessages "answer tells the outcome of the update"

/-- The codes beside those of success that the table of an operation lists. -/
def PolicyOp.otherCodes : PolicyOp → List Nat
  | .create => [308, 400, 403] | .update => [307, 308, 400, 403, 404] | .notifyUpdate => [307, 308, 400, 404] | .read | .delete | .notifyTermination => [307, 308]

/-- An answer that is no success has a status code that the table of its operation lists (`otherCodes`), or an error code that 29.500 makes mandatory for the method. To the creation of a policy, 307 is allowed too with the feature ES3XX, which concerns every operation. -/
abbrev policyFailureHasAListedCode : Rule (PolicySent "policy failure has a listed code") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && 300 ≤ x.status
  demands x := x.op.any fun o => o.otherCodes.contains x.status || (o == .create && x.status == 307 && !x.isNot (feature "ES3XX")) || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory)
  respected := { sent := policyAnswer .update 404 }
  broken := { sent := policyAnswer .update 409 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyFailureHasAListedCode.watch : Watch policyFailureHasAListedCode where read := policyMessages "policy failure has a listed code"

/-- The SMF and the PCF support, for the methods of this service, the HTTP error codes that 29.500 makes mandatory for them, and the protocol and application errors that go with these codes. `about`: the code; `known`: the method. -/
abbrev mandatoryErrorCodesApply : Rule (PolicyDeed "mandatory error codes apply") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩, ⟨"29.512", "5.7.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && ["supports an error code", "supports the errors of an error code"].contains x.deed && (x.knows "method").any fun m => ["POST", "GET"].contains m && statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 m == some .mandatory
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports an error code", about := "404", known := [("method", "POST")], done := true }
  broken := { nfType := "PCF", deed := "supports the errors of an error code", about := "404", known := [("method", "GET")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryErrorCodesApply.watch : Watch mandatoryErrorCodesApply where read := policyDeeds "mandatory error codes apply"

/-! ## Redirections -/

/-- The sender is an NF that sends its client elsewhere. -/
def policySentElsewhere {a : String} (x : PolicySent a) : Bool := !x.isRequest && x.byNf && x.op.isSome && (x.status == 307 || x.status == 308)
/-- The PCF answers because of the binding of another PCF, not to hand its work over. -/
def becauseOfABinding {a : String} (x : PolicySent a) : Bool := x.opIn [.create] && x.is "the BSF has a binding with another PCF for the combination"

/-- When the PCF answers 308 to the creation of a policy because the BSF has a binding with another PCF for the same combination, the Location header gives the URI of this other PCF, as the binding has it. -/
abbrev bindingOfAnotherPcfIsReturned : Rule (PolicySent "binding of another pcf is returned") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && x.status == 308 && becauseOfABinding x && !(x.known "URI of the PCF in the binding").isEmpty
  demands x := (x.known "URI of the PCF in the binding").any fun u => x.header "location" == some u
  respected := { sent := policyAnswer .create 308 "" [("location", "https://pcf2.example.com")] [.known "URI of the PCF in the binding" "https://pcf2.example.com"], told := [("the BSF has a binding with another PCF for the combination", true)] }
  broken := { sent := policyAnswer .create 308 "" [("location", "https://pcf1.example.com")] [.known "URI of the PCF in the binding" "https://pcf2.example.com"], told := [("the BSF has a binding with another PCF for the combination", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingOfAnotherPcfIsReturned.watch : Watch bindingOfAnotherPcfIsReturned where read := policyMessages "binding of another pcf is returned"

/-- The PCF answers 308 because of a binding with another PCF only with the feature SamePcf, and only in the non-roaming or home-routed scenario. -/
abbrev bindingIsReturnedOnlyWithSamePcf : Rule (PolicySent "binding is returned only with same pcf") where
  sources := [⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && becauseOfABinding x && (x.isNot (feature "SamePcf") || x.isNot "the PDU session is non-roaming or home-routed") && x.isNot "the PCF hands the request over to another instance"
  demands x := x.status != 308
  respected := { sent := policyAnswer .create 201 "{}" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [("the BSF has a binding with another PCF for the combination", true), (feature "SamePcf", false), ("the PCF hands the request over to another instance", false)] }
  broken := { sent := policyAnswer .create 308 "" [("location", "https://pcf2.example.com")], told := [("the BSF has a binding with another PCF for the combination", true), (feature "SamePcf", false), ("the PCF hands the request over to another instance", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingIsReturnedOnlyWithSamePcf.watch : Watch bindingIsReturnedOnlyWithSamePcf where read := policyMessages "binding is returned only with same pcf"

/-- With the feature ES3XX, a request of any operation may be answered with 307 or 308, which sends the client to another instance. -/
abbrev policyRequestsMayBeRedirected : Rule (PolicySent "policy requests may be redirected") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩, ⟨"29.512", "5.8"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := !x.isRequest && x.byNf && x.op.isSome && x.is (feature "ES3XX") && x.is "another instance has to take the request"
  demands x := x.status == 307 || x.status == 308
  respected := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [(feature "ES3XX", true), ("another instance has to take the request", true)] }
  broken := { sent := policyAnswer .read 500, told := [(feature "ES3XX", true), ("another instance has to take the request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyRequestsMayBeRedirected.watch : Watch policyRequestsMayBeRedirected where read := policyMessages "policy requests may be redirected"

/-- Without the feature ES3XX, no NF answers 307 or 308 to a request to read, update or delete a policy, nor to a notification. -/
abbrev redirectionNeedsItsFeature : Rule (PolicySent "redirection needs its feature") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.answersTo [.read, .update, .delete, .notifyUpdate, .notifyTermination] && x.byNf && x.isNot (feature "ES3XX")
  demands x := (x.status == 307 || x.status == 308) == false
  respected := { sent := policyAnswer .read 200 "{}", told := [(feature "ES3XX", false)] }
  broken := { sent := policyAnswer .read 308 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")], told := [(feature "ES3XX", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionNeedsItsFeature.watch : Watch redirectionNeedsItsFeature where read := policyMessages "redirection needs its feature"

/-- The Location header gives another URI than the one of the request; for a request to the PCF, one of the same resource. -/
def leadsElsewhere {a : String} (x : PolicySent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && (x.op.any fun o => o.isNotification || o.row.hasPath u.path)

/-- An answer 307 or 308 of an NF has a Location header. To a request to read, update or delete a policy, it gives another URI of the same resource, at another instance of the PCF or of its service; to a notification, the endpoint of another consumer instance. Only when an SCP leads to the same target over another SCP does 29.500 6.10.9.1 apply instead. -/
abbrev policyRedirectionGivesAnotherUri : Rule (PolicySent "policy redirection gives another uri") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := policySentElsewhere x && !x.opIn [.create]
  demands x := leadsElsewhere x
  respected := { sent := policyAnswer .update 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7/update")] }
  broken := { sent := policyAnswer .update 307 "" [("location", "https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7/update")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyRedirectionGivesAnotherUri.watch : Watch policyRedirectionGivesAnotherUri where read := policyMessages "policy redirection gives another uri"

/-- An answer 307 or 308 to a request to read, update or delete a policy, or to a notification, may have the header 3gpp-Sbi-Target-Nf-Id with the identity of the instance to which the request is sent. -/
abbrev newPolicyTargetMayBeNamed : Rule (PolicySent "new policy target may be named") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := policySentElsewhere x && !x.opIn [.create]
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7"), ("3gpp-sbi-target-nf-id", "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03")] }
  broken := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPolicyTargetMayBeNamed.watch : Watch newPolicyTargetMayBeNamed where read := policyMessages "new policy target may be named"

/-- The header 3gpp-Sbi-Target-Nf-Id of an answer 307 or 308 gives the identity of the instance to which the request is sent. -/
abbrev newPolicyTargetIsTrue : Rule (PolicySent "new policy target is true") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := policySentElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7"), ("3gpp-sbi-target-nf-id", "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03")] [.known "identity of the new target" "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03"] }
  broken := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7"), ("3gpp-sbi-target-nf-id", "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b04")] [.known "identity of the new target" "nfinst=5a1b2c3d-1111-4bc1-b9da-47c9c5d14b03"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPolicyTargetIsTrue.watch : Watch newPolicyTargetIsTrue where read := policyMessages "new policy target is true"

/-- An answer 307 or 308 to a request to read, update or delete a policy, or to a notification, may have a RedirectResponse as its body. An SCP may be the one that provides it. -/
abbrev redirectionMayHaveABody : Rule (PolicySent "redirection may have a body") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .may
  actors := ["SMF", "PCF", "SCP"]
  applies x := !x.isRequest && x.op.isSome && !x.opIn [.create] && (x.status == 307 || x.status == 308) && (x.byNf || x.sent.sender.kind == .scp && x.sent.originates)
  demands x := !x.sent.body.isEmpty && policyBook.fitsType "RedirectResponse" x.json
  respected := { sent := policyAnswer .read 307 "{\"cause\":\"SCP_REDIRECTION\"}" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  broken := { sent := policyAnswer .read 307 "" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionMayHaveABody.watch : Watch redirectionMayHaveABody where read := policyMessages "redirection may have a body"

/-- The body of an answer 307 or 308 of an NF to a request to read, update or delete a policy, or to a notification, if there is one, is a RedirectResponse. -/
abbrev bodyOfARedirectionHasItsType : Rule (PolicySent "body of a redirection has its type") where
  sources := [⟨"29.512", "5.3.3.3.1"⟩, ⟨"29.512", "5.3.3.4.2.2"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩, ⟨"29.512", "5.5.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := policySentElsewhere x && !x.opIn [.create] && !x.sent.body.isEmpty
  demands x := policyBook.fitsType "RedirectResponse" x.json
  respected := { sent := policyAnswer .read 307 "{\"cause\":\"SCP_REDIRECTION\"}" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  broken := { sent := policyAnswer .read 307 "{\"cause\":5}" [("location", "https://pcf2.example.com/npcf-smpolicycontrol/v1/sm-policies/p7")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfARedirectionHasItsType.watch : Watch bodyOfARedirectionHasItsType where read := policyMessages "body of a redirection has its type"

/-! ## Headers and media types -/

/-- The media type of the body of a message: Problem Details for an error, JSON otherwise. The ErrorReport in the answer 400 to an update of the policies is JSON. -/
def policyMediaType {a : String} (x : PolicySent a) : String := if x.status < 400 || (x.opIn [.notifyUpdate] && x.status == 400) then "application/json" else "application/problem+json"

/-- A body in the messages of the service is JSON with the Content-Type `application/json`. That of the problem details of an error has `application/problem+json`; the ErrorReport of an SMF is a data type of the service like the others. -/
abbrev policyBodiesHaveTheirMediaType : Rule (PolicySent "policy bodies have their media type") where
  sources := [⟨"29.512", "5.2.2.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.op.isSome && x.byNf && !x.sent.body.isEmpty && (x.status < 300 || 400 ≤ x.status)
  demands x := (x.header "content-type").map mediaTypeOf == some (policyMediaType x) && (Json.read x.sent.body).isSome
  respected := { sent := policyAnswer .update 400 "{\"cause\":\"ERROR_TRIGGER_EVENT\"}" }
  broken := { sent := { policyAsk .delete "{}" with request := { policyRequest .delete "{}" with headers := [("content-type", "text/plain")] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyBodiesHaveTheirMediaType.watch : Watch policyBodiesHaveTheirMediaType where read := policyMessages "policy bodies have their media type"

/-- When an error answer to a request of the service has details of the error in its body, these are a ProblemDetails object. An ErrorReport, in the answer 400 to an update of the policies, has them in its `error`. -/
abbrev problemDetailsExplainAnError : Rule (PolicySent "problem details explain an error") where
  sources := [⟨"29.512", "5.2.2.2"⟩, ⟨"29.512", "5.3.2.3.1"⟩, ⟨"29.512", "5.3.3.4.3.2"⟩, ⟨"29.512", "5.5.2.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.op.isSome && x.byNf && 400 ≤ x.status && !x.sent.body.isEmpty
  demands x := policyBook.fitsType (if x.opIn [.notifyUpdate] && x.status == 400 then "ErrorReport" else "ProblemDetails") x.json
  respected := { sent := policyAnswer .update 404 "{\"cause\":\"POLICY_ASSOCIATION_NOT_FOUND\"}" }
  broken := { sent := policyAnswer .update 404 "{\"cause\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def problemDetailsExplainAnError.watch : Watch problemDetailsExplainAnError where read := policyMessages "problem details explain an error"

/-- The SMF and the PCF support, in this API, the HTTP custom headers that 29.500 5.2.3.2 makes mandatory. `about`: the name of the header in lower case. -/
abbrev mandatoryCustomHeadersAreSupported : Rule (PolicyDeed "mandatory custom headers are supported") where
  sources := [⟨"29.512", "5.2.3.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports a custom header" && mandatoryCustomHeaders.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports a custom header", about := "3gpp-sbi-binding", done := true }
  broken := { nfType := "SMF", deed := "supports a custom header", about := "3gpp-sbi-callback", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryCustomHeadersAreSupported.watch : Watch mandatoryCustomHeadersAreSupported where read := policyDeeds "mandatory custom headers are supported"

/-- The SMF and the PCF may support, in this API, the HTTP custom headers of 29.500 5.2.3.3. `about`: the name of the header in lower case. -/
abbrev otherCustomHeadersMayBeSupported : Rule (PolicyDeed "other custom headers may be supported") where
  sources := [⟨"29.512", "5.2.3.1"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports a custom header" && optionalCustomHeaders.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports a custom header", about := "3gpp-sbi-max-rsp-time", done := true }
  broken := { nfType := "SMF", deed := "supports a custom header", about := "3gpp-sbi-max-rsp-time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCustomHeadersMayBeSupported.watch : Watch otherCustomHeadersMayBeSupported where read := policyDeeds "other custom headers may be supported"

/-- The header 3gpp-Sbi-Origination-Timestamp gives the date and time, with milliseconds, when the entity at the origin started the request, in the form of 29.502 6.1.2.3.2. -/
abbrev originationTimestampIsTheStartOfTheRequest : Rule (PolicySent "origination timestamp is the start of the request") where
  sources := [⟨"29.512", "5.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && x.byNf && x.op.isSome && (x.header "3gpp-sbi-origination-timestamp").isSome
  demands x := (x.header "3gpp-sbi-origination-timestamp").any fun v => senderTimestamp.accepts v && ((x.known "start of the request").isEmpty || (x.known "start of the request").contains v)
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")] [.known "start of the request" "Sun, 04 Aug 2019 08:49:37.845 GMT"] }
  broken := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37 GMT")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originationTimestampIsTheStartOfTheRequest.watch : Watch originationTimestampIsTheStartOfTheRequest where read := policyMessages "origination timestamp is the start of the request"

/-! ## What the service leaves to other clauses -/

/-- The clauses to which the service sends: the structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5), its transport (29.500 5.3), the standard headers (29.500 5.2.2), JSON (29.500 5.4), the handling of errors (29.500 5.2.4, 29.501 4.8), the negotiation of features (29.500 6.6). -/
def policyCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.3", "29.500 5.2.2", "29.500 5.4", "29.500 5.2.4", "29.501 4.8", "29.500 6.6"]

/-- The SMF and the PCF use this API as the common clauses say to which it sends (`policyCommonClauses`): the structure of the URIs and `{apiRoot}`, HTTP/2 and its transport, the standard headers, JSON, the handling of errors and the error answers, and the negotiation of features. -/
abbrev policyApiFollowsTheCommonClauses : Rule (PolicyDeed "policy api follows the common clauses") where
  sources := [⟨"29.512", "5.1"⟩, ⟨"29.512", "5.2.1"⟩, ⟨"29.512", "5.2.2.1"⟩, ⟨"29.512", "5.2.2.2"⟩, ⟨"29.512", "5.7.1"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "follows a common clause" && policyCommonClauses.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "follows a common clause", about := "29.500 5", done := true }
  broken := { nfType := "SMF", deed := "follows a common clause", about := "29.500 6.6", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyApiFollowsTheCommonClauses.watch : Watch policyApiFollowsTheCommonClauses where read := policyDeeds "policy api follows the common clauses"

/-! ## Security -/

/-- Before it uses the session policy control service, an SMF obtains an access token from the authorization server with the Access Token Request service of 29.510 5.4.2.2. -/
abbrev policyTokenIsObtainedFirst : Rule (PolicyDeed "policy token is obtained first") where
  sources := [⟨"29.512", "5.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "obtains an access token before it uses the service"
  demands x := x.done
  respected := { nfType := "SMF", deed := "obtains an access token before it uses the service", done := true }
  broken := { nfType := "SMF", deed := "obtains an access token before it uses the service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyTokenIsObtainedFirst.watch : Watch policyTokenIsObtainedFirst where read := policyDeeds "policy token is obtained first"

/-- How access to the service is authorized: each side of the sentence of 29.512 5.9, as a deed. -/
def authorizationDeeds : List String := ["authorizes the access to the service with OAuth 2.0", "uses the client credentials grant", "takes the NRF as authorization server"]

/-- Access to the service is authorized with OAuth 2.0, with the client credentials grant, and with the NRF as the authorization server (`authorizationDeeds`). -/
abbrev policyAccessIsAuthorized : Rule (PolicyDeed "policy access is authorized") where
  sources := [⟨"29.512", "5.9"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && authorizationDeeds.contains x.deed
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes the access to the service with OAuth 2.0", done := true }
  broken := { nfType := "SMF", deed := "takes the NRF as authorization server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyAccessIsAuthorized.watch : Watch policyAccessIsAuthorized where read := policyDeeds "policy access is authorized"

/-- The scope of an access token for this API is `npcf-smpolicycontrol`, for the entire API; there is no other scope for a resource or an operation. `known`: a scope that the SMF asks for, or that the PCF demands, for this API. -/
abbrev policyApiHasOneScope : Rule (PolicyDeed "policy api has one scope") where
  sources := [⟨"29.512", "5.9"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && ["asks for a scope of the API", "demands a scope of the API"].contains x.deed && x.done
  demands x := x.knows "scope" == ["npcf-smpolicycontrol"]
  respected := { nfType := "SMF", deed := "asks for a scope of the API", known := [("scope", "npcf-smpolicycontrol")], done := true }
  broken := { nfType := "PCF", deed := "demands a scope of the API", known := [("scope", "npcf-smpolicycontrol:sm-policies")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyApiHasOneScope.watch : Watch policyApiHasOneScope where read := policyDeeds "policy api has one scope"

end FiveG.SmPolicy
