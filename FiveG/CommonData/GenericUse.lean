import FiveG.CommonData.Readings

/-! What a node that receives a value of a type for generic usage takes from it: flags, changes, queries, templates, patterns, ranges, signalling counts (29.571 5.2.3, 5.2.4). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- A property is marked as required or not, and an NF as being at an unexpected status or not, according to what the sender means; to leave the flag out says no. -/
abbrev genericFlagsSayWhatIsMeant : Rule (CommonValue "generic flags say what is meant") where
  sources := [⟨"29.571", "5.2.4.20"⟩, ⟨"29.571", "5.2.4.29"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows genericFlags x).isEmpty
  demands x := saysWhatIsMeant genericFlags x
  respected := { type := "Property", value := readJson "{\"name\":\"n\",\"required\":true}", known := [("meaning of required", "the property is required")] }
  broken := { type := "Property", value := readJson "{\"name\":\"n\"}", known := [("meaning of required", "the property is required")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericFlagsSayWhatIsMeant.watch : Watch genericFlagsSayWhatIsMeant where read := commonValues "generic flags say what is meant"

/-- The receiver takes these flags for what they say, and a flag that is absent for no. -/
abbrev genericFlagsAreUnderstood : Rule (CommonConclusion "generic flags are understood") where
  sources := [⟨"29.571", "5.2.4.20"⟩, ⟨"29.571", "5.2.4.29"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows genericFlags x).isEmpty
  demands x := (readRows genericFlags x).all fun m => m.says = x.result
  respected := { type := "Property", value := readJson "{\"name\":\"n\"}", field := "required", result := "the property is not required" }
  broken := { type := "Property", value := readJson "{\"name\":\"n\"}", field := "required", result := "the property is required" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericFlagsAreUnderstood.watch : Watch genericFlagsAreUnderstood where read := commonConclusions "generic flags are understood"

/-- Who receives a change and the resource as it was finds what the operation makes of it, or that it cannot be made: what holds the target of an ADD is not there or its index is beyond the end of the array, nothing is at the place to remove, to replace or to move from, or the place to move to is inside the one moved. An empty path with ADD or REMOVE says that the whole resource was made or deleted. `result`: the resource as JSON, `no resource` or `error`. -/
abbrev changeIsReadWithItsOperation : Rule (CommonConclusion "change is read with its operation") where
  sources := [⟨"29.571", "5.2.3.3"⟩, ⟨"29.571", "5.2.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ChangeItem" ∧ x.field = "resource after"
  demands x := saysResource x.result (afterChange (((givenFor x.beside "resource before").map readJson).head?) x.value)
  respected := { type := "ChangeItem", value := readJson "{\"op\":\"ADD\",\"path\":\"/a/b\",\"newValue\":2}", field := "resource after", beside := [("resource before", "{\"q\":{\"bar\":2}}")], result := "error" }
  broken := { type := "ChangeItem", value := readJson "{\"op\":\"ADD\",\"path\":\"/a/b\",\"newValue\":2}", field := "resource after", beside := [("resource before", "{\"q\":{\"bar\":2}}")], result := "{\"q\":{\"bar\":2},\"a\":{\"b\":2}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeIsReadWithItsOperation.watch : Watch changeIsReadWithItsOperation where read := commonConclusions "change is read with its operation"

/-- The receiver of the changes of a resource understands each way to express them, such as the removal of an attribute or the replacement of the object that had it: it finds the resource that all the changes, one after the other, make of the one before. -/
abbrev everyWayToTellAChangeIsUnderstood : Rule (CommonConclusion "every way to tell a change is understood") where
  sources := [⟨"29.571", "5.2.4.9"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NotifyItem" && x.field == "resource after" && !(givenFor x.beside "resource before").isEmpty
  demands x := (givenFor x.beside "resource before").all fun b => saysResource x.result (afterChanges (readJson b) ((x.value.values "changes").flatMap Json.items))
  respected := { type := "NotifyItem", value := readJson "{\"resourceId\":\"https://a.org/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":{\"b\":1}}]}", field := "resource after", beside := [("resource before", "{\"a\":{\"b\":1,\"c\":2}}")], result := "{\"a\":{\"b\":1}}" }
  broken := { type := "NotifyItem", value := readJson "{\"resourceId\":\"https://a.org/r\",\"changes\":[{\"op\":\"REPLACE\",\"path\":\"/a\",\"newValue\":{\"b\":1}}]}", field := "resource after", beside := [("resource before", "{\"a\":{\"b\":1,\"c\":2}}")], result := "{\"a\":{\"b\":1,\"c\":2}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyWayToTellAChangeIsUnderstood.watch : Watch everyWayToTellAChangeIsUnderstood where read := commonConclusions "every way to tell a change is understood"

def queryTypes : List String := ["ComplexQuery", "Cnf", "Dnf", "CnfUnit", "DnfUnit", "Atom"]

/-- A query in conjunctive form holds when each of its units has an atom that holds; one in disjunctive form holds when all the atoms of one of its units hold. An atom holds when its parameter has its value, and the other way round when it is negated. A complex query has the form that the name of its attribute tells. `beside`: for a parameter and its value, whether it is so. -/
abbrev queryIsReadWithItsConnectives : Rule (CommonConclusion "query is read with its connectives") where
  sources := [⟨"29.571", "5.2.4.10"⟩, ⟨"29.571", "5.2.4.11"⟩, ⟨"29.571", "5.2.4.12"⟩, ⟨"29.571", "5.2.4.13"⟩, ⟨"29.571", "5.2.4.14"⟩, ⟨"29.571", "5.2.4.15"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := queryTypes.contains x.type && x.field == "holds" && (queryHolds x.beside x.type x.value).isSome
  demands x := queryHolds x.beside x.type x.value = some (x.result == "true")
  respected := { type := "ComplexQuery", value := readJson "{\"cnfUnits\":[{\"cnfUnit\":[{\"attr\":\"nf-type\",\"value\":\"AMF\"},{\"attr\":\"nf-type\",\"value\":\"SMF\"}]},{\"cnfUnit\":[{\"attr\":\"dnn\",\"value\":\"ims\",\"negative\":true}]}]}", field := "holds", beside := [("nf-type=AMF", "false"), ("nf-type=SMF", "true"), ("dnn=ims", "false")], result := "true" }
  broken := { type := "ComplexQuery", value := readJson "{\"cnfUnits\":[{\"cnfUnit\":[{\"attr\":\"nf-type\",\"value\":\"AMF\"},{\"attr\":\"nf-type\",\"value\":\"SMF\"}]},{\"cnfUnit\":[{\"attr\":\"dnn\",\"value\":\"ims\",\"negative\":true}]}]}", field := "holds", beside := [("nf-type=AMF", "false"), ("nf-type=SMF", "true"), ("dnn=ims", "false")], result := "false" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def queryIsReadWithItsConnectives.watch : Watch queryIsReadWithItsConnectives where read := commonConclusions "query is read with its connectives"

/-- A client that does not understand the method of a template uses GET. -/
abbrev unknownMethodIsTakenForGet : Rule (CommonConclusion "unknown method is taken for get") where
  sources := [⟨"29.571", "5.2.4.19"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.type = "HalTemplate" ∧ x.field = "method" ∧ ("the method is understood", "false") ∈ x.beside
  demands x := x.result = "GET"
  respected := { type := "HalTemplate", value := readJson "{\"method\":\"QUERY\"}", field := "method", beside := [("the method is understood", "false")], result := "GET" }
  broken := { type := "HalTemplate", value := readJson "{\"method\":\"QUERY\"}", field := "method", beside := [("the method is understood", "false")], result := "QUERY" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownMethodIsTakenForGet.watch : Watch unknownMethodIsTakenForGet where read := commonConclusions "unknown method is taken for get"

/-- A client that follows the link of a template should use the method of the template, when it understands it. -/
abbrev methodOfTheTemplateShouldBeUsed : Rule (CommonConclusion "method of the template should be used") where
  sources := [⟨"29.571", "5.2.4.19"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.type = "HalTemplate" ∧ x.field = "method" ∧ ("the method is understood", "true") ∈ x.beside
  demands x := x.result = textIn x.value "method"
  respected := { type := "HalTemplate", value := readJson "{\"method\":\"PUT\"}", field := "method", beside := [("the method is understood", "true")], result := "PUT" }
  broken := { type := "HalTemplate", value := readJson "{\"method\":\"PUT\"}", field := "method", beside := [("the method is understood", "true")], result := "POST" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def methodOfTheTemplateShouldBeUsed.watch : Watch methodOfTheTemplateShouldBeUsed where read := commonConclusions "method of the template should be used"

/-- The request that follows a template should have the media type of the template; without one, or with one that the client does not recognize, it should have application/json. -/
abbrev mediaTypeOfTheTemplateShouldBeUsed : Rule (CommonConclusion "media type of the template should be used") where
  sources := [⟨"29.571", "5.2.4.19"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.type = "HalTemplate" ∧ x.field = "contentType"
  demands x := x.result = (if x.value.has "contentType" && !x.beside.contains ("the media type is recognized", "false") then textIn x.value "contentType" else "application/json")
  respected := { type := "HalTemplate", value := readJson "{\"method\":\"POST\"}", field := "contentType", result := "application/json" }
  broken := { type := "HalTemplate", value := readJson "{\"method\":\"POST\"}", field := "contentType", result := "text/plain" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaTypeOfTheTemplateShouldBeUsed.watch : Watch mediaTypeOfTheTemplateShouldBeUsed where read := commonConclusions "media type of the template should be used"

/-- The body of the request that follows a template should have the properties of the template; in a JSON body they are attributes of its object. `result`: the JSON body. -/
abbrev propertiesOfTheTemplateShouldBeSent : Rule (CommonConclusion "properties of the template should be sent") where
  sources := [⟨"29.571", "5.2.4.19"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.type == "HalTemplate" && x.field == "body" && x.value.has "properties" && ["", "application/json"].contains (textIn x.value "contentType")
  demands x := ((x.value.values "properties").flatMap Json.items).all fun p => (readJson x.result).has (textIn p "name")
  respected := { type := "HalTemplate", value := readJson "{\"method\":\"POST\",\"properties\":[{\"name\":\"ueId\"},{\"name\":\"dnn\"}]}", field := "body", result := "{\"ueId\":\"imsi-123456\",\"dnn\":\"ims\"}" }
  broken := { type := "HalTemplate", value := readJson "{\"method\":\"POST\",\"properties\":[{\"name\":\"ueId\"},{\"name\":\"dnn\"}]}", field := "body", result := "{\"ueId\":\"imsi-123456\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def propertiesOfTheTemplateShouldBeSent.watch : Watch propertiesOfTheTemplateShouldBeSent where read := commonConclusions "properties of the template should be sent"

/-- A text matches a rule when it meets all the conditions of the rule, each with its operator: the same text, any text, a beginning, an end or a part of it, or the contrary of one of the last three. The case of the letters of an FQDN does not count. `beside`: the text. -/
abbrev textIsMatchedByEveryCondition : Rule (CommonConclusion "text is matched by every condition") where
  sources := [⟨"29.571", "5.2.3.6"⟩, ⟨"29.571", "5.2.4.23"⟩, ⟨"29.571", "5.2.4.24"⟩, ⟨"29.571", "5.2.4.25"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.field == "matches" && (givenFor x.beside "text").any fun t => let l := verdictsOn x.type x.value t; !l.isEmpty && l.all Option.isSome
  demands x := (givenFor x.beside "text").all fun t => x.result = (if (verdictsOn x.type x.value t).all (· == some true) then "yes" else "no")
  respected := { type := "FqdnPatternMatchingRule", value := readJson "{\"stringMatchingRule\":{\"stringMatchingConditions\":[{\"matchingString\":\"smartmeter-\",\"matchingOperator\":\"STARTS_WITH\"},{\"matchingString\":\".company.com\",\"matchingOperator\":\"ENDS_WITH\"}]}}", field := "matches", beside := [("text", "SmartMeter-01.company.com")], result := "yes" }
  broken := { type := "FqdnPatternMatchingRule", value := readJson "{\"stringMatchingRule\":{\"stringMatchingConditions\":[{\"matchingString\":\"smartmeter-\",\"matchingOperator\":\"STARTS_WITH\"},{\"matchingString\":\".company.com\",\"matchingOperator\":\"ENDS_WITH\"}]}}", field := "matches", beside := [("text", "smartmeter-01.company.se")], result := "yes" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def textIsMatchedByEveryCondition.watch : Watch textIsMatchedByEveryCondition where read := commonConclusions "text is matched by every condition"

/-- A value is in a range when it is its start, its end or between them. A range of IPv6 networks has all the addresses of its first network and of its last one. `beside`: an address, a network or an SD. -/
abbrev rangeGoesFromItsStartToItsEnd : Rule (CommonConclusion "range goes from its start to its end") where
  sources := [⟨"29.571", "5.2.4.26"⟩, ⟨"29.571", "5.2.4.27"⟩, ⟨"29.571", "5.2.4.28"⟩, ⟨"29.571", "5.4.4.67"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.field == "contains" && (givenFor x.beside "value").any fun t => (isInRange x.type x.value t).isSome
  demands x := (givenFor x.beside "value").all fun t => isInRange x.type x.value t = some (x.result == "yes")
  respected := { type := "Ipv6PrefixRange", value := readJson "{\"start\":\"240e:6a::/32\",\"end\":\"250e:6a::/32\"}", field := "contains", beside := [("value", "250e:6a:ffff::1")], result := "yes" }
  broken := { type := "Ipv6PrefixRange", value := readJson "{\"start\":\"240e:6a::/32\",\"end\":\"250e:6a::/32\"}", field := "contains", beside := [("value", "250e:6a:ffff::1")], result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangeGoesFromItsStartToItsEnd.watch : Watch rangeGoesFromItsStartToItsEnd where read := commonConclusions "range goes from its start to its end"

/-- From the counts of a service instance, the requests that failed are those left without response and those rejected, together; the requests that succeeded are all those received less the ones that failed. -/
abbrev failedRequestsAreThoseRejectedOrLeft : Rule (CommonConclusion "failed requests are those rejected or left") where
  sources := [⟨"29.571", "5.2.4.31"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NfSignallingInfoPerService" && ["failed requests", "successful requests"].contains x.field && ["numOfReq", "numOfReqUnresp", "numOfReqReject"].all x.value.has
  demands x := let failed := numberOf (textIn x.value "numOfReqUnresp") + numberOf (textIn x.value "numOfReqReject"); numberOf x.result + (if x.field = "successful requests" then failed else 0) = (if x.field = "successful requests" then numberOf (textIn x.value "numOfReq") else failed)
  respected := { type := "NfSignallingInfoPerService", value := readJson "{\"nfServiceInstanceId\":\"s\",\"serviceName\":\"nsmf-pdusession\",\"numOfReq\":10,\"numOfReqUnresp\":2,\"numOfReqReject\":1}", field := "successful requests", result := "7" }
  broken := { type := "NfSignallingInfoPerService", value := readJson "{\"nfServiceInstanceId\":\"s\",\"serviceName\":\"nsmf-pdusession\",\"numOfReq\":10,\"numOfReqUnresp\":2,\"numOfReqReject\":1}", field := "successful requests", result := "10" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRequestsAreThoseRejectedOrLeft.watch : Watch failedRequestsAreThoseRejectedOrLeft where read := commonConclusions "failed requests are those rejected or left"

/-- A node that receives a patch or a change with null as the new value accepts this value as it does another one. -/
abbrev nullIsAcceptedAsNewValue : Rule (CommonConclusion "null is accepted as new value") where
  sources := [⟨"29.571", "5.2.4.3"⟩, ⟨"29.571", "5.2.4.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["PatchItem", "ChangeItem"].contains x.type && x.field == "null is allowed as the new value" && (x.value.values "value" ++ x.value.values "newValue").any (fitsType "NullValue")
  demands x := x.result = "yes"
  respected := { type := "PatchItem", value := readJson "{\"op\":\"replace\",\"path\":\"/a\",\"value\":null}", field := "null is allowed as the new value", result := "yes" }
  broken := { type := "PatchItem", value := readJson "{\"op\":\"replace\",\"path\":\"/a\",\"value\":null}", field := "null is allowed as the new value", result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullIsAcceptedAsNewValue.watch : Watch nullIsAcceptedAsNewValue where read := commonConclusions "null is accepted as new value"

end FiveG.CommonData
