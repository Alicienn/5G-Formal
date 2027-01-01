import FiveG.CommonData.Readings

/-! Rules on single sentences of 29.571 that the other files of this folder do not state. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- The value of a property, when it is there, is a text that can be read as JSON. The attribute is a string in any case, so what is asked is that this string be itself JSON (problem 29.571/69). -/
abbrev propertyValueIsJson : Rule (CommonValue "value of a property is json") where
  sources := [⟨"29.571", "5.2.4.20"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "Property" ∧ x.value.has "value" = true
  demands x := (Json.read (ascii (x.text "value"))).isSome = true
  respected := { type := "Property", value := readJson "{\"name\":\"n\",\"value\":\"{\\\"a\\\":[1,true]}\"}" }
  broken := { type := "Property", value := readJson "{\"name\":\"n\",\"value\":\"{a:[1,true]\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def propertyValueIsJson.watch : Watch propertyValueIsJson where read := commonValues "value of a property is json"

/-- Whoever applies a default QoS that has `priorityLevel` uses this priority level for the 5QI, and not the one that is standardized or configured for it. `beside`: this other one, as "priority level of the 5QI". -/
abbrev givenPriorityLevelOverrides : Rule (CommonConclusion "priority level of the default qos") where
  sources := [⟨"29.571", "5.4.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "SubscribedDefaultQos" ∧ x.field = "priority level" ∧ x.value.has "priorityLevel" = true
  demands x := ((x.value.values "priorityLevel").filterMap Json.integer?).any fun n => x.result == toString n
  respected := { type := "SubscribedDefaultQos", value := readJson "{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"},\"priorityLevel\":70}", field := "priority level", beside := [("priority level of the 5QI", "90")], result := "70" }
  broken := { type := "SubscribedDefaultQos", value := readJson "{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"},\"priorityLevel\":70}", field := "priority level", beside := [("priority level of the 5QI", "90")], result := "90" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givenPriorityLevelOverrides.watch : Watch givenPriorityLevelOverrides where read := commonConclusions "priority level of the default qos"

def clauseValuesSubject : Subject where
  title := "Common data: value of a property and priority level (29.571 5.2.4.20, 5.4.4.1)"
  members := [⟨propertyValueIsJson.watch⟩, ⟨givenPriorityLevelOverrides.watch⟩]
  scenario := courseOfValue 1 propertyValueIsJson.respected ++ courseOfConclusion 2 givenPriorityLevelOverrides.respected
  together := Or.inr (by decide +kernel)

end FiveG.CommonData
