import FiveG.CommonData.Readings

/-! The simple common data types and the enumerations: what their values are, and what each value means (29.571 5.2.2, 5.2.3, 5.3.2, 5.3.3, 5.4.2, 5.4.3). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- A value of a simple type for generic usage has the form of its type: number with its range, or string with its pattern and its length (`genericSimpleTypes`). An IPv6 address is in the one form of RFC 5952 clause 4 and never has an IPv4 address in it; a mask has its length behind the slash; a time zone may end with +1 or +2 for daylight saving time. -/
abbrev genericSimpleValuesHaveTheirForm : Rule (CommonValue "generic simple values have their form") where
  sources := [⟨"29.571", "5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := genericSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "Ipv6Addr", value := readJson "\"2001:db8::1\"" }
  broken := { type := "Ipv6Addr", value := readJson "\"::ffff:192.0.2.1\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericSimpleValuesHaveTheirForm.watch : Watch genericSimpleValuesHaveTheirForm where read := commonValues "generic simple values have their form"

/-- A NullValue is null. A LinksValueSchema is one link, or an array of one link or more. -/
abbrev nullAndLinksHaveTheirForm : Rule (CommonValue "null and links have their form") where
  sources := [⟨"29.571", "5.2.3.5"⟩, ⟨"29.571", "5.2.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullAndLinks.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "LinksValueSchema", value := readJson "[{\"href\":\"https://a.org/x\"}]" }
  broken := { type := "LinksValueSchema", value := readJson "[]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullAndLinksHaveTheirForm.watch : Watch nullAndLinksHaveTheirForm where read := commonValues "null and links have their form"

/-- A value of a simple type for identities and numbers has the form of its type (`identitySimpleTypes`): a DNN is made of labels with dots between them, a GPSI is an External Identifier or an MSISDN, a SUPI an IMSI, a network specific identifier, a GCI or a GLI, an NF instance is a UUID of version 4, a group service is one of the three defined or above 1000. -/
abbrev identitySimpleValuesHaveTheirForm : Rule (CommonValue "identity simple values have their form") where
  sources := [⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := identitySimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "Gpsi", value := readJson "\"msisdn-33612345678\"" }
  broken := { type := "Gpsi", value := readJson "\"33612345678\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitySimpleValuesHaveTheirForm.watch : Watch identitySimpleValuesHaveTheirForm where read := commonValues "identity simple values have their form"

/-- A value of a simple type about the 5G network has the form of its type: range, pattern and number of digits (`networkSimpleTypes`). -/
abbrev networkSimpleValuesHaveTheirForm : Rule (CommonValue "network simple values have their form") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := networkSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "Tac", value := readJson "\"63F84B\"" }
  broken := { type := "Tac", value := readJson "\"63F84\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkSimpleValuesHaveTheirForm.watch : Watch networkSimpleValuesHaveTheirForm where read := commonValues "network simple values have their form"

/-- An S-NSSAI, a PLMN or a PLMN with a network identifier that is turned into a text, for the key of a map, has the form of this text: the SST in decimal digits with the SD behind a hyphen if there is one; MCC, MNC and, for the third one, 11 digits of NID, with hyphens between them. -/
abbrev objectsInKeysHaveTheirForm : Rule (CommonValue "objects in keys have their form") where
  sources := [⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.3"⟩, ⟨"29.571", "5.4.4.33"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := objectsAsText.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "Snssai as text", value := readJson "\"255-19CDE0\"" }
  broken := { type := "Snssai as text", value := readJson "\"0255-19CDE0\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def objectsInKeysHaveTheirForm.watch : Watch objectsInKeysHaveTheirForm where read := commonValues "objects in keys have their form"

/-- The text that stands for an S-NSSAI, a PLMN or a PLMN with a network identifier is made of the values of this very object, in the order of its pattern. `known`: the object. -/
abbrev keysNameTheirObject : Rule (CommonValue "keys name their object") where
  sources := [⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.3"⟩, ⟨"29.571", "5.4.4.33"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := objectsAsText.any (·.1 == x.type) && !(x.knows "object").isEmpty
  demands x := (x.knows "object").all fun o => sameText x.text (objectText (readJson o))
  respected := { type := "Snssai as text", value := readJson "\"1-0000ab\"", known := [("object", "{\"sst\":1,\"sd\":\"0000AB\"}")] }
  broken := { type := "Snssai as text", value := readJson "\"1\"", known := [("object", "{\"sst\":1,\"sd\":\"0000AB\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysNameTheirObject.watch : Watch keysNameTheirObject where read := commonValues "keys name their object"

/-- A value of a simple type whose name ends with Rm has the form of the type that it repeats, or is null (`nullableSimpleTypes`). -/
abbrev nullableSimpleValuesHaveTheirForm : Rule (CommonValue "nullable simple values have their form") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableSimpleTypes.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "UintegerRm", value := readJson "3" }
  broken := { type := "UintegerRm", value := readJson "-3" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullableSimpleValuesHaveTheirForm.watch : Watch nullableSimpleValuesHaveTheirForm where read := commonValues "nullable simple values have their form"

/-- A value of an enumeration whose name ends with Rm is a value of the enumeration that it repeats, or null (`nullableEnumerations`). -/
abbrev nullableEnumerationsHaveTheirForm : Rule (CommonValue "nullable enumerations have their form") where
  sources := [⟨"29.571", "5.4.3.10"⟩, ⟨"29.571", "5.4.3.11"⟩, ⟨"29.571", "5.4.3.12"⟩, ⟨"29.571", "5.4.3.13"⟩, ⟨"29.571", "5.4.3.14"⟩, ⟨"29.571", "5.4.3.15"⟩, ⟨"29.571", "5.4.3.17"⟩, ⟨"29.571", "5.4.3.18"⟩,
    ⟨"29.571", "5.4.3.19"⟩, ⟨"29.571", "5.4.3.22"⟩, ⟨"29.571", "5.4.3.24"⟩, ⟨"29.571", "5.4.3.26"⟩, ⟨"29.571", "5.4.3.30"⟩, ⟨"29.571", "5.4.3.34"⟩, ⟨"29.571", "5.4.3.40"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableEnumerations.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "AccessTypeRm", value := readJson "\"3GPP_ACCESS\"" }
  broken := { type := "AccessTypeRm", value := readJson "\"5G\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullableEnumerationsHaveTheirForm.watch : Watch nullableEnumerationsHaveTheirForm where read := commonValues "nullable enumerations have their form"

/-- A value of a structured type whose name ends with Rm is an object as the type that it repeats defines it, or null (`nullableObjects`). -/
abbrev nullableObjectsHaveTheirForm : Rule (CommonValue "nullable objects have their form") where
  sources := [⟨"29.571", "5.2.4.7"⟩, ⟨"29.571", "5.3.4.3"⟩, ⟨"29.571", "5.4.4.19"⟩, ⟨"29.571", "5.4.4.20"⟩, ⟨"29.571", "5.4.4.21"⟩, ⟨"29.571", "5.4.4.22"⟩, ⟨"29.571", "5.4.4.23"⟩, ⟨"29.571", "5.4.4.24"⟩,
    ⟨"29.571", "5.4.4.25"⟩, ⟨"29.571", "5.4.4.26"⟩, ⟨"29.571", "5.4.4.30"⟩, ⟨"29.571", "5.4.4.34"⟩, ⟨"29.571", "5.4.4.37"⟩, ⟨"29.571", "5.4.4.42"⟩, ⟨"29.571", "5.4.4.44"⟩, ⟨"29.571", "5.4.4.46"⟩,
    ⟨"29.571", "5.4.4.61"⟩, ⟨"29.571", "5.4.4.63"⟩, ⟨"29.571", "5.4.4.65"⟩, ⟨"29.571", "5.4.4.70"⟩, ⟨"29.571", "5.4.4.75"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableObjects.any (·.1 == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "TaiRm", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}" }
  broken := { type := "TaiRm", value := readJson "{\"tac\":\"4305\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullableObjectsHaveTheirForm.watch : Watch nullableObjectsHaveTheirForm where read := commonValues "nullable objects have their form"

/-- A sender may give null for a value of these types, where the type that they repeat does not allow it (`nullableSimpleTypes`). -/
abbrev nullMayStandForSimpleValues : Rule (CommonValue "null may stand for simple values") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableSimpleTypes.any (·.1 == x.type)
  demands x := fitsType "NullValue" x.value
  respected := { type := "UintegerRm", value := readJson "null" }
  broken := { type := "UintegerRm", value := readJson "3" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMayStandForSimpleValues.watch : Watch nullMayStandForSimpleValues where read := commonValues "null may stand for simple values"

/-- A sender may give null for a value of these types, where the type that they repeat does not allow it (`nullableEnumerations`). -/
abbrev nullMayStandForEnumeratedValues : Rule (CommonValue "null may stand for enumerated values") where
  sources := [⟨"29.571", "5.4.3.10"⟩, ⟨"29.571", "5.4.3.11"⟩, ⟨"29.571", "5.4.3.12"⟩, ⟨"29.571", "5.4.3.13"⟩, ⟨"29.571", "5.4.3.14"⟩, ⟨"29.571", "5.4.3.15"⟩, ⟨"29.571", "5.4.3.17"⟩, ⟨"29.571", "5.4.3.18"⟩,
    ⟨"29.571", "5.4.3.19"⟩, ⟨"29.571", "5.4.3.22"⟩, ⟨"29.571", "5.4.3.24"⟩, ⟨"29.571", "5.4.3.26"⟩, ⟨"29.571", "5.4.3.30"⟩, ⟨"29.571", "5.4.3.34"⟩, ⟨"29.571", "5.4.3.40"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableEnumerations.any (·.1 == x.type)
  demands x := fitsType "NullValue" x.value
  respected := { type := "AccessTypeRm", value := readJson "null" }
  broken := { type := "AccessTypeRm", value := readJson "\"3GPP_ACCESS\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMayStandForEnumeratedValues.watch : Watch nullMayStandForEnumeratedValues where read := commonValues "null may stand for enumerated values"

/-- A sender may give null for a value of these types, where the type that they repeat does not allow it (`nullableObjects`). -/
abbrev nullMayStandForObjects : Rule (CommonValue "null may stand for objects") where
  sources := [⟨"29.571", "5.2.4.7"⟩, ⟨"29.571", "5.3.4.3"⟩, ⟨"29.571", "5.4.4.19"⟩, ⟨"29.571", "5.4.4.20"⟩, ⟨"29.571", "5.4.4.21"⟩, ⟨"29.571", "5.4.4.22"⟩, ⟨"29.571", "5.4.4.23"⟩, ⟨"29.571", "5.4.4.24"⟩,
    ⟨"29.571", "5.4.4.25"⟩, ⟨"29.571", "5.4.4.26"⟩, ⟨"29.571", "5.4.4.30"⟩, ⟨"29.571", "5.4.4.34"⟩, ⟨"29.571", "5.4.4.37"⟩, ⟨"29.571", "5.4.4.42"⟩, ⟨"29.571", "5.4.4.44"⟩, ⟨"29.571", "5.4.4.46"⟩,
    ⟨"29.571", "5.4.4.61"⟩, ⟨"29.571", "5.4.4.63"⟩, ⟨"29.571", "5.4.4.65"⟩, ⟨"29.571", "5.4.4.70"⟩, ⟨"29.571", "5.4.4.75"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := nullableObjects.any (·.1 == x.type)
  demands x := fitsType "NullValue" x.value
  respected := { type := "TaiRm", value := readJson "null" }
  broken := { type := "TaiRm", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullMayStandForObjects.watch : Watch nullMayStandForObjects where read := commonValues "null may stand for objects"

/-- A value of an enumeration about operations, schemes, methods, matching and packet inspection is one of those that its table defines (`genericEnumerations`). -/
abbrev genericEnumerationsHaveOneOfTheirValues : Rule (CommonValue "generic enumerations have one of their values") where
  sources := [⟨"29.571", "5.2.3.1"⟩, ⟨"29.571", "5.2.3.2"⟩, ⟨"29.571", "5.2.3.3"⟩, ⟨"29.571", "5.2.3.4"⟩, ⟨"29.571", "5.2.3.6"⟩, ⟨"29.571", "5.2.3.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := genericEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "MatchingOperator", value := readJson "\"ENDS_WITH\"" }
  broken := { type := "MatchingOperator", value := readJson "\"ENDS_WITH_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericEnumerationsHaveOneOfTheirValues.watch : Watch genericEnumerationsHaveOneOfTheirValues where read := commonValues "generic enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about operations, schemes, methods, matching and packet inspection (`genericEnumerations`). `known`: the meaning. -/
abbrev genericValuesSayWhatIsMeant : Rule (CommonValue "generic values say what is meant") where
  sources := [⟨"29.571", "5.2.3.1"⟩, ⟨"29.571", "5.2.3.2"⟩, ⟨"29.571", "5.2.3.3"⟩, ⟨"29.571", "5.2.3.4"⟩, ⟨"29.571", "5.2.3.6"⟩, ⟨"29.571", "5.2.3.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf genericEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf genericEnumerations) x
  respected := { type := "MatchingOperator", value := readJson "\"ENDS_WITH\"", known := [("meaning", "the text ends with the one given")] }
  broken := { type := "MatchingOperator", value := readJson "\"CONTAINS\"", known := [("meaning", "the text ends with the one given")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericValuesSayWhatIsMeant.watch : Watch genericValuesSayWhatIsMeant where read := commonValues "generic values say what is meant"

/-- The receiver takes a value about operations, schemes, methods, matching and packet inspection for what its table says that it means (`genericEnumerations`). -/
abbrev genericValuesAreUnderstood : Rule (CommonConclusion "generic values are understood") where
  sources := [⟨"29.571", "5.2.3.1"⟩, ⟨"29.571", "5.2.3.2"⟩, ⟨"29.571", "5.2.3.3"⟩, ⟨"29.571", "5.2.3.4"⟩, ⟨"29.571", "5.2.3.6"⟩, ⟨"29.571", "5.2.3.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf genericEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf genericEnumerations) x).all fun m => m.says = x.result
  respected := { type := "MatchingOperator", value := readJson "\"ENDS_WITH\"", result := "the text ends with the one given" }
  broken := { type := "MatchingOperator", value := readJson "\"ENDS_WITH\"", result := "the text has the one given in it" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def genericValuesAreUnderstood.watch : Watch genericValuesAreUnderstood where read := commonConclusions "generic values are understood"

/-- A value of an enumeration about accesses, radio technologies, core networks and PDU sessions is one of those that its table defines (`accessEnumerations`). -/
abbrev accessEnumerationsHaveOneOfTheirValues : Rule (CommonValue "access enumerations have one of their values") where
  sources := [⟨"29.571", "5.4.3.1"⟩, ⟨"29.571", "5.4.3.2"⟩, ⟨"29.571", "5.4.3.3"⟩, ⟨"29.571", "5.4.3.6"⟩, ⟨"29.571", "5.4.3.7"⟩, ⟨"29.571", "5.4.3.8"⟩, ⟨"29.571", "5.4.3.9"⟩, ⟨"29.571", "5.4.3.33"⟩,
    ⟨"29.571", "5.4.3.38"⟩, ⟨"29.571", "5.4.3.39"⟩, ⟨"29.571", "5.4.3.45"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := accessEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "RatType", value := readJson "\"NR_LEO\"" }
  broken := { type := "RatType", value := readJson "\"NR_LEO_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessEnumerationsHaveOneOfTheirValues.watch : Watch accessEnumerationsHaveOneOfTheirValues where read := commonValues "access enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about accesses, radio technologies, core networks and PDU sessions (`accessEnumerations`). `known`: the meaning. -/
abbrev accessValuesSayWhatIsMeant : Rule (CommonValue "access values say what is meant") where
  sources := [⟨"29.571", "5.4.3.1"⟩, ⟨"29.571", "5.4.3.2"⟩, ⟨"29.571", "5.4.3.3"⟩, ⟨"29.571", "5.4.3.6"⟩, ⟨"29.571", "5.4.3.7"⟩, ⟨"29.571", "5.4.3.8"⟩, ⟨"29.571", "5.4.3.9"⟩, ⟨"29.571", "5.4.3.33"⟩,
    ⟨"29.571", "5.4.3.38"⟩, ⟨"29.571", "5.4.3.39"⟩, ⟨"29.571", "5.4.3.45"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf accessEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf accessEnumerations) x
  respected := { type := "RatType", value := readJson "\"NR_LEO\"", known := [("meaning", "NR by a LEO satellite")] }
  broken := { type := "RatType", value := readJson "\"NR\"", known := [("meaning", "NR by a LEO satellite")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessValuesSayWhatIsMeant.watch : Watch accessValuesSayWhatIsMeant where read := commonValues "access values say what is meant"

/-- The receiver takes a value about accesses, radio technologies, core networks and PDU sessions for what its table says that it means (`accessEnumerations`). -/
abbrev accessValuesAreUnderstood : Rule (CommonConclusion "access values are understood") where
  sources := [⟨"29.571", "5.4.3.1"⟩, ⟨"29.571", "5.4.3.2"⟩, ⟨"29.571", "5.4.3.3"⟩, ⟨"29.571", "5.4.3.6"⟩, ⟨"29.571", "5.4.3.7"⟩, ⟨"29.571", "5.4.3.8"⟩, ⟨"29.571", "5.4.3.9"⟩, ⟨"29.571", "5.4.3.33"⟩,
    ⟨"29.571", "5.4.3.38"⟩, ⟨"29.571", "5.4.3.39"⟩, ⟨"29.571", "5.4.3.45"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf accessEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf accessEnumerations) x).all fun m => m.says = x.result
  respected := { type := "RatType", value := readJson "\"NR_LEO\"", result := "NR by a LEO satellite" }
  broken := { type := "RatType", value := readJson "\"NR_LEO\"", result := "NR" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessValuesAreUnderstood.watch : Watch accessValuesAreUnderstood where read := commonConclusions "access values are understood"

/-- A value of an enumeration about the state and the authorizations of a UE, security, slices, and notifications is one of those that its table defines (`serviceEnumerations`). -/
abbrev serviceEnumerationsHaveOneOfTheirValues : Rule (CommonValue "service enumerations have one of their values") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩, ⟨"29.571", "5.4.3.20"⟩, ⟨"29.571", "5.4.3.21"⟩, ⟨"29.571", "5.4.3.23"⟩, ⟨"29.571", "5.4.3.25"⟩, ⟨"29.571", "5.4.3.27"⟩, ⟨"29.571", "5.4.3.28"⟩,
    ⟨"29.571", "5.4.3.29"⟩, ⟨"29.571", "5.4.3.32"⟩, ⟨"29.571", "5.4.3.37"⟩, ⟨"29.571", "5.4.3.41"⟩, ⟨"29.571", "5.4.3.42"⟩, ⟨"29.571", "5.4.3.43"⟩, ⟨"29.571", "5.4.3.44"⟩, ⟨"29.571", "5.4.3.46"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := serviceEnumerations.any (·.name == x.type)
  demands x := fitsType x.type x.value
  respected := { type := "PresenceState", value := readJson "\"INACTIVE\"" }
  broken := { type := "PresenceState", value := readJson "\"INACTIVE_\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceEnumerationsHaveOneOfTheirValues.watch : Watch serviceEnumerationsHaveOneOfTheirValues where read := commonValues "service enumerations have one of their values"

/-- The sender takes the value that means what it wants to say, among those about the state and the authorizations of a UE, security, slices, and notifications (`serviceEnumerations`). `known`: the meaning. -/
abbrev serviceValuesSayWhatIsMeant : Rule (CommonValue "service values say what is meant") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩, ⟨"29.571", "5.4.3.20"⟩, ⟨"29.571", "5.4.3.21"⟩, ⟨"29.571", "5.4.3.23"⟩, ⟨"29.571", "5.4.3.25"⟩, ⟨"29.571", "5.4.3.27"⟩, ⟨"29.571", "5.4.3.28"⟩,
    ⟨"29.571", "5.4.3.29"⟩, ⟨"29.571", "5.4.3.32"⟩, ⟨"29.571", "5.4.3.37"⟩, ⟨"29.571", "5.4.3.41"⟩, ⟨"29.571", "5.4.3.42"⟩, ⟨"29.571", "5.4.3.43"⟩, ⟨"29.571", "5.4.3.44"⟩, ⟨"29.571", "5.4.3.46"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (meaningsOf serviceEnumerations) x).isEmpty
  demands x := saysWhatIsMeant (meaningsOf serviceEnumerations) x
  respected := { type := "PresenceState", value := readJson "\"INACTIVE\"", known := [("meaning", "the area is not active in the serving node")] }
  broken := { type := "PresenceState", value := readJson "\"UNKNOWN\"", known := [("meaning", "the area is not active in the serving node")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceValuesSayWhatIsMeant.watch : Watch serviceValuesSayWhatIsMeant where read := commonValues "service values say what is meant"

/-- The receiver takes a value about the state and the authorizations of a UE, security, slices, and notifications for what its table says that it means (`serviceEnumerations`). -/
abbrev serviceValuesAreUnderstood : Rule (CommonConclusion "service values are understood") where
  sources := [⟨"29.571", "5.4.3.4"⟩, ⟨"29.571", "5.4.3.5"⟩, ⟨"29.571", "5.4.3.20"⟩, ⟨"29.571", "5.4.3.21"⟩, ⟨"29.571", "5.4.3.23"⟩, ⟨"29.571", "5.4.3.25"⟩, ⟨"29.571", "5.4.3.27"⟩, ⟨"29.571", "5.4.3.28"⟩,
    ⟨"29.571", "5.4.3.29"⟩, ⟨"29.571", "5.4.3.32"⟩, ⟨"29.571", "5.4.3.37"⟩, ⟨"29.571", "5.4.3.41"⟩, ⟨"29.571", "5.4.3.42"⟩, ⟨"29.571", "5.4.3.43"⟩, ⟨"29.571", "5.4.3.44"⟩, ⟨"29.571", "5.4.3.46"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (meaningsOf serviceEnumerations) x).isEmpty
  demands x := (readRows (meaningsOf serviceEnumerations) x).all fun m => m.says = x.result
  respected := { type := "PresenceState", value := readJson "\"INACTIVE\"", result := "the area is not active in the serving node" }
  broken := { type := "PresenceState", value := readJson "\"INACTIVE\"", result := "nobody knows whether the UE is in the area" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceValuesAreUnderstood.watch : Watch serviceValuesAreUnderstood where read := commonConclusions "service values are understood"

/-- A month is written from 1 for January to 12 for December and a day of the week from 1 for Monday to 7 for Sunday; the three services of a group have the numbers 1 to 3; the area that is the whole PLMN has its reserved name. -/
abbrev numbersSayWhatIsMeant : Rule (CommonValue "numbers say what is meant") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (numberedMeanings ++ identityMeanings) x).isEmpty
  demands x := saysWhatIsMeant (numberedMeanings ++ identityMeanings) x
  respected := { type := "DayOfWeek", value := readJson "7", known := [("meaning", "Sunday")] }
  broken := { type := "DayOfWeek", value := readJson "0", known := [("meaning", "Sunday")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersSayWhatIsMeant.watch : Watch numbersSayWhatIsMeant where read := commonValues "numbers say what is meant"

/-- The receiver takes the number of a month, of a day of the week or of a service of a group, and the reserved name of an area, for what it stands for. -/
abbrev numbersAreUnderstood : Rule (CommonConclusion "numbers are understood") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (numberedMeanings ++ identityMeanings) x).isEmpty
  demands x := (readRows (numberedMeanings ++ identityMeanings) x).all fun m => m.says = x.result
  respected := { type := "MonthOfYear", value := readJson "12", result := "December" }
  broken := { type := "MonthOfYear", value := readJson "12", result := "November" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersAreUnderstood.watch : Watch numbersAreUnderstood where read := commonConclusions "numbers are understood"

/-- In a mask of features, the bit of each feature that the sender supports is set and the bit of each one that it does not support is not, one that is not defined included: the last digit has the features 1 to 4 with the first one in its lowest bit, and each digit before it the next four. A mask without a digit for a feature says that it is not supported. `known`: the numbers of the features. -/
abbrev featuresAreMarkedInTheMask : Rule (CommonValue "features are marked in the mask") where
  sources := [⟨"29.571", "5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "SupportedFeatures" && !(x.knows "supported feature" ++ x.knows "feature not supported").isEmpty
  demands x := (x.knows "supported feature").all (fun n => featureIn x.text (numberOf n)) && (x.knows "feature not supported").any (fun n => featureIn x.text (numberOf n)) == false
  respected := { type := "SupportedFeatures", value := readJson "\"80000000\"", known := [("supported feature", "32"), ("feature not supported", "31")] }
  broken := { type := "SupportedFeatures", value := readJson "\"00000001\"", known := [("supported feature", "32")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresAreMarkedInTheMask.watch : Watch featuresAreMarkedInTheMask where read := commonValues "features are marked in the mask"

/-- The receiver of a mask of features takes a feature for supported when its bit is set, and for not supported when it is not or when the mask has no digit for it. `field`: the number of the feature. -/
abbrev maskIsReadBitByBit : Rule (CommonConclusion "mask is read bit by bit") where
  sources := [⟨"29.571", "5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "SupportedFeatures" && 0 < numberOf x.field
  demands x := x.result = (if featureIn (textIn x.value "") (numberOf x.field) then "supported" else "not supported")
  respected := { type := "SupportedFeatures", value := readJson "\"1\"", field := "9", result := "not supported" }
  broken := { type := "SupportedFeatures", value := readJson "\"1\"", field := "9", result := "supported" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maskIsReadBitByBit.watch : Watch maskIsReadBitByBit where read := commonConclusions "mask is read bit by bit"

/-- Data that a URI carries in a segment of its path or in a value of its query has each of its reserved characters percent-encoded, in the way of 29.500. `known`: the data. -/
abbrev reservedCharactersAreEncoded : Rule (CommonValue "reserved characters are encoded") where
  sources := [⟨"29.571", "5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "Uri" && !(x.knows "data in the URI").isEmpty
  demands x := (x.knows "data in the URI").all fun d => (piecesOfUri x.text).any (saysEncoded d)
  respected := { type := "Uri", value := readJson "\"https://a.org/n?k=a%2Fb\"", known := [("data in the URI", "a/b")] }
  broken := { type := "Uri", value := readJson "\"https://a.org/n?k=a/b\"", known := [("data in the URI", "a/b")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedCharactersAreEncoded.watch : Watch reservedCharactersAreEncoded where read := commonValues "reserved characters are encoded"

/-- The names that are the same whatever the case of their letters. -/
def namesWithoutCase : List String := ["Fqdn", "DiameterIdentity", "AmfName", "Dnn", "NfInstanceId", "NfSetId", "NfServiceSetId"]

/-- Two FQDNs, DNNs, NF instances, NF sets or NF service sets that differ only by capital and small letters are the same one for whoever compares them; those that differ otherwise are not. `beside`: the other name. -/
abbrev namesAreComparedWithoutCase : Rule (CommonConclusion "names are compared without case") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := namesWithoutCase.contains x.type && x.field == "the same as" && !(givenFor x.beside "other").isEmpty
  demands x := (givenFor x.beside "other").all fun o => x.result = (if sameText (textIn x.value "") o then "yes" else "no")
  respected := { type := "Fqdn", value := readJson "\"NRF.a.org\"", field := "the same as", beside := [("other", "nrf.A.org")], result := "yes" }
  broken := { type := "Fqdn", value := readJson "\"NRF.a.org\"", field := "the same as", beside := [("other", "nrf.A.org")], result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namesAreComparedWithoutCase.watch : Watch namesAreComparedWithoutCase where read := commonConclusions "names are compared without case"

/-- A value of a type that 29.571 takes from another specification is as this other specification defines it (`reusedTypes`). `known`: the specification that the sender followed. -/
abbrev reusedTypesFollowTheirOwnSpecification : Rule (CommonValue "reused types follow their own specification") where
  sources := [⟨"29.571", "5.2.1A"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := reusedTypes.any (·.1 == x.type) && !(x.knows "specification followed").isEmpty
  demands x := (x.knows "specification followed").all fun s => reusedTypes.contains (x.type, s)
  respected := { type := "ReferenceId", value := readJson "4", known := [("specification followed", "29.503")] }
  broken := { type := "ReferenceId", value := readJson "4", known := [("specification followed", "29.510")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedTypesFollowTheirOwnSpecification.watch : Watch reusedTypesFollowTheirOwnSpecification where read := commonValues "reused types follow their own specification"

/-- What a value of a simple type stands for; its sender tells under this name what it knows. -/
def simpleContents : List (String × String) := [
  ("DiameterIdentity", "Diameter identity of the node"), ("DurationSec", "duration in seconds"), ("StnSr", "STN-SR"), ("CMsisdn", "C-MSISDN"),
  ("Dnn", "data network"), ("Imsi", "IMSI"), ("CagId", "closed access group"), ("RfspIndex", "RAT and frequency priority of the subscriber"),
  ("NfGroupId", "group of NFs"), ("MtcProviderInformation", "MTC provider"), ("ApplicationlayerId", "application layer ID of the UE"), ("NsacSai", "service area of slice admission control"),
  ("ApplicationId", "application"), ("Mcc", "country of the PLMN"), ("Mnc", "network of the PLMN"), ("Dnai", "access to the data network"),
  ("5GMmCause", "5GMM cause"), ("AmfName", "FQDN of the AMF"), ("Nid", "network identifier of the SNPN"), ("PlmnAssiUeRadioCapId", "UE radio capability ID element given by the PLMN, from its octet 1, in base64"),
  ("ManAssiUeRadioCapId", "UE radio capability ID element given by the manufacturer, from its octet 1, in base64"), ("HfcNId", "HFC node"), ("Gli", "global line identifier, in base64"), ("Gci", "global cable identifier"),
  ("NsSrg", "simultaneous registration group of the slice"), ("RelayServiceCode", "connectivity service of the relay"), ("5GPrukId", "CP-PRUK ID of the remote or end UE"), ("NsagId", "AS group of the slice"),
  ("GeoSatelliteId", "GEO satellite"), ("SatelliteId", "satellite"), ("OpConfiguredCapability", "capability of the UPF set by the operator"), ("EnergySavingIndicator", "energy saving indicator"),
  ("OverloadControlInfo", "value of the overload control header")]

/-- A value of a simple type gives the thing for which its type is made, as the sender knows it: a cause, a name, an identity, a code, a duration in seconds (`simpleContents`). -/
abbrev simpleValuesSayWhatIsKnown : Rule (CommonValue "simple values say what is known") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := simpleContents.any fun (t, n) => t == x.type && !(x.knows n).isEmpty
  demands x := simpleContents.all fun (t, n) => t != x.type || (x.knows n).all fun k => sameContent 2 x.value (readJson k)
  respected := { type := "5GMmCause", value := readJson "22", known := [("5GMM cause", "22")] }
  broken := { type := "5GMmCause", value := readJson "111", known := [("5GMM cause", "22")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleValuesSayWhatIsKnown.watch : Watch simpleValuesSayWhatIsKnown where read := commonValues "simple values say what is known"

end FiveG.CommonData
