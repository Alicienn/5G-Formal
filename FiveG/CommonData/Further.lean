import FiveG.CommonData.Readings

/-! What the first readings of 29.571 found missing: the two forms of a DNN, and identifiers that are used once in an area. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- The labels of a DNN in lower case: it is read without regard to case. -/
def labelsOfDnn (s : String) : List String := cut '.' (String.ofList (s.toList.map Char.toLower))
/-- A Network Identifier (23.003 9.1.1): at least one label; with an octet for the length of each label, 63 octets at most; not ending in the label `gprs`, and not starting with the letters of a routing area, a location area, an SGSN or an RNC. -/
def isNetworkIdentifier (l : List String) : Bool :=
  !l.isEmpty && l.all isLabel && (l.map fun s => s.toList.length + 1).sum ≤ 63 && l.getLast? != some "gprs" && ["rac", "lac", "sgsn", "rnc"].all fun p => (after p (l.headD "")).isNone
/-- A Network Identifier alone, or with an Operator Identifier behind it: three labels, of which the last is `gprs` (23.003 9.1.2). -/
def isNetworkName (s : String) : Bool := let l := labelsOfDnn s
  if l.getLast? == some "gprs" then isNetworkIdentifier (l.take (l.length - 3)) && (l.drop (l.length - 3)).all isLabel else isNetworkIdentifier l

/-- A DNN is a Network Identifier, or a Network Identifier with an Operator Identifier behind it (`isNetworkName`). -/
abbrev dnnHasOneOfItsForms : Rule (CommonValue "form of a dnn") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "Dnn"
  demands x := isNetworkName x.text = true
  respected := { type := "Dnn", value := readJson "\"internet.mnc012.mcc345.gprs\"" }
  broken := { type := "Dnn", value := readJson "\"mnc012.mcc345.gprs\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnHasOneOfItsForms.watch : Watch dnnHasOneOfItsForms where read := commonValues "form of a dnn"

example : isNetworkName "internet" = true := by decide +kernel
example : isNetworkName "rac1.example" = false := by decide +kernel
example : isNetworkName "internet.gprs" = false := by decide +kernel

/-- The identifiers that are used once in an area: the type, the attribute if the identifier is in an object, and where nothing else has the same one.
From: 29.571 5.4.4.97, 29.571 5.9.2, 29.571 5.11.2 -/
def identifiersUsedOnce : List (String × String × String) := [
  ("LocalOffloadingManagementInfo", "offloadIdentifier", "other Local Offloading Management Information of the PLMN"),
  ("AreaSessionId", "", "another MBS session with this TMGI in the MBS service area"),
  ("SessionId", "", "another IMS session in the IMS service area"),
  ("MediaId", "", "another media flow of the IMS session")]

/-- An identifier that is used once in its area (`identifiersUsedOnce`) is not one that its sender knows to be already that of something else there. `known`: what else there is, as the table names it, with its identifier as a text. -/
abbrev identifierNamesOneThing : Rule (CommonValue "identifier used once in its area") where
  sources := [⟨"29.571", "5.4.4.97"⟩, ⟨"29.571", "5.9.2"⟩, ⟨"29.571", "5.11.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ i ∈ identifiersUsedOnce, i.1 = x.type ∧ (i.2.1 = "" ∨ x.value.has i.2.1 = true) ∧ x.knows i.2.2 ≠ []
  demands x := ∀ i ∈ identifiersUsedOnce, i.1 = x.type → ∀ k ∈ x.knows i.2.2, k ≠ x.text i.2.1
  respected := { type := "AreaSessionId", value := readJson "7", known := [("another MBS session with this TMGI in the MBS service area", "8")] }
  broken := { type := "AreaSessionId", value := readJson "8", known := [("another MBS session with this TMGI in the MBS service area", "8")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifierNamesOneThing.watch : Watch identifierNamesOneThing where read := commonValues "identifier used once in its area"

def furtherValuesSubject : Subject where
  title := "Common data: forms of a DNN and identifiers used once (29.571 5.3.2, 5.4.4.97, 5.9.2, 5.11.2)"
  members := [⟨dnnHasOneOfItsForms.watch⟩, ⟨identifierNamesOneThing.watch⟩]
  scenario := courseOfValue 1 dnnHasOneOfItsForms.respected ++ courseOfValue 2 identifierNamesOneThing.respected
  together := Or.inr (by decide +kernel)

end FiveG.CommonData
