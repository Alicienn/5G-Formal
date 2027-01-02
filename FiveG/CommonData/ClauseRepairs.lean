import FiveG.CommonData.Readings

/-! What the first readings of 29.571 found missing in the simple types of 5.3.2: the application layer ID. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- An ApplicationlayerId has the format of the information element of 24.554 11.3.4. This one leaves the characters open, and says the length of its contents in one octet: the value is a text of 1 to 255 octets. -/
abbrev applicationLayerIdFitsInItsElement : Rule (CommonValue "length of an application layer id") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "ApplicationlayerId"
  demands x := Json.isString x.value = true ∧ 1 ≤ x.text.utf8ByteSize ∧ x.text.utf8ByteSize ≤ 255
  respected := { type := "ApplicationlayerId", value := readJson "\"user7@prose.example\"" }
  broken := { type := "ApplicationlayerId", value := readJson "\"\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationLayerIdFitsInItsElement.watch : Watch applicationLayerIdFitsInItsElement where read := commonValues "length of an application layer id"

/-- A UE is named by its application layer ID. -/
def commonRepairSubject : Subject where
  title := "Common data: the application layer ID"
  members := [⟨applicationLayerIdFitsInItsElement.watch⟩]
  scenario := courseOfValue 1 applicationLayerIdFitsInItsElement.respected
  together := Or.inr (by decide +kernel)

end FiveG.CommonData
