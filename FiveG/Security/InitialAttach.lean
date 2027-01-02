import FiveG.Security.Pairs

/-! The initial attach of a UE that moves from the 5G system to EPS over N26 (33.501 8.5.3) -/
namespace FiveG.Security

def initialAttachUsesTheTauSecurityCases : List SecurityCase :=
  [{ who := ["UE", "MME", "AMF"], deeds := ["uses the security mechanism of the TAU procedure of 8.5.2"] }]

/-- The initial attach uses the security mechanism of the tracking area update of 8.5.2. What this mechanism is stands in the rules on that clause. -/
abbrev initialAttachUsesTheTauSecurity : Rule (SecurityStep "attaches initially to EPS from the 5G system with N26") where
  sources := [⟨"33.501", "8.5.3"⟩]
  strength := .must
  actors := ["UE", "MME", "AMF"]
  applies x := x.inCase initialAttachUsesTheTauSecurityCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the security mechanism of the TAU procedure of 8.5.2", done := true }
  broken := { roles := ["UE"], deed := "uses the security mechanism of the TAU procedure of 8.5.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialAttachUsesTheTauSecurity.watch : Watch initialAttachUsesTheTauSecurity where read := onOccasion "attaches initially to EPS from the 5G system with N26" initialAttachUsesTheTauSecurityCases

end FiveG.Security
