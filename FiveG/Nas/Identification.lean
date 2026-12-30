import FiveG.Nas.CommonReading

/-! The identification in the UE (24.501 5.4.3.3, 5.4.3.5) and the 5GMM status procedure (24.501 5.4.6). -/
namespace FiveG.Nas

/-! ## The IDENTITY RESPONSE -/

/-- Upon receipt of an IDENTITY REQUEST, at any time in 5GMM-CONNECTED mode, the UE sends an IDENTITY RESPONSE. This is so too after an AUTHENTICATION FAILURE of 5G AKA. -/
abbrev answersIdentityRequest : Rule (Step (gets identityRequestName)) where
  sources := [⟨"24.501", "5.4.3.3"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [comesToSend identityResponseName]
  demands x := x.done = true
  respected := { facts := [], deed := comesToSend identityResponseName, done := true }
  broken := { facts := [], deed := comesToSend identityResponseName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersIdentityRequest.watch : Watch answersIdentityRequest where read := commonAbout [comesToSend identityResponseName] isUe (gets identityRequestName)

/-- Another identity than the SUCI; the SUCI without T3519 running, and with it. -/
def givesIdentityCases : List StepCase :=
  [([], [asksSuci, identityUnavailable], [givesRequested]),
   ([asksSuci], [runs t3519, identityUnavailable], [performs freshSuci, givesRequested, starts t3519, stores suciSent]),
   ([asksSuci, runs t3519], [identityUnavailable], [givesRequested, givesStored])]

/-- The IDENTITY RESPONSE has the identity that the network requested. For the SUCI: if T3519 is not running, the UE generates a fresh SUCI, starts T3519 and stores the SUCI sent; if T3519 is running, it sends the stored SUCI. -/
abbrev givesIdentity : Rule (Step (sendsKind identityResponseName)) where
  sources := [⟨"24.501", "5.4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesIdentityCases
  demands x := x.done = true
  respected := { facts := [(asksSuci, false), (identityUnavailable, false)], deed := givesRequested, done := true }
  broken := { facts := [(asksSuci, false), (identityUnavailable, false)], deed := givesRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesIdentity.watch : Watch givesIdentity where read := commonAbout (givesIdentityCases.flatMap (·.2.2)) isUe (sendsKind identityResponseName)

/-- Another identity than the SUCI is requested; no valid USIM is available. -/
def saysNoIdentityCases : List StepCase :=
  [([identityUnavailable], [asksSuci], [givesNoIdentity]),
   ([identityUnavailable], [hasUsim], [givesNoIdentity])]

/-- If the UE cannot encode the requested identity, it encodes the identity type as "No identity". Left out: the SUCI when a valid USIM is available, for which the behaviour of the UE is implementation specific. -/
abbrev saysNoIdentity : Rule (Step (sendsKind identityResponseName)) where
  sources := [⟨"24.501", "5.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase saysNoIdentityCases
  demands x := x.done = true
  respected := { facts := [(identityUnavailable, true), (asksSuci, false)], deed := givesNoIdentity, done := true }
  broken := { facts := [(identityUnavailable, true), (asksSuci, false)], deed := givesNoIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def saysNoIdentity.watch : Watch saysNoIdentity where read := commonAbout (saysNoIdentityCases.flatMap (·.2.2)) isUe (sendsKind identityResponseName)

/-! ## 5GMM STATUS -/

/-- On receipt of a 5GMM STATUS, the UE and the AMF make no state transition and take no specific action seen from the radio interface. -/
abbrev statusChangesNothing : Rule (Step (gets mmStatusName)) where
  sources := [⟨"24.501", "5.4.6.2"⟩, ⟨"24.501", "5.4.6.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.deed.verb = "enters the state" ∨ x.deed = actsOverRadio
  demands x := x.done = false
  respected := { facts := [], deed := actsOverRadio, done := false }
  broken := { facts := [], deed := actsOverRadio, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusChangesNothing.watch : Watch statusChangesNothing where read := fun es => (commonSteps isUe (gets mmStatusName) es ++ commonSteps isNetwork (gets mmStatusName) es).filter fun (_, x) => x.deed.verb == (enters "").verb || x.deed == actsOverRadio

/-- On receipt of a 5GMM STATUS, local actions of the UE and of the AMF are possible; they are implementation dependent. -/
abbrev statusMayActLocally : Rule (Step (gets mmStatusName)) where
  sources := [⟨"24.501", "5.4.6.2"⟩, ⟨"24.501", "5.4.6.3"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.concerns [actsLocally]
  demands x := x.done = true
  respected := { facts := [], deed := actsLocally, done := true }
  broken := { facts := [], deed := actsLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusMayActLocally.watch : Watch statusMayActLocally where read := commonOnBoth [actsLocally] (gets mmStatusName)

end FiveG.Nas
