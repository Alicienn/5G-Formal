import FiveG.Eir.Subjects

/-! Further demands on the check of a PEI at a 5G-EIR (29.511): the error of an unknown PEI (5.2.2.2.2), the features of a consumer that has none and the Location of a redirection (6.1.3.2.3.1), and a token that does not give access (6.1.7.3). -/
namespace FiveG.Eir
open FiveG.Sbi
open FiveG.Nrf (textAt)

/-- The answer 404 for an unknown PEI says ERROR_EQUIPMENT_UNKNOWN in the attribute that the procedure calls `details`. ProblemDetails of 29.571 has no attribute with this name but `detail`, which is taken too. That the same error may be in `cause` as well is in `unknownEquipmentMayBeSaid`. -/
abbrev unknownEquipmentIsDetailed : Rule (EirSent "details of an unknown PEI") where
  sources := [⟨"29.511", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ x.is .peiUnknown = true ∧ x.status = 404
  demands x := textAt x.json "details" = some "ERROR_EQUIPMENT_UNKNOWN" ∨ textAt x.json "detail" = some "ERROR_EQUIPMENT_UNKNOWN"
  respected := { sent := eirAnswer eirAsk 404 "{\"cause\":\"ERROR_EQUIPMENT_UNKNOWN\",\"detail\":\"ERROR_EQUIPMENT_UNKNOWN\"}", told := [(.peiUnknown, true)] }
  broken := { sent := eirAnswer eirAsk 404 "{\"title\":\"not found\"}", told := [(.peiUnknown, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownEquipmentIsDetailed.watch : Watch unknownEquipmentIsDetailed where read := eirMessages "details of an unknown PEI"

/-- The query parameter `supported-features` depends on the support of a feature: a consumer that supports none of the API does not give it. -/
abbrev noFeaturesWithoutSupport : Rule (EirSent "features not supported") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksCheck = true ∧ x.isNot .supportsSomeFeature = true
  demands x := x.parameter "supported-features" = []
  respected := { sent := eirAsk, told := [(.supportsSomeFeature, false)] }
  broken := { sent := eirAsk ("pei=" ++ samplePei ++ "&supported-features=0"), told := [(.supportsSomeFeature, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFeaturesWithoutSupport.watch : Watch noFeaturesWithoutSupport where read := eirMessages "features not supported"

/-- An answer 307 or 308 to a check that an SCP makes itself has a Location header, with a URI of the resource `equipment-status`: the one of the request, when the SCP sends the client to the same resource through another SCP, or another one. -/
abbrev scpRedirectionHasALocation : Rule (EirSent "location given by an SCP") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.isRequest = false ∧ x.isOfCheck = true ∧ x.sent.originates = true ∧ x.sent.sender.kind = .scp ∧ (x.status = 307 ∨ x.status = 308)
  demands x := ((x.header "location").any fun l => (Http.Uri.read l).any fun u => isCheck { x.request with path := u.path }) = true
  respected := { sent := eirAnswer eirAsk 307 "{\"cause\":\"SCP_REDIRECTION\",\"targetScp\":\"https://scp2.example.com\"}" [("location", "https://eir1.example.com/n5g-eir-eic/v1/equipment-status?pei=" ++ samplePei)] [] Nrf.nrfScp }
  broken := { sent := eirAnswer eirAsk 307 "{\"cause\":\"SCP_REDIRECTION\",\"targetScp\":\"https://scp2.example.com\"}" [] [] Nrf.nrfScp }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpRedirectionHasALocation.watch : Watch scpRedirectionHasALocation where read := eirMessages "location given by an SCP"

/-- A 5G-EIR redirects a check to a service instance of the same 5G-EIR, or of its 5G-EIR set or service set: what it knows of the place of the new instance, `known "place of the new instance"`, is one of these. -/
abbrev eirRedirectsWithinItsSet : Rule (EirSent "place of a redirected check") where
  sources := [⟨"29.511", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := eirSendsElsewhere x = true ∧ x.known "place of the new instance" ≠ []
  demands x := ∀ p ∈ x.known "place of the new instance", p ∈ ["same 5G-EIR", "same 5G-EIR set", "same service set"]
  respected := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)] [.known "place of the new instance" "same 5G-EIR set"] }
  broken := { sent := eirAnswer eirAsk 307 "" [("location", otherEir)] [.known "place of the new instance" "elsewhere"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eirRedirectsWithinItsSet.watch : Watch eirRedirectsWithinItsSet where read := eirMessages "place of a redirected check"

/-- A token received with the request that is invalid, expired, or without the scope of the API gives no access: the 5G-EIR neither answers with a success nor tells that it does not know the PEI, which only a look at the resource shows. The error that it gives instead is in 29.500. -/
abbrev badTokenGivesNoAccess : Rule (EirSent "access with a bad token") where
  sources := [⟨"29.511", "6.1.7.3"⟩]
  strength := .must
  actors := ["5G-EIR"]
  applies x := x.answersCheck = true ∧ ∃ t ∈ x.known "access token", t ∈ ["invalid", "expired", "without the scope"]
  demands x := ¬(200 ≤ x.status ∧ x.status < 300) ∧ ∀ a ∈ ["cause", "detail", "details"], textAt x.json a ≠ some "ERROR_EQUIPMENT_UNKNOWN"
  respected := { sent := eirAnswer eirAsk 401 "" [("www-authenticate", "Bearer realm=\"eir\", error=\"invalid_token\"")] [.known "access token" "expired"] }
  broken := { sent := eirAnswer eirAsk 200 "{\"status\":\"WHITELISTED\"}" [] [.known "access token" "without the scope"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badTokenGivesNoAccess.watch : Watch badTokenGivesNoAccess where read := eirMessages "access with a bad token"

def eirExclusionsSubject : Subject where
  title := "5G-EIR: unknown PEI, features, places of a redirection and bad tokens"
  members := [⟨unknownEquipmentIsDetailed.watch⟩, ⟨noFeaturesWithoutSupport.watch⟩, ⟨scpRedirectionHasALocation.watch⟩, ⟨eirRedirectsWithinItsSet.watch⟩, ⟨badTokenGivesNoAccess.watch⟩]
  scenario := eirCourseOfMessage 1 unknownEquipmentIsDetailed.respected ++ eirCourseOfMessage 2 noFeaturesWithoutSupport.respected ++ eirCourseOfMessage 3 scpRedirectionHasALocation.respected ++
    eirCourseOfMessage 4 eirRedirectsWithinItsSet.respected ++ eirCourseOfMessage 5 badTokenGivesNoAccess.respected
  together := Or.inr (by decide +kernel)

end FiveG.Eir
