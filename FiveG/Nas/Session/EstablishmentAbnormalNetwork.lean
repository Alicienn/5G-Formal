import FiveG.Nas.Session.EstablishmentVocabulary

/-! Abnormal cases of the UE-requested PDU session establishment at the SMF (24.501 6.4.1.7). -/
namespace FiveG.Nas

def replacesEmergencySessionCases : List StepCase :=
  [([estRequestTypeIs initialEmergency, hasEmergencySession], [], [releasesExistingLocally, goesOnWithRequest]),
   ([estRequestTypeIs initialRequest, sameIdExists], [], [releasesExistingLocally, goesOnWithRequest])]

/-- A request of type initial emergency request from a UE with an emergency PDU session makes the SMF release the existing one locally and process the new request, whatever its PDU session ID; so does a request of type initial request with the PDU session ID of an existing PDU session. -/
abbrev replacesEmergencySession : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase replacesEmergencySessionCases
  demands x := x.done = true
  respected := { facts := [(estRequestTypeIs initialEmergency, true), (hasEmergencySession, true)], deed := releasesExistingLocally, done := true }
  broken := { facts := [(estRequestTypeIs initialEmergency, true), (hasEmergencySession, true)], deed := releasesExistingLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesEmergencySession.watch : Watch replacesEmergencySession where read := fun es => onlyAbout (replacesEmergencySessionCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def rejectsNonCompliantContainerCases : List StepCase :=
  [([dnAuthBySubscription, dnContainerIncluded], [emergencySession, estRequestTypeIs existingSession, dnContainerCompliant], [rejectsWithCause 29])]

/-- For a non-emergency PDU session whose request type is not existing PDU session, when local policy and subscription require the PDU session authentication and authorization by the external DN and the SM PDU DN request container is not compliant with them, the SMF rejects the request with #29. -/
abbrev rejectsNonCompliantContainer : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsNonCompliantContainerCases
  demands x := x.done = true
  respected := { facts := [(dnAuthBySubscription, true), (dnContainerIncluded, true), (emergencySession, false), (estRequestTypeIs existingSession, false), (dnContainerCompliant, false)], deed := rejectsWithCause 29, done := true }
  broken := { facts := [(dnAuthBySubscription, true), (dnContainerIncluded, true), (emergencySession, false), (estRequestTypeIs existingSession, false), (dnContainerCompliant, false)], deed := rejectsWithCause 29, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsNonCompliantContainer.watch : Watch rejectsNonCompliantContainer where read := fun es => onlyAbout (rejectsNonCompliantContainerCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def rejectsUnknownExistingCases : List StepCase :=
  [([estRequestTypeIs existingSession], [knowsSession], [rejectsWithCause 54]),
   ([estRequestTypeIs existingEmergency], [knowsSession], [rejectsWithCause 54])]

/-- A request of type existing PDU session or existing emergency PDU session for a PDU session of which the SMF knows nothing is rejected with #54. -/
abbrev rejectsUnknownExisting : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsUnknownExistingCases
  demands x := x.done = true
  respected := { facts := [(estRequestTypeIs existingSession, true), (knowsSession, false)], deed := rejectsWithCause 54, done := true }
  broken := { facts := [(estRequestTypeIs existingSession, true), (knowsSession, false)], deed := rejectsWithCause 54, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsUnknownExisting.watch : Watch rejectsUnknownExisting where read := fun es => onlyAbout (rejectsUnknownExistingCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def rejectsNewMaWithoutSteeringCases : List StepCase :=
  [([maRequested, noSteeringCapability], [], [rejectsWithCause 95])]

/-- A request for an MA PDU session whose 5GSM capability IE indicates no steering functionality nor steering mode is rejected with #95. -/
abbrev rejectsNewMaWithoutSteering : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsNewMaWithoutSteeringCases
  demands x := x.done = true
  respected := { facts := [(maRequested, true), (noSteeringCapability, true)], deed := rejectsWithCause 95, done := true }
  broken := { facts := [(maRequested, true), (noSteeringCapability, true)], deed := rejectsWithCause 95, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsNewMaWithoutSteering.watch : Watch rejectsNewMaWithoutSteering where read := fun es => onlyAbout (rejectsNewMaWithoutSteeringCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def rejectsWhenAcceptLostCases : List StepCase :=
  [([], [], [rejectsWithCause 26])]

/-- When the SMF finds from n2SmInfo that the accept was not forwarded to the UE by the 5G access network, it rejects the procedure with #26. -/
abbrev rejectsWhenAcceptLost : Rule (Step acceptNotForwarded) where
  sources := [⟨"24.501", "6.4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsWhenAcceptLostCases
  demands x := x.done = true
  respected := { facts := [], deed := rejectsWithCause 26, done := true }
  broken := { facts := [], deed := rejectsWithCause 26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsWhenAcceptLost.watch : Watch rejectsWhenAcceptLost where read := fun es => onlyAbout (rejectsWhenAcceptLostCases.flatMap (·.2.2)) (networkSteps acceptNotForwarded .whole es)

end FiveG.Nas
