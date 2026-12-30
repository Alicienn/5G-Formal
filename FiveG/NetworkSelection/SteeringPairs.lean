import FiveG.NetworkSelection.Csg
import FiveG.NetworkSelection.Sidelink
import FiveG.NetworkSelection.SteeringGeneral
import FiveG.NetworkSelection.SteeringNetwork
import FiveG.NetworkSelection.SteeringPhone
import FiveG.NetworkSelection.SteeringTimers

/-! Pairs of rules of 23.122 3.1A to 3.1D and annex C that no example brings together: a situation where both are respected (`Agree`), or a proof that they never meet (`Apart`) or that the text contradicts itself (`Clash`). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- Step 7 skips the acknowledgement of step 9; step 9 asks for it in the same case, when an SOR-CMCI is available. -/
def acknowledgesAtRegistration_against_laterStepsSkipped : Clash acknowledgesAtRegistration laterStepsSkipped where
  situation := { deed := completesWithAcknowledgement, known := [inFlow "C.2", steeringVerified, acknowledgementAsked, automaticMode, higherPossible, steeringHas preferredList, cmciReceived] }
  meet := by decide +kernel
  never := fun _ _ _ h => absurd (h.1.symm.trans h.2) (by decide)

def duplicatesStored_with_sidelinkDuplicatesStored : Agree duplicatesStored sidelinkDuplicatesStored := ⟨{ deed := storesDuplicates, known := [csgSelectedByUser, sidelinkSelectionStarts, csgInOtherPlmn, needsSidelinkPlmn] }, by decide +kernel⟩
/-- After a local release for steering, and a de-registration for it before. -/
def attemptAfterTimers_with_steeredAttempt : Agree attemptAfterTimers steeredAttempt := ⟨{ deed := periodicSearchNow, known := [inFlow "C.3", onVplmn, higherPossible, deregisteredForSteering, releasedForSteering, idleNow] }, by decide +kernel⟩
def mayAttemptAfterEmergency_with_mayAttemptInTheEnd : Agree mayAttemptAfterEmergency mayAttemptInTheEnd := ⟨{ deed := searchesHigherSnpn, known := [inFlow "C.5", inFlow "C.6", steeringSucceeded, onNonSubscribedSnpn, automaticMode, hadEmergencySession, higherListed, connectionEnded] }, by decide +kernel⟩
def mayReleaseInTheEnd_with_releasesAfterEmergency : Agree mayReleaseInTheEnd releasesAfterEmergency := ⟨{ deed := releasesForSteering, known := [emergencySessionReleased, inFlow "C.5", steeringSucceeded, automaticMode, higherListed, connectionLasts, releaseDue] }, by decide +kernel⟩
theorem homeSteersAfterRegistrationOnly_never_maySteerOtherwise : Apart homeSteersAfterRegistrationOnly maySteerOtherwise := ⟨fun _ h k => k.1 h⟩
theorem homeSteersAfterRegistrationOnly_never_steeredWhenMarked : Apart homeSteersAfterRegistrationOnly steeredWhenMarked := ⟨fun _ h k => k.1 h⟩
theorem maySteerOtherwise_never_steeredWhenMarked : Apart maySteerOtherwise steeredWhenMarked := ⟨fun _ h k => h.2.2 k.2.2⟩
theorem mayReleaseInTheEnd_never_noReleaseInEmergency : Apart mayReleaseInTheEnd noReleaseInEmergency := ⟨fun _ h k => h.2.2.2.2.2.2.2.2.2 k.2⟩
theorem noReleaseInEmergency_never_releasesAfterEmergency : Apart noReleaseInEmergency releasesAfterEmergency := ⟨fun _ h k => k.2.2.2 h.2⟩
theorem snpnSiMayBeGiven_never_snpnSiNotGiven : Apart snpnSiMayBeGiven snpnSiNotGiven := ⟨fun _ h k => k.2 h.2⟩
theorem timerAtNewCmci_never_timerAtSteering : Apart timerAtNewCmci timerAtSteering := ⟨fun _ h k => absurd (h.symm.trans k) (by decide)⟩
theorem timerAtNewCmci_never_timerOfNewItem : Apart timerAtNewCmci timerOfNewItem := ⟨fun _ h k => absurd (h.symm.trans k.1) (by decide)⟩
theorem timerAtSteering_never_timerOfNewItem : Apart timerAtSteering timerOfNewItem := ⟨fun _ h k => absurd (h.symm.trans k.1) (by decide)⟩

end FiveG.NetworkSelection
