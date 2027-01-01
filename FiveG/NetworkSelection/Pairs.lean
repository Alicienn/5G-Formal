import FiveG.NetworkSelection.OnlyThen
import FiveG.NetworkSelection.Overview
import FiveG.NetworkSelection.RegionalService
import FiveG.NetworkSelection.LimitedService
import FiveG.NetworkSelection.Mint
import FiveG.NetworkSelection.LocationRegistration
import FiveG.NetworkSelection.IdleStates
import FiveG.NetworkSelection.SnpnData
import FiveG.NetworkSelection.SnpnProcedures
import FiveG.NetworkSelection.ForbiddenLists
import FiveG.NetworkSelection.CapabilityLists
import FiveG.NetworkSelection.SwitchOn
import FiveG.NetworkSelection.Csg
import FiveG.NetworkSelection.Periodic
import FiveG.NetworkSelection.Abnormal
import FiveG.NetworkSelection.Manual
import FiveG.NetworkSelection.Automatic
import FiveG.NetworkSelection.Preparation
import FiveG.NetworkSelection.Disaster
import FiveG.NetworkSelection.Presentation
import FiveG.NetworkSelection.Terms
import FiveG.NetworkSelection.Timers

/-! Pairs of rules of 23.122 that no example brings together: here is a situation where both are respected (`Agree`), or they never meet (`Apart`). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Situations -/

/-- A PLMN that every requirement bars: available in GSM COMPACT too, listed as one without satellite NG-RAN and without voice in N1 mode, without eCall over IMS, seen in a CAG cell only, not allowed at this place, restricted, and weak. -/
def barredInEveryWay : Candidate :=
  { view := { sim := { hplmn := homeNet, thresholds := [(.satelliteNgran, -9000)] },
              me := { listed := [(satelliteNgranNotAllowed, netA), (noVoiceInN1, netA)], placed := [⟨⟨netA, .satelliteNgran⟩, false, false⟩], restricted := [⟨netA, .satelliteNgran⟩] },
              facts := [voiceCapable, eCallOnly, supportsCag, senseApplicable], offers := [{ network := netA, technology := .gsmCompact }, { network := netB, technology := .ngran }] },
    offer := { network := netA, technology := .satelliteNgran, quality := -9500, lacks := [eCallOverIms], cags := [7], openCell := false }, considered := false }
def compactPlmnsIgnored_with_noCapabilityNoCandidate : Agree compactPlmnsIgnored noCapabilityNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_voicelessPlmnsAvoided : Agree compactPlmnsIgnored voicelessPlmnsAvoided := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_featuresNeeded : Agree compactPlmnsIgnored featuresNeeded := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_cagDecides : Agree compactPlmnsIgnored cagDecides := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_notAtThisPlace : Agree compactPlmnsIgnored notAtThisPlace := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_restrictedNoCandidate : Agree compactPlmnsIgnored restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def compactPlmnsIgnored_with_tooWeakNoCandidate : Agree compactPlmnsIgnored tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def noCapabilityNoCandidate_with_featuresNeeded : Agree noCapabilityNoCandidate featuresNeeded := ⟨barredInEveryWay, by decide +kernel⟩
def noCapabilityNoCandidate_with_cagDecides : Agree noCapabilityNoCandidate cagDecides := ⟨barredInEveryWay, by decide +kernel⟩
def noCapabilityNoCandidate_with_notAtThisPlace : Agree noCapabilityNoCandidate notAtThisPlace := ⟨barredInEveryWay, by decide +kernel⟩
def noCapabilityNoCandidate_with_restrictedNoCandidate : Agree noCapabilityNoCandidate restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def noCapabilityNoCandidate_with_tooWeakNoCandidate : Agree noCapabilityNoCandidate tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def voicelessPlmnsAvoided_with_featuresNeeded : Agree voicelessPlmnsAvoided featuresNeeded := ⟨barredInEveryWay, by decide +kernel⟩
def voicelessPlmnsAvoided_with_cagDecides : Agree voicelessPlmnsAvoided cagDecides := ⟨barredInEveryWay, by decide +kernel⟩
def voicelessPlmnsAvoided_with_notAtThisPlace : Agree voicelessPlmnsAvoided notAtThisPlace := ⟨barredInEveryWay, by decide +kernel⟩
def voicelessPlmnsAvoided_with_restrictedNoCandidate : Agree voicelessPlmnsAvoided restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def voicelessPlmnsAvoided_with_tooWeakNoCandidate : Agree voicelessPlmnsAvoided tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def featuresNeeded_with_cagDecides : Agree featuresNeeded cagDecides := ⟨barredInEveryWay, by decide +kernel⟩
def featuresNeeded_with_notAtThisPlace : Agree featuresNeeded notAtThisPlace := ⟨barredInEveryWay, by decide +kernel⟩
def featuresNeeded_with_restrictedNoCandidate : Agree featuresNeeded restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def featuresNeeded_with_tooWeakNoCandidate : Agree featuresNeeded tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def cagDecides_with_notAtThisPlace : Agree cagDecides notAtThisPlace := ⟨barredInEveryWay, by decide +kernel⟩
def cagDecides_with_restrictedNoCandidate : Agree cagDecides restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def cagDecides_with_tooWeakNoCandidate : Agree cagDecides tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def notAtThisPlace_with_restrictedNoCandidate : Agree notAtThisPlace restrictedNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def notAtThisPlace_with_tooWeakNoCandidate : Agree notAtThisPlace tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
def restrictedNoCandidate_with_tooWeakNoCandidate : Agree restrictedNoCandidate tooWeakNoCandidate := ⟨barredInEveryWay, by decide +kernel⟩
/-- The timer of the entry expires when the phone is already far from its location. -/
def placeEntryEnds_with_placeEntryMayEnd : Agree placeEntryEnds placeEntryMayEnd := ⟨{ deed := removesFrom plmnsAtPlace, known := [expires placeTimer, hasLocation, placeStored, farFromPlace] }, by decide +kernel⟩
/-- Cause #15 tells the phone that the area is forbidden. -/
def areaAfterCause15_with_areaIsListed : Agree areaAfterCause15 areaIsListed := ⟨{ deed := addsTo laRoaming, known := [isRejected cause15, laForbidden, inAGb] }, by decide +kernel⟩
/-- The phone leaves manual mode on a PLMN that then refuses it. -/
def procedureAfterManualLsp_with_procedureAfterRefusal : Agree procedureAfterManualLsp procedureAfterRefusal := ⟨{ deed := automaticProcedure, known := [manualModeEnds, onLspPlmn, onUserSelected, isRejected plmnNotAllowed, automaticMode] }, by decide +kernel⟩
/-- The phone leaves manual mode, and a new PLMN appears. -/
def procedureAfterManualLsp_with_procedureRepeated : Agree procedureAfterManualLsp procedureRepeated := ⟨{ deed := automaticProcedure, known := [manualModeEnds, onLspPlmn, onUserSelected, newPlmnAvailable, waitingForPlmns, automaticMode] }, by decide +kernel⟩
/-- The phone leaves manual mode without a registered PLMN. -/
def procedureAfterManualLsp_with_procedureWithoutRegistered : Agree procedureAfterManualLsp procedureWithoutRegistered := ⟨{ deed := automaticProcedure, known := [manualModeEnds, onLspPlmn, onUserSelected, noRegisteredPlmn, automaticMode] }, by decide +kernel⟩
/-- The user asks for a reselection after a refusal. -/
def procedureAfterRefusal_with_procedureOfUserReselection : Agree procedureAfterRefusal procedureOfUserReselection := ⟨{ deed := manualProcedure, known := [isRejected plmnNotAllowed, reselectionAsked, manualMode] }, by decide +kernel⟩
/-- After a refusal the phone waits, and a new PLMN appears. -/
def procedureAfterRefusal_with_procedureRepeated : Agree procedureAfterRefusal procedureRepeated := ⟨{ deed := automaticProcedure, known := [isRejected plmnNotAllowed, newPlmnAvailable, waitingForPlmns, automaticMode] }, by decide +kernel⟩
/-- The refusal leaves the phone without a registered PLMN. -/
def procedureAfterRefusal_with_procedureWithoutRegistered : Agree procedureAfterRefusal procedureWithoutRegistered := ⟨{ deed := automaticProcedure, known := [isRejected plmnNotAllowed, noRegisteredPlmn, automaticMode] }, by decide +kernel⟩
/-- The user asks for a reselection when there is no registered PLMN. -/
def procedureOfUserReselection_with_procedureWithoutRegistered : Agree procedureOfUserReselection procedureWithoutRegistered := ⟨{ deed := manualProcedure, known := [reselectionAsked, noRegisteredPlmn, manualMode] }, by decide +kernel⟩
/-- A phone that waits without a registered PLMN sees a new PLMN. -/
def procedureRepeated_with_procedureWithoutRegistered : Agree procedureRepeated procedureWithoutRegistered := ⟨{ deed := automaticProcedure, known := [newPlmnAvailable, waitingForPlmns, noRegisteredPlmn, automaticMode] }, by decide +kernel⟩
/-- A phone that returns to its registered PLMN also camps on a cell of the selected one. -/
def registersAfterReturn_with_registersOnPlmn : Agree registersAfterReturn registersOnPlmn := ⟨{ deed := locationRegistration, known := [returnedToRegistered, registrationNecessary, campsOnSelected] }, by decide +kernel⟩
/-- Two EHPLMNs are available, and another PLMN lacks eCall over IMS. -/
def homesShown_with_shownWithTheirFeatures : Agree homesShown shownWithTheirFeatures := ⟨{ view := { sim := { hplmn := homeNet, ehplmns := some [homeNet, netA] }, facts := [eCallOnly], offers := [{ network := homeNet, technology := .ngran }, { network := netA, technology := .ngran }, { network := netB, technology := .ngran, lacks := [eCallOverIms] }] }, shown := [⟨homeNet, .ngran⟩] }, by decide +kernel⟩
/-- The SOR-AF provides a secured packet with the SOR-SENSE. -/
def securedPacketHolds_with_sorAfProvides : Agree securedPacketHolds sorAfProvides := ⟨{ packet := some [sorSense], toUdm := true }, by decide +kernel⟩
/-- The PeriodicSearchTimerNonLSP is above the minimum. With one below it, the two rules cannot both be respected: see problem 23.122/6. -/
def neverBelowMinimum_with_nonLspTimer : Agree neverBelowMinimum nonLspTimer := ⟨{ minimum := some 6, nonLsp := some 12, onLsp := true, used := 12 }, by decide +kernel⟩

/-! ## Never together -/

/-- What the phone does for a list: the entry of the PLMN, the start of its timer. -/
def CapabilityList.deeds (r : CapabilityList) : List Act := [addsTo r.list, starts r.timer]
theorem CapabilityList.deed_of_asksFor {r : CapabilityList} {known : List Act} {deed : Act} (h : r.asksFor known deed = true) : r.deeds.contains deed = true := by
  simp only [CapabilityList.asksFor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with h | h <;> simp [CapabilityList.deeds, h]
/-- Two lists of different strength have no deed in common. -/
theorem apart_by_strength (p q : CapabilityList → Bool) (e : ∀ a ∈ capabilityLists, ∀ b ∈ capabilityLists, p a = true → q b = true → ∀ d ∈ a.deeds, b.deeds.contains d = false) {known : List Act} {deed : Act}
    (h : capabilityLists.any (fun r => p r && r.asksFor known deed) = true) (k : capabilityLists.any (fun r => q r && r.asksFor known deed) = true) : False := by
  simp only [List.any_eq_true, Bool.and_eq_true] at h k
  obtain ⟨a, ha, pa, da⟩ := h; obtain ⟨b, hb, qb, db⟩ := k
  have no := e a ha b hb pa qb deed (List.contains_iff_mem.mp (CapabilityList.deed_of_asksFor da))
  exact absurd ((CapabilityList.deed_of_asksFor db).symm.trans no) (by decide)
/-- No timer starts when it already runs. -/
theorem apart_when_running (p q : CapabilityList → Bool) {known : List Act} {deed : Act} (runs : known.contains timerAlreadyRuns = true) (h : capabilityLists.any (fun r => p r && r.asksFor known deed) = true)
    (k : capabilityLists.any (fun r => q r && deed == starts r.timer && known.contains r.disabled) = true) : False := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h k
  obtain ⟨a, ha, _, da⟩ := h; obtain ⟨b, hb, ⟨_, e⟩, _⟩ := k
  simp only [CapabilityList.asksFor, runs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_true, Bool.false_eq_true, and_false, or_false] at da
  have all : ∀ a ∈ capabilityLists, ∀ b ∈ capabilityLists, addsTo a.list ≠ starts b.timer := by decide +kernel
  exact all a ha b hb (da.2.symm.trans e)
theorem capabilityListed_never_capabilityShouldBeListed : Apart capabilityListed capabilityShouldBeListed := ⟨fun _ h k => apart_by_strength _ _ (by decide +kernel) h k⟩
theorem capabilityListed_never_nbIotMayBeListed : Apart capabilityListed nbIotMayBeListed := ⟨fun _ h k => apart_by_strength _ _ (by decide +kernel) h k⟩
theorem capabilityShouldBeListed_never_nbIotMayBeListed : Apart capabilityShouldBeListed nbIotMayBeListed := ⟨fun _ h k => apart_by_strength _ _ (by decide +kernel) h k⟩
theorem capabilityListed_never_timerNotRestarted : Apart capabilityListed timerNotRestarted := ⟨fun _ h k => apart_when_running _ _ k.1 h k.2⟩
theorem capabilityShouldBeListed_never_timerNotRestarted : Apart capabilityShouldBeListed timerNotRestarted := ⟨fun _ h k => apart_when_running _ _ k.1 h k.2⟩
theorem nbIotMayBeListed_never_timerNotRestarted : Apart nbIotMayBeListed timerNotRestarted := ⟨fun _ h k => apart_when_running _ _ k.1 h k.2⟩
theorem capabilityListed_never_timerShouldNotBeRestarted : Apart capabilityListed timerShouldNotBeRestarted := ⟨fun _ h k => apart_when_running _ (fun r => r.should && r.startsOnlyIdle) k.1 h k.2⟩
theorem capabilityShouldBeListed_never_timerShouldNotBeRestarted : Apart capabilityShouldBeListed timerShouldNotBeRestarted := ⟨fun _ h k => apart_when_running _ (fun r => r.should && r.startsOnlyIdle) k.1 h k.2⟩
theorem nbIotMayBeListed_never_timerShouldNotBeRestarted : Apart nbIotMayBeListed timerShouldNotBeRestarted := ⟨fun _ h k => apart_when_running _ (fun r => r.should && r.startsOnlyIdle) k.1 h k.2⟩
theorem listsDeleted_never_listsRetained : Apart listsDeleted listsRetained := ⟨fun _ h k => absurd (h.symm.trans k.2) (by decide)⟩
theorem csgInRegisteredEnds_never_staysInManualCsgMode : Apart csgInRegisteredEnds staysInManualCsgMode := ⟨fun _ h k => k.2.1 h.1⟩
theorem manualCsgFollowed_never_noCsgSelectionInEmergency : Apart manualCsgFollowed noCsgSelectionInEmergency := ⟨fun _ h k => h.2 k⟩
theorem forbiddenPlmnListed_never_gprsForbiddenListed : Apart forbiddenPlmnListed gprsForbiddenListed := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem forbiddenPlmnListed_never_homeIsNeverForbidden : Apart forbiddenPlmnListed homeIsNeverForbidden := ⟨fun _ h k => h.2.1 k⟩
theorem gprsForbiddenListed_never_homeIsNeverForbidden : Apart gprsForbiddenListed homeIsNeverForbidden := ⟨fun _ h k => h.2.1 k⟩
theorem procedureAfterManualLsp_never_procedureOfUserReselection : Apart procedureAfterManualLsp procedureOfUserReselection := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem procedureOfUserReselection_never_procedureRepeated : Apart procedureOfUserReselection procedureRepeated := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem noRegistrationInECallInactive_never_registersAfterReturn : Apart noRegistrationInECallInactive registersAfterReturn := ⟨fun _ h k => k.2.2.2 h⟩
theorem noRegistrationInECallInactive_never_registersOnPlmn : Apart noRegistrationInECallInactive registersOnPlmn := ⟨fun _ h k => k.2.2 h⟩
theorem noAttemptsIfToldSo_never_periodicAttemptsMade : Apart noAttemptsIfToldSo periodicAttemptsMade := ⟨fun _ h k => k.2.2.2.2.1 h.1⟩
theorem investigationMandatory_never_investigationOptional : Apart investigationMandatory investigationOptional := ⟨fun _ h k => k h⟩
theorem ignoresDisasterPlmn_never_selectsRegisteredPlmn : Apart ignoresDisasterPlmn selectsRegisteredPlmn := ⟨fun _ h k => absurd (h.symm.trans k.2.2.2.2) (by decide)⟩
theorem determinedByTheIndication_never_determinedByTheLists : Apart determinedByTheIndication determinedByTheLists := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩
/-- A procedure outside a list of procedures. -/
theorem not_among {l : List String} {p q : String} (e : p = q) (n : l.contains q = false) (h : l.contains p = true) : False := by rw [e, n] at h; exact absurd h (by decide)
theorem disasterRoamingOnlyIf_never_reselectionOrder : Apart disasterRoamingOnlyIf reselectionOrder := ⟨fun _ h k => absurd (h.symm.trans k.1) (by decide +kernel)⟩
theorem disasterRoamingOnlyIf_never_searchesHigherPriority : Apart disasterRoamingOnlyIf searchesHigherPriority := ⟨fun _ h k => absurd (h.symm.trans k.1) (by decide +kernel)⟩
theorem aboveTheEquivalents_never_disasterRoamingOnlyIf : Apart aboveTheEquivalents disasterRoamingOnlyIf := ⟨fun _ h k => absurd (h.1.symm.trans k) (by decide +kernel)⟩
theorem aboveTheEquivalents_never_reselectionOrder : Apart aboveTheEquivalents reselectionOrder := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem reselectionOrder_never_searchesHigherPriority : Apart reselectionOrder searchesHigherPriority := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem availableAndAllowable_never_disasterRoamingOnlyIf : Apart availableAndAllowable disasterRoamingOnlyIf := ⟨fun _ h k => not_among k (by decide +kernel) h⟩
theorem disasterRoamingOnlyIf_never_staysInTheCountry : Apart disasterRoamingOnlyIf staysInTheCountry := ⟨fun _ h k => not_among h (by decide +kernel) k.1⟩
theorem followsOrder_never_reselectionOrder : Apart followsOrder reselectionOrder := ⟨fun _ h k => not_among k.1 (by decide +kernel) h.1⟩
theorem reselectionOrder_never_staysInTheCountry : Apart reselectionOrder staysInTheCountry := ⟨fun _ h k => not_among h.1 (by decide +kernel) k.1⟩
theorem allowableCombinations_never_allowablePlmns : Apart allowableCombinations allowablePlmns := ⟨fun _ h k => absurd (h.symm.trans k) (by decide +kernel)⟩
theorem allowableCombinations_never_homeOrVisited : Apart allowableCombinations homeOrVisited := ⟨fun _ h k => not_among h (by decide +kernel) k⟩
theorem allowablePlmns_never_homeOrVisited : Apart allowablePlmns homeOrVisited := ⟨fun _ h k => not_among h (by decide +kernel) k⟩
theorem firstAttempt_never_followingAttempts : Apart firstAttempt followingAttempts := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩
theorem neverBelowMinimum_never_searchTimerRange : Apart neverBelowMinimum searchTimerRange := ⟨fun _ h k => by simp [k.2.1] at h⟩
theorem nonLspTimer_never_searchTimerRange : Apart nonLspTimer searchTimerRange := ⟨fun _ h k => absurd (h.2.symm.trans k.2.2) (by decide)⟩
theorem nonLspTimer_never_searchTimerValue : Apart nonLspTimer searchTimerValue := ⟨fun _ h k => absurd (h.2.symm.trans k.2.1) (by decide)⟩

/-! ## Clauses 3.2 to 3.11, 4.5 to 4.9, 5 and 6 -/
def equivalentsDeletedAfterEmergency_with_equivalentsMayGo : Agree equivalentsDeletedAfterEmergency equivalentsMayGo := ⟨{ deed := deletes equivalentPlmns, known := [detached, emergencyBearer, inTaskState notUpdatedState] }, by decide +kernel⟩
def limitedAfterCause12_with_limitedServiceCases : Agree limitedAfterCause12 limitedServiceCases := ⟨{ deed := entersLimitedService, known := [noSim, isRejected cause12] }, by decide +kernel⟩
def limitedAfterCause12_with_solsaOthersLimited : Agree limitedAfterCause12 solsaOthersLimited := ⟨{ deed := entersLimitedService, known := [inAGb, solsaExclusiveCell, isRejected cause12] }, by decide +kernel⟩
def limitedServiceCases_with_solsaOthersLimited : Agree limitedServiceCases solsaOthersLimited := ⟨{ deed := entersLimitedService, known := [inAGb, solsaExclusiveCell, noSim] }, by decide +kernel⟩
def listensDuringSearch_with_listensForPaging : Agree listensDuringSearch listensForPaging := ⟨{ deed := listensToPaging, known := [searchesNetworks, listeningPossible, campedOnCell, registeredOnPlmn, searchIsPeriodic] }, by decide +kernel⟩
def mayStopSnpnMode_with_returnsToPlmnAfterCall : Agree mayStopSnpnMode returnsToPlmnAfterCall := ⟨{ deed := stopsSnpnMode, known := [snpnMode, enabledForSnpn, noOnboardingSnpn, hasPlmnCredentials, startedModeForEmergency, emergencyCallReleased] }, by decide +kernel⟩
def noRegistrationDuringWait_with_registersAfterEmergency : Agree noRegistrationDuringWait registersAfterEmergency := ⟨{ deed := waitedRegistration, known := [roamingWaitRuns, emergencyInitialRegistration, waitExpiredInEmergency, stillOnSelected, emergencySessionReleased] }, by decide +kernel⟩
def noRegistrationDuringWait_with_registersAfterWait : Agree noRegistrationDuringWait registersAfterWait := ⟨{ deed := waitedRegistration, known := [roamingWaitRuns, emergencyInitialRegistration, stillOnSelected, returnWithoutWait] }, by decide +kernel⟩
def registersAfterEmergency_with_registersAfterWait : Agree registersAfterEmergency registersAfterWait := ⟨{ deed := waitedRegistration, known := [waitExpiredInEmergency, stillOnSelected, returnWithoutWait, emergencySessionReleased] }, by decide +kernel⟩
def pagingByState_with_regionalAreaPaging : Agree pagingByState regionalAreaPaging := ⟨{ deed := pagingAnswer, known := [inTaskState updatedState, regionalArea] }, by decide +kernel⟩
def pagingOptional_with_regionalAreaPaging : Agree pagingOptional regionalAreaPaging := ⟨{ deed := pagingAnswer, known := [inTaskState idlePlmnNotAllowed, regionalArea, pagedWithImsi] }, by decide +kernel⟩
def selectionWhenListShrinks_with_selectionWhenValidityMet : Agree selectionWhenListShrinks selectionWhenValidityMet := ⟨{ deed := performs snpnSelection, known := [snpnMode, supportsLocalizedServices, localizedServicesEnabled, inLimitedService, noSnpnAvailable, listLeftInEmergency, emergencySessionReleased, localizedValidityMet] }, by decide +kernel⟩
theorem noLrInLimitedService_never_requestWhenNeeded : Apart noLrInLimitedService requestWhenNeeded := ⟨fun _ h k => k.2.2.2.2 h.1⟩
theorem serviceIndicated_never_serviceIndicationLags : Apart serviceIndicated serviceIndicationLags := ⟨fun _ h k => h.2.1 k.2.1⟩
theorem serviceIndicated_never_serviceIndicationLate : Apart serviceIndicated serviceIndicationLate := ⟨fun _ h k => h.2.2 k.2⟩
theorem serviceIndicationLags_never_serviceIndicationLate : Apart serviceIndicationLags serviceIndicationLate := ⟨fun _ h k => h.2.2 k.2⟩
theorem pagingByState_never_pagingOptional : Apart pagingByState pagingOptional := ⟨fun x h k => by
  have a := h.2 k.2; have b := k.1
  cases e : rowOf x.known with
  | none => simp [e] at b
  | some r => cases p : r.paging <;> simp [e, p] at a b⟩
theorem entryHoldsNothingElse_never_entryOptionsAllowed : Apart entryHoldsNothingElse entryOptionsAllowed := ⟨fun _ h k => absurd (h.symm.trans k.2) (by decide)⟩
/-- What an entry must hold is no option of it. -/
theorem notAnOption {d : Act} (h : d ∈ [subscribedIdentity, subscriberIdentifier, snpnCredentials, homeKeyAndIdentifier].map entryHolds) : entryOptions.lookup d.name = none := by
  have all : ∀ d ∈ [subscribedIdentity, subscriberIdentifier, snpnCredentials, homeKeyAndIdentifier].map entryHolds, entryOptions.lookup d.name = none := by decide +kernel
  exact all d h
theorem mustBeOneOf (x : IdleDeed (allEntryItems.map entryHolds)) (h : entryHoldsWhatItMust.applies x) : x.deed ∈ [subscribedIdentity, subscriberIdentifier, snpnCredentials, homeKeyAndIdentifier].map entryHolds := by
  rcases h with h | ⟨_, h | h | ⟨h, _⟩⟩ <;> rw [h] <;> decide +kernel
theorem entryHoldsWhatItMust_never_entryOptionsAllowed : Apart entryHoldsWhatItMust entryOptionsAllowed := ⟨fun x h k => by have := k.1; rw [notAnOption (mustBeOneOf x h)] at this; exact absurd this (by decide)⟩
theorem entryHoldsNothingElse_never_entryHoldsWhatItMust : Apart entryHoldsNothingElse entryHoldsWhatItMust := ⟨fun x h k => by
  have o := notAnOption (mustBeOneOf x k)
  have e : (x.known.contains akaForSubscribed && (mskIndication :: heldByUsim).contains x.deed.name) = true := by
    have h' : entryExcludes x.known x.deed.name = true := h
    unfold entryExcludes at h'; rw [o] at h'; simpa using h'
  rw [Bool.and_eq_true] at e
  rcases k with k | ⟨n, _⟩
  · rw [k] at e; exact absurd e.2 (by decide +kernel)
  · exact n e.1⟩

/-- A timer of a list where the text says shall or may is never one of a list where it says should. -/
theorem timerNotRestarted_never_timerShouldNotBeRestarted : Apart timerNotRestarted timerShouldNotBeRestarted := ⟨fun x h k => by
  have h2 := h.2; have k2 := k.2
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2 k2
  obtain ⟨a, ha, ⟨sa, ea⟩, _⟩ := h2
  obtain ⟨b, hb, ⟨⟨sb, _⟩, eb⟩, _⟩ := k2
  have all : ∀ a ∈ capabilityLists, ∀ b ∈ capabilityLists, (a.shall || a.may) = true → b.should = true → starts a.timer ≠ starts b.timer := by decide +kernel
  exact all a ha b hb sa sb (ea.symm.trans eb)⟩
theorem localizedTriedAgain_never_noLocalizedReattemptInEmergency : Apart localizedTriedAgain noLocalizedReattemptInEmergency := ⟨fun _ h k => k.elim h.2.2.2.2.1 h.2.2.2.2.2⟩
theorem localizedSelection_never_noLocalizedSelectionBeforeRelease : Apart localizedSelection noLocalizedSelectionBeforeRelease :=
  ⟨fun _ h k => h.2.2.elim (fun a => k.2.2.2.1.elim a.2.1 a.2.2) (fun b => k.2.2.2.2 b.2)⟩
theorem detachesAtDeactivation_never_noDetachUnlessUpdated : Apart detachesAtDeactivation noDetachUnlessUpdated := ⟨fun _ h k => k.2 h.2.2⟩
/-- A timer that already runs is loaded again only on another occasion, which `periodicNotRestarted` leaves out. -/
theorem periodicNotRestarted_never_periodicTimerStarts : Apart periodicNotRestarted periodicTimerStarts := ⟨fun x h k => by
  obtain ⟨_, runs, other⟩ := h
  simp only [otherLoadOccasion, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at other
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := other
  rcases k with ⟨nr, _⟩ | ⟨e1, e2⟩ | e | ⟨i, _⟩ | ⟨s, _⟩
  · exact nr runs
  · exact a.elim (fun a => absurd (a.symm.trans e1) (by decide)) (fun a => absurd (a.symm.trans e2) (by decide))
  · exact absurd (b.symm.trans e) (by decide)
  · exact absurd (c.symm.trans i) (by decide)
  · exact absurd (d.symm.trans s) (by decide)⟩

/-- A selection that waits for the release of the emergency session is never one that is due because no such session is there, or because it is released. -/
theorem cagSelectionAfterRelease_never_selectionWhenCagAuthorized : Apart cagSelectionAfterRelease selectionWhenCagAuthorized :=
  ⟨fun _ h k => k.2.2.elim (fun a => a.2 h.2.2.2.1) (fun b => h.2.2.2.2 b.1)⟩
/-- A new wait timer runs while an emergency registration goes on, after the emergency session that held back the earlier one was released. -/
def noRegistrationDuringWait_with_waitsForRelease : Agree noRegistrationDuringWait waitsForRelease :=
  ⟨{ deed := waitedRegistration, known := [roamingWaitRuns, emergencyInitialRegistration, waitExpiredInEmergency, emergencySessionReleased] }, by decide +kernel⟩
/-- The update at a change of PLMN is due only outside the forbidden lists, or with an emergency connection or session. -/
theorem noUpdateInForbiddenPlmn_never_updateOnNewPlmn : Apart noUpdateInForbiddenPlmn updateOnNewPlmn := ⟨fun x h k => by
  obtain ⟨_, f, p, q, _⟩ := h
  have a := k.2.2
  simp [IdleDeed.is] at f p q
  simp [updateOnNewPlmnAsked] at a
  exact a.1.1.1.2.elim (fun r => r.elim (fun s => s f) p) q⟩
/-- The exclusion holds only where no event asks for normal updating. -/
theorem noUpdatingInForbiddenArea_never_normalUpdatingRequested : Apart noUpdatingInForbiddenArea normalUpdatingRequested :=
  ⟨fun _ h k => k.elim (fun a => absurd (h.2.2.2.1.symm.trans a.2) (by decide)) h.2.2.2.2⟩
/-- The access identities that keep a timer from starting are the ones whose absence starts it. -/
theorem noWaitWithValidIdentity_never_waitTimerStarted : Apart noWaitWithValidIdentity waitTimerStarted := ⟨fun x h k => by
  have ne : starts roamingWaitTimer ≠ starts returnWaitTimer := by decide +kernel
  rcases h with ⟨d, e, i⟩ | ⟨d, ⟨e, i⟩ | ⟨e, i⟩⟩ <;> rcases k with ⟨d', -, -, m | m⟩ | ⟨d', -, -, ⟨e', m⟩ | ⟨e', m⟩⟩
  all_goals first | exact ne (d.symm.trans d') | exact ne (d'.symm.trans d) | exact e m | exact m i | exact e e' | exact e' e⟩

/-! ## Nothing enters or leaves a list otherwise -/

theorem forbiddenPlmnListed_never_gprsForbiddenOnlyThen : Apart forbiddenPlmnListed gprsForbiddenOnlyThen := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide +kernel)⟩
theorem gprsForbiddenListed_never_gprsForbiddenOnlyThen : Apart gprsForbiddenListed gprsForbiddenOnlyThen := ⟨fun _ h k => h.2.2.elim k.2.1 k.2.2⟩
/-- The home network is in neither list, whatever it answered. -/
def gprsForbiddenOnlyThen_with_homeIsNeverForbidden : Agree gprsForbiddenOnlyThen homeIsNeverForbidden := ⟨{ deed := addsTo forbiddenForGprs, done := false, known := [aboutHome] }, by decide +kernel⟩
theorem forbiddenPlmnRemoved_never_forbiddenPlmnStays : Apart forbiddenPlmnRemoved forbiddenPlmnStays := ⟨fun _ h k => k.1 h⟩
theorem gprsForbiddenRemoved_never_gprsForbiddenStays : Apart gprsForbiddenRemoved gprsForbiddenStays := ⟨fun _ h k => k.1 h⟩
theorem areaIsListed_never_areaOnlyWhenForbidden : Apart areaIsListed areaOnlyWhenForbidden := ⟨fun _ h k => by
  rcases h with ⟨a, d⟩ | ⟨a, d⟩ <;> rcases k.2 with ⟨e, b⟩ | ⟨e, b⟩
  · exact b a
  · exact e d
  · exact absurd (d.symm.trans e) (by decide +kernel)
  · exact b a⟩
theorem areaAfterCause15_never_areaOnlyWhenForbidden : Apart areaAfterCause15 areaOnlyWhenForbidden := ⟨fun _ h k => k.1 h.1⟩
theorem placeEntryEnds_never_placeEntryStays : Apart placeEntryEnds placeEntryStays := ⟨fun _ h k => k.1 h⟩
theorem placeEntryMayEnd_never_placeEntryStays : Apart placeEntryMayEnd placeEntryStays := ⟨fun _ h k => k.2 h⟩
theorem areaAfterCause12_never_regionalOnlyAfterCause12 : Apart areaAfterCause12 regionalOnlyAfterCause12 := ⟨fun _ h k => k.1 h.1⟩
theorem sidelinkInLimitedService_never_noSidelinkOtherwise : Apart sidelinkInLimitedService noSidelinkOtherwise := ⟨fun _ h k => k.2 h.2.2⟩

end FiveG.NetworkSelection
