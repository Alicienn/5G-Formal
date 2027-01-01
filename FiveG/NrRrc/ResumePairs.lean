import FiveG.NrRrc.ResumeSubjects
import FiveG.NrRrc.SiSubjects
import FiveG.NrRrc.General

/-! Pairs of rules of 5.2.2 and 5.3.13, and of these with the rules written before, on the same deeds: a situation where both are respected, or the proof that they never meet. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc)

/-! ## System information -/

theorem siAcquiresUponOccasions_apart_siRemoteMayUseUu : Apart siAcquiresUponOccasions siRemoteMayUseUu := ⟨fun x h k => x.notBoth remoteUe k.1 h.1⟩
theorem siMayUseStored_apart_siNoOtherStoredUse : Apart siMayUseStored siNoOtherStoredUse := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k.2)⟩
theorem siSystemInfoRequestContent_apart_generalNoSiRequestInSdt : Apart siSystemInfoRequestContent generalNoSiRequestInSdt := ⟨fun x h k => x.notBoth sdtOngoing k.2.2 h.2.2.1⟩

/-! ## Resumption -/

/-- A cause has one name. -/
theorem resumeOneCause {l : List Act} (x : RrcDeed l) (a b : Act) (h : x.after a = true) (k : x.after b = true) : a.verb = b.verb ∧ a.name = b.name := by
  simp only [RrcDeed.after, Bool.and_eq_true, beq_iff_eq] at h k
  exact ⟨h.1.1.symm.trans k.1.1, h.1.2.symm.trans k.1.2⟩
/-- A cause that is not the reception of a message brings none. -/
theorem resumeNoMessage {l : List Act} (x : RrcDeed l) (a : Act) (n : String) (h : x.after a = true) (k : x.got n = true) : a.verb = (receivesRrc {}).verb := by
  simp only [RrcDeed.after, RrcDeed.got, Bool.and_eq_true, beq_iff_eq] at h k
  exact h.1.1.symm.trans k.1

theorem resumeForRelays_apart_resumeOnRequest : Apart resumeForRelays resumeOnRequest := ⟨fun x h k => by
  rcases h.2.2.2.1 with a | a <;> rcases k.2.2.1 with b | b
  · exact absurd (resumeOneCause x _ _ a b).1 (by decide +kernel)
  · exact absurd (resumeOneCause x _ _ a b).2 (by decide +kernel)
  · exact absurd (resumeNoMessage x _ _ b a.1) (by decide +kernel)
  · exact absurd (resumeNoMessage x _ _ b a.1) (by decide +kernel)⟩
theorem resumeLeavesForOther_apart_pagingIdleOnCorePaging : Apart resumeLeavesForOther pagingIdleOnCorePaging := ⟨fun x h k => by
  rcases h.2.1 with a | a
  · exact absurd (resumeNoMessage x _ _ a k.1) (by decide +kernel)
  · exact absurd (resumeNoMessage x _ _ a k.1) (by decide +kernel)⟩
theorem resumeRedCapMayReselect_apart_resumeKeepsMeasuring : Apart resumeRedCapMayReselect resumeKeepsMeasuring := ⟨fun x h k => x.notBoth setupRedCapWithoutCdSsb h.2.1 k.2.1⟩
theorem resumeRedCapMayReselect_apart_setupKeepsMeasuring : Apart resumeRedCapMayReselect setupKeepsMeasuring := ⟨fun x h k => x.notBoth setupRedCapWithoutCdSsb h.2.1 k.2.1⟩
theorem setupRedCapMayReselect_apart_resumeKeepsMeasuring : Apart setupRedCapMayReselect resumeKeepsMeasuring := ⟨fun x h k => x.notBoth setupRedCapWithoutCdSsb h.2.1 k.2.1⟩
/-- The same permission, or the same duty, holds for a UE in both waits at once, which the two rules do not exclude. -/
def resumeRedCapMayReselect_with_setupRedCapMayReselect : Agree resumeRedCapMayReselect setupRedCapMayReselect :=
  ⟨upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319, timerRuns t300, setupRedCapWithoutCdSsb], by decide +kernel⟩
def resumeKeepsMeasuring_with_setupKeepsMeasuring : Agree resumeKeepsMeasuring setupKeepsMeasuring :=
  ⟨upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319, timerRuns t300], by decide +kernel⟩
def resumeMayDiscardOld_with_establishmentMayDiscardOld : Agree resumeMayDiscardOld establishmentMayDiscardOld :=
  ⟨upon (meetsInRrc "time passing") establishmentDiscardsReports [resumeTwoDaysOn, establishmentTwoDaysOn], by decide +kernel⟩
/-- Both procedures initiated since the same cause, for which upper layers gave NSAG information. -/
def resumeAppliesNsag_with_setupAppliesNsag : Agree resumeAppliesNsag setupAppliesNsag :=
  ⟨siAfterDeeds (upon (askedByUpper resumeRequest) setupNsagApplied [rejectUpperResume, setupNsagGiven]) [resumeStart, initiates setupProcedure], by decide +kernel⟩
/-- A reject that is not of an RNA update, after which the UE resumes again at once. -/
def resumeKeepsPendingRna_with_rejectSetsPendingRna : Agree resumeKeepsPendingRna rejectSetsPendingRna :=
  ⟨siAfterDeeds (rejectAt rrcResumeRequest [] rejectPendingRna [] (done := false)) [resumeStart], by decide +kernel⟩
theorem resumeRelayTells_apart_rejectRelayTells : Apart resumeRelayTells rejectRelayTells := ⟨fun x h k => by
  have no (a : Act) (e : x.after a = true) (d : a.verb ≠ (receivesRrc {}).verb) : False := d (resumeNoMessage x a _ e k.1)
  rcases h.1 with a | a
  · exact no _ a (by decide +kernel)
  · simp only [resumeFails, resumeSdtFails, Bool.or_eq_true, Bool.and_eq_true, List.any_cons, List.any_nil] at a
    rcases a with a | ⟨_, a | ⟨_, a | a | a | a | a⟩⟩
    · exact no _ a.1 (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact no _ a (by decide +kernel)
    · exact Bool.noConfusion a⟩

/-- A request with its three contents, sent after the steps that come before it. -/
def resumeWholeRequest : RrcDeed resumeRequests :=
  siWithValues (siAfterDeeds (upon (askedByUpper resumeRequest) (resumeExample "mo-Data") [rejectUpperResume, givenByUpper resumeCause "mo-Data"]) (resumeStart :: resumeAfterKeys)) resumeExampleValues
def resumeCauseSet_with_resumeSubmitsLast : Agree resumeCauseSet resumeSubmitsLast := ⟨resumeWholeRequest, by decide +kernel⟩

/-! ## RRCResumeComplete: the answer of the scenario, where every rule on its content is at work -/

def resumeWholeAnswer : RrcDeed [submission rrcResumeComplete] := siWithValues (resumeAnswer resumeFullAsked resumeFullFields resumeFullFacts) resumeFullValues
def resumeCompleteNas_with_resumeCompleteTxDc : Agree resumeCompleteNas resumeCompleteTxDc := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteIdleResults : Agree resumeCompleteNas resumeCompleteIdleResults := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteReselection : Agree resumeCompleteNas resumeCompleteReselection := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteMeasAvailable : Agree resumeCompleteNas resumeCompleteMeasAvailable := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteScg : Agree resumeCompleteNas resumeCompleteScg := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteLogs : Agree resumeCompleteNas resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteReports : Agree resumeCompleteNas resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteStatus : Agree resumeCompleteNas resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteGaps : Agree resumeCompleteNas resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteInterruption : Agree resumeCompleteNas resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteApplicability : Agree resumeCompleteNas resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteNas_with_resumeCompleteLocations : Agree resumeCompleteNas resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteIdleResults : Agree resumeCompleteTxDc resumeCompleteIdleResults := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteReselection : Agree resumeCompleteTxDc resumeCompleteReselection := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteMeasAvailable : Agree resumeCompleteTxDc resumeCompleteMeasAvailable := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteScg : Agree resumeCompleteTxDc resumeCompleteScg := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteLogs : Agree resumeCompleteTxDc resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteReports : Agree resumeCompleteTxDc resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteStatus : Agree resumeCompleteTxDc resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteGaps : Agree resumeCompleteTxDc resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteInterruption : Agree resumeCompleteTxDc resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteApplicability : Agree resumeCompleteTxDc resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteTxDc_with_resumeCompleteLocations : Agree resumeCompleteTxDc resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteReselection : Agree resumeCompleteIdleResults resumeCompleteReselection := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteMeasAvailable : Agree resumeCompleteIdleResults resumeCompleteMeasAvailable := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteScg : Agree resumeCompleteIdleResults resumeCompleteScg := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteLogs : Agree resumeCompleteIdleResults resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteReports : Agree resumeCompleteIdleResults resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteStatus : Agree resumeCompleteIdleResults resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteGaps : Agree resumeCompleteIdleResults resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteInterruption : Agree resumeCompleteIdleResults resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteApplicability : Agree resumeCompleteIdleResults resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteIdleResults_with_resumeCompleteLocations : Agree resumeCompleteIdleResults resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteMeasAvailable : Agree resumeCompleteReselection resumeCompleteMeasAvailable := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteScg : Agree resumeCompleteReselection resumeCompleteScg := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteLogs : Agree resumeCompleteReselection resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteReports : Agree resumeCompleteReselection resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteStatus : Agree resumeCompleteReselection resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteGaps : Agree resumeCompleteReselection resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteInterruption : Agree resumeCompleteReselection resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteApplicability : Agree resumeCompleteReselection resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReselection_with_resumeCompleteLocations : Agree resumeCompleteReselection resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteScg : Agree resumeCompleteMeasAvailable resumeCompleteScg := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteLogs : Agree resumeCompleteMeasAvailable resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteReports : Agree resumeCompleteMeasAvailable resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteStatus : Agree resumeCompleteMeasAvailable resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteGaps : Agree resumeCompleteMeasAvailable resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteInterruption : Agree resumeCompleteMeasAvailable resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteApplicability : Agree resumeCompleteMeasAvailable resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteMeasAvailable_with_resumeCompleteLocations : Agree resumeCompleteMeasAvailable resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteLogs : Agree resumeCompleteScg resumeCompleteLogs := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteReports : Agree resumeCompleteScg resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteStatus : Agree resumeCompleteScg resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteGaps : Agree resumeCompleteScg resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteInterruption : Agree resumeCompleteScg resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteApplicability : Agree resumeCompleteScg resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteScg_with_resumeCompleteLocations : Agree resumeCompleteScg resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteReports : Agree resumeCompleteLogs resumeCompleteReports := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteStatus : Agree resumeCompleteLogs resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteGaps : Agree resumeCompleteLogs resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteInterruption : Agree resumeCompleteLogs resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteApplicability : Agree resumeCompleteLogs resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteLogs_with_resumeCompleteLocations : Agree resumeCompleteLogs resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReports_with_resumeCompleteStatus : Agree resumeCompleteReports resumeCompleteStatus := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReports_with_resumeCompleteGaps : Agree resumeCompleteReports resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReports_with_resumeCompleteInterruption : Agree resumeCompleteReports resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReports_with_resumeCompleteApplicability : Agree resumeCompleteReports resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteReports_with_resumeCompleteLocations : Agree resumeCompleteReports resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteStatus_with_resumeCompleteGaps : Agree resumeCompleteStatus resumeCompleteGaps := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteStatus_with_resumeCompleteInterruption : Agree resumeCompleteStatus resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteStatus_with_resumeCompleteApplicability : Agree resumeCompleteStatus resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteStatus_with_resumeCompleteLocations : Agree resumeCompleteStatus resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteGaps_with_resumeCompleteInterruption : Agree resumeCompleteGaps resumeCompleteInterruption := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteGaps_with_resumeCompleteApplicability : Agree resumeCompleteGaps resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteGaps_with_resumeCompleteLocations : Agree resumeCompleteGaps resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteInterruption_with_resumeCompleteApplicability : Agree resumeCompleteInterruption resumeCompleteApplicability := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteInterruption_with_resumeCompleteLocations : Agree resumeCompleteInterruption resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩
def resumeCompleteApplicability_with_resumeCompleteLocations : Agree resumeCompleteApplicability resumeCompleteLocations := ⟨resumeWholeAnswer, by decide +kernel⟩

end FiveG.NrRrc
