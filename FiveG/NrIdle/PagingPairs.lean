import FiveG.NrIdle.Broadcast
import FiveG.NrIdle.EarlyPaging
import FiveG.NrIdle.PowerSaving
import FiveG.NrIdle.Sidelink

/-! Pairs of rules of 38.304 clauses 6 to 8 that no example brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.NrIdle

/-- A UE with a TeDRX,CN of 2 hyperframes monitors its PO within the PTW, in a cell where pagingSearchSpace has SearchSpaceId 0. -/
def occasionWithSpaceZero_with_occasionsInWindow : Agree occasionWithSpaceZero occasionsInWindow :=
  ⟨poOf { poExample { setupLongExample with searchSpace := 0 } with half := some 1, occasions := [] }, by decide +kernel⟩

theorem monitorsForChanges_apart_remoteNeedNotMonitor : Apart monitorsForChanges remoteNeedNotMonitor := ⟨fun _ h k => h.2 k.2⟩
theorem othersAreNoWarnings : forwardsOthers ≠ forwardsWarnings := by decide +kernel
theorem relayForwardsOnlyWarnings_apart_relayMayForwardWarnings : Apart relayForwardsOnlyWarnings relayMayForwardWarnings := ⟨fun _ h k => othersAreNoWarnings (h.1.symm.trans k.1)⟩
theorem needNotMonitorPo_apart_pagingAfterWakeUp : Apart needNotMonitorPo pagingAfterWakeUp := ⟨fun _ h k => Bool.noConfusion (h.2.2.symm.trans k)⟩
theorem needNotMonitorPo_apart_poAfterPei : Apart needNotMonitorPo poAfterPei := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k)⟩
theorem monitoringOccasionsOfPo_apart_occasionWithSpaceZero : Apart monitoringOccasionsOfPo occasionWithSpaceZero := ⟨fun _ h k => h.2.1 k.2.1⟩
theorem idleOnCnPaging_apart_relayStaysInactive : Apart idleOnCnPaging relayStaysInactive := ⟨fun _ h k => k.2.2.1 h.1⟩
theorem startIsNoStop : startsWakeUp ≠ stopsWakeUp := by decide +kernel
theorem mayStartWakeUp_apart_mayStopWakeUp : Apart mayStartWakeUp mayStopWakeUp := ⟨fun _ h k => startIsNoStop (h.1.symm.trans k.1)⟩
theorem mayStopWakeUp_apart_wakeUpOnlyThen : Apart mayStopWakeUp wakeUpOnlyThen := ⟨fun _ h k => startIsNoStop (k.1.symm.trans h.1)⟩
theorem preconfigurationIsNoSib : (fromPreconfiguration == fromSib12) = false ∧ (fromPreconfiguration == fromInterCarrierSib12) = false ∧ (fromPreconfiguration == fromRelaySib12) = false := by decide +kernel
theorem configurationSources_apart_noPreconfigurationWithCell : Apart configurationSources noPreconfigurationWithCell := ⟨fun x h k => by
  have g := h.1
  simp [ConfigurationTaken.given, k.1, k.2.1, k.2.2, preconfigurationIsNoSib] at g⟩
theorem noOtherConfiguration_apart_noPreconfigurationWithCell : Apart noOtherConfiguration noPreconfigurationWithCell := ⟨fun _ h k => h.2.1 ⟨k.1, k.2.2, k.2.1⟩⟩

end FiveG.NrIdle
