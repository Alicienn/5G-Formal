import FiveG.Mac.BwpSubjects

/-! Pairs of the rules about bandwidth parts that judge the same situations: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Mac

theorem activeBwpUse_apart_dormantBwpUse : Apart activeBwpUse dormantBwpUse := ⟨fun x h k => by simp_all⟩
theorem activeBwpUse_apart_inactiveBwpUse : Apart activeBwpUse inactiveBwpUse := ⟨fun x h k => by simp_all⟩
theorem dormantBwpUse_apart_inactiveBwpUse : Apart dormantBwpUse inactiveBwpUse := ⟨fun x h k => by simp_all⟩
/-- A Random Access procedure starts on the SpCell, without PRACH occasions on its active UL BWP, while bwp-InactivityTimer runs. -/
def raBwpSwitch_with_raStopsInactivity : Agree raBwpSwitch raStopsInactivity :=
  ⟨answer _ (initiates "PCell") [switchesBwp "PCell" uplinkDir "BWP 0", switchesBwp "PCell" downlink "BWP 0", stops bwpInactivityTimer "PCell"]
    { facts := [cell spCell "PCell", activeBwp "PCell" uplinkDir "BWP 1", activeBwp "PCell" downlink "BWP 1", bwpRole initialUlBwp "PCell" "BWP 0", bwpRole initialDlBwp "PCell" "BWP 0"], timers := [(bwpInactivityTimer, "PCell")] }, by decide +kernel⟩

end FiveG.Mac
