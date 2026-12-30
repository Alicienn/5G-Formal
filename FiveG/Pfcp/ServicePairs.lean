import FiveG.Pfcp.ServiceSubjects

/-! Pairs of rules of the services of 5.20 to 5.31 that no course of events shows at work together: a situation in which both are respected, or the proof that there is none in which both apply. -/
namespace FiveG.Pfcp

/-! ## Steering functionalities, their proxies and the PMF -/

theorem dualStack_ethernet : Apart dualStackGetsBothFamilies ethernetShouldGetBothFamilies := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem ethernet_common : Apart ethernetShouldGetBothFamilies proxyAddressesMayBeCommon := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem ethernet_proxyType : Apart ethernetShouldGetBothFamilies proxyTypeSaysWhatItServes := ⟨fun x h k => by dsimp only at h k; grind⟩
/-- An IPv4v6 session with MPQUIC-UDP and the PMF, and an Ethernet one with MPQUIC-E and the PMF. -/
def dualStack_pmf : Agree dualStackGetsBothFamilies pmfAddressesAreReturned :=
  ⟨{ asked := [(113, [3]), (220, ie 330 [1] ++ ie 224 [1, 0])],
     given := [(221, group 331 [ie 332 ([3, 2, 0, 80] ++ List.replicate 20 2), ie 229 ([15] ++ List.replicate 40 1)] ++ group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]])] }, by decide +kernel⟩
def ethernet_pmf : Agree ethernetShouldGetBothFamilies pmfAddressesAreReturned :=
  ⟨{ asked := [(113, [5]), (220, ie 330 [4] ++ ie 224 [1, 0])],
     given := [(221, group 331 [ie 332 ([3, 5, 0, 80] ++ List.replicate 20 2), ie 229 ([15] ++ List.replicate 40 1)] ++ group 227 [ie 230 ([4] ++ List.replicate 12 2)])] }, by decide +kernel⟩

/-! ## Clock drift and the Pause of Charging -/

theorem drift_delayMeasurement : Apart driftReportNamesItsNetwork measurementOrFailure := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem starts_staysInactive : Apart newUrrStartsItsMeasurement newUrrStaysInactive := ⟨fun x h k => by
  obtain ⟨d, known, done⟩ := x
  simp [Service.calledFor] at h k
  grind⟩

end FiveG.Pfcp
