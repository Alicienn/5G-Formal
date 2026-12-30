import FiveG.Pfcp.MultiAccess

/-! Access performance measurements, and the reports of the availability of an access (5.20.3 to 5.20.6). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Access performance and access availability -/

/-- When the PMF functionality is activated, the SMF sets PMFI in the PMF Control Information, whether or not single QoS flows are measured; and it sets PQPM, with the QFIs of these flows, when it determined that access performance is measured for them. -/
abbrev pmfControlSaysWhatToMeasure : Rule (AimSeen [.performanceMeasured]) where
  sources := [⟨"29.244", "5.20.3.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (x.request.inside 220).bit 224 1 = true ∧ (x.request.inside 220).bit 224 3 = (x.value.head? == some 1) ∧ ∀ q ∈ x.value.drop 1, q ∈ (((x.request.inside 220).first 224).getD []).drop 2
  respected := { aim := .performanceMeasured, value := [1, 5, 6], message := .sessionEstablishmentRequest, request := [(220, ie 223 [1] ++ ie 224 [5, 2, 5, 6])], after := [] }
  broken := { aim := .performanceMeasured, value := [1, 5, 6], message := .sessionEstablishmentRequest, request := [(220, ie 223 [1] ++ ie 224 [1, 1, 5])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfControlSaysWhatToMeasure.watch : Watch pmfControlSaysWhatToMeasure where read := observe (aimsSeen [.performanceMeasured])

/-- When the UE does not support PMF RTT measurements, the UPF announced that it measures the RTT without the PMF, and a MAR has ATSSS-LL with the mode "Smallest Delay", the SMF should set DRTTI in the PMF Control Information. -/
abbrev rttWithoutPmfShouldBeAsked : Rule (AimSeen [.smallestDelayWithoutPmf]) where
  sources := [⟨"29.244", "5.20.3.1"⟩]
  strength := .should
  actors := ["SMF", "CP function"]
  applies x := x.supports .rttWithoutPmf = true ∧ (marsIn x.after).any (fun m => functionalityOf m.elements == some 0 && modeOf m.elements == some 1) = true
  demands x := (x.request.inside 220).bit 224 2 = true
  respected := { aim := .smallestDelayWithoutPmf, message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 1], request := [(220, ie 223 [1] ++ ie 224 [3, 0])], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .smallestDelayWithoutPmf, message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 0, 1], request := [(220, ie 223 [1] ++ ie 224 [1, 0])], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rttWithoutPmfShouldBeAsked.watch : Watch rttWithoutPmfShouldBeAsked where read := observe (aimsSeen [.smallestDelayWithoutPmf])

/-- What the PMF Address Information has for a session of this type: 2 MAC addresses, for Ethernet; 1 an IP address with ports. -/
def pmfAddressKind (asked : Elements) : Nat := if (asked.first 113).map lowBits == some 5 then 2 else 1
/-- Each PMF Parameters that the UPF returns: its QFI, and what its address information has. -/
def pmfPairs (l : Elements) : List (Option Octets × Nat) := ((l.inside 221).contents 227).map fun o => let e := elementsOf o; (e.first 124, if e.bit 230 3 then 2 else if e.bit 230 1 || e.bit 230 2 then 1 else 0)
/-- For the PMF, the UPF allocates a default pair of UDP ports, one for each access, for an IP session, or of MAC addresses for an Ethernet one, and returns it in PMF Parameters without a QFI; when single QoS flows are measured, it also returns such a pair for each QFI of the PMF Control Information, in PMF Parameters with this QFI. -/
abbrev pmfAddressesAreReturned : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.3.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := (x.asked.inside 220).bit 224 1 = true ∧ x.asked.has 113 = true ∧ x.request = .sessionEstablishmentRequest
  demands x := (pmfPairs x.given).any (fun p => p.1 == none && p.2 == pmfAddressKind x.asked) = true ∧ ((x.asked.inside 220).bit 224 3 = true → ∀ q ∈ (((x.asked.inside 220).first 224).getD []).drop 2, (pmfPairs x.given).contains (some [q], pmfAddressKind x.asked) = true)
  respected := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 224 [5, 2, 5, 6])], given := [(221, group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]] ++ group 227 [ie 124 [5], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]] ++ group 227 [ie 124 [6], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 224 [5, 2, 5, 6])], given := [(221, group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]] ++ group 227 [ie 124 [5], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfAddressesAreReturned.watch : Watch pmfAddressesAreReturned where read := observe (answered 220 (·.has 220))

/-- A downlink PDR for GBR traffic of an MA PDU session that does not use the Redundant steering mode has a FAR and no MAR. -/
abbrev otherGbrTrafficHasNoMar : Rule (AimSeen [.guaranteedWithoutRedundancy]) where
  sources := [⟨"29.244", "5.20.4.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => !(farsOf x.after p).isEmpty && !p.elements.has 170) = true
  respected := { aim := .guaranteedWithoutRedundancy, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .guaranteedWithoutRedundancy, ids := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherGbrTrafficHasNoMar.watch : Watch otherGbrTrafficHasNoMar where read := observe (aimsSeen [.guaranteedWithoutRedundancy])

/-- When an SRR asks for reports on the availability of the accesses, the UPF reports a change that it detects with an Access Availability Report, which has the access type and whether this access is now available. -/
abbrev accessChangeIsReported : Rule (AimSeen [.accessChangeDetected]) where
  sources := [⟨"29.244", "5.20.4.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.after.any (fun r => r.kind == 212 && (r.elements.inside 216).bit 217 1) = true
  demands x := x.message = .sessionReportRequest ∧ x.request.bit 39 6 = true ∧ ((x.request.contents 214).flatMap fun o => ((elementsOf o).inside 218).contents 219).contains [x.value.getD 0 0 + 4 * x.value.getD 1 0] = true
  respected := { aim := .accessChangeDetected, value := [1, 1], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 218 [ie 219 [5]])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨212, 1, [(216, ie 217 [1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨212, 1, [(216, ie 217 [1])]⟩] }
  broken := { aim := .accessChangeDetected, value := [1, 1], message := .sessionReportRequest, request := [(39, [32]), (214, ie 215 [1] ++ group 218 [ie 219 [1]])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨212, 1, [(216, ie 217 [1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨212, 1, [(216, ie 217 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessChangeIsReported.watch : Watch accessChangeIsReported where read := observe (aimsSeen [.accessChangeDetected])

/-- The request has an Update MAR for this MAR that adds the information of the access with a FAR, or takes it away with a null length. -/
def marUpdated {l : List ServiceAim} (x : AimSeen l) (added : Bool) (mar : Nat) : Bool := (x.request.contents 169).any fun o =>
  let u := elementsOf o; let second := x.value.head? == some 1
  (u.first 170).map number == some mar && if added then (u.inside (if second then 167 else 166)).has 108 else u.contains (if second then 176 else 175, [])
/-- When an access of an MA PDU session is lost for good, the SMF sends a PFCP Session Modification Request with an Update MAR that removes the forwarding action information for this access; when a new access is available, one with an Update MAR that adds it. -/
abbrev marFollowsTheAccesses : Rule (AimSeen [.accessGone, .accessAdded]) where
  sources := [⟨"29.244", "5.20.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, marUpdated x (x.aim == .accessAdded) i = true
  respected := { aim := .accessGone, ids := [1], value := [1], message := .sessionModificationRequest, request := [(169, ie 170 [0, 1] ++ ie 176 [])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .accessGone, ids := [1], value := [1], message := .sessionModificationRequest, request := [(169, ie 170 [0, 1] ++ ie 175 [])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marFollowsTheAccesses.watch : Watch marFollowsTheAccesses where read := observe (aimsSeen [.accessGone, .accessAdded])

/-- When an access becomes unavailable for a time, the SMF tells the UPF with an Access Availability Information in a PFCP Session Modification Request. -/
abbrev transientLossIsNotified : Rule (AimSeen [.accessLost]) where
  sources := [⟨"29.244", "5.20.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ ((x.request.contents 219).contains [x.value.getD 0 0 + 0]) = true
  respected := { aim := .accessLost, value := [1], message := .sessionModificationRequest, request := [(219, [1])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .accessLost, value := [1], message := .sessionModificationRequest, request := [(219, [5])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transientLossIsNotified.watch : Watch transientLossIsNotified where read := observe (aimsSeen [.accessLost])

/-- When such an access is available again, the SMF should tell the UPF in the same way. -/
abbrev returnShouldBeNotified : Rule (AimSeen [.accessBack]) where
  sources := [⟨"29.244", "5.20.5"⟩]
  strength := .should
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ ((x.request.contents 219).contains [x.value.getD 0 0 + 4]) = true
  respected := { aim := .accessBack, value := [1], message := .sessionModificationRequest, request := [(219, [5])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .accessBack, value := [1], message := .sessionModificationRequest, request := [(219, [1])], before := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnShouldBeNotified.watch : Watch returnShouldBeNotified where read := observe (aimsSeen [.accessBack])

/-- The UPF sends no more traffic on an access that the SMF removed from the MAR. -/
abbrev removedAccessGetsNoTraffic : Rule (Service [.sendsOnTheRemovedAccess]) where
  sources := [⟨"29.244", "5.20.5"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.sendsOnTheRemovedAccess, [[.accessRemoved]])] = true
  demands x := x.done = false
  respected := ⟨.sendsOnTheRemovedAccess, [.accessRemoved], false⟩
  broken := ⟨.sendsOnTheRemovedAccess, [.accessRemoved], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removedAccessGetsNoTraffic.watch : Watch removedAccessGetsNoTraffic where read := observe (services [.sendsOnTheRemovedAccess])

/-- Once the SMF told the UPF that an access is unavailable for a time, the UPF should send no downlink traffic on it until the UE or the SMF says that it is available again. -/
abbrev lostAccessShouldGetNoTraffic : Rule (Service [.sendsOnTheLostAccess]) where
  sources := [⟨"29.244", "5.20.5"⟩]
  strength := .should
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.sendsOnTheLostAccess, [[.toldUnavailable]])] = true
  demands x := x.done = false
  respected := ⟨.sendsOnTheLostAccess, [.toldUnavailable], false⟩
  broken := ⟨.sendsOnTheLostAccess, [.toldUnavailable], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostAccessShouldGetNoTraffic.watch : Watch lostAccessShouldGetNoTraffic where read := observe (services [.sendsOnTheLostAccess])

/-- Each deed with the circumstances that call for it. -/
def pmfProceduresMayBeStartedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.measuresTheRtt, [[.byTheUe], [.byTheUpf]]), (.measuresTheLoss, [[.byTheUe], [.byTheUpf]]), (.reportsAnAccess, [[.byTheUe]]), (.givesAssistanceData, [[.byTheUe]]), (.asksAboutDuplication, [[.byTheUpf]])]
/-- The UE and the UPF may each start the measurements of the RTT and of the Packet Loss Rate, also for single QoS flows; the UE may report the availability of an access and provide UE Assistance Data, and the UPF may ask to suspend or resume the duplication of traffic. -/
abbrev pmfProceduresMayBeStarted : Rule (Service [.measuresTheRtt, .measuresTheLoss, .reportsAnAccess, .givesAssistanceData, .asksAboutDuplication]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .may
  actors := ["UE", "UPF", "UP function"]
  applies x := x.calledFor pmfProceduresMayBeStartedCases = true
  demands x := x.done = true
  respected := ⟨.measuresTheRtt, [.byTheUe], true⟩
  broken := ⟨.measuresTheRtt, [.byTheUe], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfProceduresMayBeStarted.watch : Watch pmfProceduresMayBeStarted where read := observe (services [.measuresTheRtt, .measuresTheLoss, .reportsAnAccess, .givesAssistanceData, .asksAboutDuplication])

/-- Only the UE reports the availability of an access or provides UE Assistance Data, and only the UPF asks to suspend or resume the duplication of traffic. -/
abbrev pmfProceduresComeFromTheRightSide : Rule (Service [.measuresTheRtt, .measuresTheLoss, .reportsAnAccess, .givesAssistanceData, .asksAboutDuplication]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UE", "UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor pmfProceduresMayBeStartedCases = true
  respected := ⟨.measuresTheRtt, [.byTheUe], true⟩
  broken := ⟨.measuresTheRtt, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfProceduresComeFromTheRightSide.watch : Watch pmfProceduresComeFromTheRightSide where read := observe (services [.measuresTheRtt, .measuresTheLoss, .reportsAnAccess, .givesAssistanceData, .asksAboutDuplication])

/-- The UE and the UPF exchange PMFP messages only through the default QoS flow or a dedicated one. -/
abbrev pmfpUsesItsFlow : Rule (Service [.usesAnotherFlowForPmfp]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UE", "UPF", "UP function"]
  applies x := x.calledFor [(.usesAnotherFlowForPmfp, [[.pmfpExchanged]])] = true
  demands x := x.done = false
  respected := ⟨.usesAnotherFlowForPmfp, [.pmfpExchanged], false⟩
  broken := ⟨.usesAnotherFlowForPmfp, [.pmfpExchanged], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfpUsesItsFlow.watch : Watch pmfpUsesItsFlow where read := observe (services [.usesAnotherFlowForPmfp])

/-- Each deed with the circumstances that call for it. -/
def pmfpMessagesAreHandledCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.learnsTheFlowOfThePmf, [[.pmfpReceived]]), (.handsToThePmf, [[.pmfpReceived]]), (.learnsTheAddressOfThePmf, [[.pmfpReceived]]), (.sendsPmfpOnTheLearntFlow, [[.pmfpToSend]]), (.usesTheAddressOfThePmf, [[.pmfpToSend]])]
/-- From an uplink PMFP message, the UPF learns the QFI of the QoS flow and the address information of the PMF in the UE, and hands the message to its own PMF functionality. Its downlink PMFP messages go through the QoS flow learnt, to the address learnt. -/
abbrev pmfpMessagesAreHandled : Rule (Service [.learnsTheFlowOfThePmf, .handsToThePmf, .learnsTheAddressOfThePmf, .sendsPmfpOnTheLearntFlow, .usesTheAddressOfThePmf]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor pmfpMessagesAreHandledCases = true
  demands x := x.done = true
  respected := ⟨.learnsTheFlowOfThePmf, [.pmfpReceived], true⟩
  broken := ⟨.learnsTheFlowOfThePmf, [.pmfpReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pmfpMessagesAreHandled.watch : Watch pmfpMessagesAreHandled where read := observe (services [.learnsTheFlowOfThePmf, .handsToThePmf, .learnsTheAddressOfThePmf, .sendsPmfpOnTheLearntFlow, .usesTheAddressOfThePmf])

/-- Each deed with the circumstances that call for it. -/
def splitOfTheUeMayBeAppliedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.appliesTheSplitOfTheUe, [[.balancedWithAssistance, .assistanceDataReceived]])]
/-- With Load Balancing and the UE Assistance Indicator, the UPF may apply the split percentages that it received in UE Assistance Data to the downlink traffic for which the SMF enabled this. -/
abbrev splitOfTheUeMayBeApplied : Rule (Service [.appliesTheSplitOfTheUe]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor splitOfTheUeMayBeAppliedCases = true
  demands x := x.done = true
  respected := ⟨.appliesTheSplitOfTheUe, [.balancedWithAssistance, .assistanceDataReceived], true⟩
  broken := ⟨.appliesTheSplitOfTheUe, [.balancedWithAssistance, .assistanceDataReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitOfTheUeMayBeApplied.watch : Watch splitOfTheUeMayBeApplied where read := observe (services [.appliesTheSplitOfTheUe])

/-- The UPF applies split percentages of the UE only with Load Balancing and the UE Assistance Indicator, and only until the UE ends the assistance. -/
abbrev splitOfTheUeNeedsItsMode : Rule (Service [.appliesTheSplitOfTheUe]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor splitOfTheUeMayBeAppliedCases = true
  respected := ⟨.appliesTheSplitOfTheUe, [.balancedWithAssistance, .assistanceDataReceived], true⟩
  broken := ⟨.appliesTheSplitOfTheUe, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitOfTheUeNeedsItsMode.watch : Watch splitOfTheUeNeedsItsMode where read := observe (services [.appliesTheSplitOfTheUe])

/-- Each deed with the circumstances that call for it. -/
def originalSplitIsKeptCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.keepsTheOriginalSplit, [[.splitOfTheUeApplied]]), (.returnsToTheOriginalSplit, [[.assistanceEnded]])]
/-- While the UPF applies the percentages of the UE, it stores the Weights that the SMF provisioned in the MAR, and applies them again when a PMF message ends the UE assistance. -/
abbrev originalSplitIsKept : Rule (Service [.keepsTheOriginalSplit, .returnsToTheOriginalSplit]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor originalSplitIsKeptCases = true
  demands x := x.done = true
  respected := ⟨.keepsTheOriginalSplit, [.splitOfTheUeApplied], true⟩
  broken := ⟨.keepsTheOriginalSplit, [.splitOfTheUeApplied], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originalSplitIsKept.watch : Watch originalSplitIsKept where read := observe (services [.keepsTheOriginalSplit, .returnsToTheOriginalSplit])

/-- Each deed with the circumstances that call for it. -/
def duplicationMayBeSuspendedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.suspendsDuplication, [[.redundantSteering]]), (.resumesDuplication, [[.redundantSteering, .duplicationSuspended]])]
/-- With the Redundant steering mode, the UPF may have the UE suspend the duplication of traffic over an access, for example while it is congested, and may have it resumed later. -/
abbrev duplicationMayBeSuspended : Rule (Service [.suspendsDuplication, .resumesDuplication]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor duplicationMayBeSuspendedCases = true
  demands x := x.done = true
  respected := ⟨.suspendsDuplication, [.redundantSteering], true⟩
  broken := ⟨.suspendsDuplication, [.redundantSteering], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationMayBeSuspended.watch : Watch duplicationMayBeSuspended where read := observe (services [.suspendsDuplication, .resumesDuplication])

/-- The UPF asks to suspend the duplication only with the Redundant steering mode, and to resume it only after it had it suspended. -/
abbrev suspensionNeedsRedundantSteering : Rule (Service [.suspendsDuplication, .resumesDuplication]) where
  sources := [⟨"29.244", "5.20.6"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor duplicationMayBeSuspendedCases = true
  respected := ⟨.suspendsDuplication, [.redundantSteering], true⟩
  broken := ⟨.suspendsDuplication, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionNeedsRedundantSteering.watch : Watch suspensionNeedsRedundantSteering where read := observe (services [.suspendsDuplication, .resumesDuplication])

end FiveG.Pfcp
