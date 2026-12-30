import FiveG.NetworkSelection.Reading

/-! What bars a PLMN, or a PLMN in one access technology, as a candidate for the selection (23.122 3.1, 4.4.3.1.1, 4.4.3.2.1, 4.4.3.3, 4.4.3.5). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-! ## Networks of the examples -/

def homeNet : Octets := [0x00, 0xf1, 0x10]
def netA : Octets := [0x00, 0xf1, 0x20]
def netB : Octets := [0x00, 0xf1, 0x30]
def netC : Octets := [0x00, 0xf1, 0x40]
/-- One of another country, and one with the shared MCC 901. -/
def netAbroad : Octets := [0x00, 0xf2, 0x10]
def netShared : Octets := [0x09, 0xf1, 0x10]
def exampleSim : SimLists := { hplmn := homeNet }

/-- The procedures of automatic selection, with the periodic attempts, which follow the same requirements. -/
def automaticProcedures : List String := [automaticSelection, disasterSelection, higherPrioritySearch, disasterPeriodicSearch, signalLevelSearch]

/-- A phone with voice capability ignores PLMNs for which it has identified at least one GSM COMPACT; not during the investigation scan. This is requirement a, which also holds for the user reselection. -/
abbrev compactPlmnsIgnored : Rule Candidate where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.compactBars x.offer = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, facts := [voiceCapable], offers := [{ network := netA, technology := .gsmCompact }] }, offer := { network := netA, technology := .gsm }, considered := false }
  broken := { view := { sim := exampleSim, facts := [voiceCapable], offers := [{ network := netA, technology := .gsmCompact }] }, offer := { network := netA, technology := .gsm }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compactPlmnsIgnored.watch : Watch compactPlmnsIgnored where read := candidatesSeen

/-- In automatic PLMN selection, a PLMN of one of the lists of PLMNs without a capability is no candidate for the access technologies of this list, unless no other PLMN is available: E-UTRAN where voice service was not possible in E-UTRAN or E-UTRAN is not allowed; satellite NG-RAN or satellite E-UTRAN where it is not allowed; NG-RAN and satellite NG-RAN where voice service was not possible in N1 mode or N1 mode is not allowed; satellite NG-RAN where voice service was not possible over it; E-UTRAN in NB-S1 mode where NB-IoT is not allowed. In other access technologies this does not prevent the selection. The rule is judged whenever another PLMN is available, allowable or not. Requirement r lifts the list "PLMNs with E-UTRAN not allowed" for disaster roaming. -/
abbrev noCapabilityNoCandidate : Rule Candidate where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.me.lacksCapability x.offer.combination = true ∧ x.view.otherAvailable x.offer.network = true ∧ ¬ (x.procedure = disasterSelection ∧ x.view.offersDisaster x.offer = true)
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, me := { listed := [(eutranNotAllowed, netA)] }, offers := [{ network := netB, technology := .ngran }] }, offer := { network := netA, technology := .eutran }, considered := false }
  broken := { view := { sim := exampleSim, me := { listed := [(eutranNotAllowed, netA)] }, offers := [{ network := netB, technology := .ngran }] }, offer := { network := netA, technology := .eutran }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCapabilityNoCandidate.watch : Watch noCapabilityNoCandidate where read := candidatesSeen

/-- In steps i to vii, a PLMN where voice service was not possible is no candidate, in any access technology, unless it is available in GERAN or UTRAN or no other allowed PLMN is available. This is requirement i, which does not hold for the user reselection. -/
abbrev voicelessPlmnsAvoided : Rule Candidate where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := automaticProcedures.contains x.procedure = true ∧ x.view.voiceless x.offer = true ∧ x.view.otherAllowable x.offer.network = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, me := { listed := [(noVoiceInN1, netA)] }, offers := [{ network := netB, technology := .ngran }] }, offer := { network := netA, technology := .ngran }, considered := false }
  broken := { view := { sim := exampleSim, me := { listed := [(noVoiceInN1, netA)] }, offers := [{ network := netB, technology := .ngran }] }, offer := { network := netA, technology := .ngran }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voicelessPlmnsAvoided.watch : Watch voicelessPlmnsAvoided where read := candidatesSeen

/-- The phone does not consider a PLMN that does not advertise a feature that it needs: EMM-REGISTERED without PDN connection, if it only supports this; EPS services with control plane CIoT EPS optimization, if it only supports this, with or without overhead reduction, and camps on an E-UTRA cell that is not an NB-IoT cell; both in steps i to v-0. In steps i to vii: eCall over IMS, for a phone in eCall only mode, unless the PLMN is available in GERAN or UTRAN; the control plane CIoT 5GS optimization, if it only supports this and camps on an E-UTRA cell connected to 5GCN that is not an NB-IoT cell; its preferred CIoT network behaviour, if it supports CIoT 5GS optimizations; support of RedCap or eRedCap UEs, for such a UE that camps on an NR cell connected to 5GCN. The two last ones are not among the requirements of the user reselection. -/
abbrev featuresNeeded : Rule Candidate where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.lacksFeature x.procedure x.offer = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, facts := [eCallOnly] }, offer := { network := netA, technology := .ngran, lacks := [eCallOverIms] }, considered := false }
  broken := { view := { sim := exampleSim, facts := [eCallOnly] }, offer := { network := netA, technology := .ngran, lacks := [eCallOverIms] }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresNeeded.watch : Watch featuresNeeded where read := candidatesSeen

/-- A phone that supports CAG considers a PLMN indicated by an NG-RAN cell only if the cell is a CAG cell that broadcasts for this PLMN a CAG-ID authorized by the entry of the PLMN in its "CAG information list", or is not a CAG cell and no entry for the PLMN says that it is only allowed to access 5GS via CAG cells. With an empty list, or none, the cell must not be a CAG cell. This is requirement m. -/
abbrev cagDecides : Rule Candidate where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.cagBars x.offer = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, facts := [supportsCag] }, offer := { network := netA, technology := .ngran, cags := [7], openCell := false }, considered := false }
  broken := { view := { sim := exampleSim, facts := [supportsCag] }, offer := { network := netA, technology := .ngran, cags := [7], openCell := false }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagDecides.watch : Watch cagDecides where read := candidatesSeen

/-- In automatic selection, a PLMN of the "PLMNs not allowed to operate at the present UE location" is a candidate for satellite NG-RAN or satellite E-UTRAN only if the current location is known, one is stored for the entry, and the distance is larger than the implementation specific value; so is a combination of the "LSP PLMNs not allowed to operate at the present UE location" for NG-RAN or E-UTRAN. In other access technologies this does not prevent the selection. -/
abbrev notAtThisPlace : Rule Candidate where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.me.barredHere x.offer.combination = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, me := { placed := [⟨⟨netA, .satelliteNgran⟩, false, false⟩] } }, offer := { network := netA, technology := .satelliteNgran }, considered := false }
  broken := { view := { sim := exampleSim, me := { placed := [⟨⟨netA, .satelliteNgran⟩, false, false⟩] } }, offer := { network := netA, technology := .satelliteNgran }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notAtThisPlace.watch : Watch notAtThisPlace where read := candidatesSeen

/-- In automatic selection, a combination restricted by the access technology utilization control is no candidate, except for disaster roaming services on an allowable PLMN as requirement r says. -/
abbrev restrictedNoCandidate : Rule Candidate where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (userReselection :: automaticProcedures).contains x.procedure = true ∧ x.view.restrictionBars x.procedure x.offer = true
  demands x := x.considered = false
  respected := { view := { sim := exampleSim, me := { restricted := [⟨netA, .eutran⟩] } }, offer := { network := netA, technology := .eutran }, considered := false }
  broken := { view := { sim := exampleSim, me := { restricted := [⟨netA, .eutran⟩] } }, offer := { network := netA, technology := .eutran }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedNoCandidate.watch : Watch restrictedNoCandidate where read := candidatesSeen

/-- If signal level enhanced network selection is applicable, a combination received below the "Operator controlled signal threshold per access technology" is no candidate: in steps i, ii, iii, v and v-0 of automatic selection and of user reselection; in steps i, ii and iii of the periodic attempts for a higher priority PLMN; in all steps of the periodic attempts for signal level enhanced network selection. -/
abbrev tooWeakNoCandidate : Rule Candidate where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.thresholdBars x.procedure x.offer = true
  demands x := x.considered = false
  respected := { view := { sim := { hplmn := homeNet, thresholds := [(.ngran, -9000)] }, facts := [senseApplicable] }, offer := { network := netA, technology := .ngran, quality := -9500 }, considered := false }
  broken := { view := { sim := { hplmn := homeNet, thresholds := [(.ngran, -9000)] }, facts := [senseApplicable] }, offer := { network := netA, technology := .ngran, quality := -9500 }, considered := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tooWeakNoCandidate.watch : Watch tooWeakNoCandidate where read := candidatesSeen

def candidateScenario : List Event :=
  let sees (first : Nat) (node : String) (sim : SimLists) (me : MeLists) (facts : List Act) (offers : List Offer) (c : Combination) : List Event :=
    story first node ([(.fact, isUe), (.fact, simHolds sim), (.fact, meHolds me), (.fact, networksFound offers)] ++ facts.map (.fact, ·) ++ [(.deed, begins automaticSelection), (.omission, considers c)])
  sees 1 "ue 1" exampleSim {} [voiceCapable] [{ network := netA, technology := .gsmCompact }, { network := netA, technology := .gsm }] ⟨netA, .gsm⟩ ++
  sees 11 "ue 2" exampleSim { listed := [(eutranNotAllowed, netA)] } [] [{ network := netA, technology := .eutran }, { network := netB, technology := .ngran }] ⟨netA, .eutran⟩ ++
  sees 21 "ue 3" exampleSim { listed := [(noVoiceInN1, netA)] } [] [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }] ⟨netA, .ngran⟩ ++
  sees 31 "ue 4" exampleSim {} [eCallOnly] [{ network := netA, technology := .ngran, lacks := [eCallOverIms] }] ⟨netA, .ngran⟩ ++
  sees 41 "ue 5" exampleSim {} [supportsCag] [{ network := netA, technology := .ngran, cags := [7], openCell := false }] ⟨netA, .ngran⟩ ++
  sees 51 "ue 6" exampleSim { placed := [⟨⟨netA, .satelliteNgran⟩, false, false⟩] } [] [{ network := netA, technology := .satelliteNgran }] ⟨netA, .satelliteNgran⟩ ++
  sees 61 "ue 7" exampleSim { restricted := [⟨netA, .eutran⟩] } [] [{ network := netA, technology := .eutran }] ⟨netA, .eutran⟩ ++
  sees 71 "ue 8" { hplmn := homeNet, thresholds := [(.ngran, -9000)] } {} [senseApplicable] [{ network := netA, technology := .ngran, quality := -9500 }] ⟨netA, .ngran⟩

def candidateSubject : Subject where
  title := "23.122: what bars a candidate"
  members := [⟨compactPlmnsIgnored.watch⟩, ⟨noCapabilityNoCandidate.watch⟩, ⟨voicelessPlmnsAvoided.watch⟩, ⟨featuresNeeded.watch⟩,
    ⟨cagDecides.watch⟩, ⟨notAtThisPlace.watch⟩, ⟨restrictedNoCandidate.watch⟩, ⟨tooWeakNoCandidate.watch⟩]
  scenario := candidateScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
