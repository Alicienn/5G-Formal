import FiveG.NetworkSelection.Choice

/-! The PLMNs shown to the user in manual mode: their order, the EHPLMNs, the CAG-IDs, access to RLOS (23.122 4.4.3.1.2). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- No element of the list should have come before an earlier one. -/
def inOrder {α : Type} (before : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (!before · a) && inOrder before l
/-- The place in the list shown to the user: as in automatic selection, but with all EHPLMNs in step i, in their order, if the SIM says that all are presented. -/
def View.shownPlace (v : View) (o : Offer) : Place := match if v.sim.showAllEhplmns == some true then v.sim.homes.findIdx? (· == o.network) else none with
  | some i => ⟨1, i⟩
  | none => v.ordinaryPlace false o
def Presentation.offers (x : Presentation) : List Offer := x.shown.filterMap fun c => x.view.offers.find? (·.combination == c)
/-- The EHPLMNs that are available, with those that are to be presented. -/
def Presentation.homesShown (x : Presentation) : Bool :=
  let here := x.view.sim.homes.filter (x.view.offers.map (·.network)).contains
  if x.view.sim.showAllEhplmns = some true then here.all (x.shown.map (·.network)).contains else (here.drop 1).all fun p => !(x.shown.map (·.network)).contains p

/-- If displayed, the PLMNs are presented in this order: i) the HPLMN or the EHPLMNs; ii) the "User Controlled", iii) the "Operator Controlled PLMN Selector with Access Technology", in priority order, or with a SIM without access technology information storage the "PLMN Selector"; iv) others with high quality signal, in random order; v) others, in order of decreasing signal quality within each access technology; v-0) the lower selection-priority list, in priority order if it says "Descending priority", randomly otherwise. -/
abbrev shownInOrder : Rule Presentation where
  sources := [⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.shown ≠ []
  demands x := inOrder (comesBefore x.view.shownPlace) x.offers = true
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, shown := [⟨netA, .ngran⟩, ⟨netB, .ngran⟩] }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, shown := [⟨netB, .ngran⟩, ⟨netA, .ngran⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shownInOrder.watch : Watch shownInOrder where read := presentationsSeen

/-- If EHPLMNs are available, an optional data field on the SIM decides whether only the highest priority one that is available is presented, or all that are available. Without this field, only the highest priority one is. -/
abbrev homesShown : Rule Presentation where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.sim.ehplmns.any (!·.isEmpty) = true
  demands x := x.homesShown = true
  respected := { view := { sim := { hplmn := homeNet, ehplmns := some [homeNet, netA] }, offers := [{ network := homeNet, technology := .ngran }, { network := netA, technology := .ngran }] }, shown := [⟨homeNet, .ngran⟩] }
  broken := { view := { sim := { hplmn := homeNet, ehplmns := some [homeNet, netA] }, offers := [{ network := homeNet, technology := .ngran }, { network := netA, technology := .ngran }] }, shown := [⟨homeNet, .ngran⟩, ⟨netA, .ngran⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homesShown.watch : Watch homesShown where read := presentationsSeen

/-- Requirement j, k or l is not met by this combination. -/
def Presentation.lacking (x : Presentation) (o : Offer) : Bool := x.view.lacksECall o || (featureNeeds.filter (!·.later)).any fun n => n.needed.all x.view.is && o.lacks.contains n.feature

/-- Requirements j, k and l of 4.4.3.1.1 apply to the list presented to the user: it holds no PLMN that does not advertise EMM-REGISTERED without PDN connection, EPS services with control plane CIoT EPS optimization, or eCall over IMS, when the phone needs this feature as these requirements say. -/
abbrev shownWithTheirFeatures : Rule Presentation where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.view.offers.any x.lacking) = true
  demands x := (x.offers.any x.lacking) = false
  respected := { view := { sim := exampleSim, facts := [eCallOnly], offers := [{ network := netA, technology := .ngran, lacks := [eCallOverIms] }, { network := netB, technology := .ngran }] }, shown := [⟨netB, .ngran⟩] }
  broken := { view := { sim := exampleSim, facts := [eCallOnly], offers := [{ network := netA, technology := .ngran, lacks := [eCallOverIms] }, { network := netB, technology := .ngran }] }, shown := [⟨netA, .ngran⟩, ⟨netB, .ngran⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shownWithTheirFeatures.watch : Watch shownWithTheirFeatures where read := presentationsSeen

/-- The CAG-ID may be shown with the PLMN: a CAG cell broadcasts it for the PLMN, and it is authorized by the "Allowed CAG list", or the cell broadcasts that the user may select it. -/
def CagPresentation.fits (x : CagPresentation) : Bool := match x.cag with
  | some c => (x.offer.cags.contains c && x.view.nas.allowedCags.contains (x.offer.network, c)) || (x.offer.cags.contains c && x.offer.manualCags.contains c)
  | none => x.offer.openCell

/-- A phone that supports CAG presents a combination of NG-RAN or satellite NG-RAN with those CAG-IDs that an available CAG cell broadcasts for the PLMN and that are authorized by the "Allowed CAG list" of the PLMN, or for which the cell also broadcasts that the user may select them manually; and without a list of CAG-IDs if an available cell of the PLMN is not a CAG cell. -/
abbrev cagsShown : Rule CagPresentation where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.is supportsCag = true ∧ anyNgran.contains x.offer.technology = true
  demands x := x.shown = x.fits
  respected := { view := { sim := exampleSim, facts := [supportsCag] }, offer := { network := netA, technology := .ngran, cags := [7], manualCags := [7] }, cag := some 7, shown := true }
  broken := { view := { sim := exampleSim, facts := [supportsCag] }, offer := { network := netA, technology := .ngran, cags := [7], manualCags := [7] }, cag := some 7, shown := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagsShown.watch : Watch cagsShown where read := cagsSeen

/-- The place of a PLMN offering access to RLOS in the list shown: the RLOS preferred PLMN list in its order, then the others. -/
def View.rlosPlace (v : View) (c : Combination) : Nat := v.sim.rlosPreferred.idxOf c.network

/-- Under the same conditions as for the automatic selection of a PLMN offering access to RLOS, the phone indicates these PLMNs in this order: those of the RLOS preferred PLMN list, in priority order, then the remaining ones, each only if its MCC is in the RLOS allowed MCC list. -/
abbrev rlosShown : Rule RlosPresentation where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.mayUseRlos = true
  demands x := x.shown.all ((x.view.rlosOffers true ++ x.view.rlosOffers false).map (·.combination)).contains = true ∧ (x.view.rlosOffers true ++ x.view.rlosOffers false).all (fun o => x.shown.contains o.combination) = true ∧ inOrder (fun a b => decide (x.view.rlosPlace a < x.view.rlosPlace b)) x.shown = true
  respected := { view := { sim := { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }, facts := [supportsRlos, inLimitedService, registrationImpossible], offers := [{ network := netA, technology := .eutran, rlos := true }, { network := netB, technology := .eutran, rlos := true }] }, shown := [⟨netA, .eutran⟩, ⟨netB, .eutran⟩] }
  broken := { view := { sim := { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }, facts := [supportsRlos, inLimitedService, registrationImpossible], offers := [{ network := netA, technology := .eutran, rlos := true }, { network := netB, technology := .eutran, rlos := true }] }, shown := [⟨netB, .eutran⟩, ⟨netA, .eutran⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlosShown.watch : Watch rlosShown where read := rlosPresentationsSeen

def presentationScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, eCallOnly), (.fact, simHolds { hplmn := homeNet, ehplmns := some [homeNet, netA], user := some [⟨netB, []⟩] }),
    (.fact, networksFound [{ network := netB, technology := .ngran }, { network := homeNet, technology := .ngran }, { network := netA, technology := .ngran }, { network := netC, technology := .ngran, lacks := [eCallOverIms] }]),
    (.deed, presents [⟨homeNet, .ngran⟩, ⟨netB, .ngran⟩])] ++
  story 11 "ue 2" [(.fact, isUe), (.fact, simHolds exampleSim), (.fact, supportsCag), (.fact, networksFound [{ network := netA, technology := .ngran, cags := [7, 8], manualCags := [7], openCell := false }]),
    (.deed, presentsCag ⟨netA, .ngran⟩ (some 7)), (.omission, presentsCag ⟨netA, .ngran⟩ (some 8)), (.omission, presentsCag ⟨netA, .ngran⟩ none)] ++
  story 21 "ue 3" [(.fact, isUe), (.fact, simHolds { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }), (.fact, supportsRlos), (.fact, inLimitedService), (.fact, registrationImpossible),
    (.fact, networksFound [{ network := netB, technology := .eutran, rlos := true }, { network := netA, technology := .eutran, rlos := true }]), (.deed, presentsRlos [⟨netA, .eutran⟩, ⟨netB, .eutran⟩])]

def presentationSubject : Subject where
  title := "23.122: the PLMNs shown to the user"
  members := [⟨shownInOrder.watch⟩, ⟨homesShown.watch⟩, ⟨shownWithTheirFeatures.watch⟩, ⟨cagsShown.watch⟩,
    ⟨rlosShown.watch⟩]
  scenario := presentationScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
