import FiveG.NetworkSelection.Candidates

/-! The choice of a PLMN: which one is selected, in automatic mode, for disaster roaming, in user reselection and by periodic attempts, and for access to RLOS (23.122 3.1, 4.4.3.0, 4.4.3.1.1, 4.4.3.2.1, 4.4.3.3, 4.4.3.5). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- The combination has been attempted. The HPLMN or EHPLMN, and a PLMN of the "PLMN Selector", are each one item of the order: they are tried once attempted in one access technology. -/
def SelectionAttempt.exhausted (x : SelectionAttempt) (o : Offer) : Bool :=
  let step := (x.view.ordinaryPlace false o).step
  x.tried.contains o.combination || ((step == 1 || (step == 2 && x.view.sim.old)) && x.tried.any (·.network == o.network))
/-- The combinations that this procedure should have attempted before `o`. -/
def SelectionAttempt.ahead (x : SelectionAttempt) (procedure : String) (o : Offer) : List Offer := x.view.offers.filter fun a => x.view.wanted procedure a && !x.exhausted a && comesBefore (x.view.place procedure) a o
/-- The combination was selected before the user reselection, and is not the HPLMN or EHPLMN of step i, which excludes nothing. -/
def SelectionAttempt.wasPrevious (x : SelectionAttempt) (o : Offer) : Bool := x.previous == some o.combination && (x.view.place userReselection o).step != 1
/-- The combinations that the phone passes over by this attempt. For disaster roaming, all candidates of steps i to v-0 come first. In user reselection, the previously selected combination comes last, or as the alternative of steps v and v-0 once steps i to iv are done. -/
def SelectionAttempt.passedOver (x : SelectionAttempt) (o : Offer) : List Offer :=
  if x.procedure = disasterSelection then (x.view.offers.filter fun a => x.view.wanted automaticSelection a && !x.exhausted a) ++ x.ahead disasterSelection o
  else if x.procedure = userReselection then
    if x.wasPrevious o then x.view.offers.filter fun a => x.view.wanted userReselection a && !x.exhausted a && !x.wasPrevious a && decide ((x.view.place userReselection a).step ≤ 4)
    else (x.ahead userReselection o).filter (!x.wasPrevious ·)
  else x.ahead x.procedure o
def periodicProcedures : List String := [higherPrioritySearch, disasterPeriodicSearch, signalLevelSearch]

/-- The phone selects and attempts registration on combinations that are available and allowable: in automatic mode in steps i to v-0, in user reselection, in the periodic attempts. -/
abbrev availableAndAllowable : Rule SelectionAttempt where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (automaticSelection :: userReselection :: periodicProcedures).contains x.procedure = true
  demands x := x.offer.isSome = true ∧ x.view.allowable x.combination = true
  respected := { view := { sim := exampleSim, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, combination := ⟨netB, .ngran⟩ }
  broken := { view := { sim := exampleSim, me := { listed := [(forbiddenPlmns, netB)] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, combination := ⟨netB, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableAndAllowable.watch : Watch availableAndAllowable where read := attemptsSeen

/-- In automatic selection, the phone attempts the combinations in this order: i) the HPLMN, or the highest priority EHPLMN that is available if this list is present and not empty; ii) the "User Controlled PLMN Selector with Access Technology", in priority order; iii) the "Operator Controlled PLMN Selector with Access Technology", in priority order; iv) others with high quality signal, in random order; v) others, in order of decreasing signal quality within each access technology; v-0) the lower selection-priority list, in priority order if it says "Descending priority", randomly otherwise. The combinations of this last list are left out of iv and v.
For disaster roaming services then: v-a) the registered PLMN in E-UTRAN, if it broadcasts the disaster related indication or a list that includes itself; vi) the PLMNs of the "list of PLMN(s) to be used in disaster condition" that applies, in its order; vi-a) other allowable PLMNs in E-UTRAN; vii) others.
The periodic attempts follow the same order among the PLMNs that they look for. In those for a higher priority PLMN, and in the option that 4.4.3.1.0 gives for a registered PLMN aborted due to SOR, the "PLMNs where registration was aborted due to SOR" have the lowest priority in iii. -/
abbrev followsOrder : Rule SelectionAttempt where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ([automaticSelection, disasterSelection] ++ periodicProcedures).contains x.procedure = true ∧ x.offer.isSome = true
  demands x := (x.offer.map x.passedOver).getD [] = []
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, combination := ⟨netA, .ngran⟩ }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, combination := ⟨netB, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followsOrder.watch : Watch followsOrder where read := attemptsSeen

/-- In user reselection in automatic mode, the phone attempts the combinations in the same order i to v-0, the previously selected combination being excluded from ii to v; this one comes last, or alternatively may be chosen in v, ignoring its signal quality, or in v-0. -/
abbrev reselectionOrder : Rule SelectionAttempt where
  sources := [⟨"23.122", "4.4.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.procedure = userReselection ∧ x.offer.isSome = true
  demands x := (x.offer.map x.passedOver).getD [] = []
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, procedure := userReselection, combination := ⟨netB, .ngran⟩, previous := some ⟨netA, .ngran⟩ }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩] }, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }] }, procedure := userReselection, combination := ⟨netA, .ngran⟩, previous := some ⟨netA, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectionOrder.watch : Watch reselectionOrder where read := attemptsSeen

/-- The phone performs steps v-a to vii, to select a PLMN for disaster roaming services, only if MINT or MINT-EPS is enabled (supported, with the indication that disaster roaming, or disaster roaming in EPS, is enabled in the UE); it is neither in 5GMM-REGISTERED state nor in 5GMM-CONNECTED mode over non-3GPP access; it has no PDN connection via an ePDG connected to EPC; and an NG-RAN cell if MINT is enabled, or an E-UTRAN cell if MINT-EPS is, of this PLMN broadcasts for it the disaster related indication, or a list that includes the UE determined PLMN with disaster condition. -/
abbrev disasterRoamingOnlyIf : Rule SelectionAttempt where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.procedure = disasterSelection
  demands x := ¬ x.view.is (registered .non) ∧ ¬ x.view.is (connected .non) ∧ ¬ x.view.is hasEpdgConnection ∧ (x.offer.any x.view.offersDisaster) = true
  respected := { view := { sim := exampleSim, me := { listed := [(forbiddenPlmns, netA)] }, facts := [supportsMint, disasterRoamingEnabled], disaster := some homeNet, offers := [{ network := netA, technology := .ngran, disasterFor := [homeNet] }] }, procedure := disasterSelection, combination := ⟨netA, .ngran⟩ }
  broken := { view := { sim := exampleSim, me := { listed := [(forbiddenPlmns, netA)] }, facts := [supportsMint], disaster := some homeNet, offers := [{ network := netA, technology := .ngran, disasterFor := [homeNet] }] }, procedure := disasterSelection, combination := ⟨netA, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRoamingOnlyIf.watch : Watch disasterRoamingOnlyIf where read := attemptsSeen

/-- In a VPLMN that is in the lower selection-priority list, the periodic attempts are for the higher priority combinations of steps i to v; in another one, for the HPLMN or an EHPLMN, or for higher priority combinations of the user controlled or operator controlled PLMN selector. From a VPLMN of the lower selection-priority list, they may also be for a higher priority PLMN of this list with a shared MCC. -/
abbrev searchesHigherPriority : Rule SelectionAttempt where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.procedure = higherPrioritySearch ∧ x.view.serving.isSome = true
  demands x := (x.offer.any x.view.higherPriority) = true ∧ (x.offer.any fun o => (x.view.place higherPrioritySearch o).step != 6 || x.view.shared o.network) = true
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, []⟩, ⟨netAbroad, []⟩, ⟨netB, []⟩] }, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netA, .ngran⟩ }
  broken := { view := { sim := exampleSim, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netA, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesHigherPriority.watch : Watch searchesHigherPriority where read := attemptsSeen

/-- The periodic attempts are limited to combinations of the same country as the current serving VPLMN; for a higher priority PLMN, this is said of steps i to iii. The exceptions allow others: from a VPLMN through satellite access with a shared MCC, whatever their MCC; to a PLMN with a shared MCC over satellite access, from any VPLMN for a higher priority PLMN, and from access that is not by satellite in disaster roaming and for signal level enhanced network selection; except in disaster roaming, from a VPLMN of the lower selection-priority list with a shared MCC, whatever their MCC, and from any VPLMN of this list to PLMNs of the list with a shared MCC. -/
abbrev staysInTheCountry : Rule SelectionAttempt where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩, ⟨"23.122", "4.4.3.3.1.2"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := periodicProcedures.contains x.procedure = true ∧ x.view.serving.isSome = true ∧ (x.procedure ≠ higherPrioritySearch ∨ (x.offer.any fun o => decide ((x.view.place higherPrioritySearch o).step ≤ 3)) = true)
  demands x := x.view.sameCountryAsServing x.combination.network = true ∨ x.view.mayLeaveCountry x.procedure x.combination = true
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, []⟩, ⟨netAbroad, []⟩, ⟨netB, []⟩] }, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netA, .ngran⟩ }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netA, []⟩, ⟨netAbroad, []⟩, ⟨netB, []⟩] }, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netAbroad, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInTheCountry.watch : Watch staysInTheCountry where read := attemptsSeen

/-- With a stored "Equivalent PLMNs" list, a periodic attempt for a higher priority PLMN only selects a PLMN of a higher priority than the equivalent PLMNs of the same country as the serving PLMN and those with a shared MCC over satellite access; through satellite access with a shared MCC, than all equivalent PLMNs. Those in the "PLMNs where registration was aborted due to SOR" are not taken into account. -/
abbrev aboveTheEquivalents : Rule SelectionAttempt where
  sources := [⟨"23.122", "4.4.3.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.procedure = higherPrioritySearch ∧ x.view.nas.equivalents ≠ [] ∧ x.view.serving.isSome = true
  demands x := (x.offer.any x.view.aboveEquivalents) = true
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netA, []⟩, ⟨netAbroad, []⟩, ⟨netB, []⟩] }, nas := { equivalents := [netB] }, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netA, .ngran⟩ }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netA, []⟩, ⟨netAbroad, []⟩, ⟨netB, []⟩] }, nas := { equivalents := [netA] }, serving := some ⟨netB, .ngran⟩, offers := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran }, { network := netAbroad, technology := .ngran }] }, procedure := higherPrioritySearch, combination := ⟨netA, .ngran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aboveTheEquivalents.watch : Watch aboveTheEquivalents where read := attemptsSeen

/-- The PLMNs offering access to RLOS that the RLOS allowed MCC list lets the phone access, those of the RLOS preferred PLMN list, and the others. -/
def View.rlosOffers (v : View) (preferred : Bool) : List Offer := v.offers.filter fun o => o.rlos && v.sim.rlosCountries.contains (mcc o.network) && v.sim.rlosPreferred.contains o.network == preferred
/-- The conditions of access to RLOS: supported, without a USIM or with one whose IMSI has an allowed MCC, in limited service state, with no registration on any PLMN. -/
def View.mayUseRlos (v : View) : Bool := v.is supportsRlos && (v.is noSim || v.sim.rlosCountries.contains (mcc v.sim.hplmn)) && v.is inLimitedService && v.is registrationImpossible

/-- A phone that supports access to RLOS, without a USIM or with an IMSI whose MCC is in the RLOS allowed MCC list, in limited service state, that can register on no PLMN and has found PLMNs offering access to RLOS, selects one of them whose MCC is in the RLOS allowed MCC list: one of the RLOS preferred PLMN list if there is any, otherwise one of the others. -/
abbrev choosesRlosPlmn : Rule RlosChoice where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.mayUseRlos = true ∧ (x.view.rlosOffers true ++ x.view.rlosOffers false) ≠ []
  demands x := x.chosen.any (fun c => ((if (x.view.rlosOffers true).isEmpty then x.view.rlosOffers false else x.view.rlosOffers true).map (·.combination)).contains c) = true
  respected := { view := { sim := { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }, facts := [supportsRlos, inLimitedService, registrationImpossible], offers := [{ network := netA, technology := .eutran, rlos := true }, { network := netB, technology := .eutran, rlos := true }] }, chosen := some ⟨netA, .eutran⟩ }
  broken := { view := { sim := { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }, facts := [supportsRlos, inLimitedService, registrationImpossible], offers := [{ network := netA, technology := .eutran, rlos := true }, { network := netB, technology := .eutran, rlos := true }] }, chosen := some ⟨netB, .eutran⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesRlosPlmn.watch : Watch choosesRlosPlmn where read := rlosChoicesSeen

def choiceScenario : List Event :=
  let selector : SimLists := { hplmn := homeNet, user := some [⟨netA, [.ngran]⟩, ⟨netB, []⟩] }
  let found : List Offer := [{ network := netA, technology := .ngran }, { network := netB, technology := .ngran, high := true }, { network := netC, technology := .ngran, high := true }]
  story 1 "ue 1" [(.fact, isUe), (.fact, simHolds selector), (.fact, meHolds {}), (.fact, networksFound found), (.deed, begins automaticSelection),
    (.deed, attempts automaticSelection ⟨netA, .ngran⟩), (.deed, attempts automaticSelection ⟨netB, .ngran⟩), (.deed, attempts automaticSelection ⟨netC, .ngran⟩),
    (.fact, previouslySelected ⟨netA, .ngran⟩), (.deed, begins userReselection), (.deed, attempts userReselection ⟨netB, .ngran⟩), (.deed, attempts userReselection ⟨netC, .ngran⟩), (.deed, attempts userReselection ⟨netA, .ngran⟩)] ++
  story 21 "ue 2" [(.fact, isUe), (.fact, simHolds exampleSim), (.fact, meHolds { listed := [(forbiddenPlmns, netA)] }), (.fact, supportsMint), (.fact, disasterRoamingEnabled), (.fact, networksFound [{ network := netA, technology := .ngran, disasterFor := [homeNet] }]),
    (.deed, begins automaticSelection), (.deed, determines homeNet true), (.deed, attempts disasterSelection ⟨netA, .ngran⟩)] ++
  story 41 "ue 3" [(.fact, isUe), (.fact, simHolds selector), (.fact, meHolds {}), (.cause, nasGives { equivalents := [netB] }), (.fact, networksFound found), (.fact, servedBy ⟨netB, .ngran⟩), (.deed, begins higherPrioritySearch), (.deed, attempts higherPrioritySearch ⟨netA, .ngran⟩)] ++
  story 61 "ue 4" [(.fact, isUe), (.fact, simHolds { hplmn := homeNet, rlosPreferred := [netA], rlosCountries := [1] }), (.fact, supportsRlos), (.fact, inLimitedService), (.fact, registrationImpossible),
    (.fact, networksFound [{ network := netA, technology := .eutran, rlos := true }]), (.deed, attempts rlosSelection ⟨netA, .eutran⟩)]

def choiceSubject : Subject where
  title := "23.122: the choice of a PLMN"
  members := [⟨availableAndAllowable.watch⟩, ⟨followsOrder.watch⟩, ⟨reselectionOrder.watch⟩, ⟨disasterRoamingOnlyIf.watch⟩,
    ⟨searchesHigherPriority.watch⟩, ⟨staysInTheCountry.watch⟩, ⟨aboveTheEquivalents.watch⟩, ⟨choosesRlosPlmn.watch⟩]
  scenario := choiceScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
