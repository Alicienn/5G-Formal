import FiveG.NetworkSelection.Presentation

/-! The choice of an SNPN: the order in automatic mode and in user reselection, the SNPNs indicated in manual mode, and the subscription used (23.122 4.9.3.1.1, 4.9.3.1.2, 4.9.3.2.1). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-! ## The order -/

def SnpnSubscription.met (s : SnpnSubscription) (valid : Bool) : List Octets := (s.localized.filter (·.2 == valid)).map (·.1)
def SnpnSubscription.metGins (s : SnpnSubscription) (valid : Bool) : List Nat := (s.localizedGins.filter (·.2 == valid)).map (·.1)
/-- The place of the first GIN of a list that the SNPN broadcasts. -/
def placeOfGin (l : List Nat) (o : SnpnOffer) : Option Nat := l.findIdx? o.gins.contains
/-- The steps for localized services: the entries for SNPN identities, then those for GINs, whose validity information is met (`valid`) or not. -/
def SnpnSubscription.localizedPlace (s : SnpnSubscription) (valid : Bool) (first : Nat) (o : SnpnOffer) : Option Place :=
  match (s.met valid).findIdx? (· == o.snpn), placeOfGin (s.metGins valid) o with
  | some i, _ => some ⟨first, i⟩
  | none, some i => some ⟨first + 1, i⟩
  | none, none => none
/-- The steps for credentials from a credentials holder: the user controlled list, the credentials holder controlled list, that of GINs. -/
def SnpnSubscription.holderPlace (s : SnpnSubscription) (first : Nat) (o : SnpnOffer) : Option Place :=
  match s.user.findIdx? (· == o.snpn), s.byHolder.findIdx? (· == o.snpn), placeOfGin s.gins o with
  | some i, _, _ => some ⟨first, i⟩
  | none, some i, _ => some ⟨first + 1, i⟩
  | none, none, some i => some ⟨first + 2, i⟩
  | none, none, none => none
def SnpnView.subscriptions (v : SnpnView) : List SnpnSubscription := v.selected :: v.others
/-- The SNPN identity is in the SNPN selection parameters of no entry and not in those of the PLMN subscription. -/
def SnpnView.unconfigured (v : SnpnView) (o : SnpnOffer) : Bool := v.subscriptions.all fun s => !(s.user ++ s.byHolder ++ s.localized.map (·.1)).contains o.snpn
def SnpnView.isRegistered (v : SnpnView) (o : SnpnOffer) : Bool := v.registered == some o.snpn || (v.registered.isSome && v.equivalents.contains o.snpn)
def SnpnView.usesLocalized (v : SnpnView) : Bool := v.localizedUse && v.enabled
/-- Where an SNPN stands in the automatic selection: 1 to 3 for a0) 1) to 3), 4 for a), 5 for b), 6 to 9 for c) 1) to 4); in user reselection, 2 and 3 for a0), 5 for a), 6 to 9 for b), and 10 for c), the previously selected SNPN. `none`: it is no candidate. Within step 9, which has no order, all SNPNs are equal. -/
def SnpnView.place (v : SnpnView) (reselection : Bool) (o : SnpnOffer) : Option Place :=
  if reselection && v.previous == some o.snpn then some ⟨10, 0⟩
  else if !reselection && v.usesLocalized && v.byLocalized == some true && v.isRegistered o then some ⟨1, 0⟩
  else match (if v.usesLocalized && o.holder then v.selected.localizedPlace true 2 o else none) with
  | some p => some p
  | none =>
    if !reselection && v.byLocalized.isNone && v.isRegistered o then some ⟨4, 0⟩
    else if v.selected.subscribed == some o.snpn then some ⟨5, 0⟩
    else match (if v.credentials && o.holder then v.selected.holderPlace 6 o else none) with
    | some p => some p
    | none => if v.credentials && v.unconfigured o && o.open_ && (reselection || (placeOfGin v.selected.gins o).isNone) then some ⟨9, 0⟩ else none
/-- The SNPN is allowable: for an SNPN selected for localized services, it is in none of the lists of forbidden SNPNs for these; for another one, in none of the ordinary lists. -/
def SnpnView.allows (v : SnpnView) (p : Place) (snpn : Octets) : Bool := !(if p.step ≤ 3 then [temporaryLocalized, permanentLocalized] else [temporarySnpns, permanentSnpns]).any fun l => v.listed.contains (l, snpn)
/-- N1 mode was disabled in the SNPN, or voice service was not possible in N1 mode there. -/
def SnpnView.withoutN1 (v : SnpnView) (snpn : Octets) : Bool := [n1DisabledSnpns, noVoiceSnpns].any fun l => v.listed.contains (l, snpn)
/-- The SNPN is passed over: it lacks N1 mode or voice in N1 mode, and another SNPN is available. -/
def SnpnView.passes (v : SnpnView) (snpn : Octets) : Bool := v.withoutN1 snpn && v.offers.any (·.snpn != snpn)
def SnpnView.wanted (v : SnpnView) (reselection : Bool) (o : SnpnOffer) : Option Place := (v.place reselection o).filter fun p => v.allows p o.snpn && !v.passes o.snpn && !v.tried.contains o.snpn
/-- The candidates that stand before this place. -/
def SnpnView.before (v : SnpnView) (reselection : Bool) (p : Place) : List SnpnOffer := v.offers.filter fun a => (v.wanted reselection a).any (·.before p)
def SnpnView.offer (v : SnpnView) (snpn : Octets) : Option SnpnOffer := v.offers.find? (·.snpn == snpn)
def SnpnChoice.place (x : SnpnChoice) : Option Place := (x.view.offer x.chosen).bind (x.view.place x.reselection)
/-- Four SNPNs for the examples, and a phone that knows them: the first is the subscribed one, the second preferred by the user, the third reached by its GIN, the fourth for localized services. -/
def snpn1 : Octets := [0x99, 0xf9, 0x07, 0, 0, 0, 0, 0, 1]
def snpn2 : Octets := [0x99, 0xf9, 0x07, 0, 0, 0, 0, 0, 2]
def snpn3 : Octets := [0x99, 0xf9, 0x07, 0, 0, 0, 0, 0, 3]
def snpn4 : Octets := [0x99, 0xf9, 0x07, 0, 0, 0, 0, 0, 4]
def exampleSubscription : SnpnSubscription := { subscribed := some snpn1, user := [snpn2], gins := [7], localized := [(snpn4, true)] }
def exampleSnpns : SnpnView := { selected := exampleSubscription, credentials := true, localizedUse := true, enabled := true, offers := [{ snpn := snpn1 }, { snpn := snpn2, holder := true }, { snpn := snpn3, holder := true, gins := [7] }, { snpn := snpn4, holder := true }] }

/-! ## The choice -/

/-- In automatic mode, the phone selects an SNPN that is available, allowable and in one of the steps of the order: a0) if it supports access to an SNPN providing access for localized services in SNPN and this access is enabled, the SNPN last registered that was selected as result of an entry for these services whose validity information is still met, or an equivalent one; the SNPNs of the credentials holder controlled list of preferred SNPNs for localized services, then those that broadcast a GIN of the list of preferred GINs for them, with their validity information met; a) the SNPN last registered or an equivalent SNPN, except if it was selected as result of such an entry whose validity information is no longer met, or if this access is no longer enabled; b) the subscribed SNPN of the selected entry; c) if it supports access using credentials from a credentials holder, the SNPNs of the user controlled list, those of the credentials holder controlled list, those that broadcast a GIN of the list of GINs, and those that are in no SNPN selection parameters, broadcast no GIN of this list, and allow registration attempts from phones not explicitly configured to select them. The SNPNs of the lists count only if they broadcast that access using credentials from a credentials holder is supported. In user reselection, the last registered SNPN has no step of its own, the previously selected SNPN is excluded from all steps and comes last, and a GIN of the list does not exclude an SNPN from the last step of c). -/
abbrev snpnIsCandidate : Rule SnpnChoice where
  sources := [⟨"23.122", "4.9.3.1.1"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := (x.place.any fun p => x.view.allows p x.chosen) = true
  respected := { view := exampleSnpns, chosen := snpn4 }
  broken := { view := { exampleSnpns with listed := [(permanentLocalized, snpn4)] }, chosen := snpn4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnIsCandidate.watch : Watch snpnIsCandidate where read := carried "selects the SNPN"

/-- The phone selects the SNPNs in the order of these steps, and within the lists in priority order. Among SNPNs that broadcast the same GIN, and among those of the last step of the credentials holder part, the order is implementation specific. -/
abbrev snpnsInOrder : Rule SnpnChoice where
  sources := [⟨"23.122", "4.9.3.1.1"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.place.isSome = true
  demands x := (x.place.all fun p => (x.view.before x.reselection p).isEmpty) = true
  respected := { view := { exampleSnpns with tried := [snpn4, snpn1] }, chosen := snpn2 }
  broken := { view := { exampleSnpns with tried := [snpn4, snpn1] }, chosen := snpn3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnsInOrder.watch : Watch snpnsInOrder where read := carried "selects the SNPN"

/-- In automatic SNPN selection, the phone does not select an SNPN for which the N1 mode capability was disabled, nor one where voice service was not possible in N1 mode, unless no other SNPN is available. -/
abbrev n1SnpnsAvoided : Rule SnpnChoice where
  sources := [⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.view.withoutN1 x.chosen = true
  demands x := (x.view.offers.all (·.snpn == x.chosen)) = true
  respected := { view := { exampleSnpns with offers := [{ snpn := snpn1 }], listed := [(n1DisabledSnpns, snpn1)] }, chosen := snpn1 }
  broken := { view := { exampleSnpns with listed := [(n1DisabledSnpns, snpn4)] }, chosen := snpn4 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1SnpnsAvoided.watch : Watch n1SnpnsAvoided where read := carried "selects the SNPN"

/-- Where an SNPN stands for one subscription in the list shown to the user: 1 to 4 for a) 1) to 4), 5 for a) 5), 6 to 8 for b) 1) to 3). -/
def SnpnView.shownFor (v : SnpnView) (s : SnpnSubscription) (o : SnpnOffer) : Option Place :=
  match (if v.localizedUse then s.localizedPlace true 1 o else none), (if v.localizedUse then s.localizedPlace false 3 o else none) with
  | some p, _ => some p
  | none, some p => some p
  | none, none => if s.subscribed == some o.snpn then some ⟨5, 0⟩ else if v.credentials && o.holder then s.holderPlace 6 o else none
def least (l : List Nat) : Option Nat := l.foldl (fun m n => some (min (m.getD n) n)) none
/-- The step of an SNPN over all subscriptions; 9 for b) 4), any other SNPN that supports access using credentials from a credentials holder. -/
def SnpnView.shownStep (v : SnpnView) (o : SnpnOffer) : Option Nat :=
  (least ((v.subscriptions.filterMap (v.shownFor · o)).map (·.step))).or (if v.credentials && o.holder then some 9 else none)
/-- `a` has to be shown before `b`: by the steps or, in the steps for credentials from a credentials holder, by the order of a list that has both, unless another list has them in the other order. -/
def SnpnView.shownBefore (v : SnpnView) (a b : SnpnOffer) : Bool := match v.shownStep a, v.shownStep b with
  | some i, some j =>
    let first (c d : SnpnOffer) : Bool := v.subscriptions.any fun s => match v.shownFor s c, v.shownFor s d with
      | some p, some q => p.step == i && q.step == i && decide (p.index < q.index)
      | _, _ => false
    decide (i < j) || (i == j && [6, 7, 8].contains i && first a b && !first b a)
  | _, _ => false

/-- In manual mode, the phone indicates to the user any available SNPN that meets the criteria of a) or b), those of the lists of forbidden SNPNs included: a) if it supports access to an SNPN providing access for localized services in SNPN, an SNPN of a list of preferred SNPNs, or broadcasting a GIN of a list of preferred GINs, for these services, whether the validity information is met or not; the SNPN of an entry of the "list of subscriber data"; b) if it supports access to an SNPN using credentials from a credentials holder, any SNPN that broadcasts the indication that this access is supported. -/
abbrev snpnsIndicated : Rule SnpnPresentation where
  sources := [⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := (x.view.offers.all fun o => (x.view.shownStep o).isNone || x.shown.contains o.snpn) = true
  respected := { view := { exampleSnpns with listed := [(permanentSnpns, snpn3)] }, shown := [snpn4, snpn1, snpn2, snpn3] }
  broken := { view := { exampleSnpns with listed := [(permanentSnpns, snpn3)] }, shown := [snpn4, snpn1, snpn2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnsIndicated.watch : Watch snpnsIndicated where read := carried "indicates to the user the SNPNs"

/-- The SNPNs are indicated in this order: a) the SNPNs of the lists of preferred SNPNs for localized services, then those broadcasting a GIN of the lists of preferred GINs for them, with their validity information met; the same with their validity information not met; the SNPNs of the entries of the "list of subscriber data"; b) those of the user controlled lists, of the credentials holder controlled lists, those broadcasting a GIN of the lists of GINs, SNPNs of the same list in the order of this list; the others. The prioritization between lists, and the order of SNPNs that broadcast the same GIN and of the others, are implementation specific. -/
abbrev snpnsShownInOrder : Rule SnpnPresentation where
  sources := [⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := inOrder x.view.shownBefore (x.shown.filterMap x.view.offer) = true
  respected := { view := exampleSnpns, shown := [snpn4, snpn1, snpn2, snpn3] }
  broken := { view := exampleSnpns, shown := [snpn1, snpn4, snpn2, snpn3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnsShownInOrder.watch : Watch snpnsShownInOrder where read := carried "indicates to the user the SNPNs"

/-- The subscription stands for the SNPN in the step where the SNPN is shown; when this step is one of the user controlled list, the credentials holder controlled list or the list of GINs, any of these three steps will do, as NOTE 1 leaves the choice to the phone when the SNPN is in several of these lists. -/
def placedLikeShown (v : SnpnView) (s : SnpnSubscription) (o : SnpnOffer) : Bool :=
  let mine := (v.shownFor s o).map (·.step)
  if (v.shownStep o).any ([6, 7, 8].contains ·) then mine.any ([6, 7, 8].contains ·) else mine == v.shownStep o

/-- For the registration on the SNPN that the user selected, the entry of the "list of subscriber data", or the PLMN subscription, that is considered as selected is one because of which the SNPN stands in its step of this order: the one whose list for localized services includes the SNPN or a GIN that it broadcasts, with the validity information met or not as the step says; the entry of the SNPN. When the SNPN is shown because of a user controlled or credentials holder controlled list, or of a list of GINs, it is one whose list of one of these three kinds includes the SNPN, or a GIN that it broadcasts: if several do, which one is implementation specific. For the other SNPNs, the selection is implementation specific. -/
abbrev subscriptionOfSelected : Rule SnpnCredentials where
  sources := [⟨"23.122", "4.9.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ((x.view.offer x.chosen).bind x.view.shownStep).any (· ≤ 8) = true
  demands x := (x.view.offer x.chosen).any (placedLikeShown x.view x.used) = true ∧ x.used ∈ x.view.subscriptions
  respected := { view := { exampleSnpns with others := [{ subscribed := some snpn3 }] }, chosen := snpn3, used := { subscribed := some snpn3 } }
  broken := { view := { exampleSnpns with others := [{ subscribed := some snpn3 }] }, chosen := snpn3, used := exampleSubscription }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionOfSelected.watch : Watch subscriptionOfSelected where read := carried "considers as selected for the SNPN the subscription"

/-- For automatic SNPN selection and for user reselection in automatic mode, the phone selects one entry of the "list of subscriber data", or the PLMN subscription, if the list has at least one entry, or if its USIM holds a PLMN subscription for which SNPN selection parameters are provisioned in the ME. Which one is implementation specific. -/
abbrev subscriptionSelected : Rule (IdleDeed [selectsSubscription]) where
  sources := [⟨"23.122", "4.9.3.1.1"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectingSnpnAutomatically ∧ (x.is entryInList ∨ (x.is hasPlmnSubscription ∧ x.is parametersOfPlmnSubscription))
  demands x := x.done = true
  respected := { deed := selectsSubscription, known := [selectingSnpnAutomatically, entryInList] }
  broken := { deed := selectsSubscription, done := false, known := [selectingSnpnAutomatically, entryInList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionSelected.watch : Watch subscriptionSelected where read := occasions [selectsSubscription]

/-- In the SNPN selection process, the phone considers only the access networks of the NG-RAN access technology, and limits its search for the SNPN to it: in automatic mode, manual mode and user reselection, for onboarding services in SNPN or not. -/
abbrev onlyNgranForSnpns : Rule (IdleDeed [snpnSearchOutsideNgran]) where
  sources := [⟨"23.122", "4.9.1"⟩, ⟨"23.122", "4.9.3.1.1"⟩, ⟨"23.122", "4.9.3.1.2"⟩, ⟨"23.122", "4.9.3.1.3"⟩, ⟨"23.122", "4.9.3.1.4"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is snpnMode
  demands x := x.done = false
  respected := { deed := snpnSearchOutsideNgran, done := false, known := [snpnMode] }
  broken := { deed := snpnSearchOutsideNgran, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyNgranForSnpns.watch : Watch onlyNgranForSnpns where read := occasions [snpnSearchOutsideNgran]

def snpnChoiceScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, selectingSnpnAutomatically), (.fact, entryInList), (.deed, selectsSubscription)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, snpnMode), (.omission, snpnSearchOutsideNgran)] ++
  story 8 "ue 3" [(.deed, selectsSnpn { view := exampleSnpns, chosen := snpn4 })] ++
  story 9 "ue 4" [(.deed, selectsSnpn { view := { exampleSnpns with offers := [{ snpn := snpn1 }], listed := [(n1DisabledSnpns, snpn1)] }, chosen := snpn1 })] ++
  story 10 "ue 5" [(.deed, presentsSnpns { view := exampleSnpns, shown := [snpn4, snpn1, snpn2, snpn3] })] ++
  story 11 "ue 6" [(.deed, considersSelected { view := exampleSnpns, chosen := snpn2, used := exampleSubscription })]

def snpnChoiceSubject : Subject where
  title := "23.122: choice of an SNPN"
  members := [⟨snpnIsCandidate.watch⟩, ⟨snpnsInOrder.watch⟩, ⟨n1SnpnsAvoided.watch⟩, ⟨snpnsIndicated.watch⟩,
    ⟨snpnsShownInOrder.watch⟩, ⟨subscriptionOfSelected.watch⟩, ⟨subscriptionSelected.watch⟩, ⟨onlyNgranForSnpns.watch⟩]
  scenario := snpnChoiceScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
