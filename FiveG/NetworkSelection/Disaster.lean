import FiveG.NetworkSelection.Choice

/-! The UE determined PLMN with disaster condition (23.122 4.4.3.1.1, requirements q1 and q2). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- Whether a PLMN is in a selector, and at which place. -/
def plmnPlace (l : List SelectorEntry) (plmn : Octets) : Option Nat := l.findIdx? (·.network == plmn)
/-- The place of a PLMN in the order of q1 and q2. `among`: those from which the phone determines. The home PLMN comes first, then the two selectors, then other PLMNs, then the lower selection-priority list. -/
def View.disasterRank (v : View) (among : List Octets) (plmn : Octets) : Place :=
  if v.firstHome among == some plmn then ⟨1, 0⟩
  else match plmnPlace v.userSelector plmn, plmnPlace v.operatorSelector plmn, plmnPlace v.lowerPriority plmn with
    | some i, _, _ => ⟨2, i⟩
    | none, some i, _ => ⟨3, i⟩
    | none, none, none => ⟨4, 0⟩
    | none, none, some i => ⟨5, if v.me.descending then i else 0⟩
/-- The PLMNs of the lists broadcast by the cells that count for disaster roaming, and the available PLMNs for which they broadcast the disaster related indication. -/
def View.inDisasterLists (v : View) : List Octets := (v.offers.filter fun o => v.countsForDisaster o.technology).flatMap (·.disasterFor)
def View.withIndication (v : View) : List Octets := (v.offers.filter fun o => v.countsForDisaster o.technology && o.disasterRelated).map (·.network)
/-- The registered PLMN, if it is allowable. -/
def View.ownPlmn (v : View) : Option Octets := v.nas.registered.filter v.allowablePlmn
/-- The allowable PLMNs from which q1 determines; q2: those of the home PLMNs and of the two selectors that are of the country of a PLMN with the indication. -/
def View.byLists (v : View) : List Octets := v.inDisasterLists.filter v.allowablePlmn
def View.byCountry (v : View) : List Octets := (v.sim.homes ++ (v.userSelector ++ v.operatorSelector).map (·.network)).filter fun p => v.allowablePlmn p && v.withIndication.any (sameCountry p)
/-- The PLMN is one of these, and none of them comes before it. -/
def View.firstAmong (v : View) (l : List Octets) (plmn : Octets) : Bool := l.contains plmn && !l.any fun a => (v.disasterRank l a).before (v.disasterRank l plmn)

/-- If PLMNs broadcast the "list of one or more PLMN(s) with disaster condition for which disaster roaming services is offered by the available PLMN" (in NG-RAN or satellite NG-RAN if MINT is enabled, in E-UTRAN if MINT-EPS is), the UE determined PLMN with disaster condition is the registered PLMN if it is in any of these lists and allowable; otherwise the first allowable PLMN of these lists in this order: the HPLMN or the highest priority EHPLMN, the User Controlled selector, the Operator Controlled selector, other PLMNs, the lower selection-priority list. -/
abbrev determinedByTheLists : Rule Determination where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.byList = true ∧ x.view.inDisasterLists ≠ []
  demands x := if (x.view.ownPlmn.any x.view.inDisasterLists.contains) = true then x.view.nas.registered = some x.plmn else x.view.firstAmong x.view.byLists x.plmn = true
  respected := { view := { sim := exampleSim, nas := { registered := some homeNet }, facts := [supportsMint, disasterRoamingEnabled], offers := [{ network := netA, technology := .ngran, disasterFor := [homeNet, netB] }] }, plmn := homeNet, byList := true }
  broken := { view := { sim := exampleSim, nas := { registered := some homeNet }, facts := [supportsMint, disasterRoamingEnabled], offers := [{ network := netA, technology := .ngran, disasterFor := [homeNet, netB] }] }, plmn := netB, byList := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def determinedByTheLists.watch : Watch determinedByTheLists where read := determinationsSeen

/-- If PLMNs broadcast the disaster related indication, the UE determined PLMN with disaster condition is the registered PLMN if its country matches that of a PLMN for which the indication is broadcast and it is allowable; otherwise the first of the allowable PLMNs whose country matches so, in this order: the HPLMN or the highest priority EHPLMN, the User Controlled selector, the Operator Controlled selector. -/
abbrev determinedByTheIndication : Rule Determination where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.byList = false ∧ x.view.withIndication ≠ []
  demands x := if (x.view.ownPlmn.any fun p => x.view.withIndication.any (sameCountry p)) = true then x.view.nas.registered = some x.plmn else x.view.firstAmong x.view.byCountry x.plmn = true
  respected := { view := { sim := { hplmn := homeNet, user := some [⟨netB, []⟩] }, nas := { registered := some homeNet }, facts := [supportsMint, disasterRoamingEnabled], offers := [{ network := netA, technology := .ngran, disasterRelated := true }] }, plmn := homeNet, byList := false }
  broken := { view := { sim := { hplmn := homeNet, user := some [⟨netB, []⟩] }, nas := { registered := some homeNet }, facts := [supportsMint, disasterRoamingEnabled], offers := [{ network := netA, technology := .ngran, disasterRelated := true }] }, plmn := netB, byList := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def determinedByTheIndication.watch : Watch determinedByTheIndication where read := determinationsSeen

def disasterScenario : List Event :=
  let start (offers : List Offer) (byList : Bool) : List (Saying × Act) :=
    [(.fact, isUe), (.fact, simHolds exampleSim), (.fact, supportsMint), (.fact, disasterRoamingEnabled), (.cause, nasGives { registered := some netC }), (.fact, networksFound offers), (.deed, determines homeNet byList)]
  story 1 "ue 1" (start [{ network := netA, technology := .ngran, disasterFor := [netB, homeNet] }] true) ++ story 11 "ue 2" [(.fact, isUe), (.fact, simHolds exampleSim), (.fact, supportsMint), (.fact, disasterRoamingEnabled),
    (.fact, networksFound [{ network := netA, technology := .ngran, disasterRelated := true }]), (.deed, determines homeNet false)]

def disasterSubject : Subject where
  title := "23.122: the PLMN with disaster condition"
  members := [⟨determinedByTheLists.watch⟩, ⟨determinedByTheIndication.watch⟩]
  scenario := disasterScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
