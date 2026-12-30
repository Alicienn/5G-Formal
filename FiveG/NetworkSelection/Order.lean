import FiveG.NetworkSelection.Events

/-! What the text computes from the lists of the phone: countries, home and allowable PLMNs, the priority order of the combinations, and what bars one as a candidate. Each is one definition, used by every rule of 23.122 that needs it. -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- All that counts when a PLMN is chosen: the files of the SIM, the lists of the ME, what NAS shares with AS, the facts that hold, the combinations available, the one that serves the phone, and the UE determined PLMN with disaster condition.
From: none, it is what the events said before the choice -/
structure View where
  sim : SimLists
  me : MeLists := {}
  nas : NasLists := {}
  facts : List Act := []
  offers : List Offer := []
  serving : Option Combination := none
  disaster : Option Octets := none
deriving DecidableEq
def View.is (v : View) (a : Act) : Bool := v.facts.contains a

/-! ## Countries -/

/-- The MCC of a PLMN given by its three octets. -/
def mcc : Octets → Nat
  | a :: b :: _ => a.toNat % 16 * 100 + a.toNat / 16 * 10 + b.toNat % 16
  | _ => 0
/-- The ranges of MCC values that identify a single country, from and to: USA, India, Japan, China, United Kingdom. -/
def countryRanges : List (Nat × Nat) := [(310, 316), (404, 406), (440, 441), (460, 461), (234, 235)]
/-- A country, by the first MCC value that identifies it. -/
def country (plmn : Octets) : Nat := ((countryRanges.find? fun r => decide (r.1 ≤ mcc plmn) && decide (mcc plmn ≤ r.2)).map (·.1)).getD (mcc plmn)
def sameCountry (a b : Octets) : Bool := country a == country b
/-- For the selection of a PLMN, 999 is not a shared MCC. -/
def isSharedMcc (listed : List Nat) (m : Nat) : Bool := m != 999 && listed.contains m
def View.shared (v : View) (plmn : Octets) : Bool := isSharedMcc v.me.sharedCountries (mcc plmn)

/-! ## Home, forbidden and allowable PLMNs -/

/-- The PLMNs that count as home: the EHPLMNs, the highest priority first, or the HPLMN if this list is not present or is empty. -/
def SimLists.homes (s : SimLists) : List Octets := match s.ehplmns with
  | none | some [] => [s.hplmn]
  | some l => l
def MeLists.lists (m : MeLists) (list : String) (plmn : Octets) : Bool := m.listed.contains (list, plmn)
/-- The PLMN is in the "forbidden PLMNs", in the SIM or in the extension of the ME. -/
def View.forbids (v : View) (plmn : Octets) : Bool := v.me.lists forbiddenPlmns plmn || v.me.lists forbiddenExtension plmn
/-- The phone operates in MS operation mode C, or supports neither A/Gb nor Iu mode. Otherwise it is in mode A or B. -/
def View.onlyGprs (v : View) : Bool := v.is operationModeC || !v.is supportsAGbOrIu
def View.allowablePlmn (v : View) (plmn : Octets) : Bool := !v.forbids plmn && !(v.onlyGprs && v.me.lists forbiddenForGprs plmn)
def View.allowable (v : View) (c : Combination) : Bool :=
  !v.forbids c.network && !((v.onlyGprs || packetOnly.contains c.technology) && v.me.lists forbiddenForGprs c.network)

/-! ## The priority order -/

/-- Where a combination stands in the order of 4.4.3.1.1. `step`: 1 to 6 for i, ii, iii, iv, v and v-0; 7 to 10 for v-a, vi, vi-a and vii. `index`: its place within the step, if the step has an order of its own.
From: 23.122 4.4.3.1.1, 23.122 4.4.3.1.2, 23.122 4.4.3.2.1 -/
structure Place where
  step : Nat
  index : Nat := 0
deriving DecidableEq
def Place.before (a b : Place) : Bool := decide (a.step < b.step) || (a.step == b.step && decide (a.index < b.index))

/-- The place of the first entry of a selector that holds the combination. Without a particular access technology, the entry holds all those that the ME supports; one with none that the ME supports is ignored. -/
def placeIn (supported : List Technology) (l : List SelectorEntry) (c : Combination) : Option Nat :=
  l.findIdx? fun e => e.network == c.network && supported.contains c.technology && (e.technologies.isEmpty || e.technologies.contains c.technology)
/-- The SIM has no access technology information storage: the "PLMN Selector" is used instead. -/
def SimLists.old (s : SimLists) : Bool := s.user.isNone && s.operator.isNone
def View.userSelector (v : View) : List SelectorEntry := if v.sim.old then v.sim.plmnSelector.map fun p => ⟨p, []⟩ else v.sim.user.getD []
/-- The one of the ME if its last update was due to steering of roaming with a list of preferred combinations, else the one of the SIM. -/
def View.operatorSelector (v : View) : List SelectorEntry := if v.me.fromSteering then v.me.operator.getD [] else v.sim.operator.getD []
/-- The lower selection-priority list: the one of the USIM, or else that of the ME; empty if the ME does not support it. -/
def View.lowerPriority (v : View) : List SelectorEntry := if v.is supportsLspList then v.sim.lowerPriority.getD (v.me.lowerPriority.getD []) else []
def View.inLowerPriority (v : View) (c : Combination) : Bool := (placeIn v.me.supported v.lowerPriority c).isSome
/-- The HPLMN, or the highest priority EHPLMN that is among these PLMNs. -/
def View.firstHome (v : View) (among : List Octets) : Option Octets := v.sim.homes.find? among.contains

/-- The place in steps i to v-0. `sorLast`: within iii, the PLMNs of the list "PLMNs where registration was aborted due to SOR" come after all others. -/
def View.ordinaryPlace (v : View) (sorLast : Bool) (o : Offer) : Place :=
  if v.firstHome (v.offers.map (·.network)) == some o.network then ⟨1, 0⟩
  else match placeIn v.me.supported v.userSelector o.combination with
    | some i => ⟨2, i⟩
    | none => match placeIn v.me.supported v.operatorSelector o.combination with
      | some i => ⟨3, if sorLast && v.me.aborted.contains o.network then i + v.operatorSelector.length else i⟩
      | none => match placeIn v.me.supported v.lowerPriority o.combination with
        | some i => ⟨6, if v.me.descending then i else 0⟩
        | none => ⟨if o.high then 4 else 5, 0⟩
/-- `a` comes before `b`: in the order of the steps and, in step v, by decreasing signal quality within one access technology. -/
def comesBefore (place : Offer → Place) (a b : Offer) : Bool :=
  (place a).before (place b) || ((place a).step == 5 && (place b).step == 5 && a.technology == b.technology && decide (b.quality < a.quality))

/-! ## Disaster roaming -/

def View.mint (v : View) : Bool := v.is supportsMint && v.is disasterRoamingEnabled
def View.mintEps (v : View) : Bool := v.is supportsMintEps && v.is epsDisasterRoamingEnabled
/-- The cells of this combination count for disaster roaming: NG-RAN if MINT is enabled, E-UTRAN if MINT-EPS is. -/
def View.countsForDisaster (v : View) (t : Technology) : Bool := (anyNgran.contains t && v.mint) || (eutranOnly.contains t && v.mintEps)
/-- It broadcasts the disaster related indication, or a list with the UE determined PLMN with disaster condition. -/
def View.offersDisaster (v : View) (o : Offer) : Bool := v.countsForDisaster o.technology && (o.disasterRelated || v.disaster.any o.disasterFor.contains)
/-- The "list of PLMN(s) to be used in disaster condition" of step vi: the one associated with the determined PLMN if those of a VPLMN are applicable and there is one, else the one associated with the HPLMN. -/
def View.disasterList (v : View) : List Octets :=
  let home := (v.me.disasterLists.lookup v.sim.hplmn).getD []
  if v.me.disasterByVplmn then ((v.disaster.bind fun p => v.me.disasterLists.lookup p).getD home) else home
def View.disasterPlace (v : View) (o : Offer) : Place :=
  if eutranOnly.contains o.technology && v.nas.registered == some o.network && (o.disasterRelated || o.disasterFor.contains o.network) then ⟨7, 0⟩
  else match v.disasterList.findIdx? (· == o.network) with
    | some i => ⟨8, i⟩
    | none => if eutranOnly.contains o.technology && v.allowable o.combination then ⟨9, 0⟩ else ⟨10, 0⟩

/-! ## What bars a candidate -/

/-- A feature that a PLMN has to advertise. `needed`: when the phone is so. `later`: the requirement also holds in steps v-a to vii, otherwise only in i to v-0. `reselection`: it is one of those that apply to the user reselection.
From: 23.122 4.4.3.1.1 -/
structure FeatureNeed where
  feature : String
  needed : List Act
  later : Bool := true
  reselection : Bool := true
/-- Requirements j, k, n, o, s and s1. -/
def featureNeeds : List FeatureNeed :=
  [⟨attachWithoutPdn, [onlyAttachWithoutPdn], false, true⟩, ⟨controlPlaneEps, [onlyControlPlaneEps, onWbEutraCell], false, true⟩, ⟨controlPlane5gs, [onlyControlPlane5gs, onWbEutraOf5gc], true, true⟩,
   ⟨preferredCiot, [supportsCiot5gs], true, true⟩, ⟨redCapSupport, [redCapUe, onNrOf5gc], true, false⟩, ⟨eRedCapSupport, [eRedCapUe, onNrOf5gc], true, false⟩]
/-- The phone selects as one in eCall only mode does: it is in this mode, or uses the option of 4.4.3.1.0 for an eCall that it is asked to start. -/
def View.asECallOnly (v : View) : Bool := v.is eCallOnly || (v.is usesAlternative && v.is supportsECallAndNormal && v.is eCallAsked)
def View.availableIn (v : View) (plmn : Octets) (l : List Technology) : Bool := v.offers.any fun o => o.network == plmn && l.contains o.technology
/-- Requirement l: no support for eCall over IMS, for a PLMN that is not available in GERAN or UTRAN. -/
def View.lacksECall (v : View) (o : Offer) : Bool := v.asECallOnly && o.lacks.contains eCallOverIms && !v.availableIn o.network [.gsm, .utran]
def View.lacksFeature (v : View) (procedure : String) (o : Offer) : Bool :=
  v.lacksECall o || featureNeeds.any fun n => (n.later || procedure != disasterSelection) && (n.reselection || procedure != userReselection) && n.needed.all v.is && o.lacks.contains n.feature
/-- Requirement m: whether a phone that supports CAG may consider the PLMN by the NG-RAN cells found. Without a "CAG information list", or with an empty one, only a cell that is not a CAG cell counts. -/
def cagPermits (nas : NasLists) (o : Offer) : Bool := o.cags.any (fun c => nas.allowedCags.contains (o.network, c)) || (o.openCell && !nas.cagOnly.contains o.network)
def View.cagBars (v : View) (o : Offer) : Bool := v.is supportsCag && anyNgran.contains o.technology && !cagPermits v.nas o
/-- The lists of PLMNs without a capability, each with the access technologies in which the PLMN is no candidate. -/
def capabilityBars : List (String × List Technology) :=
  [(noVoiceInEutran, eutranOnly), (eutranNotAllowed, eutranOnly), (satelliteNgranNotAllowed, [.satelliteNgran]), (satelliteEutranNotAllowed, satelliteEutranOnly), (noVoiceInN1, anyNgran),
   (noVoiceInSatelliteNgran, [.satelliteNgran]), (n1NotAllowed, anyNgran), (nbIotNotAllowed, [.eutranNb])]
def MeLists.lacksCapability (m : MeLists) (c : Combination) : Bool := capabilityBars.any fun b => m.lists b.1 c.network && b.2.contains c.technology
/-- Requirement i: voice service was not possible there, and it is not available in GERAN or UTRAN. -/
def View.voiceless (v : View) (o : Offer) : Bool := [noVoiceInEutran, noVoiceInN1, noVoiceInSatelliteNgran].any (v.me.lists · o.network) && !v.availableIn o.network [.gsm, .utran]
/-- Another PLMN is available; it is also allowable. -/
def View.otherAvailable (v : View) (plmn : Octets) : Bool := v.offers.any (·.network != plmn)
def View.otherAllowable (v : View) (plmn : Octets) : Bool := v.offers.any fun o => o.network != plmn && v.allowable o.combination
/-- Requirements t and u: the PLMN is in a list of those not allowed at the present location, for a satellite access technology, or the combination is in the one for LSP PLMNs, and the phone does not know that it is far enough. -/
def MeLists.barredHere (m : MeLists) (c : Combination) : Bool := m.placed.any fun e => !e.far &&
  (if e.lsp then e.combination == c && [Technology.ngran, .eutran, .eutranNb].contains c.technology else e.combination.network == c.network && anySatellite.contains c.technology)
/-- Requirement a. -/
def View.compactBars (v : View) (o : Offer) : Bool := v.is voiceCapable && !v.is investigationScan && v.availableIn o.network [.gsmCompact]
/-- The combination is restricted, and requirement r does not lift this for disaster roaming on an allowable PLMN. -/
def View.restrictionBars (v : View) (procedure : String) (o : Offer) : Bool := v.me.restricted.contains o.combination && !(procedure == disasterSelection && v.allowable o.combination && v.offersDisaster o)
/-- A list of PLMNs without a capability bars the combination. For disaster roaming, "PLMNs with E-UTRAN not allowed" does not bar a PLMN whose cell offers it. -/
def View.capabilityBars (v : View) (procedure : String) (o : Offer) : Bool :=
  let me := if procedure == disasterSelection && v.offersDisaster o then { v.me with listed := v.me.listed.filter (·.1 != eutranNotAllowed) } else v.me
  me.lacksCapability o.combination

def sorComesLast (v : View) (procedure : String) : Bool := procedure == higherPrioritySearch || (v.is usesAlternative && v.is registeredAbortedBySor)
def View.place (v : View) (procedure : String) (o : Offer) : Place := if procedure = disasterSelection then v.disasterPlace o else v.ordinaryPlace (sorComesLast v procedure) o
/-- Below the "Operator controlled signal threshold per access technology" of the SIM. -/
def View.tooWeak (v : View) (o : Offer) : Bool := v.is senseApplicable && (v.sim.thresholds.lookup o.technology).any fun t => decide (o.quality < t)
/-- The steps in which the threshold counts: i, ii, iii, v and v-0 in automatic mode and in user reselection; i, ii and iii in the periodic attempts for a higher priority PLMN; all in those for signal level enhanced network selection. -/
def thresholdSteps (procedure : String) : List Nat :=
  if procedure = signalLevelSearch then [1, 2, 3, 4, 5, 6] else if procedure = higherPrioritySearch then [1, 2, 3] else if [automaticSelection, userReselection].contains procedure then [1, 2, 3, 5, 6] else []
def View.thresholdBars (v : View) (procedure : String) (o : Offer) : Bool := v.tooWeak o && (thresholdSteps procedure).contains (v.place procedure o).step

/-- The combination is a sure candidate in this procedure: nothing bars it, nor could bar it in another reading of "no other PLMN is available". -/
def View.eligible (v : View) (procedure : String) (o : Offer) : Bool :=
  (if procedure = disasterSelection then v.offersDisaster o else v.allowable o.combination) && !v.lacksFeature procedure o && !v.cagBars o && !v.me.barredHere o.combination && !v.compactBars o &&
  !v.restrictionBars procedure o && !v.thresholdBars procedure o && !(v.otherAvailable o.network && (v.capabilityBars procedure o || v.voiceless o))

/-! ## Periodic attempts -/

/-- The phone is in its serving PLMN through satellite access with a shared MCC. -/
def View.onSharedSatellite (v : View) : Bool := v.serving.any fun s => anySatellite.contains s.technology && v.shared s.network
def View.servingOffer (v : View) : Option Offer := v.serving.map fun s => (v.offers.find? (·.combination == s)).getD { network := s.network, technology := s.technology }
def View.onLowerPriority (v : View) : Bool := v.serving.any v.inLowerPriority
/-- The exceptions that let a periodic attempt leave the country of the serving PLMN: from satellite access with a shared MCC; from a PLMN of the lower selection-priority list with a shared MCC; to a PLMN with a shared MCC over satellite access, from any VPLMN for the first kind of attempts, from access that is not by satellite for the others; from a PLMN of the lower selection-priority list to one of this list with a shared MCC. A phone in disaster roaming has only the first and the third. -/
def View.mayLeaveCountry (v : View) (procedure : String) (c : Combination) : Bool :=
  v.onSharedSatellite || (anySatellite.contains c.technology && v.shared c.network && (procedure == higherPrioritySearch || v.serving.any fun s => !anySatellite.contains s.technology)) ||
  (procedure != disasterPeriodicSearch && v.onLowerPriority && (v.serving.any (v.shared ·.network) || (v.inLowerPriority c && v.shared c.network)))
def View.sameCountryAsServing (v : View) (plmn : Octets) : Bool := v.serving.any fun s => sameCountry s.network plmn
/-- What the periodic attempts for a higher priority PLMN look for: from a PLMN of the lower selection-priority list, all that comes before it; from another one, the HPLMN, the EHPLMNs, and the combinations of the two selectors that come before it. -/
def View.higherPriority (v : View) (o : Offer) : Bool := v.servingOffer.any fun s =>
  let place := v.place higherPrioritySearch
  s.network != o.network && (v.sim.homes.contains o.network || ((v.onLowerPriority || decide ((place o).step ≤ 3)) && comesBefore place o s))
/-- The priority level of a PLMN, available or not: the best place that one of its access technologies has. -/
def View.levelOf (v : View) (plmn : Octets) : Place :=
  if v.sim.homes.contains plmn then ⟨1, 0⟩ else
    let here := v.offers.filter (·.network == plmn)
    (here ++ v.me.supported.map fun t => ({ network := plmn, technology := t } : Offer)).foldl (fun best o => let p := v.place higherPrioritySearch o; if p.before best then p else best) ⟨6, v.lowerPriority.length⟩
/-- The equivalent PLMNs with whose priority that of the selected PLMN is compared: those that are not in the "PLMNs where registration was aborted due to SOR", and are of the same country as the serving PLMN, or have a shared MCC and satellite access; from satellite access with a shared MCC, whatever their country. -/
def View.comparedEquivalents (v : View) : List Octets := v.nas.equivalents.filter fun p => !v.me.aborted.contains p && (v.sameCountryAsServing p || v.onSharedSatellite || (v.shared p && v.availableIn p anySatellite))
def View.aboveEquivalents (v : View) (o : Offer) : Bool := v.comparedEquivalents.all fun p => (v.place higherPrioritySearch o).before (v.levelOf p)

/-- A phone that goes on without this combination leaves it out: it is a sure candidate, and one that the procedure looks for. A PLMN abroad, that a periodic attempt may but need not look for, is not. -/
def View.wanted (v : View) (procedure : String) (o : Offer) : Bool :=
  v.eligible procedure o && ([automaticSelection, disasterSelection, userReselection].contains procedure || v.sameCountryAsServing o.network) &&
  (procedure != higherPrioritySearch || (v.higherPriority o && v.aboveEquivalents o))

end FiveG.NetworkSelection
