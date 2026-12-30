import FiveG.NrIdle.Reading

/-! Slice-based cell reselection, and the cells that are excluded as candidates for some time (38.304 5.2.4.1, 5.2.4.4, 5.2.4.11). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-! ## Slices -/

/-- The NSAG and tracking area of this entry are in the NSAG information provided by NAS, and FreqPriorityListDedicatedSlicing, if it is configured, has this NSAG for the frequency. -/
def SliceInfo.countsFor (s : SliceInfo) (groups : List SliceGroup) (pairs : Option (List (Nat × Nat))) (frequency : Nat) : Bool :=
  (groups.any fun g => g.id == s.group && (g.areas.isEmpty || g.areas.contains s.tac)) && pairs.all fun l => l.contains (s.group, frequency)
/-- The cell is in sliceAllowedCellListNR, or it is not in sliceExcludedCellListNR, or none of the two is configured. -/
def SliceInfo.admits (s : SliceInfo) (cell : Nat) : Bool := match s.allowed, s.excluded with
  | none, none => true
  | a, e => a.any (·.contains cell) || e.any fun l => !l.contains cell
/-- The frequency supports all slices of the NSAG. -/
def SliceFrequency.supports (f : SliceFrequency) (groups : List SliceGroup) (pairs : Option (List (Nat × Nat))) (group : Nat) : Bool := f.slices.any fun s => s.group == group && s.countsFor groups pairs f.frequency
/-- The cell on the frequency does: by an entry of dedicated signalling that is not in SIB16, or by one of SIB16 that admits the cell. -/
def SliceFrequency.cellSupports (f : SliceFrequency) (groups : List SliceGroup) (pairs : Option (List (Nat × Nat))) (group cell : Nat) : Bool := f.slices.any fun s => s.group == group && s.countsFor groups pairs f.frequency &&
  if s.broadcast then s.admits cell else !f.slices.any fun b => b.broadcast && b.group == s.group && b.tac == s.tac

/-- The UE considers an NR frequency to support all slices of an NSAG if the NSAG and tracking area indicated for it are in the NSAG information provided by NAS; with FreqPriorityListDedicatedSlicing, only for the pairs indicated there. It considers a cell on it to do so if they are, and are indicated in dedicated signalling but not in SIB16, or are in SIB16 and the cell is in sliceAllowedCellListNR, or not in sliceExcludedCellListNR, or neither list is configured. -/
abbrev supportOfSlices : Rule SliceSupport where
  sources := [⟨"38.304", "5.2.4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.taken = match x.cell with
    | none => x.frequency.supports x.groups x.dedicatedPairs x.group
    | some c => x.frequency.cellSupports x.groups x.dedicatedPairs x.group c
  respected := { groups := [⟨1, 5, []⟩], group := 1, frequency := ⟨10, [{ group := 1, tac := [0, 0, 1] }], 40⟩, taken := true }
  broken := { groups := [⟨1, 5, []⟩], group := 1, frequency := ⟨10, [{ group := 1, tac := [0, 0, 1], excluded := some [7] }], 40⟩, cell := some 7, taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportOfSlices.watch : Watch supportOfSlices where read := observe fun s => if s.judged? "takes as supporting the NSAG" then [{ (Gtpu.unpack s.act.about : SliceSupport) with taken := s.saying == .deed }] else []

/-- The NSAGs of NAS that the frequency supports, each with its priority from NAS and its nsag-CellReselectionPriority with the sub-priority; without this one, the lowest value. -/
def SliceOrder.supported (x : SliceOrder) (f : SliceFrequency) : List (Nat × Int) := f.slices.flatMap fun s => if s.countsFor x.groups x.dedicatedPairs f.frequency then
  (x.groups.filter (·.id == s.group)).map fun g => (g.priority, (s.priority.map fun p => priorityWithSub p s.subPriority).getD lowestPriority) else []
/-- The highest priority from NAS, which is the lowest value: 24.501 9.11.3.87 has 0 as the highest priority and 255 as the lowest. -/
def bestNasPriority (l : List (Nat × Int)) : Nat := l.foldl (fun m g => min m g.1) 255
/-- The highest nsag-CellReselectionPriority among the NSAGs with the highest priority from NAS. -/
def bestGroupPriority (l : List (Nat × Int)) : Int := (l.filter fun g => g.1 == bestNasPriority l).foldl (fun m g => max m g.2) lowestPriority
/-- `f` has a higher reselection priority than `g`. -/
def SliceOrder.above (x : SliceOrder) (f g : SliceFrequency) : Bool := match x.supported f, x.supported g with
  | [], [] => f.priority > g.priority
  | [], _ :: _ => false
  | _ :: _, [] => true
  | a, b => bestNasPriority a < bestNasPriority b || (bestNasPriority a == bestNasPriority b && bestGroupPriority a > bestGroupPriority b)

/-- In slice-based cell reselection, frequencies that support an NSAG received from NAS have a higher priority than those that support none. They are in the order of the priority that NAS gives to the highest NSAG supported on the frequency; a lower value being a higher priority; for the same priority, in the order of the highest nsag-CellReselectionPriority of these NSAGs, an NSAG without one having the lowest value. Frequencies that support none are in the order of their cellReselectionPriority. -/
abbrev orderOfFrequencies : Rule SliceOrder where
  sources := [⟨"38.304", "5.2.4.11"⟩, ⟨"38.304", "5.2.4.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.above x.first x.second ≠ x.above x.second x.first
  demands x := x.above x.first x.second = true
  respected := { groups := [⟨1, 3, []⟩, ⟨2, 5, []⟩], first := ⟨10, [{ group := 1, tac := [0, 0, 1] }], 10⟩, second := ⟨20, [{ group := 2, tac := [0, 0, 1], priority := some 7 }], 70⟩ }
  broken := { groups := [⟨1, 5, []⟩], first := ⟨10, [{ group := 1, tac := [0, 0, 1] }], 70⟩, second := ⟨20, [{ group := 1, tac := [0, 0, 1], priority := some 0 }], 10⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def orderOfFrequencies.watch : Watch orderOfFrequencies where read := observe fun s => if s.deed? "gives a higher priority to the first frequency" then [Gtpu.unpack s.act.about] else []

/-! ## Exclusions -/

/-- The highest ranked or best cell is not suitable, and the UE does not consider it, or other cells with it, as candidates (`whom`) for these seconds; 0 if it still does. `nr`: it is an intra-frequency or inter-frequency cell; otherwise it is of another RAT. `licensed`: operation in licensed spectrum.
From: 38.304 5.2.4.4 -/
structure CandidatesExcluded where
  reason : String
  whom : String
  nr : Bool := true
  licensed : Bool := true
  seconds : Nat
deriving DecidableEq
/-- The reasons that an NR cell is not suitable, for which only licensed spectrum excludes the other cells of the frequency. -/
def networkReasons : List String := [notEquivalentPlmn, cagNotAllowed, notCagCell, notOwnSnpn]
/-- Whom the reason excludes. -/
def CandidatesExcluded.excluded (x : CandidatesExcluded) : Bool :=
  if x.reason = restrictedRat then x.whom == thisCell || x.whom == sameFrequencyAndRat
  else if x.reason = forbiddenArea || (x.reason = notEquivalentPlmn && !x.nr) then x.whom == thisCell || x.whom == sameFrequency
  else x.nr && networkReasons.contains x.reason && (x.whom == thisCell || (x.whom == sameFrequency && x.licensed))
def candidatesExcluded (es : List Event) : List (Nat × CandidatesExcluded) := observe (fun s => if !s.deed? "excludes from the candidates" then [] else
  let e : Exclusion := Gtpu.unpack s.act.about
  (s.before.cell e.cell).toList.map fun c => ⟨e.reason, e.whom, c.rat == .nr, !c.shared, e.seconds⟩) es

/-- When the highest ranked or best cell is not suitable, the UE does not consider it as a candidate for a maximum of 300 seconds. For an NR cell of a PLMN that is not equivalent, or that fails the Allowed CAG list or the CAG-only indication, or of an SNPN that is not its own nor equivalent, nor other cells on the frequency in licensed spectrum. For a cell of a forbidden tracking area, or a cell of another RAT and of a PLMN that is not equivalent, nor other cells on the frequency. For an access technology that is restricted, nor other cells of this technology on the frequency. -/
abbrev excludesUnsuitableCells : Rule CandidatesExcluded where
  sources := [⟨"38.304", "5.2.4.4"⟩, ⟨"38.304", "5.2.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.excluded = true
  demands x := 0 < x.seconds ∧ x.seconds ≤ 300
  respected := { reason := cagNotAllowed, whom := sameFrequency, seconds := 300 }
  broken := { reason := forbiddenArea, whom := sameFrequency, licensed := false, seconds := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludesUnsuitableCells.watch : Watch excludesUnsuitableCells where read := candidatesExcluded

/-- With shared spectrum channel access, when the highest ranked or best NR cell is no candidate for one of these reasons of PLMN, CAG or SNPN, the UE should continue to consider other cells on the same frequency for reselection. -/
abbrev considersOthersInSharedSpectrum : Rule CandidatesExcluded where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.nr = true ∧ x.licensed = false ∧ x.reason ∈ networkReasons ∧ x.whom = sameFrequency
  demands x := x.seconds = 0
  respected := { reason := notEquivalentPlmn, whom := sameFrequency, licensed := false, seconds := 0 }
  broken := { reason := notEquivalentPlmn, whom := sameFrequency, licensed := false, seconds := 300 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def considersOthersInSharedSpectrum.watch : Watch considersOthersInSharedSpectrum where read := candidatesExcluded

/-- The UE excludes, on account of an unsuitable best cell, only the cells that go with one of these reasons. With shared spectrum, the other cells of the frequency are in `considersOthersInSharedSpectrum`, as the text only says "should". -/
abbrev excludesOnlyForAReason : Rule CandidatesExcluded where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.seconds = 0 ∨ x.excluded = true ∨ (x.nr = true ∧ x.licensed = false ∧ x.reason ∈ networkReasons ∧ x.whom = sameFrequency)
  respected := { reason := cagNotAllowed, whom := sameFrequency, seconds := 300 }
  broken := { reason := cagNotAllowed, whom := sameFrequency, nr := false, seconds := 300 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludesOnlyForAReason.watch : Watch excludesOnlyForAReason where read := candidatesExcluded

/-- An exclusion of candidates for one of the reasons of 5.2.4.4, and whether its cell is the highest ranked or best cell (`best`), as `bestCellIs` says.
From: 38.304 5.2.4.4 -/
structure ExclusionGround where
  exclusion : Exclusion
  best : Bool
deriving DecidableEq

/-- These exclusions come from the highest ranked or best cell being unsuitable: the UE does not exclude a cell, or the cells that go with it, because some other cell is unsuitable. -/
abbrev excludesAroundBestCell : Rule ExclusionGround where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := 0 < x.exclusion.seconds
  demands x := x.best = true
  respected := { exclusion := ⟨1, notEquivalentPlmn, sameFrequency, 300⟩, best := true }
  broken := { exclusion := ⟨2, notEquivalentPlmn, sameFrequency, 300⟩, best := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludesAroundBestCell.watch : Watch excludesAroundBestCell where
  read := observe fun s => if s.deed? "excludes from the candidates" then let e : Exclusion := Gtpu.unpack s.act.about; [⟨e, s.before.is (bestCellIs e.cell)⟩] else []

/-- With shared spectrum channel access, the UE takes a frequency as the lowest priority for these seconds on account of its unsuitable cells. `known`: the facts that hold.
From: 38.304 5.2.4.4 -/
structure SharedFrequencyLowered where
  known : List Act
  seconds : Nat
deriving DecidableEq
/-- It does so only if the highest ranked or best cell of the frequency is no candidate for one of the reasons of PLMN, CAG or SNPN, and the second highest ranked one is unsuitable for one of them too. -/
abbrev lowersOnlyIfSecondUnsuitable : Rule SharedFrequencyLowered where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := 0 < x.seconds
  demands x := sharedSpectrum ∈ x.known ∧ bestNotCandidate ∈ x.known ∧ secondAlsoUnsuitable ∈ x.known
  respected := ⟨[sharedSpectrum, bestNotCandidate, secondAlsoUnsuitable], 300⟩
  broken := ⟨[sharedSpectrum, bestNotCandidate], 300⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowersOnlyIfSecondUnsuitable.watch : Watch lowersOnlyIfSecondUnsuitable where
  read := observe fun s => if s.deed? "lets last" && s.act.name == sharedFrequencyLowest then [⟨s.before.known, Gtpu.unpack s.act.about⟩] else []

/-- The UE lets something last for these seconds; 0 if it does not do it at all.
From: 38.304 5.2.4.1, 38.304 5.2.4.4, 38.304 5.2.4.11 -/
structure LastingChoice where
  what : String
  seconds : Nat
deriving DecidableEq
def lastingChoices (es : List Event) : List (Nat × LastingChoice) := observe (fun s => if s.deed? "lets last" then [⟨s.act.name, Gtpu.unpack s.act.about⟩] else []) es

/-- These last for 300 seconds at most: the exclusion of a non-mobile-IAB cell from the mobile IAB frequency prioritization, the lowest priority of a frequency with shared spectrum channel access whose best cells are unsuitable, and the use of a re-derived reselection priority for slices. -/
abbrev atMost300Seconds : Rule LastingChoice where
  sources := [⟨"38.304", "5.2.4.1"⟩, ⟨"38.304", "5.2.4.4"⟩, ⟨"38.304", "5.2.4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.what ∈ [withoutMobileIab, sharedFrequencyLowest, rederivedPriority]
  demands x := x.seconds ≤ 300
  respected := ⟨withoutMobileIab, 300⟩
  broken := ⟨rederivedPriority, 301⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMost300Seconds.watch : Watch atMost300Seconds where read := lastingChoices

/-- A non-mobile-IAB cell may be excluded from the mobile IAB frequency prioritization for up to 300 seconds. -/
abbrev mayExcludeOrdinaryCell : Rule LastingChoice where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.what = withoutMobileIab
  demands x := 0 < x.seconds ∧ x.seconds ≤ 300
  respected := ⟨withoutMobileIab, 300⟩
  broken := ⟨withoutMobileIab, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayExcludeOrdinaryCell.watch : Watch mayExcludeOrdinaryCell where read := lastingChoices

/-! ## At work -/

def slicesScenario : List Event :=
  let groups : List SliceGroup := [⟨1, 3, []⟩, ⟨2, 5, [[0, 0, 1]]⟩]
  let first : SliceFrequency := ⟨10, [{ group := 1, tac := [0, 0, 1], priority := some 3, allowed := some [7] }], 10⟩
  story 1 "ue" [(.fact, isUe), (.fact, cellIs { id := 1, frequency := 10 }), (.fact, cellIs { id := 2, frequency := 20, shared := true }),
    (.deed, takesSupport { groups, group := 1, frequency := first, taken := true }), (.deed, takesSupport { groups, group := 1, frequency := first, cell := some 7, taken := true }), (.omission, takesSupport { groups, group := 1, frequency := first, cell := some 8, taken := false }),
    (.deed, ordersFrequencies { groups, first, second := ⟨20, [{ group := 2, tac := [0, 0, 1], priority := some 7 }], 70⟩ }),
    (.fact, bestCellIs 1), (.deed, excludes ⟨1, forbiddenArea, thisCell, 300⟩), (.deed, excludes ⟨1, forbiddenArea, sameFrequency, 300⟩),
    (.noFact, bestCellIs 1), (.fact, bestCellIs 2), (.deed, excludes ⟨2, notOwnSnpn, thisCell, 200⟩), (.deed, excludes ⟨2, notOwnSnpn, sameFrequency, 0⟩),
    (.deed, lastsFor withoutMobileIab 200), (.deed, lastsFor rederivedPriority 300),
    (.fact, sharedSpectrum), (.fact, bestNotCandidate), (.fact, secondAlsoUnsuitable), (.deed, lastsFor sharedFrequencyLowest 300)]

def slicesSubject : Subject where
  title := "38.304: slice-based reselection and cells excluded for a time"
  members := [⟨supportOfSlices.watch⟩, ⟨orderOfFrequencies.watch⟩, ⟨excludesUnsuitableCells.watch⟩, ⟨considersOthersInSharedSpectrum.watch⟩, ⟨excludesOnlyForAReason.watch⟩, ⟨excludesAroundBestCell.watch⟩, ⟨lowersOnlyIfSecondUnsuitable.watch⟩, ⟨atMost300Seconds.watch⟩, ⟨mayExcludeOrdinaryCell.watch⟩]
  scenario := slicesScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
