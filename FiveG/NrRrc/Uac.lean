import FiveG.NrRrc.Reading

/-! Unified access control (38.331 5.3.14): the access barring check of an access attempt, its outcome, T390, and the alleviation of barring.

## How an access attempt is written

An Access Category is a number from 0 to 63. Every act of this clause that concerns one category carries it in `about`, as one octet: `uacBarred 3`, `uacAllowed 3`, `(starts t390).of [3]`.
* The cause of a check that upper layers ask for is `uacUpperCheck c`; one that the RRC layer itself asks for is `uacRrcCheck c`. A check made inside another procedure, such as the establishment of 5.3.3.2, is written under the cause of that procedure.
* The UE says the outcome with `uacBarred c` or `uacAllowed c`, and that it runs the check of 5.3.14.5 with `uacCheck c`; its selections of 5.3.14.2 are written with `uacFor _ c` too. These deeds are written in the order of the steps: the check before its outcome, the outcome before T390 and before what upper layers are told.
* What SIB1 gives for the selected PLMN or SNPN, and the parameters of the attempt, are facts: `uacPerPlmnListed`, `uacNpnUsed`, `uacCommonInSib1`, `uacExplicitOrCommon`, `uacImplicit`, `uacCatEntry c`, `uacSetIndexed c`, `uacIdentity n`, `uacBitZero n c`, `uacFactorAi3 c`, `uacBarringTime c ms`.
* The duration given to T390 is the deed `uacT390Duration c ms`, in milliseconds, next to the start of T390.
* The barring alleviation of 5.3.14.4 is written under the expiry of T302 or of T390 (with the category in `about`), or, where another clause stops one of them, after the deed `alleviationActions` that this clause then calls. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.Gtpu (pack unpack)

/-! ## Words of this clause -/

/-- An act about this Access Category; the category of an act. -/
def uacFor (a : Act) (c : Nat) : Act := a.of [c.toUInt8]
def uacCategoryOf (a : Act) : Nat := (a.about.headD 0).toNat
/-- Causes: upper layers, or the RRC layer, ask for the check of an access attempt of this category. -/
def uacUpperCheck (c : Nat) : Act := uacFor (askedByUpper accessCheckRequest) c
def uacRrcCheck (c : Nat) : Act := uacFor (meetsInRrc accessCheckRequest) c
/-- Deeds: the attempt is considered barred, or allowed; the check of 5.3.14.5 is performed with the UAC-BarringInfoSet selected. -/
def uacBarredKind := considering "access attempt of the Access Category" "barred"
def uacAllowedKind := considering "access attempt of the Access Category" "allowed"
def uacCheckKind := carriesOut "access barring check of 5.3.14.5 with the selected UAC-BarringInfoSet"
def uacBarred (c : Nat) : Act := uacFor uacBarredKind c
def uacAllowed (c : Nat) : Act := uacFor uacAllowedKind c
def uacCheck (c : Nat) : Act := uacFor uacCheckKind c
/-- Deeds: which UAC-BarringPerPLMN entry is selected, and which parameters are then used. -/
def uacSelectsNpnEntry := carriesOut "selection of the UAC-BarringPerPLMN entry of the npn-IdentityInfoList information used"
def uacSelectsPlmnEntry := carriesOut "selection of the UAC-BarringPerPLMN entry of the selected PLMN or SNPN"
def uacUsesEntry := carriesOut "use of the selected UAC-BarringPerPLMN entry"
def uacUsesCommon := carriesOut "use of uac-BarringForCommon"
/-- Deeds: the UAC-BarringPerCat entry of the category, the uac-BarringInfoSetIndex of the implicit list, the UAC-BarringInfoSet entry, are selected. -/
def uacSelectsCatEntryKind := carriesOut "selection of the UAC-BarringPerCat entry of the Access Category"
def uacSelectsIndexKind := carriesOut "selection of the uac-BarringInfoSetIndex of the Access Category in uac-ImplicitACBarringList"
def uacSelectsSetKind := carriesOut "selection of the UAC-BarringInfoSet entry of the selected index"
/-- Deeds: what upper layers are told of the attempt of the category. -/
def uacInformsBarredKind := informsUpper "access attempt barred for the Access Category"
def uacInformsAllowedKind := informsUpper "access attempt allowed for the Access Category"
/-- Deed: the duration given to T390 for the category, in milliseconds. -/
def uacT390Duration (c ms : Nat) : Act := { verb := "gives T390 the duration in ms", about := pack (c, ms) }
/-- Deeds of 5.3.14.4: the barring of the category is considered alleviated; upper layers are told of it. -/
def uacAlleviatedKind := considering "barring of the Access Category" "alleviated"
def uacInformsAlleviationKind := informsUpper "barring alleviation for the Access Category"

/-- Facts. The UE is an IAB-MT or an NCR-MT (from Events); it initiates an establishment or a resumption as an L2 U2N Relay UE because of a message of a remote or child UE on SL-RLC0 or SL-RLC1;
it changed PCell in RRC_CONNECTED and has not obtained SIB1 of the target cell yet. -/
def uacRelayTriggered := fact "connecting as L2 U2N Relay UE because a remote or child UE sent a message on SL-RLC0 or SL-RLC1"
def uacAwaitingSib1 := fact "after a PCell change in RRC_CONNECTED, without SIB1 of the target cell yet"
/-- Fact: the attempt with category 0 is for a resumption that multicast reception triggers (5.3.13.2). -/
def uacMulticastResume := fact "accessing for an RRC resumption triggered by multicast reception"
/-- Facts on SIB1: it has a UAC-BarringPerPLMN for the selected PLMN or SNPN; the PLMN selection of 5.2.2.4.2 used npn-IdentityInfoList and an entry has the matching plmn-IdentityIndex; it has uac-BarringForCommon. -/
def uacPerPlmnListed := sibHas "SIB1" "UAC-BarringPerPLMN for the selected PLMN or SNPN"
def uacNpnUsed := fact "with a PLMN selected through npn-IdentityInfoList that a UAC-BarringPerPLMN entry indexes"
def uacCommonInSib1 := sibHas "SIB1" "uac-BarringForCommon"
/-- Facts on the parameters used: uac-BarringForCommon applies, or uac-ACBarringListType says uac-ExplicitACBarringList; it says uac-ImplicitACBarringList.
The UAC-BarringPerCatList has an entry for the category; the uac-BarringInfoSetList has the entry of the index selected for the category. -/
def uacExplicitOrCommon := fact "using uac-BarringForCommon or an explicit list of barring per category"
def uacImplicit := fact "using an implicit list of barring per category"
def uacCatEntry (c : Nat) : Act := uacFor (fact "with a UAC-BarringPerCat entry for the Access Category") c
def uacSetIndexed (c : Nat) : Act := uacFor (fact "with a UAC-BarringInfoSet at the index selected for the Access Category") c
/-- Facts on the attempt: upper layers indicate this Access Identity (24.501); the bit of this Access Identity in uac-BarringForAccessIdentity of the barring parameter of the category is zero;
the barring parameter of the category has uac-BarringFactorForAI3; the establishment comes from a release with redirect with mpsPriorityIndication; uac-BarringTime of the category, in milliseconds. -/
def uacIdentity (n : Nat) : Act := { verb := "has for the access attempt the Access Identity", value := toString n }
def uacBitZero (n c : Nat) : Act := uacFor { verb := "has a zero bit in uac-BarringForAccessIdentity for", value := toString n } c
def uacFactorAi3 (c : Nat) : Act := uacFor (fact "with uac-BarringFactorForAI3 in the barring parameter") c
def uacRedirectMps := fact "establishing after a release with redirect with mpsPriorityIndication"
def uacBarringTime (c ms : Nat) : Act := { verb := "has the uac-BarringTime in ms", about := pack (c, ms) }
/-- Fact: upper layers were told that the attempts of the category are barred. -/
def uacToldBarred (c : Nat) : Act := uacFor (fact "having told upper layers that the Access Category is barred") c

/-! ## What the text decides -/

/-- The checks of this clause apply to the UE: it is neither an IAB-MT nor an NCR-MT, it does not connect because of a remote UE, and it need not wait for SIB1 after a PCell change. -/
def uacApplies {l : List Act} (x : RrcDeed l) : Bool := x.isNot iabMt && x.isNot ncrMt && x.isNot uacRelayTriggered && x.isNot uacAwaitingSib1
def uacT390Runs {l : List Act} (x : RrcDeed l) (c : Nat) : Bool := x.is (uacFor (timerRuns t390) c)
/-- The branch of 5.3.14.2 where the attempt falls: T390 runs for it; T302 runs and bars it; T302 runs and does not decide; category 0; the barring parameters. -/
def uacBranch {l : List Act} (x : RrcDeed l) (c : Nat) : String :=
  if uacT390Runs x c then "T390" else if x.runs t302 then (if (c != 0 && c != 2) || (c == 0 && x.is uacMulticastResume) then "T302 bars" else "T302 open")
  else if c == 0 then "zero" else "parameters"
/-- The parameters used: those of the selected entry, uac-BarringForCommon, or none. -/
def uacUse {l : List Act} (x : RrcDeed l) : String := if x.is uacPerPlmnListed then "entry" else if x.is uacCommonInSib1 then "common" else "none"
/-- A UAC-BarringInfoSet is selected for the category. -/
def uacSetFound {l : List Act} (x : RrcDeed l) (c : Nat) : Bool :=
  x.is (uacSetIndexed c) && ((x.is uacExplicitOrCommon && x.is (uacCatEntry c)) || (x.isNot uacExplicitOrCommon && x.is uacImplicit))
/-- The check of 5.3.14.5 runs. -/
def uacChecks {l : List Act} (x : RrcDeed l) (c : Nat) : Bool := uacBranch x c == "parameters" && uacUse x != "none" && uacSetFound x c
/-- 5.3.14.5 allows the attempt whatever the draw: an Access Identity 1, 2 or 11 to 15 with its bit zero; a redirect with mpsPriorityIndication with the bit of Access Identity 1 zero; Access Identity 3 without uac-BarringFactorForAI3. -/
def uacSurelyAllowed {l : List Act} (x : RrcDeed l) (c : Nat) : Bool :=
  [1, 2, 11, 12, 13, 14, 15].any (fun n => x.is (uacIdentity n) && x.is (uacBitZero n c)) || (x.is uacRedirectMps && x.is (uacBitZero 1 c))
    || (x.isNot uacRedirectMps && x.is (uacIdentity 3) && x.isNot (uacFactorAi3 c))
/-- The outcome that the text gives: `barred`, `allowed`, `not barred` (T302 runs, category 0 or 2), or `either` (left to the draw). -/
def uacExpected {l : List Act} (x : RrcDeed l) (c : Nat) : String :=
  let b := uacBranch x c
  if b == "T390" || b == "T302 bars" then "barred" else if b == "T302 open" then "not barred" else if b == "zero" then "allowed"
  else if !uacChecks x c || uacSurelyAllowed x c then "allowed" else "either"
/-- The outcome said agrees with the one that the text gives. -/
def uacFits {l : List Act} (x : RrcDeed l) : Bool :=
  let e := uacExpected x (uacCategoryOf x.deed); let barred := x.isDeed uacBarredKind
  if e == "barred" then barred else if e == "allowed" || e == "not barred" then !barred else true

/-- What upper layers are told when they asked for the check: the attempt considered barred, with T302 running and T390 running for category 2, or not; or not running; the attempt allowed. Nothing when the RRC layer asked. -/
def uacToldExpected {l : List Act} (x : RrcDeed l) : Option Act :=
  let c := uacCategoryOf x.cause
  if !x.after (askedByUpper accessCheckRequest) then none
  else if x.didEarlier (uacBarred c) then
    (if x.runs t302 then (if uacT390Runs x 2 then some barringExceptZero else some barringExceptZeroAndTwo) else some uacInformsBarredKind)
  else some uacInformsAllowedKind

/-- The barring of the category is alleviated by what came: T302 expires or is stopped and T390 does not run for it; T390 of the category expires or is stopped, and it is category 2 or T302 does not run. -/
def uacAlleviates {l : List Act} (x : RrcDeed l) (c : Nat) : Bool :=
  let t302Ends := x.after (expires t302) || x.didEarlier (stops t302)
  let t390Ends := (x.after (expires t390) && uacCategoryOf x.cause == c) || x.didEarlier (stops t390) || x.didEarlier (uacFor (stops t390) c)
  let t390Now := uacT390Runs x c && !t390Ends
  let t302Now := x.runs t302 && !t302Ends
  (t302Ends && !t390Now) || (t390Ends && (c == 2 || !t302Now))
/-- An occasion of 5.3.14.4: T302 or T390 expires, or another clause calls the alleviation. -/
def uacAlleviationOccasion {l : List Act} (x : RrcDeed l) : Bool := x.after (expires t302) || x.after (expires t390) || x.didEarlier alleviationActions

def uacOutcomes : List Act := [uacBarredKind, uacAllowedKind]
def uacJudged : List Act := [uacBarredKind, uacAllowedKind, uacCheckKind]
def uacTold : List Act := [barringExceptZero, barringExceptZeroAndTwo, uacInformsBarredKind, uacInformsAllowedKind]

/-! ## Rules -/

/-- An IAB-MT or an NCR-MT does not perform unified access control, nor does an L2 U2N Relay UE that connects because of a message of a remote or child UE on SL-RLC0 or SL-RLC1; after a PCell change in RRC_CONNECTED, the UE waits for SIB1 of the target cell before any barring check. -/
abbrev uacNotForThese : Rule (RrcDeed uacJudged) where
  sources := [⟨"38.331", "5.3.14.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = false ∧ x.deed.verb ∈ [uacBarredKind.verb, uacCheckKind.verb]
  demands x := x.done = false
  respected := upon (uacUpperCheck 3) (uacCheck 3) [iabMt] (done := false)
  broken := upon (uacUpperCheck 3) (uacCheck 3) [ncrMt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacNotForThese.watch : Watch uacNotForThese where read := rrcDeeds uacJudged

/-- The outcome of a check follows 5.3.14.2 and 5.3.14.5: barred while T390 runs for the category; barred while T302 runs, unless the category is 2, or 0 for another reason than a multicast resumption, in which case it is not barred;
allowed for category 0; allowed when no barring parameters are found for the category; when the check of 5.3.14.5 runs, allowed whatever the draw if an Access Identity 1, 2 or 11 to 15 has its bit zero, or after a redirect with mpsPriorityIndication the bit of Access Identity 1 is zero, or Access Identity 3 has no barring factor; else the draw decides. -/
abbrev uacOutcome : Rule (RrcDeed uacOutcomes) where
  sources := [⟨"38.331", "5.3.14.2"⟩, ⟨"38.331", "5.3.14.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = true ∧ x.done = true
  demands x := uacFits x = true
  respected := upon (uacUpperCheck 3) (uacBarred 3) [uacFor (timerRuns t390) 3]
  broken := upon (uacUpperCheck 3) (uacAllowed 3) [uacFor (timerRuns t390) 3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacOutcome.watch : Watch uacOutcome where read := rrcDeeds uacOutcomes

/-- The UE runs the access barring check of 5.3.14.5 exactly when neither T390 nor T302 decides, the category is not 0, barring parameters are in use and a UAC-BarringInfoSet is found for the category: through its UAC-BarringPerCat entry when uac-BarringForCommon applies or the explicit list is used, through the implicit list otherwise. -/
abbrev uacRunsCheck : Rule (RrcDeed [uacCheckKind]) where
  sources := [⟨"38.331", "5.3.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = true
  demands x := x.done = uacChecks x (uacCategoryOf x.deed)
  respected := upon (uacUpperCheck 3) (uacCheck 3) [uacCommonInSib1, uacExplicitOrCommon, uacCatEntry 3, uacSetIndexed 3]
  broken := upon (uacUpperCheck 3) (uacCheck 3) [uacCommonInSib1, uacExplicitOrCommon, uacSetIndexed 3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacRunsCheck.watch : Watch uacRunsCheck where read := rrcDeeds [uacCheckKind]

/-- When SIB1 has a UAC-BarringPerPLMN for the selected PLMN or SNPN, and neither T390, T302 nor category 0 decides, the UE selects the entry of the npn-IdentityInfoList information if the PLMN selection used it and an entry indexes it, and otherwise the entry of the selected PLMN or SNPN; not the other one. -/
abbrev uacSelectsEntry : Rule (RrcDeed [uacSelectsNpnEntry, uacSelectsPlmnEntry]) where
  sources := [⟨"38.331", "5.3.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = true ∧ x.is uacPerPlmnListed ∧ uacBranch x (uacCategoryOf x.deed) = "parameters"
  demands x := x.done = (FiveG.NrIdle.kind x.deed == if x.is uacNpnUsed then uacSelectsNpnEntry else uacSelectsPlmnEntry)
  respected := upon (uacUpperCheck 3) (uacFor uacSelectsNpnEntry 3) [uacPerPlmnListed, uacNpnUsed]
  broken := upon (uacUpperCheck 3) (uacFor uacSelectsPlmnEntry 3) [uacPerPlmnListed, uacNpnUsed]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacSelectsEntry.watch : Watch uacSelectsEntry where read := rrcDeeds [uacSelectsNpnEntry, uacSelectsPlmnEntry]

/-- With an entry selected, the UE uses it, whatever uac-BarringForCommon says; without one, it uses uac-BarringForCommon if SIB1 has it; with neither, it uses no parameters and the attempt is allowed. -/
abbrev uacUsesParameters : Rule (RrcDeed [uacUsesEntry, uacUsesCommon]) where
  sources := [⟨"38.331", "5.3.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = true ∧ uacBranch x (uacCategoryOf x.deed) = "parameters"
  demands x := x.done = ((x.isDeed uacUsesEntry && uacUse x == "entry") || (x.isDeed uacUsesCommon && uacUse x == "common"))
  respected := upon (uacUpperCheck 3) (uacFor uacUsesCommon 3) [uacCommonInSib1]
  broken := upon (uacUpperCheck 3) (uacFor uacUsesCommon 3) [uacPerPlmnListed, uacCommonInSib1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacUsesParameters.watch : Watch uacUsesParameters where read := rrcDeeds [uacUsesEntry, uacUsesCommon]

/-- With barring parameters in use, the UE selects the UAC-BarringPerCat entry of the category when uac-BarringForCommon applies or the explicit list is used and the entry is there; the index of the category in the implicit list when that list is used instead; and the UAC-BarringInfoSet entry when one is found that way. -/
abbrev uacSelectsSet : Rule (RrcDeed [uacSelectsCatEntryKind, uacSelectsIndexKind, uacSelectsSetKind]) where
  sources := [⟨"38.331", "5.3.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacApplies x = true ∧ uacBranch x (uacCategoryOf x.deed) = "parameters" ∧ uacUse x ≠ "none"
  demands x := x.done = (if x.isDeed uacSelectsCatEntryKind then x.is uacExplicitOrCommon && x.is (uacCatEntry (uacCategoryOf x.deed))
    else if x.isDeed uacSelectsIndexKind then x.isNot uacExplicitOrCommon && x.is uacImplicit else uacSetFound x (uacCategoryOf x.deed))
  respected := upon (uacUpperCheck 3) (uacFor uacSelectsIndexKind 3) [uacCommonInSib1, uacImplicit]
  broken := upon (uacUpperCheck 3) (uacFor uacSelectsIndexKind 3) [uacCommonInSib1, uacExplicitOrCommon, uacImplicit]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacSelectsSet.watch : Watch uacSelectsSet where read := rrcDeeds [uacSelectsCatEntryKind, uacSelectsIndexKind, uacSelectsSetKind]

/-- When upper layers asked for the check, the UE tells them, and tells them only this: for an attempt considered barred while T302 runs, that barring applies to all categories but 0 if T390 runs for category 2, and to all but 0 and 2 otherwise;
for an attempt barred while T302 does not run, that the attempt of the category is barred; for an attempt not barred, that it is allowed. When the RRC layer asked, the procedure ends without telling them. -/
abbrev uacTellsUpper : Rule (RrcDeed uacTold) where
  sources := [⟨"38.331", "5.3.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (askedByUpper accessCheckRequest) ∨ x.after (meetsInRrc accessCheckRequest)
  demands x := x.done = (uacToldExpected x).any (fun a => x.isDeed a)
  respected := { upon (l := uacTold) (uacUpperCheck 3) barringExceptZeroAndTwo [timerRuns t302] with earlier := [uacBarred 3] }
  broken := { upon (l := uacTold) (uacUpperCheck 3) barringExceptZero [timerRuns t302] with earlier := [uacBarred 3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacTellsUpper.watch : Watch uacTellsUpper where read := rrcDeeds uacTold

/-- After the check of 5.3.14.5, the UE starts T390 for the category exactly when it considers the attempt barred. -/
abbrev uacStartsT390 : Rule (RrcDeed [starts t390]) where
  sources := [⟨"38.331", "5.3.14.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier (uacCheck (uacCategoryOf x.deed))
  demands x := x.done = x.didEarlier (uacBarred (uacCategoryOf x.deed))
  respected := { upon (l := [starts t390]) (uacUpperCheck 3) (uacFor (starts t390) 3) with earlier := [uacCheck 3, uacBarred 3] }
  broken := { upon (l := [starts t390]) (uacUpperCheck 3) (uacFor (starts t390) 3) with earlier := [uacCheck 3, uacAllowed 3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacStartsT390.watch : Watch uacStartsT390 where read := rrcDeeds [starts t390]

/-- The barring time of a category, in milliseconds, if it is known. -/
def uacTimeOf (known : List Act) (c : Nat) : Option Nat := (known.filterMap fun a => if a.verb == (uacBarringTime 0 0).verb then
  let (k, ms) : Nat × Nat := unpack a.about; if k == c then some ms else none else none).head?
/-- The duration fits the formula of 5.3.14.5: from 0.7 times uac-BarringTime included to 1.3 times excluded. -/
def uacDurationFits (known : List Act) (about : List UInt8) : Bool :=
  let (c, d) : Nat × Nat := unpack about
  (uacTimeOf known c).all fun t => 7 * t ≤ 10 * d && 10 * d < 13 * t

/-- T390 is given a duration of (0.7 + 0.6 × rand) times uac-BarringTime of the category, rand being drawn uniformly in [0, 1): from 0.7 times included to 1.3 times excluded. -/
abbrev uacT390Value : Rule (RrcDeed [{ verb := (uacT390Duration 0 0).verb }]) where
  sources := [⟨"38.331", "5.3.14.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := uacDurationFits x.known x.deed.about = true
  respected := upon (uacUpperCheck 3) (uacT390Duration 3 1000) [uacBarringTime 3 1000]
  broken := upon (uacUpperCheck 3) (uacT390Duration 3 1300) [uacBarringTime 3 1000]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacT390Value.watch : Watch uacT390Value where read := rrcDeeds [{ verb := (uacT390Duration 0 0).verb }]

/-- On the expiry or the stop of T302 or of T390, the UE considers the barring of a category alleviated exactly when: T302 ended and T390 does not run for the category; or T390 of the category ended, and the category is 2 or T302 does not run. -/
abbrev uacAlleviation : Rule (RrcDeed [uacAlleviatedKind]) where
  sources := [⟨"38.331", "5.3.14.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacAlleviationOccasion x = true
  demands x := x.done = uacAlleviates x (uacCategoryOf x.deed)
  respected := upon (expires t302) (uacFor uacAlleviatedKind 3) [timerRuns t302]
  broken := upon (expires t302) (uacFor uacAlleviatedKind 3) [timerRuns t302, uacFor (timerRuns t390) 3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacAlleviation.watch : Watch uacAlleviation where read := rrcDeeds [uacAlleviatedKind]

/-- Once the barring of a category is alleviated, the UE tells upper layers of it exactly when it had told them that this category was barred. -/
abbrev uacTellsAlleviation : Rule (RrcDeed [uacInformsAlleviationKind]) where
  sources := [⟨"38.331", "5.3.14.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier (uacFor uacAlleviatedKind (uacCategoryOf x.deed))
  demands x := x.done = x.is (uacToldBarred (uacCategoryOf x.deed))
  respected := { upon (l := [uacInformsAlleviationKind]) (expires t302) (uacFor uacInformsAlleviationKind 3) [uacToldBarred 3] with earlier := [uacFor uacAlleviatedKind 3] }
  broken := { upon (l := [uacInformsAlleviationKind]) (expires t302) (uacFor uacInformsAlleviationKind 3) [uacToldBarred 3] (done := false) with earlier := [uacFor uacAlleviatedKind 3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacTellsAlleviation.watch : Watch uacTellsAlleviation where read := rrcDeeds [uacInformsAlleviationKind]

/-- When the barring of category 0 is alleviated, upper layers were not told it was barred, and the attempt was for a resumption that multicast reception triggers, the UE performs the actions of 5.3.13.1d; otherwise not. -/
abbrev uacMulticastResumes : Rule (RrcDeed [actsAs "5.3.13.1d"]) where
  sources := [⟨"38.331", "5.3.14.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacAlleviationOccasion x = true
  demands x := x.done = (x.didEarlier (uacFor uacAlleviatedKind 0) && x.isNot (uacToldBarred 0) && x.is uacMulticastResume)
  respected := { upon (l := [actsAs "5.3.13.1d"]) (expires t302) (actsAs "5.3.13.1d") [uacMulticastResume] with earlier := [uacFor uacAlleviatedKind 0] }
  broken := { upon (l := [actsAs "5.3.13.1d"]) (expires t302) (actsAs "5.3.13.1d") [uacMulticastResume] (done := false) with earlier := [uacFor uacAlleviatedKind 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacMulticastResumes.watch : Watch uacMulticastResumes where read := rrcDeeds [actsAs "5.3.13.1d"]

/-- When the barring of category 8 or of category 2 is alleviated, the UE performs the actions of 5.3.13.8; otherwise not. -/
abbrev uacAfterTwoOrEight : Rule (RrcDeed [actsAs "5.3.13.8"]) where
  sources := [⟨"38.331", "5.3.14.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := uacAlleviationOccasion x = true
  demands x := x.done = (x.didEarlier (uacFor uacAlleviatedKind 2) || x.didEarlier (uacFor uacAlleviatedKind 8))
  respected := { upon (l := [actsAs "5.3.13.8"]) (expires t302) (actsAs "5.3.13.8") with earlier := [uacFor uacAlleviatedKind 8] }
  broken := { upon (l := [actsAs "5.3.13.8"]) (expires t302) (actsAs "5.3.13.8") (done := false) with earlier := [uacFor uacAlleviatedKind 8] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uacAfterTwoOrEight.watch : Watch uacAfterTwoOrEight where read := rrcDeeds [actsAs "5.3.13.8"]

end FiveG.NrRrc
