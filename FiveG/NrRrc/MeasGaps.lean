import FiveG.NrRrc.MeasConfig

/-! Measurement gaps, their sharing, and the effective measurement window (38.331 5.5.2.9, 5.5.2.11, 5.5.2.12).

A gap is named by what configures it: "gapFR1", "gapFR2", "gapUE"; "gap 3" for the GapConfig of gapToAddModList with the measGapId 3; "posGap 3" for the PosGapConfig with the measPosPreConfigGapId 3. Its parameters are fields and numbers of the message named after it: `("gapType of gap 3", "perFR1")`, `("gapOffset of gap 3", 25)`, `("mgrp of gap 3", 40)`, in ms. The message gives mgta as text, in ms: "0.25". -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

def measGapKind := "measurement gap configuration"
/-- Fact: this gap is set up, with these fields of its configuration. -/
def measGap (id : String) (fields : List (String × String) := []) : Act := measHolds measGapKind id fields []
def measGapHeld (x : RrcDeed []) (id : String) : Bool := !reconfFull x && measHas x measGapKind id
/-- The three gaps that have a field of their own, each with the type of gap that it is. -/
def measGapFields : List (String × String) := [("gapFR1", "perFR1"), ("gapFR2", "perFR2"), ("gapUE", "perUE")]
def measGapFieldsSet {l : List Act} (x : RrcDeed l) (value : String) : List String := (measGapFields.map (·.1)).filter fun f => x.message.says f value
def measGapListed {l : List Act} (x : RrcDeed l) (list name : String) : List String := (x.message.all list).map (name ++ " " ++ ·)
/-- The gaps of GapConfig entries that the message brings; those of PosGapConfig; all that it sets up. -/
def measGapsGiven {l : List Act} (x : RrcDeed l) : List String := measGapListed x "gapToAddModList" "gap"
def measGapsPos {l : List Act} (x : RrcDeed l) : List String := measGapListed x "posMeasGapPreConfigToAddModList" "posGap"
def measGapsSet {l : List Act} (x : RrcDeed l) : List String := measGapFieldsSet x setupValue ++ measGapsGiven x ++ measGapsPos x
/-- The gaps that the message takes away for good; those that it takes away before it sets them up again. -/
def measGapsGone {l : List Act} (x : RrcDeed l) : List String := measGapFieldsSet x releaseValue ++ measGapListed x "gapToReleaseList" "gap" ++ measGapListed x "posMeasGapPreConfigToReleaseList" "posGap"
def measGapsRemade {l : List Act} (x : RrcDeed l) : List String := measGapFieldsSet x setupValue ++ measGapsPos x

/-! ## The gaps -/

def measGapRelease := releasing measGapKind
def measGapCases : List (Act × SiCase) := [(measGapRelease, fun x => measGapHeld x (reconfItem x) && (measGapsGone x ++ measGapsRemade x).contains (reconfItem x))]
/-- The UE releases each measurement gap that is set up and that the message releases, gapFR1, gapFR2 or gapUE set to release, a measGapId of gapToReleaseList, a measPosPreConfigGapId of posMeasGapPreConfigToReleaseList; and each one set up that the message sets up anew by gapFR1, gapFR2 or gapUE set to setup, or by an entry of posMeasGapPreConfigToAddModList with the same identity. It releases no other.
    For a measGapId that gapToAddModList gives and that is already set up, the clause is silent, and the rule does not judge its release. -/
abbrev measGapsReleased : Rule (RrcDeed (measGapCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measGapCases [] ∧ (x.done = false ∨ (measGapsGiven x).contains (reconfItem x) = false ∨ siDue x measGapCases)
  demands x := x.done = siDue x measGapCases
  respected := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapFR2", setupValue)] (reconfOn measGapRelease "gapFR2") [measGap "gapFR2"]
  broken := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapFR1", releaseValue)] (reconfOn measGapRelease "gapUE") [measGap "gapFR1", measGap "gapUE"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measGapsReleased.watch : Watch measGapsReleased where read := rrcDeeds (measGapCases.map (·.1))

def measGapSetting := "setup of the measurement gap"
/-- Deed: the UE sets this gap up; a gap begins at this SFN and subframe, before the timing advance. -/
def measGapSetup (id : String) (sfn subframe : Nat) : Act := gapSetup "measurement gap" id sfn subframe
/-- The repetition of a gap, in frames, and its offset, in ms. -/
def measGapFrames {l : List Act} (x : RrcDeed l) (id : String) : Nat := gapNumber x (resumeEntryOf "mgrp" id) / 10
def measGapOffset {l : List Act} (x : RrcDeed l) (id : String) : Nat := gapNumber x (resumeEntryOf "gapOffset" id)
def measDeedNumber {l : List Act} (x : RrcDeed l) (f : String) : Nat := ((rcfEntry x).number f).getD 0
def measDeedAligned {l : List Act} (x : RrcDeed l) (frames offset : Nat) : Bool := gapAligned frames offset (measDeedNumber x "SFN") (measDeedNumber x "subframe")
/-- The UE sets up the measurement gap of each of gapFR1, gapFR2 and gapUE set to setup, of each GapConfig of gapToAddModList and of each PosGapConfig of posMeasGapPreConfigToAddModList, and no other. The first subframe of each gap is at an SFN and a subframe such that SFN mod T is gapOffset divided by 10 and rounded down, and the subframe is gapOffset mod 10, where T is MGRP divided by 10. -/
abbrev measGapsSetUp : Rule (RrcDeed [rcfKind measGapSetting]) where
  sources := [⟨"38.331", "5.5.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := if (measGapsSet x).contains (rcfEntry x).name then x.done = true ∧ measDeedAligned x (measGapFrames x (rcfEntry x).name) (measGapOffset x (rcfEntry x).name) = true else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measGapConfig", present), ("gapToAddModList", "3")], numbers := [("gapOffset of gap 3", 25), ("mgrp of gap 3", 40)] } (measGapSetup "gap 3" 6 5)
  broken := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measGapConfig", present), ("gapUE", setupValue)], numbers := [("gapOffset of gapUE", 25), ("mgrp of gapUE", 40)] } (measGapSetup "gapUE" 5 5)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measGapsSetUp.watch : Watch measGapsSetUp where read := rrcDeeds [rcfKind measGapSetting]

/-- What a gap needs once it is set up, as steps on a gap with a value. -/
def measGapAdvance := "start of the measurement before the gap, in ms"
def measGapType := "application of the gap type to the measurement gap"
def measGapLink := "association of the measurement gap with its measGapId"
def measGapShares := "setup of the gap sharing configuration for the measurement gap"
def measGapStep (what id value : String) : Act := rcfAct what id [("value", value)]
/-- The value that a step takes for a gap of the message; none when the step is not for this gap. -/
def measGapValue {l : List Act} (x : RrcDeed l) (what id : String) : Option String :=
  if what == measGapAdvance && (measGapsSet x).contains id then x.message.get (resumeEntryOf "mgta" id)
  else if what == measGapType then if (measGapsGiven x ++ measGapsPos x).contains id then x.message.get (resumeEntryOf "gapType" id) else (measGapFields.find? fun f => (measGapFieldsSet x setupValue).contains id && f.1 == id).map (·.2)
  else if what == measGapLink then (x.message.all "gapToAddModList").find? fun n => "gap " ++ n == id
  else if what == measGapShares && (measGapsGiven x).contains id then x.message.get (resumeEntryOf "gapSharing" id) else none
/-- For each gap that the message sets up, the UE starts the measurement mgta ms before the occurrences of the gap. It applies the gap as one per UE, for FR1 or for FR2: by gapType for a GapConfig and a PosGapConfig, and by the field for gapFR1, gapFR2 and gapUE. It associates the gap of a GapConfig with its measGapId, and, when this GapConfig has gapSharing, sets up the gap sharing of this gap with the value received. It takes none of these steps with another value, for a gap that the message does not set up, or, for gapSharing, when the GapConfig does not have it. -/
abbrev measGapsApplied : Rule (RrcDeed [rcfKind measGapAdvance, rcfKind measGapType, rcfKind measGapLink, rcfKind measGapShares]) where
  sources := [⟨"38.331", "5.5.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := x.done = ((measGapValue x x.deed.name (rcfEntry x).name).isSome && measGapValue x x.deed.name (rcfEntry x).name == (rcfEntry x).get "value")
  respected := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapToAddModList", "3"), ("gapType of gap 3", "perFR1")] (measGapStep measGapType "gap 3" "perFR1")
  broken := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapFR2", setupValue), ("mgta of gapFR2", "0.25")] (measGapStep measGapAdvance "gapFR2" "0.5")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measGapsApplied.watch : Watch measGapsApplied where read := rrcDeeds [rcfKind measGapAdvance, rcfKind measGapType, rcfKind measGapLink, rcfKind measGapShares]

/-- Kind for `reconfHas`: the gap sharing configuration of this measurement gap. -/
def measGapSharing := "gap sharing configuration of the measurement gap"
def measGapUnshares := releasing measGapSharing
def measGapUnshareCases : List (Act × SiCase) := [(measGapUnshares, fun x => (measGapsGiven x).contains (reconfItem x) && !x.message.has (resumeEntryOf "gapSharing" (reconfItem x)) && !reconfFull x && reconfOwns x measGapSharing)]
/-- When a GapConfig of gapToAddModList does not have gapSharing, the UE releases the gap sharing configuration of this gap, if there is one. It does not release that of a gap whose GapConfig has gapSharing, nor that of one that the message leaves alone. -/
abbrev measGapsUnshared : Rule (RrcDeed (measGapUnshareCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measGapUnshareCases [] ∧ (measGapsGone x).contains (reconfItem x) = false
  demands x := x.done = siDue x measGapUnshareCases
  respected := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapToAddModList", "3")] (reconfOn measGapUnshares "gap 3") [reconfHas measGapSharing "gap 3"]
  broken := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapToAddModList", "3"), ("gapSharing of gap 3", "scheme01")] (reconfOn measGapUnshares "gap 3") [reconfHas measGapSharing "gap 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measGapsUnshared.watch : Watch measGapsUnshared where read := rrcDeeds (measGapUnshareCases.map (·.1))

def measGapOn := considering "measurement gap" "activated"
def measGapOff := considering "measurement gap" "deactivated"
def measGapAsks := actsAs "38.133" "whether the measurement gap is activated"
/-- The gap is set up once the message is applied. -/
def measGapStands (x : RrcDeed []) (id : String) : Bool := (measGapsSet x).contains id || (measGapHeld x id && !(measGapsGone x).contains id)
def measGapPre (x : RrcDeed []) (id : String) : Bool := if (measGapsSet x).contains id then x.message.has (resumeEntryOf "preConfigInd" id) && (measGapsGiven x).contains id else (measHeld x measGapKind id).has "preConfigInd"
def measGapIsPos (id : String) : Bool := id.startsWith "posGap "
def measGapStateCases : List (Act × SiCase) :=
  [(measGapAsks, fun x => measGapStands x (reconfItem x) && measGapPre x (reconfItem x)), (measGapOff, fun x => measGapStands x (reconfItem x) && !measGapPre x (reconfItem x) && measGapIsPos (reconfItem x)),
   (measGapOn, fun x => measGapStands x (reconfItem x) && !measGapPre x (reconfItem x) && !measGapIsPos (reconfItem x))]
/-- Once the measGapConfig is applied, the UE looks at each measurement gap that is set up, whether by this message or before. For one of a GapConfig with preConfigInd, it determines by 38.133 whether it is activated. It considers one of a PosGapConfig deactivated, and any other activated. Here it does none of these in another case; what 38.133 then decides for a gap with preConfigInd is not judged. -/
abbrev measGapsActive : Rule (RrcDeed (measGapStateCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ x.message.has "measGapConfig" = true ∧ siInCases x measGapStateCases ∧ (measGapPre (x.retag []) (reconfItem x) = false ∨ siDue x measGapStateCases)
  demands x := x.done = siDue x measGapStateCases
  respected := reconfAt [("measConfig", present), ("measGapConfig", present), ("posMeasGapPreConfigToAddModList", "3")] (reconfOn measGapOff "posGap 3")
  broken := reconfAt [("measConfig", present), ("measGapConfig", present), ("gapFR1", setupValue)] (reconfOn measGapOn "gapFR1") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measGapsActive.watch : Watch measGapsActive where read := rrcDeeds (measGapStateCases.map (·.1))

/-! ## 5.5.2.11: gap sharing -/

/-- The field of measGapSharingConfig for each of the sharings. -/
def measSharingFields : List String := ["gapSharingFR1", "gapSharingFR2", "gapSharingUE"]
def measSharingKind := "measurement gap sharing configuration"
def measSharingRelease := releasing measSharingKind
def measSharingSetup := "setup of the measurement gap sharing configuration"
def measSharingCases : List (Act × SiCase) := [(measSharingRelease, fun x => measSharingFields.contains (reconfItem x) && !reconfFull x && reconfOwns x measSharingKind && x.message.has (reconfItem x))]
/-- When gapSharingFR1, gapSharingFR2 or gapSharingUE is there, set to release or to setup, the UE releases the gap sharing configuration for FR1, for FR2 or per UE that this same field had set up, if there is one. It does not release one whose field is absent. -/
abbrev measSharingReleased : Rule (RrcDeed (measSharingCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measSharingCases []
  demands x := x.done = siDue x measSharingCases
  respected := reconfAt [("measConfig", present), ("measGapSharingConfig", present), ("gapSharingUE", setupValue)] (reconfOn measSharingRelease "gapSharingUE") [reconfHas measSharingKind "gapSharingUE"]
  broken := reconfAt [("measConfig", present), ("measGapSharingConfig", present), ("gapSharingFR1", releaseValue)] (reconfOn measSharingRelease "gapSharingFR2") [reconfHas measSharingKind "gapSharingFR2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSharingReleased.watch : Watch measSharingReleased where read := rrcDeeds (measSharingCases.map (·.1))

/-- When gapSharingFR1, gapSharingFR2 or gapSharingUE is set to setup, the UE sets up the gap sharing configuration for FR1, for FR2 or per UE with the scheme received in this field. It sets up no other, and none with another scheme. -/
abbrev measSharingSetUp : Rule (RrcDeed [rcfKind measSharingSetup]) where
  sources := [⟨"38.331", "5.5.2.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := x.done = (measSharingFields.contains (rcfEntry x).name && x.message.says (rcfEntry x).name setupValue && (x.message.get (resumeEntryOf "scheme" (rcfEntry x).name)).isSome && x.message.get (resumeEntryOf "scheme" (rcfEntry x).name) == (rcfEntry x).get "value")
  respected := reconfAt [("measConfig", present), ("measGapSharingConfig", present), ("gapSharingFR2", setupValue), ("scheme of gapSharingFR2", "scheme10")] (measGapStep measSharingSetup "gapSharingFR2" "scheme10")
  broken := reconfAt [("measConfig", present), ("measGapSharingConfig", present), ("gapSharingFR2", setupValue), ("scheme of gapSharingFR2", "scheme10")] (measGapStep measSharingSetup "gapSharingFR2" "scheme00")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSharingSetUp.watch : Watch measSharingSetUp where read := rrcDeeds [rcfKind measSharingSetup]

/-! ## 5.5.2.12: the effective measurement window -/

def measWindow := "effective measurement window configuration"
def measWindowField := "effectiveMeasWindowConfig"
def measHasWindow := configuredWith measWindow
def measWindowRelease := releasing measWindow
def measWindowSetup (sfn subframe : Nat) : Act := gapSetup measWindow "" sfn subframe
def measWindowCases : List (Act × SiCase) := [(measWindowRelease, fun x => !reconfFull x && x.is measHasWindow && x.message.has measWindowField)]
/-- When effectiveMeasWindowConfig is there, set to release or to setup, the UE releases the effective measurement window configuration that is set up, if there is one; without this field it keeps it. -/
abbrev measWindowReleased : Rule (RrcDeed (measWindowCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measWindowCases []
  demands x := x.done = siDue x measWindowCases
  respected := reconfAt [("measConfig", present), (measWindowField, setupValue)] measWindowRelease [measHasWindow]
  broken := reconfAt [("measConfig", present), (measWindowField, releaseValue)] measWindowRelease [measHasWindow] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measWindowReleased.watch : Watch measWindowReleased where read := rrcDeeds (measWindowCases.map (·.1))

/-- When effectiveMeasWindowConfig is set to setup, and only then, the UE sets up an effective measurement window. The first subframe of each window is at an SFN and a subframe such that SFN mod T is the offset of windowOffsetPeriodicity divided by 10 and rounded down, and the subframe is this offset mod 10, where T is its periodicity divided by 10. -/
abbrev measWindowSetUp : Rule (RrcDeed [rcfKind ("setup of the " ++ measWindow)]) where
  sources := [⟨"38.331", "5.5.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := if x.message.says measWindowField setupValue then x.done = true ∧ measDeedAligned x (gapNumber x "periodicity of the window" / 10) (gapNumber x "offset of the window") = true else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("measConfig", present), (measWindowField, setupValue)], numbers := [("periodicity of the window", 80), ("offset of the window", 42)] } (measWindowSetup 12 2)
  broken := gets { name := rrcReconfiguration, fields := [("measConfig", present), (measWindowField, setupValue)], numbers := [("periodicity of the window", 80), ("offset of the window", 42)] } (measWindowSetup 12 3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measWindowSetUp.watch : Watch measWindowSetUp where read := rrcDeeds [rcfKind ("setup of the " ++ measWindow)]

/-- What the message releases and sets up again goes first: when a gap by gapFR1, gapFR2, gapUE or a PosGapConfig, a gap sharing configuration or the effective measurement window is already set up and the message sets it up, the UE has released the former one when it sets up the new one. -/
abbrev measRemadeAfterRelease : Rule (RrcDeed [rcfKind measGapSetting, rcfKind measSharingSetup, rcfKind ("setup of the " ++ measWindow)]) where
  sources := [⟨"38.331", "5.5.2.9"⟩, ⟨"38.331", "5.5.2.11"⟩, ⟨"38.331", "5.5.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ reconfFull x = false ∧ x.done = true ∧ (if x.deed.name = measGapSetting then (measGapHeld (x.retag []) (rcfEntry x).name && (measGapsRemade x).contains (rcfEntry x).name) else if x.deed.name = measSharingSetup then x.is (reconfHas measSharingKind (rcfEntry x).name) && x.message.says (rcfEntry x).name setupValue else x.is measHasWindow && x.message.says measWindowField setupValue) = true
  demands x := x.didEarlier (if x.deed.name = measGapSetting then reconfOn measGapRelease (rcfEntry x).name else if x.deed.name = measSharingSetup then reconfOn measSharingRelease (rcfEntry x).name else measWindowRelease) = true
  respected := reconfAt [("measConfig", present), (measWindowField, setupValue)] (measWindowSetup 12 2) [measHasWindow] (earlier := [measWindowRelease])
  broken := reconfAt [("measConfig", present), ("gapFR1", setupValue)] (measGapSetup "gapFR1" 6 5) [measGap "gapFR1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRemadeAfterRelease.watch : Watch measRemadeAfterRelease where read := rrcDeeds [rcfKind measGapSetting, rcfKind measSharingSetup, rcfKind ("setup of the " ++ measWindow)]

/-! ## The subjects -/

/-- A UE gets an FR1 gap anew, a gap with an identity and without sharing, a gap for positioning, and the release of its per UE gap. -/
def measGapScenario : List Event :=
  let m : RrcMessage := { name := rrcReconfiguration, fields := [("measConfig", present), ("measGapConfig", present), ("gapFR1", setupValue), ("mgta of gapFR1", "0.5"), ("gapUE", releaseValue), ("gapToAddModList", "3"), ("gapType of gap 3", "perFR2"), ("mgta of gap 3", "0"), ("gapToAddModList", "4"), ("gapSharing of gap 4", "scheme01"), ("preConfigInd of gap 4", "true"), ("posMeasGapPreConfigToAddModList", "3")],
                          numbers := [("gapOffset of gapFR1", 25), ("mgrp of gapFR1", 40), ("gapOffset of gap 3", 7), ("mgrp of gap 3", 20), ("gapOffset of gap 4", 7), ("mgrp of gap 4", 20), ("gapOffset of posGap 3", 7), ("mgrp of posGap 3", 20)] }
  let known := [asSecurityOn, measGap "gapFR1", measGap "gapUE", reconfHas measGapSharing "gap 3"]
  siCourse [reconfTurn (receivesRrc m) known [measGapCases, measGapUnshareCases] ["gapFR1", "gapUE", "gapFR2"] ++ [(.deed, reconfOn measGapUnshares "gap 3"), (.deed, measGapSetup "gapFR1" 6 5), (.deed, measGapSetup "gap 3" 2 7), (.deed, measGapSetup "posGap 3" 4 7), (.omission, measGapSetup "gapFR2" 0 0),
      (.deed, measGapStep measGapAdvance "gapFR1" "0.5"), (.deed, measGapStep measGapType "gapFR1" "perFR1"), (.deed, measGapStep measGapType "gap 3" "perFR2"), (.deed, measGapStep measGapLink "gap 3" "3"), (.deed, measGapStep measGapShares "gap 4" "scheme01"), (.omission, measGapStep measGapShares "gap 3" "scheme01")]
    ++ reconfPlayed (receivesRrc m) known measGapStateCases ["gapFR1", "gapUE", "gap 3", "posGap 3"] ++ [(.deed, reconfOn measGapAsks "gap 4")]]
def measGapSubject : Subject where
  title := "Measurement gaps"
  members := [⟨measGapsReleased.watch⟩, ⟨measGapsSetUp.watch⟩, ⟨measGapsApplied.watch⟩, ⟨measGapsUnshared.watch⟩, ⟨measGapsActive.watch⟩, ⟨measRemadeAfterRelease.watch⟩]
  scenario := measGapScenario
  together := Or.inr (by decide +kernel)

/-- A UE gets a new gap sharing for FR1 and the end of the one per UE, with a new window; then it gets the release of the window. -/
def measSharingScenario : List Event :=
  let m : RrcMessage := { name := rrcReconfiguration, fields := [("measConfig", present), ("measGapSharingConfig", present), ("gapSharingFR1", setupValue), ("scheme of gapSharingFR1", "scheme10"), ("gapSharingUE", releaseValue), (measWindowField, setupValue)], numbers := [("periodicity of the window", 40), ("offset of the window", 13)] }
  siCourse [reconfTurn (receivesRrc m) [asSecurityOn, measHasWindow, reconfHas measSharingKind "gapSharingFR1", reconfHas measSharingKind "gapSharingUE"] [measSharingCases, measWindowCases] ["gapSharingFR1", "gapSharingFR2", "gapSharingUE"]
      ++ [(.deed, measGapStep measSharingSetup "gapSharingFR1" "scheme10"), (.omission, measGapStep measSharingSetup "gapSharingUE" "scheme10"), (.deed, measWindowSetup 5 3)],
    siPlain (receivesRrc (reconfMsg [("measConfig", present), (measWindowField, releaseValue)])) [asSecurityOn, measHasWindow] [measWindowRelease] [measWindowSetup 0 0]]
def measSharingSubject : Subject where
  title := "Sharing of measurement gaps, and the effective measurement window"
  members := [⟨measSharingReleased.watch⟩, ⟨measSharingSetUp.watch⟩, ⟨measWindowReleased.watch⟩, ⟨measWindowSetUp.watch⟩, ⟨measRemadeAfterRelease.watch⟩]
  scenario := measSharingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
