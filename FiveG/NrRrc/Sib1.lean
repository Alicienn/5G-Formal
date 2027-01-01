import FiveG.NrRrc.Paging
import FiveG.NrRrc.Story

/-! What the field descriptions of SIB1 ask, of the cell that sends it and of the UE that reads it (38.331 6.2.2, SIB1).

* The cell submits SIB1 as the message `inSib1`: a field that is there has the value `present` or its own value; `featurePriorities` is written as one number for each feature, named `sib1PriorityOf f`.
* The UE knows the SIB1 of its cell by the facts `sibHas inSib1 f`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact story)
open FiveG.NrIdle (inSib1)

/-! ## The cell -/

def sib1PriorityOf (feature : String) : String := "featurePriorities " ++ feature
/-- Fact of the cell: this feature maps to at least one of the FeatureCombinationPreambles of the cell. -/
def sib1Maps (feature : String) : Act := { verb := "maps to FeatureCombinationPreambles the feature", name := feature }
def sib1AsPCell := fact "a cell operating as PCell"
def sib1NtnCell := fact "an NTN cell"
/-- Stored value of the cell: what cellBarred of its MIB says, `barred` or `notBarred`. -/
def sib1MibBarred := "cellBarred of the MIB"

/-- The features that map to FeatureCombinationPreambles. -/
def sib1Mapped {l : List Act} (x : RrcDeed l) : List String := (x.known.filter fun a => a.verb == (sib1Maps "").verb).map (·.name)
/-- No two of these numbers are equal. -/
def sib1Distinct : List Nat → Bool := fun l => l.eraseDups.length == l.length

/-- The cell gives a priority in featurePriorities to every feature that maps to FeatureCombinationPreambles, and never the same priority to two features. -/
abbrev sib1FeaturePriorities : Rule (RrcDeed [submission inSib1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits inSib1 = true ∧ x.done = true
  demands x := (∀ f ∈ sib1Mapped x, (x.sent.number (sib1PriorityOf f)).isSome = true) ∧ sib1Distinct ((x.sent.numbers.filter fun n => n.1.startsWith (sib1PriorityOf "")).map (·.2)) = true
  respected := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, numbers := [(sib1PriorityOf "redCap", 0), (sib1PriorityOf "smallData", 1)] }) [sib1Maps "redCap", sib1Maps "smallData"]
  broken := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, numbers := [(sib1PriorityOf "redCap", 1), (sib1PriorityOf "smallData", 1)] }) [sib1Maps "redCap", sib1Maps "smallData"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1FeaturePriorities.watch : Watch sib1FeaturePriorities where read := rrcDeeds [submission inSib1]

/-- A cell that operates as PCell always has ue-TimersAndConstants in its SIB1. -/
abbrev sib1TimersInPCell : Rule (RrcDeed [submission inSib1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits inSib1 = true ∧ x.done = true ∧ x.is sib1AsPCell
  demands x := x.sent.has "ue-TimersAndConstants" = true
  respected := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("ue-TimersAndConstants", present)] }) [sib1AsPCell]
  broken := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1 }) [sib1AsPCell]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1TimersInPCell.watch : Watch sib1TimersInPCell where read := rrcDeeds [submission inSib1]

/-- An NTN cell always has cellBarredNTN in its SIB1, whichever its value, and its MIB says barred, so that a UE without NTN stays away. -/
abbrev sib1NtnBarring : Rule (RrcDeed [submission inSib1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits inSib1 = true ∧ x.done = true ∧ x.is sib1NtnCell
  demands x := x.sent.has "cellBarredNTN" = true ∧ x.value sib1MibBarred = some "barred"
  respected := { (upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarredNTN", "notBarred")] }) [sib1NtnCell] : RrcDeed [submission inSib1]) with values := [(sib1MibBarred, "barred")] }
  broken := { (upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarredNTN", "notBarred")] }) [sib1NtnCell] : RrcDeed [submission inSib1]) with values := [(sib1MibBarred, "notBarred")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1NtnBarring.watch : Watch sib1NtnBarring where read := rrcDeeds [submission inSib1]

/-- The SIB1 of an NTN cell that is a PCell and maps one feature. -/
def sib1Full : RrcDeed [submission inSib1] :=
  { (upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarredNTN", "notBarred"), ("ue-TimersAndConstants", present)], numbers := [(sib1PriorityOf "redCap", 0)] }) [sib1NtnCell, sib1AsPCell, sib1Maps "redCap"] : RrcDeed [submission inSib1])
    with values := [(sib1MibBarred, "barred")] }
def sib1FeaturePriorities_with_sib1TimersInPCell : Agree sib1FeaturePriorities sib1TimersInPCell := ⟨sib1Full, by decide +kernel⟩
def sib1FeaturePriorities_with_sib1NtnBarring : Agree sib1FeaturePriorities sib1NtnBarring := ⟨sib1Full, by decide +kernel⟩
def sib1TimersInPCell_with_sib1NtnBarring : Agree sib1TimersInPCell sib1NtnBarring := ⟨sib1Full, by decide +kernel⟩

/-! ## The UE -/

/-- Deeds: the UE uses extended DRX for CN paging; for RAN paging with a cycle of at most 10.24 s; for RAN paging with a longer one. -/
def sib1EdrxCn := carriesOut "extended DRX for CN paging"
def sib1EdrxRanShort := carriesOut "extended DRX for RAN paging with a cycle of at most 10.24 s"
def sib1EdrxRanLong := carriesOut "extended DRX for RAN paging with a cycle longer than 10.24 s"
/-- The field of SIB1 that allows each of them. -/
def sib1EdrxTable : List (Act × String) := [(sib1EdrxCn, "eDRX-AllowedIdle"), (sib1EdrxRanShort, "eDRX-AllowedInactive-r17"), (sib1EdrxRanLong, "eDRX-AllowedInactive-r18")]

/-- The UE stops extended DRX in a cell whose SIB1 does not allow it: for CN paging, in RRC_IDLE and RRC_INACTIVE, without eDRX-AllowedIdle; for RAN paging, in RRC_INACTIVE, without eDRX-AllowedInactive-r17 when the cycle is at most 10.24 s, without eDRX-AllowedInactive-r18 when it is longer. -/
abbrev sib1EdrxOnlyIfAllowed : Rule (RrcDeed (sib1EdrxTable.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.inState inactiveState ∨ (x.inState idleState ∧ x.deed = sib1EdrxCn)) ∧ (sib1EdrxTable.any fun (d, f) => x.deed == d && x.isNot (sibHas inSib1 f)) = true
  demands x := x.done = false
  respected := upon (meetsInRrc "a paging occasion") sib1EdrxCn [FiveG.NrIdle.inRrc idleState] (done := false)
  broken := upon (meetsInRrc "a paging occasion") sib1EdrxRanLong [FiveG.NrIdle.inRrc inactiveState, sibHas inSib1 "eDRX-AllowedIdle", sibHas inSib1 "eDRX-AllowedInactive-r17"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1EdrxOnlyIfAllowed.watch : Watch sib1EdrxOnlyIfAllowed where read := rrcDeeds (sib1EdrxTable.map (·.1))

def sib1ResumeIdentity := "resumeIdentity"
/-- Stored value of the UE: its shortI-RNTI. -/
def sib1ShortIRnti := "shortI-RNTI stored by the UE"

/-- The UE asks to resume with RRCResumeRequest1 and its fullI-RNTI when SIB1 has useFullResumeID, and with RRCResumeRequest and its shortI-RNTI when it has not. -/
abbrev sib1ResumeMessage : Rule (RrcDeed [submission rrcResumeRequest, submission rrcResumeRequest1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.submits (if x.is (sibHas inSib1 "useFullResumeID") then rrcResumeRequest1 else rrcResumeRequest) = true ∧ (x.sent.get sib1ResumeIdentity).isSome = true ∧
    x.sent.get sib1ResumeIdentity = x.value (if x.is (sibHas inSib1 "useFullResumeID") then pagingFullIRnti else sib1ShortIRnti)
  respected := { (upon (meetsInRrc "a need to resume") (submitsRrc { name := rrcResumeRequest1, fields := [(sib1ResumeIdentity, "f")] }) [sibHas inSib1 "useFullResumeID"] : RrcDeed [submission rrcResumeRequest, submission rrcResumeRequest1]) with values := [(pagingFullIRnti, "f"), (sib1ShortIRnti, "s")] }
  broken := { (upon (meetsInRrc "a need to resume") (submitsRrc { name := rrcResumeRequest, fields := [(sib1ResumeIdentity, "s")] }) [sibHas inSib1 "useFullResumeID"] : RrcDeed [submission rrcResumeRequest, submission rrcResumeRequest1]) with values := [(pagingFullIRnti, "f"), (sib1ShortIRnti, "s")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1ResumeMessage.watch : Watch sib1ResumeMessage where read := rrcDeeds [submission rrcResumeRequest, submission rrcResumeRequest1]

def sib1UsesOldAssistance := carriesOut "decision on Access Category 1 from uac-AccessCategory1-SelectionAssistanceInfo"

/-- When SIB1 has uac-AC1-SelectAssistInfo-r16, the UE does not use uac-AccessCategory1-SelectionAssistanceInfo to decide whether Access Category 1 is for it. -/
abbrev sib1IgnoresOldAssistance : Rule (RrcDeed [sib1UsesOldAssistance]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (sibHas inSib1 "uac-AC1-SelectAssistInfo-r16")
  demands x := x.done = false
  respected := upon (meetsInRrc "an access attempt") sib1UsesOldAssistance [sibHas inSib1 "uac-AC1-SelectAssistInfo-r16"] (done := false)
  broken := upon (meetsInRrc "an access attempt") sib1UsesOldAssistance [sibHas inSib1 "uac-AC1-SelectAssistInfo-r16", sibHas inSib1 "uac-AccessCategory1-SelectionAssistanceInfo"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1IgnoresOldAssistance.watch : Watch sib1IgnoresOldAssistance where read := rrcDeeds [sib1UsesOldAssistance]

def sib1FourRxBand := fact "in a cell on a band where four receive antenna ports are mandated"
def sib1BarredForTwoRx := considering "the cell" "barred for a 2Rx XR UE"

/-- In a cell on a band that mandates four receive antenna ports, a 2Rx XR UE does not take the cell as barred for 2Rx XR UEs when SIB1 has no cellBarred2RxXR. The cell can still be barred for another reason. -/
abbrev sib1TwoRxNotBarred : Rule (RrcDeed [sib1BarredForTwoRx]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is FiveG.NrIdle.twoRxXrUe ∧ x.is sib1FourRxBand ∧ x.isNot (sibHas inSib1 "cellBarred2RxXR")
  demands x := x.done = false
  respected := upon (meetsInRrc "the reading of SIB1") sib1BarredForTwoRx [FiveG.NrIdle.twoRxXrUe, sib1FourRxBand] (done := false)
  broken := upon (meetsInRrc "the reading of SIB1") sib1BarredForTwoRx [FiveG.NrIdle.twoRxXrUe, sib1FourRxBand]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1TwoRxNotBarred.watch : Watch sib1TwoRxNotBarred where read := rrcDeeds [sib1BarredForTwoRx]

/-! ## Scenario -/

/-- An NTN cell that is a PCell broadcasts SIB1; a 2Rx XR UE reads the SIB1 of another cell, stops extended DRX, and resumes with its short identity. -/
def sib1Scenario : List Event :=
  story 1 "Cell" (aNetwork ++ knowing [sib1NtnCell, sib1AsPCell, sib1Maps "redCap", sib1Maps "smallData", hasValue sib1MibBarred "barred"] ++
    uponCause (meetsInRrc "time to broadcast") [submitsRrc { name := inSib1, fields := [("cellBarredNTN", "notBarred"), ("ue-TimersAndConstants", present)], numbers := [(sib1PriorityOf "redCap", 0), (sib1PriorityOf "smallData", 1)] }] ++ settling) ++
  story 101 "UE" (aUe ++ knowing [FiveG.NrIdle.inRrc inactiveState, FiveG.NrIdle.twoRxXrUe, sib1FourRxBand, sibHas inSib1 "uac-AC1-SelectAssistInfo-r16", hasValue pagingFullIRnti "f", hasValue sib1ShortIRnti "s"] ++
    uponCause (meetsInRrc "the reading of SIB1") [] [sib1BarredForTwoRx, sib1EdrxCn, sib1EdrxRanShort, sib1EdrxRanLong] ++
    uponCause (meetsInRrc "an access attempt") [submitsRrc { name := rrcResumeRequest, fields := [(sib1ResumeIdentity, "s")] }] [sib1UsesOldAssistance] ++ settling)

def sib1Subject : Subject where
  title := "SIB1: what the cell must broadcast, and what the UE takes from it"
  members := [⟨sib1FeaturePriorities.watch⟩, ⟨sib1TimersInPCell.watch⟩, ⟨sib1NtnBarring.watch⟩, ⟨sib1EdrxOnlyIfAllowed.watch⟩, ⟨sib1ResumeMessage.watch⟩, ⟨sib1IgnoresOldAssistance.watch⟩, ⟨sib1TwoRxNotBarred.watch⟩]
  scenario := sib1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
