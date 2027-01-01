import FiveG.NrRrc.ReconfFailure

/-! Words of the second part of the RRC reconfiguration (38.331 5.3.5.9 to 5.3.5.19), beside those of `ReconfWords.lean`.

* **The steps of a clause that the message calls** stand in the turn of the message, after the deed `actsAs` that calls them.
* **The cell group** for which a message configures something follows from its way: a message on SRB3, in nr-SCG or in an E-UTRA message configures the SCG, any other the MCG. A deed on the SCG names it, as in `reconfOn (stops "T346a") "SCG"`; one without a name is on the MCG.
* **A deed with fields** (`rcfAct`) says for which entry it is done, with what the UE puts there. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-- The cell group that a message of this way configures. -/
def rcfGroup {l : List Act} (x : RrcDeed l) : String := if [reconfSrb1, reconfInTransfer, reconfOtherRat].contains (reconfWay x) then "MCG" else "SCG"
/-- The deed is on that cell group. -/
def rcfOnGroup : SiCase := fun x => reconfTimerGroup x == rcfGroup x
/-- The deed is one of the table. It is not judged when the table does not ask for it and something else may: the full configuration, which releases by itself what the UE had, or, for a deed of `shared`, another clause in the same turn. -/
def rcfJudged {l : List Act} (x : RrcDeed l) (cases : List (Act × SiCase)) (shared : List Act) : Bool :=
  siInCases x cases && (siDue x cases || (!reconfFull x && !shared.contains (FiveG.NrIdle.kind x.deed)))

/-- Deed: the UE carries out this step for the entry of this identity, with these values. -/
def rcfAct (what id : String) (fields : List (String × String) := []) (numbers : List (String × Nat) := []) : Act :=
  { verb := "carries out for an entry", name := what, about := pack ({ name := id, fields := fields, numbers := numbers } : RrcMessage) }
/-- The entry and the values of such a deed.
Differs: FiveG.NrRrc.generalContent, which reads the message that a deed protects, not an entry of a configuration -/
def rcfEntry {l : List Act} (x : RrcDeed l) : RrcMessage := unpack x.deed.about
/-- Such deeds as a rule lists them. -/
def rcfKind (what : String) : Act := { verb := "carries out for an entry", name := what }

/-- A turn of a scenario where some deeds are written out, with what was done and what was checked not to be. -/
def rcfTurn (cause : Act) (known done : List Act) (omitted : List Act := []) (values : List (String × String) := []) : List (FiveG.Nas.Saying × Act) := siPlain cause (asSecurityOn :: known) done omitted values

end FiveG.NrRrc
