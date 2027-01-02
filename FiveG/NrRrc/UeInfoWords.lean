import FiveG.NrRrc.ReconfSubmission
import FiveG.NrRrc.MeasBeams
import FiveG.NrRrc.AssistWords

/-! Words of the UE information procedure, 38.331 5.7.10.

* **What the UE holds.** The fact `ueInfoHolds` says what a UE variable holds, or what the UE knows of the thing that it reports, with fields and numbers as in a message. The fields have the names of the fields of the report; what is no field of a report is said in words.
* **An entry of a list** has a name of its own, which stands for all that the entry contains. What a rule compares of it is a field `… of entry`.
* **A cell** has a name of its own too, and the UE may know its identity in two ways: see `ueInfoCell`.
* **Time.** The numbers that the UE holds are in the unit of the field that reports them, before the limit of this field. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

def ueInformationRequest := "UEInformationRequest"

/-- Fact: the UE holds this, in the variable or on the matter `what`. -/
def ueInfoHolds (what : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act :=
  { verb := "holds for its information report", name := what, about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
def ueInfoFound {l : List Act} (x : RrcDeed l) (what : String) : Option RrcMessage := (x.known.find? fun a => a.verb == (ueInfoHolds "" []).verb && a.name == what).map fun a => unpack a.about
def ueInfoHeld {l : List Act} (x : RrcDeed l) (what : String) : RrcMessage := (ueInfoFound x what).getD {}

/-! ## Comparing -/

/-- A number, no greater than the maximum of its field. -/
def ueInfoCapped (most : Nat) (n : Option Nat) : Option Nat := n.map (min · most)
/-- The same, with the same place in both. -/
def ueInfoSame (m own : RrcMessage) (fields : List String) : Bool := fields.all fun f => assistSame m own f f
/-- The field is there when it is due, and absent otherwise. -/
def ueInfoFlag (m : RrcMessage) (field : String) (due : Bool) : Bool := m.has field == due
/-- The field has this value, or is absent if there is none. -/
def ueInfoIs (m : RrcMessage) (field : String) (value : Option String) : Bool := m.get field == value && (value.isSome || !m.has field)
/-- The field has this number, or is absent if there is none. -/
def ueInfoCounts (m : RrcMessage) (field : String) (n : Option Nat) : Bool := m.number field == n && (n.isSome || !m.has field)

/-- The two ways in which a UE may know a cell. -/
def ueInfoGlobal (cell : String) : String := "global cell identity, with the tracking area code if known, of " ++ cell
def ueInfoLocal (cell : String) : String := "physical cell identity and carrier frequency of " ++ cell
/-- The identity by which a report names a cell: the global cell identity, with the tracking area code if it is known, when the UE has it, and otherwise the physical cell identity and the carrier frequency. -/
def ueInfoCell (own : RrcMessage) (cell : String) : Option String := (own.get (ueInfoGlobal cell)).orElse fun _ => own.get (ueInfoLocal cell)

/-! ## The answer -/

/-- The UE submits UEInformationResponse because of UEInformationRequest. -/
def ueInfoAnswers {l : List Act} (x : RrcDeed l) : Bool := x.got ueInformationRequest && x.submits ueInformationResponse && x.done
/-- To write a situation shortly: this answer to this request. -/
def ueInfoReply {l : List Act} (asked : List (String × String)) (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) (askedNumbers : List (String × Nat) := []) (values : List (String × String) := []) : RrcDeed l :=
  siWithValues (gets { name := ueInformationRequest, fields := asked, numbers := askedNumbers } (submitsRrc { name := ueInformationResponse, fields := fields, numbers := numbers }) known) values
/-- To write a rich situation: one answer to all these requests. -/
def ueInfoJoined {l : List Act} (xs : List (RrcDeed l)) : RrcDeed l :=
  ueInfoReply (xs.flatMap (·.message.fields)) (asSecurityOn :: xs.flatMap (·.known)) (xs.flatMap (·.sent.fields)) (xs.flatMap (·.sent.numbers)) (xs.flatMap (·.message.numbers)) (xs.flatMap (·.values))
/-- For a scenario: what such a situation knows, its cause, and its deeds. -/
def ueInfoPlay (x : RrcDeed []) : List (FiveG.Nas.Saying × Act) := siPlain x.cause x.known (x.earlier ++ if x.done then [x.deed] else []) (if x.done then [] else [x.deed]) x.values

end FiveG.NrRrc
