import FiveG.NrRrc.MeasReporting
import FiveG.NrRrc.ReestMessages
import FiveG.NrRrc.ReconfFailure

/-! Words that the files `Fail…`, `Mob…`, `Cap…`, `Info…` and `Mbs…` share: what lower layers indicate of a failing link, what a message holds field by field, and lists of measured cells.

* **The link** that a timer or an indication is about is named "MCG", "SCG" or "source", the last one for the source cell group of a DAPS handover. A timer without a name is one of the MCG.
* **A field of a message** is a `FailField`: its name, the condition under which it is there, and the value that it then has. A rule on a table of fields says both halves: the field is there, with this value, when its condition holds, and it is absent otherwise.
* **A field of a variable** such as VarRLF-Report is the deed `setsValue "field of the variable" "value in words"`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

/-! ## Fields of a message -/

/-- A field of a message: its name, when it is there, and its value, if the rule knows it.
From: none, it is how the tables of these files write one line of a clause on the content of a message -/
abbrev FailField := String × SiCase × (RrcDeed [] → Option String)
/-- The value of the field: any; this one; the one that is stored under this name, if it was said. -/
def failAny : RrcDeed [] → Option String := fun _ => none
def failSays (v : String) : RrcDeed [] → Option String := fun _ => some v
def failFrom (name : String) : RrcDeed [] → Option String := fun x => x.value name
/-- The message of the deed holds each field of the table when its condition holds, with its value, and not otherwise. -/
def failHolds {l : List Act} (x : RrcDeed l) (fields : List FailField) : Bool := fields.all fun (f, due, value) =>
  if due (x.retag []) then x.sent.has f && (value (x.retag [])).all fun v => x.sent.get f == some v else !x.sent.has f

/-! ## Lists of measured cells -/

/-- Fact: this item, a cell most often, has measurement results for this list, in these quantities. `fields`: what it is beside, for example ("is", "PCell"). -/
def failItemKind (list : String) : String := "candidate for the list " ++ list
def failItem (list item : String) (results : List (String × Nat)) (fields : List (String × String) := []) : Act := measHolds (failItemKind list) item fields results
/-- Deed: the UE fills in this list of a variable with these items, in this order. -/
def failLists (list : String) (items : List String) : Act := { verb := "fills in the list", name := list, about := pack ({ name := list, fields := items.map fun i => ("item", i) } : RrcMessage) }
/-- The items that have results for the list, with what they are. -/
def failItems {l : List Act} (x : RrcDeed l) (list : String) : List RrcMessage :=
  (x.known.filterMap fun a => if a.verb == (measHolds "" "" [] []).verb && a.name == failItemKind list then some a.value else none).eraseDups.map (measHeld x (failItemKind list))
/-- The groups of quantities follow each other. In each group the items that have one of its quantities, and that no earlier group took, come in decreasing order of its first quantity for which an item has a result. No item left out is better than one of the list. -/
def failOrdered : List (List String) → List RrcMessage → List String → Bool
  | [], _, said => said.isEmpty
  | group :: rest, items, said =>
    let own := items.filter fun m => group.any fun q => (m.number q).isSome
    let quantity := (group.find? fun q => own.any fun m => (m.number q).isSome).getD ""
    let n := min own.length said.length
    measTop n (own.map fun m => (m.name, (m.number quantity).getD 0)) (said.take n) && failOrdered rest (items.filter fun m => !own.contains m) (said.drop n)
def failSsb := ["SS/PBCH block RSRP", "SS/PBCH block RSRQ", "SS/PBCH block SINR"]
def failCsi := ["CSI-RS RSRP", "CSI-RS RSRQ", "CSI-RS SINR"]
def failScgChoList := "cho-WithCandidateSCGInfoList"

/-! ## The links -/

def failSource := "source"
/-- The cause or the deed is about this link. -/
def failAbout (a : Act) (link : String) : Bool := a.about == letters link || (link == "MCG" && a.about == [])
/-- The cause is the expiry of this timer of this link. -/
def failExpires (timer link : String) : SiCase := fun x => x.cause.verb == (expires "").verb && x.cause.name == timer && failAbout x.cause link
/-- Causes, from the lower layers of a link: N310 consecutive "out-of-sync" indications, N311 consecutive "in-sync" ones; a random access problem; the maximum number of retransmissions reached in RLC; consistent uplink LBT failure; a BH RLF indication on the BAP entity. -/
def failOutOfSync (link : String) : Act := toldByLower "N310 consecutive out-of-sync indications" link
def failInSync (link : String) : Act := toldByLower "N311 consecutive in-sync indications" link
def failRandomAccess (link : String) : Act := toldByLower "random access problem" link
def failMaxRetx (link : String) : Act := toldByLower "maximum number of RLC retransmissions reached" link
def failLbt (link : String) : Act := toldByLower "consistent uplink LBT failure" link
def failBhRlf (link : String) : Act := toldByLower "BH RLF indication on the BAP entity" link
/-- Fact: the RLC entity that failed serves a logical channel whose allowedServingCells has only SCells, while CA duplication is configured and activated for this link. -/
def failDuplicated (link : String) : Act := { verb := "has CA duplication active, with the failed RLC entity on SCells only, for", name := link }
def failIndirectUsable : SiCase := fun x => x.is reestT316 && x.isNot reestIndirectSuspended && x.isNot reestIndirectChanging
/-- The global cell identity of the cell is available to the UE. Without it, a report names the cell by its physical cell identity and its carrier frequency. -/
def failGlobalKnown (cell : String) : Act := hasInfoIn "what it knows of cells, with the global cell identity" cell
def failGlobal (cell : String) : String := "global cell identity of the " ++ cell
def failGlobalTac (cell : String) : String := "global cell identity and tracking area code of the " ++ cell
def failPhysical (cell : String) : String := "physical cell identity and carrier frequency of the " ++ cell
/-- The two ways of naming a cell in a field of a variable: with the global identity if it is available, otherwise with the physical one. -/
def failNames (field cell : String) (due : SiCase) (global : String → String := failGlobal) : List (Act × SiCase) :=
  [(setsValue field (global cell), fun x => due x && x.is (failGlobalKnown cell)), (setsValue field (failPhysical cell), fun x => due x && x.isNot (failGlobalKnown cell))]

end FiveG.NrRrc
