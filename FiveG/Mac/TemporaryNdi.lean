import FiveG.Mac.Downlink
import FiveG.Mac.Uplink
import FiveG.Mac.Reset

/-! Two things that the HARQ entity and its processes do with what the PDCCH indicates (38.321 5.3.2, 5.4.2.1): a TB goes to a HARQ process, and the NDIs that came for the TEMPORARY_C-RNTI do not count for those of the C-RNTI. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- When a downlink assignment has been indicated, the TB received with its HARQ information is allocated to a HARQ process, the one that the HARQ information indicates, or the broadcast one: the entity does not leave it out.
For the MCCH and for broadcast MTCH the choice of the process is left to the UE, and nothing is asked here. -/
abbrev tbIsAllocated : Rule (Answer "tbIsAllocated") where
  sources := [⟨"38.321", "5.3.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ≠ mcchRnti ∧ x.act.name ≠ multicastMcchRnti ∧ (isGRnti x.act.name = false ∨ x.m.is (multicastMtch x.act.name) = true)
  demands x := (x.omitted.any fun a => a.verb == "allocates to the HARQ process") = false
  respected := answer _ (receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded]) [allocates "PCell HARQ 0"]
  broken := answer _ (receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded]) [] {} [allocates "PCell HARQ 0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbIsAllocated.watch : Watch tbIsAllocated where read := look (answering _ (causeIs "receives a transport block"))

/-- Two assignments, or two grants, on the PDCCH for the C-RNTI and the same HARQ process, with others for the TEMPORARY_C-RNTI and this process in between. `last`, `now`: the NDI of the first and of the second. `temporary`: those in between. `toggled`: the entity considers the NDI toggled in the second.
From: 38.321 5.3.2.2, 38.321 5.4.2.1 -/
structure NdiAfterTemporary where
  uplink : Bool
  last : Int
  temporary : List Int
  now : Int
  toggled : Bool
deriving DecidableEq

/-- No situation when something else came for this process in between, such as a configured assignment or grant, nor after a reset. -/
def ndiAfterTemporary (s : Step) (r : List Step) : List NdiAfterTemporary :=
  let verb := s.act.verb; let p := s.act.about
  if s.saying != .cause || (verb != "receives a downlink assignment" && verb != "receives an uplink grant") || s.act.name != cRnti then [] else
  let same (t : Step) : Bool := t.saying == .cause && t.act.verb == verb && t.act.about == p
  let between := r.takeWhile fun t => !(same t && t.act.name != tcRnti)
  let other := between.any fun t => t.saying == .cause && (t.act.verb == "reaches a PDSCH duration of a configured downlink assignment" || t.act.verb == "reaches a PUSCH duration of a configured uplink grant" || isReset t)
  let temporary := (between.filter same).map fun t => t.act.num.getD (-1)
  if other || temporary.isEmpty then [] else
  (r.drop between.length).head?.toList.flatMap fun t =>
    let kind := if verb == "receives an uplink grant" then prevUl t.before p else prevDl t.before p
    if t.act.name != cRnti || csDl kind || configuredKind kind || kind == configuredUnicast || kind == configuredMulticast then [] else
    let after := r.drop (between.length + 1)
    let toggledNow := doneAfter after fun a => a == considers ndi toggled p
    (if toggledNow.isSome then toggledNow else (doneAfter after fun a => a == considers ndi notToggled p).map (!·)).toList.map fun b => ⟨verb == "receives an uplink grant", s.act.num.getD (-1), temporary, t.act.num.getD (-1), b⟩

/-- An NDI that came on the PDCCH for the TEMPORARY_C-RNTI is ignored when the entity determines if the NDI for its C-RNTI has been toggled: it compares with the last NDI that came for the process otherwise, in the downlink and in the uplink. -/
abbrev temporaryNdiIgnored : Rule NdiAfterTemporary where
  sources := [⟨"38.321", "5.3.2.2"⟩, ⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.temporary ≠ []
  demands x := x.toggled = decide (x.now ≠ x.last)
  respected := ⟨false, 0, [1], 1, true⟩
  broken := ⟨true, 0, [1], 1, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporaryNdiIgnored.watch : Watch temporaryNdiIgnored where read := look ndiAfterTemporary

/-- On one HARQ process, the C-RNTI, then the TEMPORARY_C-RNTI with the other NDI, then the C-RNTI with this other NDI: toggled. In the uplink, the third NDI is the first one again: not toggled. -/
def temporaryNdiCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"),
  (.cause, dlAssignment cRnti "PCell" "PCell HARQ 0" 0), (.cause, receivesTb "PCell" "PCell HARQ 0" cRnti [firstOfTb, decoded]), (.deed, allocates "PCell HARQ 0"),
  (.cause, dlAssignment tcRnti "PCell" "PCell HARQ 0" 1), (.cause, dlAssignment cRnti "PCell" "PCell HARQ 0" 1), (.deed, considers ndi toggled "PCell HARQ 0"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1), (.cause, ulGrantOn tcRnti "PCell" "PCell HARQ 0" 0), (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1), (.deed, considers ndi notToggled "PCell HARQ 0")]

def temporaryNdiSubject : Subject where
  title := "TBs allocated to HARQ processes, and the NDIs for the TEMPORARY_C-RNTI"
  members := [⟨tbIsAllocated.watch⟩, ⟨temporaryNdiIgnored.watch⟩]
  scenario := temporaryNdiCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
