import FiveG.Rule

/-! The receiving transparent mode RLC entity of LTE (36.322 4.2.1.1.3). -/
namespace FiveG.Rlc

/-- What a receiving TM RLC entity has received from the lower layer, and what it has delivered to the upper layer. Each is a list of contents, in octets:
a TMD PDU has no header, so that the RLC SDU is the PDU itself.
From: 36.322 4.2.1.1.3, 36.322 6.2.1.2
Also: Receiving TM RLC entity -/
structure TmReception where
  tmdPdus : List (List UInt8)
  delivered : List (List UInt8)
deriving DecidableEq

/-- From the notes `receives a TMD PDU` and `delivers to upper layer`, one situation for each entity, judged at its last note. A node name stands for one entity. -/
def tmReceptions (es : List Event) : List (Nat × TmReception) :=
  let notes := es.filterMap fun
    | .inside n _ node what d => if what == "receives a TMD PDU" then some (n, node, true, d) else if what == "delivers to upper layer" then some (n, node, false, d) else none
    | _ => none
  (notes.map (·.2.1)).eraseDups.filterMap fun entity =>
    let own := notes.filter (·.2.1 == entity)
    own.getLast?.map fun last => (last.1, ⟨own.filterMap fun (_, _, r, d) => if r then some d else none, own.filterMap fun (_, _, r, d) => if r then none else some d⟩)

/-- Each TMD PDU received is delivered to the upper layer as it is, and as many times as it was received. The clause does not speak of order. -/
abbrev tmDelivers : Rule TmReception where
  sources := [⟨"36.322", "4.2.1.1.3"⟩]
  strength := .must
  actors := ["receiving TM RLC entity"]
  applies r := r.tmdPdus ≠ []
  demands r := ∀ p ∈ r.tmdPdus, r.delivered.count p = r.tmdPdus.count p
  respected := ⟨[[1, 2, 3], [4]], [[1, 2, 3], [4]]⟩
  broken := ⟨[[1, 2, 3], [4]], [[1, 2, 3]]⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "A delivery to the upper layer is inside the node that received the PDU: no packet carries it."
def tmDelivers.watch : Watch tmDelivers where read := tmReceptions

/-- The receiving side of transparent mode. -/
def tmReceiving : Subject where
  title := "LTE RLC, receiving in transparent mode"
  members := [⟨tmDelivers.watch⟩]
  scenario := [.inside 1 0 "UE BCCH" "receives a TMD PDU" [64, 72], .inside 2 1 "UE BCCH" "delivers to upper layer" [64, 72],
    .inside 3 9 "UE BCCH" "receives a TMD PDU" [96], .inside 4 9 "UE BCCH" "delivers to upper layer" [96]]

end FiveG.Rlc
