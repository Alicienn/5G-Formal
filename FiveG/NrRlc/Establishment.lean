import FiveG.NrRlc.Handling
import FiveG.NrRlc.Transparent
import FiveG.NrRlc.Unacknowledged
import FiveG.NrRlc.AcknowledgedSending
import FiveG.NrRlc.AcknowledgedReceiving

/-! What an entity does once it is established: the data transfer procedures of 38.322 5.2, as 5.1.1 asks. -/
namespace FiveG.NrRlc

/-- One PDU that goes through an entity established by the UE, from its establishment on, seen as the rules of 38.322 5.2 for its mode see it. `cause`: why it was established. A part is `none` when it is not about this PDU, or not shown.
`tmSent`, `tmReceived`: in TM. `umSent`, `umReceived`, `umPlaced`: a UMD PDU submitted, received, and placed in the reception buffer.
`amSent`, `amReceived`, `amPlaced`: the same for an AMD PDU, `amData` being the one submitted with the SDU that it carries. `status`: a STATUS PDU received.
From: 38.322 5.1.1, 38.322 5.2 -/
structure TransferStep where
  cause : HandlingCause
  tmSent : Option SubmittedTmd := none
  tmReceived : Option ReceivedTmd := none
  umSent : Option SubmittedUmd := none
  umReceived : Option ReceivedUmd := none
  umPlaced : Option PlacedUmd := none
  amSent : Option SubmittedAmd := none
  amData : Option SubmittedData := none
  amReceived : Option ReceivedAmd := none
  amPlaced : Option PlacedAmd := none
  status : Option ReceivedStatus := none
deriving DecidableEq

/-- Something of the PDU is shown. -/
def TransferStep.shown (x : TransferStep) : Bool := x != { cause := x.cause }

/-- Each PDU from the establishment on, the one that caused it included, until the entity is re-established or released. -/
def transferSteps (b : Beat) (r : List Beat) : List TransferStep := match b.handlingCause with
  | some k =>
    if (k ≠ .establishmentAsked ∧ k ≠ .firstSidelinkPdu) ∨ b.after.exists_ = false then [] else
    ((b :: sameLife r).map fun x =>
      { cause := k, tmSent := x.submittedTmd, tmReceived := x.receivedTmd, umSent := x.submittedUmd, umReceived := x.receivedUmd, umPlaced := x.placedUmdSeen, amSent := x.submittedAmd,
        amData := x.submittedData.filter fun y => y.isAmd && y.carried != none, amReceived := x.receivedAmd,
        amPlaced := if x.before.hidden = false ∨ x.delivered ≠ [] then x.placedAmd else none, status := x.receivedStatusSeen : TransferStep }).filter (·.shown)
  | none => []

/-- In TM, the SDU is submitted, and the PDU delivered, without modification. -/
def TransferStep.asTm (x : TransferStep) : Prop := (∀ y ∈ x.tmSent, tmUnmodified.demands y) ∧ (∀ y ∈ x.tmReceived, tmDeliversUnmodified.demands y)
instance (x : TransferStep) : Decidable x.asTm := by unfold TransferStep.asTm; infer_instance

/-- In UM, a segment is submitted with the SN TX_Next; a PDU received is delivered, discarded or placed in the reception buffer as its SN tells, and an SDU all received is delivered. -/
def TransferStep.asUm (x : TransferStep) : Prop :=
  (∀ y ∈ x.umSent, umdSnIsNext.applies y → umdSnIsNext.demands y) ∧
  (∀ y ∈ x.umReceived, umDeliversWithoutSn.applies y → umDeliversWithoutSn.demands y) ∧
  (∀ y ∈ x.umReceived, umDiscardsOld.applies y → umDiscardsOld.demands y) ∧
  (∀ y ∈ x.umReceived, umPlacesOther.applies y → umPlacesOther.demands y) ∧
  (∀ y ∈ x.umPlaced, umDelivers.applies y → umDelivers.demands y)
instance (x : TransferStep) : Decidable x.asUm := by unfold TransferStep.asUm; infer_instance

/-- In AM, a PDU is submitted with the SN of its SDU, inside the transmitting window, and an SDU acknowledged is indicated as delivered. -/
def TransferStep.asAmSending (x : TransferStep) : Prop :=
  (∀ y ∈ x.amSent, amInsideWindow.demands y) ∧ (∀ y ∈ x.amData, amdSnIsSduSn.demands y) ∧ (∀ y ∈ x.status, indicatesDelivered.applies y → indicatesDelivered.demands y)
instance (x : TransferStep) : Decidable x.asAmSending := by unfold TransferStep.asAmSending; infer_instance

/-- A PDU received is discarded or placed as its SN and its bytes tell, and an SDU all received is delivered. -/
def TransferStep.asAmReceiving (x : TransferStep) : Prop :=
  (∀ y ∈ x.amReceived, amDiscardsOutside.applies y → amDiscardsOutside.demands y) ∧
  (∀ y ∈ x.amReceived, amDiscardsDuplicate.applies y → amDiscardsDuplicate.demands y) ∧
  (∀ y ∈ x.amReceived, amPlacesOther.applies y → amPlacesOther.demands y) ∧
  (∀ y ∈ x.amPlaced, amDelivers.applies y → amDelivers.demands y)
instance (x : TransferStep) : Decidable x.asAmReceiving := by unfold TransferStep.asAmReceiving; infer_instance

/-- An entity that the UE establishes because upper layers request it follows the data transfer procedures of clause 5.2. The finer steps of these procedures, variables and timers, have their own rules. -/
abbrev transfersOnceEstablished : Rule TransferStep where
  sources := [⟨"38.322", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .establishmentAsked
  demands x := x.asTm ∧ x.asUm ∧ x.asAmSending ∧ x.asAmReceiving
  respected := { cause := .establishmentAsked, tmReceived := some ⟨[1, 2], [[1, 2]]⟩ }
  broken := { cause := .establishmentAsked, tmReceived := some ⟨[1, 2], []⟩ }
  respected_ok := by decide
  broken_ok := by decide
def transfersOnceEstablished.watch : Watch transfersOnceEstablished where read := look transferSteps

/-- So does a receiving entity that the UE establishes at the first UMD PDU of a sidelink pair of Layer 2 IDs, from this PDU on. -/
abbrev transfersFromSidelinkPdu : Rule TransferStep where
  sources := [⟨"38.322", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = .firstSidelinkPdu
  demands x := x.asTm ∧ x.asUm ∧ x.asAmSending ∧ x.asAmReceiving
  respected := { cause := .firstSidelinkPdu, umReceived := some ⟨6, ⟨9, 9, 0⟩, some 9, [1], [.placed], []⟩ }
  broken := { cause := .firstSidelinkPdu, umReceived := some ⟨6, ⟨9, 9, 0⟩, some 9, [1], [.discarded], []⟩ }
  respected_ok := by decide
  broken_ok := by decide
def transfersFromSidelinkPdu.watch : Watch transfersFromSidelinkPdu where read := look transferSteps

end FiveG.NrRlc
