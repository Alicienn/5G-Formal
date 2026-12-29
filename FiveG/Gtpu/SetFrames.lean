import FiveG.Gtpu.SessionFrames

/-! The PDU Set Information user plane protocol (38.415 6): the frame DL PDU SET INFORMATION. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- A PDU SET INFORMATION frame that a node sends in a PDU Set Information Container. `flow`: the QoS flow of the packet. `place`: its place in its PDU Set. `previous`: the PDU Set of the packet sent before it for the same QoS flow on the tunnel, and the PSSN that it had.
From: 38.415 6.5 -/
structure SetFrameSent where
  frame : SetFrame
  flow : Option Nat := none
  place : Option PduSetFacts := none
  previous : Option (Nat × Nat) := none
deriving DecidableEq
def setFramesSent (s : GtpuStep) : List SetFrameSent := s.sent.flatMap fun x => x.message.setFrame.toList.map fun f =>
  ⟨f, x.facts.flow, x.facts.pduSet, x.tunnel.bind fun t => (s.before.stream t.id).set.get? f.qfi⟩
/-- The third PDU, and the last, of a PDU Set of 4000 octets and of a burst. -/
def fullSetFrame : SetFrameSent := ⟨readSetFrame (setContainer 5 700 2 3 true true (some 4000)).2, some 5, some { set := 1, position := 2, last := true, endOfBurst := true, importance := some 3, size := some 4000 }, some (1, 700)⟩

/-- The PDU Type is 0, for DL PDU SET INFORMATION. The others are reserved. -/
abbrev setFrameType : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.1"⟩, ⟨"38.415", "6.5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.frame.type = 0
  respected := fullSetFrame
  broken := ⟨readSetFrame [0x10, 20, 1, 0, 0, 0], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setFrameType.watch : Watch setFrameType where read := observe setFramesSent

/-- The frame has the QFI, the PSSN, the PSN, the PSI, the EDB and the EPDU, and the PSSize if the PSSI is 1. -/
abbrev setFrameIsWhole : Rule SetFrameSent where
  sources := [⟨"38.415", "6.4.1.1"⟩, ⟨"38.415", "6.5.2.1"⟩, ⟨"38.415", "6.5.3.5"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.frame.whole = true
  respected := fullSetFrame
  broken := ⟨readSetFrame [0x02, 20, 1, 0, 0, 0], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setFrameIsWhole.watch : Watch setFrameIsWhole where read := observe setFramesSent

/-- After these fields come at most 3 octets of padding, so that the length of the frame is n times 4, minus 2 octets. -/
abbrev setFramePadding : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.13"⟩, ⟨"38.415", "6.5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.whole = true
  demands x := x.frame.length % 4 = 2 ∧ x.frame.rest.length ≤ 3
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 0, 0, 0, 0, 0, 0], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setFramePadding.watch : Watch setFramePadding where read := observe setFramesSent

/-- The sender should set the spare bits to 0. -/
abbrev setFrameSpareIsZero : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.2"⟩, ⟨"38.415", "6.5.1"⟩]
  strength := .should
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := ∀ n ∈ x.frame.spares, n = 0
  respected := fullSetFrame
  broken := ⟨readSetFrame [1, 20, 1, 0, 0, 0], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setFrameSpareIsZero.watch : Watch setFrameSpareIsZero where read := observe setFramesSent

/-- The QFI is the one of the QoS flow to which the packet belongs. -/
abbrev setFrameQfi : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.3"⟩, ⟨"38.415", "6.4.1.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.flow.isSome = true
  demands x := x.flow = some x.frame.qfi
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 0, 0], some 6, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setFrameQfi.watch : Watch setFrameQfi where read := observe setFramesSent

/-- The EPDU is 1 for the last PDU of the PDU Set and 0 for the others. -/
abbrev lastPduIsMarked : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.place.isSome = true
  demands x := ∀ p ∈ x.place, x.frame.lastOfSet = p.last
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 1, 0], none, some { set := 1, position := 1, last := true }, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastPduIsMarked.watch : Watch lastPduIsMarked where read := observe setFramesSent

/-- The EDB is 1 for the last PDU of a data burst and 0 for the others. -/
abbrev endOfBurstIsMarked : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.8"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.place.isSome = true
  demands x := ∀ p ∈ x.place, x.frame.endOfBurst = p.endOfBurst
  respected := fullSetFrame
  broken := ⟨readSetFrame [8, 20, 1, 0, 1, 0], none, some { set := 1, position := 1 }, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfBurstIsMarked.watch : Watch endOfBurstIsMarked where read := observe setFramesSent

/-- The PSI tells the importance of the PDU Set among those of the same QoS flow, from 1 for the most important to 15 for the least; it is 0 if the sender cannot define it. -/
abbrev setImportance : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.9"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.place.isSome = true
  demands x := ∀ p ∈ x.place, x.frame.importance = p.importance.getD 0
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 15, 1, 0], none, some { set := 1, position := 1, importance := some 1 }, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setImportance.watch : Watch setImportance where read := observe setFramesSent

/-- The PSN is 0 for the first PDU of the PDU Set and goes up by one for every PDU of the set, in the order in which the sender transmits them. The text says nothing beyond 255. -/
abbrev pduNumberInSet : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.11"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := ∃ p ∈ x.place, p.position ≤ 255
  demands x := ∀ p ∈ x.place, x.frame.position = p.position
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 1, 0], none, some { set := 1, position := 0 }, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduNumberInSet.watch : Watch pduNumberInSet where read := observe setFramesSent

/-- The PSSN identifies the PDU Set: it is the same for all the PDUs of a set, and another one for the next set of the QoS flow. -/
abbrev setNumberIdentifiesSet : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.10"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.place.isSome = true ∧ x.previous.isSome = true
  demands x := ∀ p ∈ x.place, ∀ q ∈ x.previous, (p.set = q.1 ↔ x.frame.setNumber = q.2)
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 0, 0], none, some { set := 2, position := 0 }, some (1, 1)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setNumberIdentifiesSet.watch : Watch setNumberIdentifiesSet where read := observe setFramesSent

/-- The PSSize is the total size in bytes of all the PDUs of the PDU Set. -/
abbrev setSize : Rule SetFrameSent where
  sources := [⟨"38.415", "6.5.3.12"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.size.isSome = true ∧ ∃ p ∈ x.place, p.size.isSome = true
  demands x := ∀ p ∈ x.place, x.frame.size = p.size
  respected := fullSetFrame
  broken := ⟨readSetFrame (setContainer 5 1 0 0 false false (some 1500)).2, none, some { set := 1, position := 0, size := some 4000 }, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSize.watch : Watch setSize where read := observe setFramesSent

/-- The frame may have the PSSize. -/
abbrev mayGiveSetSize : Rule SetFrameSent where
  sources := [⟨"38.415", "6.4.1.1"⟩, ⟨"38.415", "6.5.3.5"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.frame.size.isSome = true
  respected := fullSetFrame
  broken := ⟨readSetFrame [0, 20, 1, 0, 0, 0], none, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSetSize.watch : Watch mayGiveSetSize where read := observe setFramesSent

end FiveG.Gtpu
