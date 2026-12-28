import FiveG.Rule
namespace FiveG.Trial

/-- A PFCP message as bytes.
From: 29.244 7.2.1
Also: PFCP message -/
structure Msg where
  bytes : List UInt8

def Msg.at (m : Msg) (i : Nat) : Nat := (m.bytes.getD i 0).toNat
def Msg.length (m : Msg) : Nat := m.at 2 * 256 + m.at 3
def pfcp (ps : List Packet) : List (Nat × Msg) :=
  (ps.filter (·.proto == "pfcp")).map fun p => (p.number, ⟨p.data⟩)

-- COMMENT THAT MUST NOT REACH THE READER
abbrev lengthMultiple : Rule Msg where
  sources := [⟨"29.244", "7.2.2.1"⟩]
  applies m := 8 ≤ m.bytes.length
  demands m := m.bytes.length = m.length + 4
  respected := ⟨[0x20, 1, 0, 4, 0, 0, 1, 0]⟩
  broken := ⟨[0x20, 1, 0, 9, 0, 0, 1, 0]⟩
  respected_ok := by decide
  broken_ok := by decide
def lengthMultiple.watch : Watch lengthMultiple where read := pfcp

/-- Wrong on purpose: real traffic contradicts it. -/
abbrev neverSession : Rule Msg where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  applies m := 8 ≤ m.bytes.length
  demands m := m.at 0 % 2 = 0
  respected := ⟨[0x20, 1, 0, 4, 0, 0, 1, 0]⟩
  broken := ⟨[0x21, 1, 0, 4, 0, 0, 1, 0]⟩
  respected_ok := by decide
  broken_ok := by decide
def neverSession.watch : Watch neverSession where read := pfcp

/-- Unfinished: the proof is missing. -/
abbrev unproved : Rule Msg where
  sources := [⟨"29.244", "7.2.2.1"⟩]
  applies _ := True
  demands m := m.at 0 = 1
  respected := ⟨[2]⟩
  broken := ⟨[2]⟩
  respected_ok := by sorry
  broken_ok := by decide

end FiveG.Trial
