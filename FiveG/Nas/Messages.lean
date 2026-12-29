import FiveG.Nas.Reading

/-! How the four de-registration messages are written (24.501 8.2.12.1, 8.2.13.1, 8.2.14.1, 8.2.15.1). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- An IE of a table: its IEI, the least and the greatest length of its contents.
From: 24.501 8.2.12.1, 24.501 8.2.14.1 -/
abbrev TableRow := Nat × Nat × Nat
/-- Each optional IE is one of the table, and its contents have a length that the table allows; 65535 stands for no greatest length. -/
abbrev Message.keepsTo (m : Message) (table : List TableRow) : Prop := ∀ ie ∈ m.ies, ∃ row ∈ table, row.1 = ie.1 ∧ row.2.1 ≤ ie.2.length ∧ ie.2.length ≤ row.2.2

/-- The DEREGISTRATION REQUEST of table 8.2.12.1.1 (message type 0x45) is sent by the UE to the AMF. -/
abbrev ueRequestDirection : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.12.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x45
  demands x := x.byUe = true
  respected := ⟨true, ueRequest false [.gpp] 0 gutiExample⟩
  broken := ⟨false, ueRequest false [.gpp] 0 gutiExample⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestDirection.watch : Watch ueRequestDirection where read := writtenMessages

/-- The DEREGISTRATION REQUEST of the UE has the mandatory part of its table: extended protocol discriminator, security header type and spare half octet (0), message type, ngKSI and De-registration type, and a 5GS mobile identity of at least 6 octets with its two octets of length. -/
abbrev ueRequestMandatory : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.12.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x45
  demands x := octetAt x.octets 0 = 0x7e ∧ octetAt x.octets 1 / 16 = 0 ∧ 4 ≤ octetAt x.octets 4 * 256 + octetAt x.octets 5 ∧ 6 + (octetAt x.octets 4 * 256 + octetAt x.octets 5) ≤ x.octets.length
  respected := ⟨true, ueRequest false [.gpp] 0 gutiExample⟩
  broken := ⟨true, [0x7e, 0x00, 0x45, 0x01]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestMandatory.watch : Watch ueRequestMandatory where read := writtenMessages

/-- The optional IEs of the DEREGISTRATION REQUEST of the UE are Unavailability information (0x3C, 3 to 9 octets) and NAS message container (0x71, 4 octets or more). -/
abbrev ueRequestOptional : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.12.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x45
  demands x := Message.keepsTo x.octets [(0x3c, 1, 7), (0x71, 1, 65535)]
  respected := ⟨true, ueRequest false [.gpp] 0 gutiExample (tlv 0x3c [8, 0, 1, 0])⟩
  broken := ⟨true, ueRequest false [.gpp] 0 gutiExample (tlv 0x3c [])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRequestOptional.watch : Watch ueRequestOptional where read := writtenMessages

/-- The DEREGISTRATION ACCEPT of table 8.2.13.1.1 (message type 0x46) is sent by the AMF to the UE. -/
abbrev networkAcceptDirection : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.13.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x46
  demands x := x.byUe = false
  respected := ⟨false, networkAccept⟩
  broken := ⟨true, networkAccept⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAcceptDirection.watch : Watch networkAcceptDirection where read := writtenMessages

/-- The DEREGISTRATION ACCEPT of the AMF is made of extended protocol discriminator, security header type and spare half octet (0), message type, and nothing else. -/
abbrev networkAcceptContent : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.13.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x46
  demands x := octetAt x.octets 0 = 0x7e ∧ octetAt x.octets 1 / 16 = 0 ∧ x.octets.length = 3
  respected := ⟨false, networkAccept⟩
  broken := ⟨false, [0x7e, 0x00, 0x46, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAcceptContent.watch : Watch networkAcceptContent where read := writtenMessages

/-- The DEREGISTRATION REQUEST of table 8.2.14.1.1 (message type 0x47) is sent by the AMF to the UE. -/
abbrev networkRequestDirection : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.14.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x47
  demands x := x.byUe = false
  respected := ⟨false, networkRequest false [.gpp]⟩
  broken := ⟨true, networkRequest false [.gpp]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRequestDirection.watch : Watch networkRequestDirection where read := writtenMessages

/-- The DEREGISTRATION REQUEST of the AMF has the mandatory part of its table: extended protocol discriminator, security header type and spare half octet (0), message type, De-registration type and spare half octet (0). -/
abbrev networkRequestMandatory : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.14.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x47
  demands x := octetAt x.octets 0 = 0x7e ∧ octetAt x.octets 1 / 16 = 0 ∧ 4 ≤ x.octets.length ∧ octetAt x.octets 3 / 16 = 0
  respected := ⟨false, networkRequest false [.gpp]⟩
  broken := ⟨false, [0x7e, 0x00, 0x47, 0x11]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRequestMandatory.watch : Watch networkRequestMandatory where read := writtenMessages

/-- The optional IEs of the DEREGISTRATION REQUEST of the AMF are those of its table, with their lengths. IEIs 0x3B and 0x3C are tolerated for the two lists of forbidden TAIs, as its NOTE says. -/
abbrev networkRequestOptional : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.14.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x47
  demands x := Message.keepsTo x.octets [(0x58, 1, 1), (0x5f, 1, 1), (0x6d, 2, 40), (0x75, 0, 65535), (0x68, 3, 88), (0x2c, 2, 2), (0x71, 0, 65535), (0x3a, 1, 1), (0x1d, 7, 112), (0x1e, 7, 112), (0x63, 2, 3), (0x3b, 7, 112), (0x3c, 7, 112)]
  respected := ⟨false, networkRequest false [.gpp] (causeIe 11 ++ tlv 0x5f [33])⟩
  broken := ⟨false, networkRequest false [.gpp] (tlv 0x5f [33, 0])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRequestOptional.watch : Watch networkRequestOptional where read := writtenMessages

/-- The DEREGISTRATION ACCEPT of table 8.2.15.1.1 (message type 0x48) is sent by the UE to the AMF. -/
abbrev ueAcceptDirection : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.15.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x48
  demands x := x.byUe = true
  respected := ⟨true, ueAccept⟩
  broken := ⟨false, ueAccept⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAcceptDirection.watch : Watch ueAcceptDirection where read := writtenMessages

/-- The DEREGISTRATION ACCEPT of the UE is made of extended protocol discriminator, security header type and spare half octet (0), message type, and nothing else. -/
abbrev ueAcceptContent : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.15.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := Message.type x.octets = some 0x48
  demands x := octetAt x.octets 0 = 0x7e ∧ octetAt x.octets 1 / 16 = 0 ∧ x.octets.length = 3
  respected := ⟨true, ueAccept⟩
  broken := ⟨true, [0x7e, 0x00, 0x48, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAcceptContent.watch : Watch ueAcceptContent where read := writtenMessages

end FiveG.Nas
