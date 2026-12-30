import FiveG.Nas.CommonReading

/-! How the messages of the security mode control, of the identification, of the 5GMM status and of the network slice-specific authentication and authorization are written (24.501 8.2.21, 8.2.22, 8.2.25 to 8.2.29, 8.2.31 to 8.2.33), and those of the NAS transport (8.2.10.1, 8.2.11.1). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The tables -/

/-- The table of a message. `directions`: who sends it, true for the UE, false for the network. `mandatory`: the fields after the message type, each with the octets of its length indicator (0: format V, 1: LV, 2: LV-E), the least and the greatest length of its contents; 65535 stands for no greatest length. `spare`: the octet that has a spare half octet in its high bits, beside the one of the security header type; 1 if there is no other. `optional`: IEI, least and greatest length of the contents.
From: 24.501 8.2.21.1, 24.501 8.2.22.1, 24.501 8.2.25.1, 24.501 8.2.26.1, 24.501 8.6.27.1, 24.501 8.2.29.1, 24.501 8.2.31.1, 24.501 8.2.32.1, 24.501 8.2.33.1, 24.501 8.2.1.1, 24.501 8.2.2.1, 24.501 8.2.3.1, 24.501 8.2.4.1, 24.501 8.2.5.1, 24.501 8.2.10.1, 24.501 8.2.11.1 -/
structure FieldTable where
  type : Nat
  directions : List Bool
  mandatory : List (Nat × Nat × Nat)
  spare : Nat := 1
  optional : List (Nat × Nat × Nat) := []

/-- An S-NSSAI in LV of 2 to 5 octets, an EAP message in LV-E of 6 to 1502 octets. -/
def nssaaFields : List (Nat × Nat × Nat) := [(1, 1, 4), (2, 4, 1500)]
/-- IDENTITY REQUEST, IDENTITY RESPONSE, SECURITY MODE COMMAND, COMPLETE and REJECT, 5GMM STATUS, NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND, COMPLETE and RESULT; AUTHENTICATION REQUEST, RESPONSE, RESULT, FAILURE and REJECT; UL NAS TRANSPORT and DL NAS TRANSPORT, whose payload container type takes the low half of the octet after the message type. -/
def commonTables : List FieldTable :=
  [{ type := 0x5b, directions := [false], mandatory := [(0, 1, 1)], spare := 3 }, { type := 0x5c, directions := [true], mandatory := [(2, 1, 65535)] },
    { type := 0x5d, directions := [false], mandatory := [(0, 1, 1), (0, 1, 1), (1, 2, 8)], spare := 4, optional := [(0xe0, 1, 1), (0x57, 1, 1), (0x36, 1, 1), (0x78, 4, 1500), (0x38, 2, 65535), (0x19, 2, 5), (0x55, 34, 255)] },
    { type := 0x5e, directions := [true], mandatory := [], optional := [(0x77, 9, 9), (0x71, 1, 65535), (0x78, 4, 65535)] }, { type := 0x5f, directions := [true], mandatory := [(0, 1, 1)] }, { type := 0x64, directions := [true, false], mandatory := [(0, 1, 1)] },
    { type := 0x50, directions := [false], mandatory := nssaaFields }, { type := 0x51, directions := [true], mandatory := nssaaFields }, { type := 0x52, directions := [false], mandatory := nssaaFields },
    { type := 0x56, directions := [false], mandatory := [(0, 1, 1), (1, 2, 65535)], spare := 3, optional := [(0x21, 16, 16), (0x20, 16, 16), (0x78, 4, 1500)] }, { type := 0x57, directions := [true], mandatory := [], optional := [(0x2d, 16, 16), (0x78, 4, 1500)] },
    { type := 0x5a, directions := [false], mandatory := [(0, 1, 1), (2, 4, 1500)], spare := 3, optional := [(0x38, 2, 65535), (0x55, 34, 65535)] }, { type := 0x59, directions := [true], mandatory := [(0, 1, 1)], optional := [(0x30, 14, 14)] },
    { type := 0x58, directions := [false], mandatory := [], optional := [(0x78, 4, 1500)] },
    { type := 0x67, directions := [true], mandatory := [(0, 1, 1), (2, 1, 65535)], spare := 3, optional := [(0x12, 1, 1), (0x59, 1, 1), (0x80, 1, 1), (0x22, 1, 8), (0x25, 1, 100), (0x24, 1, 255), (0xa0, 1, 1), (0xf0, 1, 1), (0x4e, 1, 1), (0x5a, 1, 8), (0x90, 1, 1)] },
    { type := 0x68, directions := [false], mandatory := [(0, 1, 1), (2, 1, 65535)], spare := 3, optional := [(0x12, 1, 1), (0x24, 1, 255), (0x58, 1, 1), (0x37, 1, 1), (0x3a, 1, 1)] }]

/-- What follows these fields; `none` if one is missing, cut, too short or too long. -/
def afterFields : List (Nat × Nat × Nat) → Octets → Option Octets
  | [], r => some r
  | (indicator, least, most) :: l, r =>
    let n := match indicator with | 0 => least | 1 => octetAt r 0 | _ => octetAt r 0 * 256 + octetAt r 1
    if r.length < indicator + n || n < least || most < n then none else afterFields l (r.drop (indicator + n))
/-- The table of a plain message; `none` for the others. -/
def tableOf (m : Message) : Option FieldTable := if octetAt m 1 % 16 = 0 then m.type.bind fun t => commonTables.find? (·.type == t) else none

/-- The messages of these procedures, as they are written. -/
def commonWritten (es : List Event) : List (Nat × WrittenMessage) :=
  let of (side : Act) (b : Bool) := (nodesOf side es).flatMap fun l => l.filterMap fun (n, _, s, a) => if s == .deed && a.verb == "sends" && (tableOf a.about).isSome then some (n, (⟨b, a.about⟩ : WrittenMessage)) else none
  of isUe true ++ of isNetwork false

/-! ## The rules -/

/-- The IDENTITY REQUEST, the SECURITY MODE COMMAND, the NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND and RESULT, the AUTHENTICATION REQUEST, RESULT and REJECT, the DL NAS TRANSPORT are sent by the AMF to the UE; the IDENTITY RESPONSE, the SECURITY MODE COMPLETE and REJECT and the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE, the AUTHENTICATION RESPONSE and FAILURE, the UL NAS TRANSPORT by the UE to the AMF; the 5GMM STATUS by both. -/
abbrev commonDirections : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.21.1"⟩, ⟨"24.501", "8.2.22.1"⟩, ⟨"24.501", "8.2.25.1"⟩, ⟨"24.501", "8.2.26.1"⟩, ⟨"24.501", "8.6.27.1"⟩, ⟨"24.501", "8.2.29.1"⟩, ⟨"24.501", "8.2.31.1"⟩, ⟨"24.501", "8.2.32.1"⟩, ⟨"24.501", "8.2.33.1"⟩, ⟨"24.501", "8.2.1.1"⟩, ⟨"24.501", "8.2.2.1"⟩, ⟨"24.501", "8.2.3.1"⟩, ⟨"24.501", "8.2.4.1"⟩, ⟨"24.501", "8.2.5.1"⟩, ⟨"24.501", "8.2.10.1"⟩, ⟨"24.501", "8.2.11.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := (tableOf x.octets).isSome = true
  demands x := (tableOf x.octets).any (·.directions.contains x.byUe) = true
  respected := ⟨false, identityRequest 1⟩
  broken := ⟨true, identityRequest 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonDirections.watch : Watch commonDirections where read := commonWritten

/-- These messages have the mandatory part of their table: extended protocol discriminator, security header type and spare half octet (0), message type; then the identity type and a spare half octet; the 5GS mobile identity; the selected NAS security algorithms, the ngKSI with a spare half octet and the replayed UE security capabilities; the 5GMM cause; the S-NSSAI and the EAP message; the ngKSI with a spare half octet, then the ABBA or the EAP message; the payload container type with a spare half octet, then the payload container of 1 to 65535 octets in LV-E. -/
abbrev commonMandatory : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.21.1"⟩, ⟨"24.501", "8.2.22.1"⟩, ⟨"24.501", "8.2.25.1"⟩, ⟨"24.501", "8.2.26.1"⟩, ⟨"24.501", "8.6.27.1"⟩, ⟨"24.501", "8.2.29.1"⟩, ⟨"24.501", "8.2.31.1"⟩, ⟨"24.501", "8.2.32.1"⟩, ⟨"24.501", "8.2.33.1"⟩, ⟨"24.501", "8.2.1.1"⟩, ⟨"24.501", "8.2.2.1"⟩, ⟨"24.501", "8.2.3.1"⟩, ⟨"24.501", "8.2.4.1"⟩, ⟨"24.501", "8.2.5.1"⟩, ⟨"24.501", "8.2.10.1"⟩, ⟨"24.501", "8.2.11.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := (tableOf x.octets).isSome = true
  demands x := (tableOf x.octets).any (fun t => octetAt x.octets 0 == 0x7e && octetAt x.octets 1 / 16 == 0 && octetAt x.octets t.spare / 16 == 0 && (afterFields t.mandatory (x.octets.drop 3)).isSome) = true
  respected := ⟨false, securityCommand 0x11 1⟩
  broken := ⟨false, [0x7e, 0x00, 0x5d, 0x11, 0x11, 2, 0xe0, 0xe0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonMandatory.watch : Watch commonMandatory where read := commonWritten

/-- After the mandatory part, the SECURITY MODE COMMAND, the SECURITY MODE COMPLETE and the five messages of the primary authentication, the UL and DL NAS TRANSPORT have only the optional IEs of their table, with their lengths; the other messages have nothing. -/
abbrev commonOptional : Rule WrittenMessage where
  sources := [⟨"24.501", "8.2.21.1"⟩, ⟨"24.501", "8.2.22.1"⟩, ⟨"24.501", "8.2.25.1"⟩, ⟨"24.501", "8.2.26.1"⟩, ⟨"24.501", "8.6.27.1"⟩, ⟨"24.501", "8.2.29.1"⟩, ⟨"24.501", "8.2.31.1"⟩, ⟨"24.501", "8.2.32.1"⟩, ⟨"24.501", "8.2.33.1"⟩, ⟨"24.501", "8.2.1.1"⟩, ⟨"24.501", "8.2.2.1"⟩, ⟨"24.501", "8.2.3.1"⟩, ⟨"24.501", "8.2.4.1"⟩, ⟨"24.501", "8.2.5.1"⟩, ⟨"24.501", "8.2.10.1"⟩, ⟨"24.501", "8.2.11.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := (tableOf x.octets).any (fun t => (afterFields t.mandatory (x.octets.drop 3)).isSome) = true
  demands x := (tableOf x.octets).any (fun t => (afterFields t.mandatory (x.octets.drop 3)).any fun r => (iesWith [(0x57, 1), (0x21, 16), (0x12, 1), (0x59, 1), (0x58, 1)] r.length r).all fun ie => t.optional.any fun row => row.1 == ie.1 && row.2.1 ≤ ie.2.length && ie.2.length ≤ row.2.2) = true
  respected := ⟨false, securityCommand 0x11 1 [0xe1]⟩
  broken := ⟨false, securityCommand 0x11 1 (tlv 0x36 [])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonOptional.watch : Watch commonOptional where read := commonWritten

/-- A SECURITY PROTECTED 5GS NAS MESSAGE, sent by the UE or the network: extended protocol discriminator 0x7E and a security header type other than "plain".
From: 24.501 8.2.28.1 -/
structure ProtectedMessage where
  octets : Octets
  sender : Act
deriving DecidableEq
def protectedMessages (es : List Event) : List (Nat × ProtectedMessage) := [isUe, isNetwork].flatMap fun side => (nodesOf side es).flatMap fun l => l.filterMap fun (n, _, s, a) =>
  if s == .deed && a.verb == "sends" && octetAt a.about 0 == 0x7e && octetAt a.about 1 % 16 != 0 then some (n, ⟨a.about, side⟩) else none

/-- The SECURITY PROTECTED 5GS NAS MESSAGE is made of extended protocol discriminator, security header type and spare half octet (0), message authentication code of 4 octets, sequence number of 1 octet, and a plain 5GS NAS message of at least 3 octets, or of at least 2 if this is a Test Mode Control message (protocol discriminator 0x0F). -/
abbrev protectedLayout : Rule ProtectedMessage where
  sources := [⟨"24.501", "8.2.28.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "network"]
  applies x := octetAt x.octets 0 = 0x7e ∧ octetAt x.octets 1 % 16 ≠ 0
  demands x := octetAt x.octets 1 / 16 = 0 ∧ (10 ≤ x.octets.length ∨ (x.octets.length = 9 ∧ octetAt x.octets 7 = 0x0f))
  respected := ⟨[0x7e, 0x02, 1, 2, 3, 4, 0] ++ securityComplete, isUe⟩
  broken := ⟨[0x7e, 0x02, 1, 2, 3, 4, 0, 0x7e, 0x00], isUe⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedLayout.watch : Watch protectedLayout where read := protectedMessages

end FiveG.Nas
