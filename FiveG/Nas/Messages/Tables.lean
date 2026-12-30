import FiveG.Nas.Messages.Vocabulary

/-! The tables of the registration messages, of the CONTROL PLANE SERVICE REQUEST, of the relay key and relay authentication messages and of the 5GSM messages (24.501 8.2.6.1, 8.2.7.1, 8.2.8.1, 8.2.9.1, 8.2.30.1, 8.2.34.1 to 8.2.38.1, 8.3.1.1 to 8.3.20.1). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- REGISTRATION ACCEPT and REJECT, RELAY KEY ACCEPT and REJECT, RELAY AUTHENTICATION REQUEST, PDU SESSION ESTABLISHMENT ACCEPT and REJECT, PDU SESSION AUTHENTICATION COMMAND and RESULT, PDU SESSION MODIFICATION REJECT and COMMAND, PDU SESSION RELEASE REJECT and COMMAND, SERVICE-LEVEL AUTHENTICATION COMMAND and REMOTE UE REPORT RESPONSE go from the network to the UE; REGISTRATION REQUEST and COMPLETE, CONTROL PLANE SERVICE REQUEST, RELAY KEY REQUEST, RELAY AUTHENTICATION RESPONSE and the other 5GSM messages from the UE to the network; 5GSM STATUS both ways. -/
abbrev tablesDirections : Rule TabledMessage where
  sources := [⟨"24.501", "8.2.6.1"⟩, ⟨"24.501", "8.2.7.1"⟩, ⟨"24.501", "8.2.8.1"⟩, ⟨"24.501", "8.2.9.1"⟩, ⟨"24.501", "8.2.30.1"⟩, ⟨"24.501", "8.2.34.1"⟩, ⟨"24.501", "8.2.35.1"⟩, ⟨"24.501", "8.2.36.1"⟩, ⟨"24.501", "8.2.37.1"⟩, ⟨"24.501", "8.2.38.1"⟩, ⟨"24.501", "8.3.1.1"⟩, ⟨"24.501", "8.3.2.1"⟩, ⟨"24.501", "8.3.3.1"⟩, ⟨"24.501", "8.3.4.1"⟩, ⟨"24.501", "8.3.5.1"⟩, ⟨"24.501", "8.3.6.1"⟩, ⟨"24.501", "8.3.7.1"⟩, ⟨"24.501", "8.3.8.1"⟩, ⟨"24.501", "8.3.9.1"⟩, ⟨"24.501", "8.3.10.1"⟩, ⟨"24.501", "8.3.11.1"⟩, ⟨"24.501", "8.3.12.1"⟩, ⟨"24.501", "8.3.13.1"⟩, ⟨"24.501", "8.3.14.1"⟩, ⟨"24.501", "8.3.15.1"⟩, ⟨"24.501", "8.3.16.1"⟩, ⟨"24.501", "8.3.17.1"⟩, ⟨"24.501", "8.3.18.1"⟩, ⟨"24.501", "8.3.19.1"⟩, ⟨"24.501", "8.3.20.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "SMF", "network"]
  applies x := (writtenTableOf x.octets).isSome = true
  demands x := (writtenTableOf x.octets).any (·.directions.contains x.byUe) = true
  respected := ⟨true, false, [0x7e, 0x00, 0x43]⟩
  broken := ⟨false, false, [0x7e, 0x00, 0x43]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tablesDirections.watch : Watch tablesDirections where read := tabledMessages

/-- These messages have the mandatory part of their table. A 5GMM message: extended protocol discriminator, security header type with a spare half octet at zero, message type, then its fields, with the lengths of the table. A 5GSM message: extended protocol discriminator, PDU session ID, PTI and message type, then its fields. -/
abbrev tablesMandatory : Rule TabledMessage where
  sources := [⟨"24.501", "8.2.6.1"⟩, ⟨"24.501", "8.2.7.1"⟩, ⟨"24.501", "8.2.8.1"⟩, ⟨"24.501", "8.2.9.1"⟩, ⟨"24.501", "8.2.30.1"⟩, ⟨"24.501", "8.2.34.1"⟩, ⟨"24.501", "8.2.35.1"⟩, ⟨"24.501", "8.2.36.1"⟩, ⟨"24.501", "8.2.37.1"⟩, ⟨"24.501", "8.2.38.1"⟩, ⟨"24.501", "8.3.1.1"⟩, ⟨"24.501", "8.3.2.1"⟩, ⟨"24.501", "8.3.3.1"⟩, ⟨"24.501", "8.3.4.1"⟩, ⟨"24.501", "8.3.5.1"⟩, ⟨"24.501", "8.3.6.1"⟩, ⟨"24.501", "8.3.7.1"⟩, ⟨"24.501", "8.3.8.1"⟩, ⟨"24.501", "8.3.9.1"⟩, ⟨"24.501", "8.3.10.1"⟩, ⟨"24.501", "8.3.11.1"⟩, ⟨"24.501", "8.3.12.1"⟩, ⟨"24.501", "8.3.13.1"⟩, ⟨"24.501", "8.3.14.1"⟩, ⟨"24.501", "8.3.15.1"⟩, ⟨"24.501", "8.3.16.1"⟩, ⟨"24.501", "8.3.17.1"⟩, ⟨"24.501", "8.3.18.1"⟩, ⟨"24.501", "8.3.19.1"⟩, ⟨"24.501", "8.3.20.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "SMF", "network"]
  applies x := (writtenTableOf x.octets).isSome = true
  demands x := ((nasTableOf x.octets).isNone || octetAt x.octets 1 / 16 == 0) && (afterMandatory x.octets).isSome = true
  respected := ⟨false, false, [0x7e, 0x00, 0x44, 0x03]⟩
  broken := ⟨false, false, [0x7e, 0x00, 0x44]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tablesMandatory.watch : Watch tablesMandatory where read := tabledMessages

/-- After the mandatory part, these messages have only optional IEs of their table, each with a length of contents that the table allows; 65535 stands for no greatest length. -/
abbrev tablesOptional : Rule TabledMessage where
  sources := [⟨"24.501", "8.2.6.1"⟩, ⟨"24.501", "8.2.7.1"⟩, ⟨"24.501", "8.2.8.1"⟩, ⟨"24.501", "8.2.9.1"⟩, ⟨"24.501", "8.2.30.1"⟩, ⟨"24.501", "8.2.34.1"⟩, ⟨"24.501", "8.2.35.1"⟩, ⟨"24.501", "8.2.36.1"⟩, ⟨"24.501", "8.2.37.1"⟩, ⟨"24.501", "8.2.38.1"⟩, ⟨"24.501", "8.3.1.1"⟩, ⟨"24.501", "8.3.2.1"⟩, ⟨"24.501", "8.3.3.1"⟩, ⟨"24.501", "8.3.4.1"⟩, ⟨"24.501", "8.3.5.1"⟩, ⟨"24.501", "8.3.6.1"⟩, ⟨"24.501", "8.3.7.1"⟩, ⟨"24.501", "8.3.8.1"⟩, ⟨"24.501", "8.3.9.1"⟩, ⟨"24.501", "8.3.10.1"⟩, ⟨"24.501", "8.3.11.1"⟩, ⟨"24.501", "8.3.12.1"⟩, ⟨"24.501", "8.3.13.1"⟩, ⟨"24.501", "8.3.14.1"⟩, ⟨"24.501", "8.3.15.1"⟩, ⟨"24.501", "8.3.16.1"⟩, ⟨"24.501", "8.3.17.1"⟩, ⟨"24.501", "8.3.18.1"⟩, ⟨"24.501", "8.3.19.1"⟩, ⟨"24.501", "8.3.20.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "SMF", "network"]
  applies x := (tabledIes x.octets).isSome = true
  demands x := (tabledIes x.octets).any (fun (t, ies) => ies.all fun ie => t.optional.any fun row => row.1 == ie.1 && row.2.1 ≤ ie.2.length && ie.2.length ≤ row.2.2) = true
  respected := ⟨false, false, [0x7e, 0x00, 0x44, 0x03, 0x5f, 0x01, 0x21]⟩
  broken := ⟨false, false, [0x7e, 0x00, 0x44, 0x03, 0x5f, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tablesOptional.watch : Watch tablesOptional where read := tabledMessages

/-- The Registration accept type 6 IE container of a REGISTRATION ACCEPT carries only Extended LADN information (IEI 1), S-NSSAI location validity information (2), Partially allowed NSSAI (3) and Partially rejected NSSAI (4), each in TLV-E with a length of contents that its table allows. -/
abbrev acceptContainerTable : Rule TabledMessage where
  sources := [⟨"24.501", "8.2.7.54.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (tabledIes x.octets).any (fun (t, ies) => t.type == 0x42 && (ies.lookup 0x7d).isSome) = true
  demands x := (tabledIes x.octets).any (fun (_, ies) => (ies.lookup 0x7d).any fun c => (typeSixIes c.length c).all fun ie => typeSixRows.any fun row => row.1 == ie.1 && row.2.1 ≤ ie.2.length && ie.2.length ≤ row.2.2) = true
  respected := ⟨false, false, [0x7e, 0x00, 0x42, 0x01, 0x09, 0x7d, 0x00, 0x03, 0x03, 0x00, 0x00]⟩
  broken := ⟨false, false, [0x7e, 0x00, 0x42, 0x01, 0x09, 0x7d, 0x00, 0x03, 0x05, 0x00, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptContainerTable.watch : Watch acceptContainerTable where read := tabledMessages

end FiveG.Nas
