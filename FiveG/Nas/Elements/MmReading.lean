import FiveG.Nas.Elements.Meanings
import FiveG.Nas.Elements.Handling

/-! How the information elements that 24.501 9.11.2 and 9.11.3 define, those of 5GS mobility management and those common to both protocols, and those of the UE policy delivery protocol
(annex D), are read: where the messages put them, and the acts by which a node says what it did with them. The pieces of their figures and the reader are those of `Reading.lean`.

It only adds to that vocabulary. An element is read from its value part, without its IEI and its length; for an element of type 1 that is one octet whose low half is the value and whose
high half is 0. A node is seen writing an element when it sends a message that holds it, plain or protected, in the NAS message container of another message or in a payload container, or
when it says so itself (`writesMmElement`). Saying one of these acts changes nothing that was said before; an element written replaces the ones about which `meansByMm` speaks. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-! ## The acts -/

def writesMmVerb : String := "writes the 5GMM or common information element"
/-- The node writes the element of this clause, with this value part, in a place that no message shows. -/
def writesMmElement (clause : String) (content : Octets) : Act := { verb := writesMmVerb, name := clause, about := content }
def meansMmVerb : String := "means by the 5GMM or common information element"
/-- The node says of the element of this clause in what it last wrote that the fact holds (done) or not (omitted). -/
def meansByMm (clause fact : String) : Act := { verb := meansMmVerb, name := clause, value := fact }
def takesMmVerb : String := "takes a value of a 5GMM or common information element as"
/-- The node takes the value `written` of this field of a received element as the value `taken`. -/
def takesMmValue (clause field : String) (written taken : Nat) : Act := { verb := takesMmVerb, name := clause, value := field, about := [written.toUInt8, taken.toUInt8] }
def treatsMmVerb : String := "treats a 5GMM or common information element"
/-- What the node does with an element, in this circumstance: done, or omitted. -/
def treatsMmElement (deed circumstance : String) : Act := { verb := treatsMmVerb, name := deed, value := circumstance }

/-! ## Where the messages put the elements -/

/-- A field of the mandatory part of a message, with the clauses of its elements: two halves of one octet, the low one first ("" for a spare half); a value of `n` octets;
a value after one octet of length, or after two.
From: 24.501 8.1, 24.501 9.1.1 -/
inductive MmPart where
  | halves (low high : String)
  | fixed (n : Nat) (clause : String)
  | short (clause : String)
  | long (clause : String)
deriving DecidableEq

/-- The mandatory elements of the 5GMM messages, by message type. -/
def mmMandatory : List (Nat × List MmPart) := [
  (0x56, [.halves "9.11.3.32" "", .short "9.11.3.10"]), (0x57, []), (0x5a, [.halves "9.11.3.32" "", .long "9.11.2.2"]), (0x59, [.fixed 1 "9.11.3.2"]), (0x58, []),
  (0x41, [.halves "9.11.3.7" "9.11.3.32", .long "9.11.3.4"]), (0x42, [.short "9.11.3.6"]), (0x43, []), (0x44, [.fixed 1 "9.11.3.2"]),
  (0x67, [.halves "9.11.3.40" "", .long "9.11.3.39"]), (0x68, [.halves "9.11.3.40" "", .long "9.11.3.39"]),
  (0x45, [.halves "9.11.3.20" "9.11.3.32", .long "9.11.3.4"]), (0x46, []), (0x47, [.halves "9.11.3.20" ""]), (0x48, []),
  (0x4c, [.halves "9.11.3.32" "9.11.3.50", .long "9.11.3.4"]), (0x4e, []), (0x4d, [.fixed 1 "9.11.3.2"]), (0x54, []), (0x55, []), (0x5b, [.halves "9.11.3.3" ""]),
  (0x5c, [.long "9.11.3.4"]), (0x65, [.halves "9.11.2.1A" ""]), (0x66, []), (0x5d, [.fixed 1 "9.11.3.34", .halves "9.11.3.32" "", .short "9.11.3.54"]), (0x5e, []),
  (0x64, [.fixed 1 "9.11.3.2"]), (0x4f, [.halves "9.11.3.18D" "9.11.3.32"]), (0x50, [.short "9.11.2.8", .long "9.11.2.2"]),
  (0x51, [.short "9.11.2.8", .long "9.11.2.2"]), (0x52, [.short "9.11.2.8", .long "9.11.2.2"]), (0x69, [.fixed 1 "9.11.3.88", .long "9.11.3.89"]),
  (0x6a, [.fixed 1 "9.11.3.88", .long "9.11.3.90"]), (0x6b, [.fixed 1 "9.11.3.88"]), (0x6c, [.fixed 1 "9.11.3.88", .long "9.11.2.2"]),
  (0x6d, [.fixed 1 "9.11.3.88", .long "9.11.2.2"])]

/-- The optional IEs of the 5GMM messages, and those of the 5GSM messages that 9.11.2 defines: message type, IEI, clause, and what the table of the message calls an NSSAI ("" for other elements). -/
def mmPlaces : List (Nat × Nat × String × String) := [
  (0x56, 0x21, "9.11.3.16", ""), (0x56, 0x20, "9.11.3.15", ""), (0x56, 0x78, "9.11.2.2", ""), (0x57, 0x2d, "9.11.3.17", ""), (0x57, 0x78, "9.11.2.2", ""),
  (0x5a, 0x38, "9.11.3.10", ""), (0x5a, 0x55, "9.11.3.107", ""), (0x59, 0x30, "9.11.3.14", ""), (0x58, 0x78, "9.11.2.2", ""), (0x41, 0xc0, "9.11.3.32", ""),
  (0x41, 0x10, "9.11.3.1", ""), (0x41, 0x2e, "9.11.3.54", ""), (0x41, 0x2f, "9.11.3.37", "Requested NSSAI"), (0x41, 0x52, "9.11.3.8", ""),
  (0x41, 0x17, "9.11.3.48", ""), (0x41, 0x40, "9.11.3.57", ""), (0x41, 0x50, "9.11.3.44", ""), (0x41, 0xb0, "9.11.3.31", ""), (0x41, 0x2b, "9.11.3.56", ""),
  (0x41, 0x77, "9.11.3.4", ""), (0x41, 0x25, "9.11.3.13", ""), (0x41, 0x18, "9.11.3.55", ""), (0x41, 0x51, "9.11.3.2A", ""), (0x41, 0x70, "9.11.3.24", ""),
  (0x41, 0x74, "9.11.3.29", ""), (0x41, 0x80, "9.11.3.40", ""), (0x41, 0x7b, "9.11.3.39", ""), (0x41, 0x90, "9.11.3.36", ""), (0x41, 0x53, "9.11.3.9A", ""),
  (0x41, 0x41, "9.11.3.31C", ""), (0x41, 0x42, "9.11.3.51A", ""), (0x41, 0x71, "9.11.3.33", ""), (0x41, 0x60, "9.11.3.23A", ""), (0x41, 0x6e, "9.11.3.26A", ""),
  (0x41, 0x6a, "9.11.2.5", ""), (0x41, 0x67, "9.11.3.68", ""), (0x41, 0x35, "9.11.3.31B", ""), (0x41, 0x48, "9.11.3.12A", ""), (0x41, 0x1a, "9.11.3.71", ""),
  (0x41, 0xa0, "9.11.3.72", ""), (0x41, 0x30, "9.11.3.73", ""), (0x41, 0x29, "9.11.3.76", ""), (0x41, 0x28, "9.11.3.77", ""), (0x41, 0x72, "9.11.2.10", ""),
  (0x41, 0x32, "9.11.3.79", ""), (0x41, 0x16, "9.11.3.85", ""), (0x41, 0x2a, "9.11.3.80", ""), (0x41, 0x3b, "9.11.2.5", ""), (0x41, 0x3c, "9.11.2.20", ""),
  (0x41, 0x3f, "9.11.3.102", ""), (0x41, 0x56, "9.11.3.104", ""), (0x41, 0x64, "9.11.3.111", ""), (0x42, 0x77, "9.11.3.4", ""), (0x42, 0x4a, "9.11.3.45", ""),
  (0x42, 0x54, "9.11.3.9", ""), (0x42, 0x15, "9.11.3.37", "Allowed NSSAI"), (0x42, 0x11, "9.11.3.46", ""), (0x42, 0x31, "9.11.3.37", "Configured NSSAI"),
  (0x42, 0x21, "9.11.3.5", ""), (0x42, 0x50, "9.11.3.44", ""), (0x42, 0x26, "9.11.3.42", ""), (0x42, 0x72, "9.11.3.43", ""), (0x42, 0x79, "9.11.3.30", ""),
  (0x42, 0xb0, "9.11.3.31", ""), (0x42, 0x90, "9.11.3.36", ""), (0x42, 0x27, "9.11.3.49", ""), (0x42, 0x5e, "9.11.2.5", ""), (0x42, 0x5d, "9.11.2.4", ""),
  (0x42, 0x16, "9.11.2.4", ""), (0x42, 0x34, "9.11.3.23", ""), (0x42, 0x7a, "9.11.3.26", ""), (0x42, 0x73, "9.11.3.51", ""), (0x42, 0x78, "9.11.2.2", ""),
  (0x42, 0xa0, "9.11.3.37A", ""), (0x42, 0x76, "9.11.3.38", ""), (0x42, 0x51, "9.11.3.2A", ""), (0x42, 0xd0, "9.11.3.36A", ""), (0x42, 0x60, "9.11.3.23A", ""),
  (0x42, 0x6e, "9.11.3.26A", ""), (0x42, 0x6c, "9.11.2.5", ""), (0x42, 0x6b, "9.11.2.4", ""), (0x42, 0x6a, "9.11.2.5", ""), (0x42, 0x67, "9.11.3.68", ""),
  (0x42, 0xe0, "9.11.3.69", ""), (0x42, 0x39, "9.11.3.37", "Pending NSSAI"), (0x42, 0x74, "9.11.3.18C", ""), (0x42, 0x75, "9.11.3.18A", ""),
  (0x42, 0x1b, "9.11.3.70", ""), (0x42, 0x1c, "9.11.3.71", ""), (0x42, 0x29, "9.11.3.73", ""), (0x42, 0x68, "9.11.3.75", ""), (0x42, 0x7b, "9.11.2.10", ""),
  (0x42, 0x33, "9.11.3.80", ""), (0x42, 0x35, "9.11.3.81", ""), (0x42, 0x70, "9.11.3.82", ""), (0x42, 0x14, "9.11.3.84", ""), (0x42, 0x2c, "9.11.3.84", ""),
  (0x42, 0x13, "9.11.3.83", ""), (0x42, 0x1d, "9.11.3.9", ""), (0x42, 0x1e, "9.11.3.9", ""), (0x42, 0x71, "9.11.3.86", ""), (0x42, 0x7c, "9.11.3.87", ""),
  (0x42, 0x3d, "9.11.3.92", ""), (0x42, 0x32, "9.11.3.79", ""), (0x42, 0x7d, "9.11.3.98", ""), (0x42, 0x4b, "9.11.3.95", ""), (0x42, 0x4c, "9.11.3.97", ""),
  (0x42, 0x4f, "9.11.2.5", ""), (0x42, 0x5b, "9.11.3.101", ""), (0x42, 0x3c, "9.11.2.21", ""), (0x42, 0x5c, "9.11.3.105", ""), (0x42, 0x61, "9.11.3.108", ""),
  (0x42, 0x63, "9.11.3.110", ""), (0x42, 0x64, "9.11.3.111", ""), (0x42, 0x80, "9.11.3.112", ""), (0x43, 0x73, "9.11.3.51", ""), (0x44, 0x5f, "9.11.2.4", ""),
  (0x44, 0x16, "9.11.2.4", ""), (0x44, 0x78, "9.11.2.2", ""), (0x44, 0x69, "9.11.3.46", ""), (0x44, 0x75, "9.11.3.18A", ""), (0x44, 0x68, "9.11.3.75", ""),
  (0x44, 0x2c, "9.11.3.84", ""), (0x44, 0x71, "9.11.3.86", ""), (0x44, 0x3a, "9.11.2.5", ""), (0x44, 0x1d, "9.11.3.9", ""), (0x44, 0x1e, "9.11.3.9", ""),
  (0x44, 0x3e, "9.11.3.93", ""), (0x44, 0x4d, "9.11.3.94", ""), (0x44, 0x62, "9.11.3.109", ""), (0x44, 0x63, "9.11.3.110", ""), (0x67, 0x12, "9.11.3.41", ""),
  (0x67, 0x59, "9.11.3.41", ""), (0x67, 0x80, "9.11.3.47", ""), (0x67, 0x22, "9.11.2.8", ""), (0x67, 0x25, "9.11.2.1B", ""), (0x67, 0x24, "9.11.2.1", ""),
  (0x67, 0xa0, "9.11.3.31A", ""), (0x67, 0xf0, "9.11.3.46A", ""), (0x67, 0x4e, "9.11.3.99", ""), (0x67, 0x5a, "9.11.2.8", ""), (0x67, 0x90, "9.11.3.106", ""),
  (0x68, 0x12, "9.11.3.41", ""), (0x68, 0x24, "9.11.2.1", ""), (0x68, 0x58, "9.11.3.2", ""), (0x68, 0x37, "9.11.2.5", ""), (0x68, 0x3a, "9.11.2.5", ""),
  (0x45, 0x3c, "9.11.2.20", ""), (0x45, 0x71, "9.11.3.33", ""), (0x47, 0x58, "9.11.3.2", ""), (0x47, 0x5f, "9.11.2.4", ""), (0x47, 0x6d, "9.11.3.46", ""),
  (0x47, 0x75, "9.11.3.18A", ""), (0x47, 0x68, "9.11.3.75", ""), (0x47, 0x2c, "9.11.3.84", ""), (0x47, 0x71, "9.11.3.86", ""), (0x47, 0x3a, "9.11.2.5", ""),
  (0x47, 0x1d, "9.11.3.9", ""), (0x47, 0x1e, "9.11.3.9", ""), (0x47, 0x63, "9.11.3.110", ""), (0x4c, 0x40, "9.11.3.57", ""), (0x4c, 0x50, "9.11.3.44", ""),
  (0x4c, 0x25, "9.11.3.13", ""), (0x4c, 0x71, "9.11.3.33", ""), (0x4c, 0x29, "9.11.3.76", ""), (0x4c, 0x28, "9.11.3.77", ""), (0x4e, 0x50, "9.11.3.44", ""),
  (0x4e, 0x26, "9.11.3.42", ""), (0x4e, 0x72, "9.11.3.43", ""), (0x4e, 0x78, "9.11.2.2", ""), (0x4e, 0x6b, "9.11.2.4", ""), (0x4e, 0x34, "9.11.3.81", ""),
  (0x4e, 0x1d, "9.11.3.9", ""), (0x4e, 0x1e, "9.11.3.9", ""), (0x4d, 0x50, "9.11.3.44", ""), (0x4d, 0x5f, "9.11.2.4", ""), (0x4d, 0x78, "9.11.2.2", ""),
  (0x4d, 0x6b, "9.11.2.4", ""), (0x4d, 0x75, "9.11.3.18A", ""), (0x4d, 0x2c, "9.11.3.84", ""), (0x4d, 0x71, "9.11.3.86", ""), (0x4d, 0x3a, "9.11.2.5", ""),
  (0x4d, 0x1d, "9.11.3.9", ""), (0x4d, 0x1e, "9.11.3.9", ""), (0x4d, 0x63, "9.11.3.110", ""), (0x54, 0xd0, "9.11.3.18", ""), (0x54, 0x77, "9.11.3.4", ""),
  (0x54, 0x54, "9.11.3.9", ""), (0x54, 0x15, "9.11.3.37", "Allowed NSSAI"), (0x54, 0x27, "9.11.3.49", ""), (0x54, 0x43, "9.11.3.35", ""),
  (0x54, 0x45, "9.11.3.35", ""), (0x54, 0x46, "9.11.3.52", ""), (0x54, 0x47, "9.11.3.53", ""), (0x54, 0x49, "9.11.3.19", ""), (0x54, 0x79, "9.11.3.30", ""),
  (0x54, 0xb0, "9.11.3.31", ""), (0x54, 0x90, "9.11.3.36", ""), (0x54, 0x31, "9.11.3.37", "Configured NSSAI"), (0x54, 0x11, "9.11.3.46", ""),
  (0x54, 0x76, "9.11.3.38", ""), (0x54, 0xf0, "9.11.3.50A", ""), (0x54, 0x6c, "9.11.2.5", ""), (0x54, 0x75, "9.11.3.18A", ""), (0x54, 0x67, "9.11.3.68", ""),
  (0x54, 0xa0, "9.11.3.69", ""), (0x54, 0x44, "9.11.3.6", ""), (0x54, 0x1b, "9.11.3.70", ""), (0x54, 0xc0, "9.11.3.74", ""), (0x54, 0x68, "9.11.3.75", ""),
  (0x54, 0x72, "9.11.2.10", ""), (0x54, 0x70, "9.11.3.82", ""), (0x54, 0x14, "9.11.3.84", ""), (0x54, 0x2c, "9.11.3.84", ""), (0x54, 0x13, "9.11.3.83", ""),
  (0x54, 0x71, "9.11.3.86", ""), (0x54, 0x1f, "9.11.3.80", ""), (0x54, 0x73, "9.11.3.87", ""), (0x54, 0xe0, "9.11.3.91", ""), (0x54, 0x4b, "9.11.3.95", ""),
  (0x54, 0x78, "9.11.3.96", ""), (0x54, 0x4c, "9.11.3.97", ""), (0x54, 0x7b, "9.11.3.100", ""), (0x54, 0x5b, "9.11.3.101", ""), (0x54, 0x4f, "9.11.2.5", ""),
  (0x54, 0x74, "9.11.3.103", ""), (0x54, 0x7a, "9.11.3.103", ""), (0x54, 0x5c, "9.11.3.105", ""), (0x54, 0x61, "9.11.3.108", ""), (0x54, 0x63, "9.11.3.110", ""),
  (0x54, 0x64, "9.11.3.111", ""), (0x54, 0x80, "9.11.3.112", ""), (0x66, 0x50, "9.11.3.44", ""), (0x5d, 0xe0, "9.11.3.28", ""), (0x5d, 0x57, "9.11.3.25", ""),
  (0x5d, 0x36, "9.11.3.12", ""), (0x5d, 0x78, "9.11.2.2", ""), (0x5d, 0x38, "9.11.3.10", ""), (0x5d, 0x19, "9.11.3.48A", ""), (0x5d, 0x55, "9.11.3.107", ""),
  (0x5e, 0x77, "9.11.3.4", ""), (0x5e, 0x71, "9.11.3.33", ""), (0x5e, 0x78, "9.11.3.4", ""), (0x4f, 0x6f, "9.11.3.18B", ""), (0x4f, 0x80, "9.11.3.40", ""),
  (0x4f, 0x7b, "9.11.3.39", ""), (0x4f, 0x12, "9.11.3.41", ""), (0x4f, 0x50, "9.11.3.44", ""), (0x4f, 0xf0, "9.11.3.46A", ""), (0x4f, 0x40, "9.11.3.57", ""),
  (0x4f, 0x71, "9.11.3.33", ""), (0x4f, 0x24, "9.11.2.1", ""), (0x4f, 0x25, "9.11.3.13", ""), (0x4f, 0x29, "9.11.3.76", ""), (0x4f, 0x28, "9.11.3.77", ""),
  (0x6a, 0x78, "9.11.2.2", ""), (0x6b, 0x78, "9.11.2.2", ""), (0xc1, 0x72, "9.11.2.10", ""), (0xc2, 0x56, "9.11.2.3", ""), (0xc2, 0x22, "9.11.2.8", ""),
  (0xc2, 0x78, "9.11.2.2", ""), (0xc2, 0x25, "9.11.2.1B", ""), (0xc2, 0x72, "9.11.2.10", ""), (0xc3, 0x37, "9.11.2.5", ""), (0xc3, 0x78, "9.11.2.2", ""),
  (0xc3, 0x72, "9.11.2.10", ""), (0xc7, 0x78, "9.11.2.2", ""), (0xc9, 0x72, "9.11.2.10", ""), (0xca, 0x37, "9.11.2.5", ""), (0xcb, 0x56, "9.11.2.3", ""),
  (0xcb, 0x72, "9.11.2.10", ""), (0xcb, 0x5a, "9.11.2.8", ""), (0xd3, 0x37, "9.11.2.5", ""), (0xd3, 0x78, "9.11.2.2", ""), (0xd3, 0xd0, "9.11.2.1A", ""),
  (0xd3, 0x72, "9.11.2.10", ""), (0xd3, 0x5a, "9.11.2.8", "")]

/-- The optional IEs without a length octet (format TV, more than a half octet), by message type, with the octets of their value. -/
def mmFixedIes : List (Nat × List (Nat × Nat)) := [(0x41, [(0x52, 6)]), (0x47, [(0x58, 1)]), (0x4f, [(0x12, 1)]), (0x54, [(0x46, 1), (0x47, 7)]), (0x56, [(0x21, 16)]), (0x5d, [(0x57, 1)]),
  (0x67, [(0x12, 1), (0x59, 1)]), (0x68, [(0x12, 1), (0x58, 1)])]
/-- The messages of which a condition of a table speaks. -/
def mmMessageNames : List (Nat × String) := [(0x41, "REGISTRATION REQUEST"), (0x4f, "CONTROL PLANE SERVICE REQUEST"), (0x54, "CONFIGURATION UPDATE COMMAND"), (0x67, "UL NAS TRANSPORT"), (0x68, "DL NAS TRANSPORT")]

/-- The elements of the mandatory part, and what follows it; when the message is cut, those before. -/
def mmTake : List MmPart → Octets → List (String × Octets) × Octets
  | [], r => ([], r)
  | p :: l, r =>
    let go (head n : Nat) (c : String) := if r.length < head + n then ([], []) else
      let (es, rest) := mmTake l (r.drop (head + n)); ((c, (r.drop head).take n) :: es, rest)
    match p with
    | .halves low high => if r.isEmpty then ([], []) else
        let (es, rest) := mmTake l (r.drop 1)
        ([(low, [(octetAt r 0 % 16).toUInt8]), (high, [(octetAt r 0 / 16).toUInt8])].filter (·.1 != "") ++ es, rest)
    | .fixed n c => go 0 n c
    | .short c => go 1 (octetAt r 0) c
    | .long c => go 2 (octetAt r 0 * 256 + octetAt r 1) c

/-- The clause of a payload container with this payload container type: its entries have a figure of their own when it holds several payloads, and so has an event notification. -/
def payloadClause (kind : Nat) : String := if kind == 15 then "9.11.3.39 multiple payloads" else if kind == 10 then "9.11.3.39 event notification" else "9.11.3.39"

/-- The optional IEs of a message of UE policy delivery that are elements of D.6: message type, IEI, clause. -/
def policyPlaces : List (Nat × Nat × String) := [(1, 0x42, "D.6.7"), (1, 0x70, "D.6.8"), (4, 0x41, "D.6.6")]
/-- The elements of a message of UE policy delivery: PTI, message type, then its IEs. -/
def policyElementsOf (m : Octets) : List (String × Octets) :=
  let t := octetAt m 1
  let parts : List MmPart := if t == 1 then [.long "D.6.2"] else if t == 3 then [.long "D.6.3"] else if t == 4 then [.long "D.6.4", .short "D.6.5"] else []
  let (es, r) := mmTake parts (m.drop 2)
  es ++ (iesWith [] r.length r).filterMap fun (i, c) => (policyPlaces.find? fun (u, j, _) => u == t && j == i).map (·.2.2, c)

/-- The elements of a plain 5GMM message, those of the message in its NAS message container aside, with their clause and the facts that their place says. -/
def mmElementsOfPlain (m : Message) : List (String × Octets × Facts) :=
  let t := octetAt m 2
  match mmMandatory.lookup t with
  | none => []
  | some parts =>
    let (es, r) := mmTake parts (m.drop 3)
    let ies := iesWith ((mmFixedIes.lookup t).getD []) r.length r
    let said : Facts := ((mmMessageNames.lookup t).map fun n => (fact ("writing a " ++ n), true)).toList
    let kind := if t == 0x67 || t == 0x68 then octetAt m 3 % 16 else ((ies.lookup 0x80).map (octetAt · 0)).getD 0
    let clauseOf (c : String) := if c == "9.11.3.39" then payloadClause kind else c
    let policy := if kind != 5 then [] else
      ((if t == 0x67 || t == 0x68 then (es.find? (·.1 == "9.11.3.39")).map (·.2) else ies.lookup 0x7b).map policyElementsOf).getD []
    es.map (fun (c, o) => (clauseOf c, o, said)) ++ ies.filterMap (fun (i, o) => (mmPlaces.find? fun (u, j, _) => u == t && j == i).map fun (_, _, c, role) =>
      (clauseOf c, o, if role == "" then said else (fact ("writing the IE " ++ role), true) :: said)) ++ policy.map fun (c, o) => (c, o, said)
/-- The elements of 9.11.2 in a plain 5GSM message. The mandatory one of the authentication messages and of the service-level authentication messages is after their message type. -/
def commonElementsOfSession (m : Message) : List (String × Octets × Facts) :=
  let t := octetAt m 3
  (if [0xc5, 0xc6, 0xd8, 0xd9].contains t then [(if t < 0xd0 then "9.11.2.2" else "9.11.2.10", (m.drop 6).take (octetAt m 4 * 256 + octetAt m 5), [])] else []) ++
  ((tabledIes m).map fun (_, ies) => ies.filterMap fun (i, o) => (mmPlaces.find? fun (u, j, _) => u == t && j == i).map fun (_, _, c, _) => (c, o, ([] : Facts))).getD []
/-- All the elements of this vocabulary in a message, plain or protected. -/
def mmElementsOfMessage (m : Message) : List (String × Octets × Facts) :=
  let p := plainOf m
  (if octetAt p 0 == 0x7e && octetAt p 1 % 16 == 0 then mmElementsOfPlain p else []) ++ (((containerOf p).bind (heldRequest p)).map mmElementsOfPlain).getD []
  ++ ((tabledIn m).filter Message.isSm).flatMap commonElementsOfSession

/-! ## What the nodes do about elements -/

/-- What the nodes of one side do about these elements, with the event. `f`: what is known of the node; `last`: the elements that it wrote last. -/
def mmEventsOf (byUe : Bool) : Facts → List SmSeen → List Said → List (Nat × SmEvent)
  | _, _, [] => []
  | f, last, (n, _, s, a) :: r =>
    if s == .fact then mmEventsOf byUe (f.put a true) last r
    else if s == .noFact then mmEventsOf byUe (f.put a false) last r
    else if s != .deed && s != .omission then mmEventsOf byUe f last r
    else if a.verb == "sends" && s == .deed then
      let l : List SmSeen := (mmElementsOfMessage a.about).map fun (c, o, g) => { byUe, message := octetAt (plainOf a.about) 2, clause := c, content := o, facts := g ++ f }
      l.map (fun x => (n, SmEvent.wrote x)) ++ mmEventsOf byUe f l r
    else if a.verb == writesMmVerb && s == .deed then
      let x : SmSeen := { byUe, clause := a.name, content := a.about, facts := f }
      (n, .wrote x) :: mmEventsOf byUe f [x] r
    else if a.verb == meansMmVerb then (n, .meant last a.name a.value (s == .deed)) :: mmEventsOf byUe f last r
    else if a.verb == takesMmVerb then (n, .took byUe a.name a.value (octetAt a.about 0) (octetAt a.about 1)) :: mmEventsOf byUe f last r
    else if a.verb == treatsMmVerb then (n, .treated byUe a.name a.value (s == .deed)) :: mmEventsOf byUe f last r
    else mmEventsOf byUe f last r
def mmEvents (es : List Event) : List (Nat × SmEvent) :=
  (nodesOf isUe es).flatMap (mmEventsOf true [] []) ++ (nodesOf isNetwork es).flatMap (mmEventsOf false [] [])

/-! ## Tables of elements -/

/-- A group of elements: their figures, with those of other groups that go inside them, and the least and the greatest length of their value part. The figure of an element is named by its clause.
From: 24.501 9.11.1 -/
structure MmTable where
  figures : List SmFigure
  lengths : List (String × Nat × Nat)

/-- The name of the field that stands for the length of the whole value part. -/
def lengthOfValue : String := "length of the value part"
/-- What every figure of an element may refer to: the length of the whole value part, and the number 1, for an entry that is always there before the others that a number counts. -/
def aroundElement (x : SmSeen) : List SmGot := [⟨lengthOfValue, x.content.length, []⟩, ⟨"one", 1, []⟩]
/-- What the reader gives for an element of the table; `none` when its octets do not follow its figure to the last one. -/
def MmTable.read (t : MmTable) (x : SmSeen) : Option (List SmGot × List SmInstance) :=
  match smRun x t.figures (64 * (x.content.length + 4)) (.fields (smFieldsOf t.figures x.clause)) [] (aroundElement x) x.content with
  | some (g, l, []) => some (g, l)
  | _ => none
/-- The element itself and each figure read inside it. -/
def MmTable.instances (t : MmTable) (x : SmSeen) : List SmInstance :=
  ((t.read x).map fun (g, l) => (⟨x.clause, g, aroundElement x⟩ : SmInstance) :: l).getD []
def MmTable.has (t : MmTable) (clause : String) : Bool := t.figures.any (·.name == clause)

/-- An element that a node writes, to be read with the table `t`.
From: 24.501 9.11.1
Differs: FiveG.Nas.SmSeen, any element written, whatever its table -/
structure MmWritten (t : MmTable) where
  seen : SmSeen
deriving DecidableEq
def MmWritten.got {t : MmTable} (x : MmWritten t) : List SmGot := ((t.read x.seen).map (·.1)).getD []
def MmWritten.follows {t : MmTable} (x : MmWritten t) : Bool := (t.read x.seen).isSome
def MmWritten.bounds {t : MmTable} (x : MmWritten t) : Option (Nat × Nat) := t.lengths.lookup x.seen.clause

/-- A node says, of what it wrote last, whether a fact was so, and a meaning of the table about this fact holds on a figure read there.
From: 24.501 9.11.1
Differs: FiveG.Nas.SmMeant, which is about the table of 9.11.4 -/
structure MmMeant (table : List SmMeaning) where
  meaning : SmMeaning
  said : Bool
deriving DecidableEq

/-- A value of a field that the text leaves unused, and the value as which a receiver takes it, as a node took it.
From: 24.501 9.11.1
Differs: FiveG.Nas.SmTaken, which is about the elements of 9.11.4 -/
structure MmTaken (values : List SmUnusedValue) where
  byUe : Bool
  clause : String
  field : String
  written : Nat
  taken : Nat
deriving DecidableEq
def MmTaken.unused {values : List SmUnusedValue} (x : MmTaken values) : Option SmUnusedValue :=
  values.find? fun u => u.clause == x.clause && u.field == x.field && u.written.contains x.written && (u.byUe.map (· == x.byUe)).getD true
def mmTakenBy (values : List SmUnusedValue) (es : List Event) : List (Nat × MmTaken values) := (mmEvents es).filterMap fun (n, e) => match e with
  | .took u c f w t => some (n, ⟨u, c, f, w, t⟩)
  | _ => none

def mmTreatedBy (side : Option Bool) (deeds : List String) (es : List Event) : List (Nat × SmTreated deeds) := (mmEvents es).filterMap fun (n, e) => match e with
  | .treated u d c b => if (side.map (· == u)).getD true && deeds.contains d then some (n, ⟨u, d, c, b⟩) else none
  | _ => none

end FiveG.Nas
