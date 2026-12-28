import FiveG.Rule

/-! A PFCP message as its sender puts it together, and the kinds of messages. Rules: `Header.lean`, `Seid.lean`. -/
namespace FiveG.Pfcp

/-- The fields of the PFCP header, and what follows it. `last` is the octet that ends the header: spare, or Message Priority and four spare bits.
From: 29.244 7.2.2.1, 29.244 7.2.1
Also: PFCP header field -/
inductive Part where
  | flags | type | length | seid | sequence | last | elements
  deriving DecidableEq

/-- A PFCP message: the octets that its sender wrote, each run of them with the field it was written for, in the order of sending.
The field is kept so that a SEID field where none belongs, or fields in a wrong order, can be told from the octets alone.
From: 29.244 7.2.1, 29.244 7.2.2.1
Also: PFCP message
Differs: FiveG.Diameter.Message, FiveG.Http.Message, other protocols -/
structure Message where
  parts : List (Part × List UInt8)
  deriving DecidableEq

/-- Octets as a binary number, the most significant first. -/
def number (os : List UInt8) : Nat := os.foldl (fun n o => n * 256 + o.toNat) 0

def Message.octets (m : Message) : List UInt8 := m.parts.flatMap (·.2)

/-- Octet `i` of the message, counted from 1 as in the figures; 0 past the end. -/
def Message.octet (m : Message) (i : Nat) : Nat := (m.octets.getD (i - 1) 0).toNat

/-- Bit `b` of octet `i`, both counted from 1; bit 8 is the most significant. -/
def Message.bit (m : Message) (i b : Nat) : Bool := m.octet i / 2 ^ (b - 1) % 2 == 1

def Message.sFlag (m : Message) : Bool := m.bit 1 1
def Message.mpFlag (m : Message) : Bool := m.bit 1 2
def Message.foFlag (m : Message) : Bool := m.bit 1 3
/-- Bits 6 to 8 of octet 1. -/
def Message.version (m : Message) : Nat := m.octet 1 / 32
def Message.typeValue (m : Message) : Nat := m.octet 2
def Message.lengthField (m : Message) : Nat := m.octet 3 * 256 + m.octet 4
/-- Bits 5 to 8 of octet 16. -/
def Message.priorityBits (m : Message) : Nat := m.octet 16 / 16

/-- First and last octet of a field, counted from 1; `none` when the message has no such field. -/
def placeFrom (p : Part) : Nat → List (Part × List UInt8) → Option (Nat × Nat)
  | _, [] => none
  | n, (q, os) :: rest => if q = p then some (n, n + os.length - 1) else placeFrom p (n + os.length) rest

def Message.place (m : Message) (p : Part) : Option (Nat × Nat) := placeFrom p 1 m.parts

def Message.field (m : Message) (p : Part) : Option (List UInt8) := (m.parts.find? (·.1 = p)).map (·.2)

/-- How many octets the message spends on a field. -/
def Message.size (m : Message) (p : Part) : Nat := ((m.field p).getD []).length

/-- Everything before the information elements. -/
def Message.headerLength (m : Message) : Nat := ((m.parts.filter (·.1 ≠ .elements)).flatMap (·.2)).length

/-- The value of the SEID field, `none` when there is no such field. -/
def Message.seid (m : Message) : Option Nat := (m.field .seid).map number

def Message.sequenceNumber (m : Message) : Option Nat := (m.field .sequence).map number

/-- Information elements, type and content; the walk stops where an element does not fit. `fuel` bounds the walk. -/
def elementsIn : Nat → List UInt8 → List (Nat × List UInt8)
  | 0, _ => []
  | fuel + 1, os =>
    let n := number ((os.drop 2).take 2)
    if os.length < 4 + n then [] else (number (os.take 2), (os.drop 4).take n) :: elementsIn fuel (os.drop (4 + n))

/-- The content of the first information element of this type, at the level of the message. -/
def Message.element (m : Message) (type : Nat) : Option (List UInt8) :=
  let os := (m.field .elements).getD []
  ((elementsIn os.length os).find? (·.1 = type)).map (·.2)

/-- The value of the Cause IE (type 19). -/
def Message.cause (m : Message) : Option Nat := (m.element 19).map fun c => number (c.take 1)

/-- The SEID inside the F-SEID IE (type 57): CP F-SEID, UP F-SEID or Old CP F-SEID, according to the message. -/
def Message.fseid (m : Message) : Option Nat := (m.element 57).map fun c => number ((c.drop 1).take 8)

/-- A well-formed message, with the Message Length that its content calls for. -/
def compose (first type : UInt8) (seid : Option (List UInt8)) (sequence : List UInt8) (last : UInt8) (elements : List UInt8 := []) : Message :=
  let n := (seid.getD []).length + sequence.length + 1 + elements.length
  ⟨[(.flags, [first]), (.type, [type]), (.length, [(n / 256).toUInt8, n.toUInt8])] ++ (seid.map fun s => (Part.seid, s)).toList
    ++ [(.sequence, sequence), (.last, last :: [])] ++ if elements = [] then [] else [(.elements, elements)]⟩

/-- The messages that Table 7.3-1 names.
From: 29.244 7.3
Also: PFCP message type -/
inductive MessageKind where
  | heartbeatRequest | heartbeatResponse | pfdManagementRequest | pfdManagementResponse
  | associationSetupRequest | associationSetupResponse | associationUpdateRequest | associationUpdateResponse
  | associationReleaseRequest | associationReleaseResponse | versionNotSupportedResponse | nodeReportRequest | nodeReportResponse
  | sessionSetDeletionRequest | sessionSetDeletionResponse | sessionSetModificationRequest | sessionSetModificationResponse
  | sessionEstablishmentRequest | sessionEstablishmentResponse | sessionModificationRequest | sessionModificationResponse
  | sessionDeletionRequest | sessionDeletionResponse | sessionReportRequest | sessionReportResponse
  deriving DecidableEq

/-- Table 7.3-1, first column. -/
def MessageKind.value : MessageKind → Nat
  | .heartbeatRequest => 1 | .heartbeatResponse => 2
  | .pfdManagementRequest => 3 | .pfdManagementResponse => 4
  | .associationSetupRequest => 5 | .associationSetupResponse => 6
  | .associationUpdateRequest => 7 | .associationUpdateResponse => 8
  | .associationReleaseRequest => 9 | .associationReleaseResponse => 10
  | .versionNotSupportedResponse => 11
  | .nodeReportRequest => 12 | .nodeReportResponse => 13
  | .sessionSetDeletionRequest => 14 | .sessionSetDeletionResponse => 15
  | .sessionSetModificationRequest => 16 | .sessionSetModificationResponse => 17
  | .sessionEstablishmentRequest => 50 | .sessionEstablishmentResponse => 51
  | .sessionModificationRequest => 52 | .sessionModificationResponse => 53
  | .sessionDeletionRequest => 54 | .sessionDeletionResponse => 55
  | .sessionReportRequest => 56 | .sessionReportResponse => 57

/-- Each request with the response that answers it. -/
def exchanges : List (MessageKind × MessageKind) :=
  [(.heartbeatRequest, .heartbeatResponse), (.pfdManagementRequest, .pfdManagementResponse), (.associationSetupRequest, .associationSetupResponse),
   (.associationUpdateRequest, .associationUpdateResponse), (.associationReleaseRequest, .associationReleaseResponse), (.nodeReportRequest, .nodeReportResponse),
   (.sessionSetDeletionRequest, .sessionSetDeletionResponse), (.sessionSetModificationRequest, .sessionSetModificationResponse),
   (.sessionEstablishmentRequest, .sessionEstablishmentResponse), (.sessionModificationRequest, .sessionModificationResponse),
   (.sessionDeletionRequest, .sessionDeletionResponse), (.sessionReportRequest, .sessionReportResponse)]

/-- The kind of the response that answers this message, `none` when it is not a request. -/
def Message.responseKind (m : Message) : Option MessageKind := (exchanges.find? (·.1.value = m.typeValue)).map (·.2)

/-- The rows of Table 7.3-1 under "PFCP Node related messages", those for future use included. -/
def Message.nodeRelated (m : Message) : Bool := 1 ≤ m.typeValue && m.typeValue ≤ 49

/-- The rows of Table 7.3-1 under "PFCP Session related messages", those for future use included. -/
def Message.sessionRelated (m : Message) : Bool := 50 ≤ m.typeValue && m.typeValue ≤ 99

end FiveG.Pfcp
