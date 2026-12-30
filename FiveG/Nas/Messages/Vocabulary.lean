import FiveG.Nas.CommonMessages
import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.Session.EstablishmentVocabulary

/-! How the registration messages, the CONTROL PLANE SERVICE REQUEST, the five messages of the relay key and relay authentication, and the 5GSM messages are written and read (24.501 8.2.6 to 8.2.9, 8.2.30, 8.2.34 to 8.2.38, 8.3). It only adds to the vocabulary: no act defined before changes meaning.

A message is read from its octets. When a node sends one of these messages, or one of them in the payload container of an UL or DL NAS TRANSPORT, protected or not, each optional IE of its table gives a step whose deed is `putsIe type iei`, done if the IE is there. A REGISTRATION REQUEST and a CONTROL PLANE SERVICE REQUEST are read in each form in which 4.4.6 has them sent (`formsOf`): a message with cleartext IEs only leaves out nothing but cleartext IEs, and the entire message is the one in the NAS message container, of the request itself or of the SECURITY MODE COMPLETE. What is known then: first what the message itself says (its type, which IEs it carries, its 5GS registration type, its causes, its PDU session type), then the facts said of the node before, the last one said of each counting, then the access. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The tables -/

/-- The tables of REGISTRATION REQUEST, ACCEPT, COMPLETE and REJECT, CONTROL PLANE SERVICE REQUEST, RELAY KEY REQUEST, ACCEPT and REJECT, RELAY AUTHENTICATION REQUEST and RESPONSE. The relay key request parameters are read as LV-E, the format of their IE; REGISTRATION REJECT also takes the IEIs 0x3B and 0x3C of the two lists of forbidden TAIs, as the NOTE of its table says. -/
def nasTables : List FieldTable :=
  [{ type := 0x41, directions := [true], mandatory := [(0, 1, 1), (2, 4, 65535)], optional := [(0xc0, 1, 1), (0x10, 1, 13), (0x2e, 2, 8), (0x2f, 2, 72), (0x52, 6, 6), (0x17, 2, 13), (0x40, 2, 32), (0x50, 2, 32), (0xb0, 1, 1), (0x2b, 1, 1), (0x77, 11, 11), (0x25, 2, 32), (0x18, 1, 1), (0x51, 1, 1), (0x70, 1, 65535), (0x74, 0, 808), (0x80, 1, 1), (0x7b, 1, 65535), (0x90, 1, 1), (0x53, 1, 1), (0x41, 3, 3), (0x42, 3, 255), (0x71, 1, 65535), (0x60, 2, 2), (0x6e, 1, 2), (0x6a, 1, 1), (0x67, 1, 255), (0x35, 1, 40), (0x48, 1, 1), (0x1a, 1, 1), (0xa0, 1, 1), (0x30, 1, 1), (0x29, 1, 1), (0x28, 1, 33), (0x72, 1, 65535), (0x32, 6, 6), (0x16, 3, 3), (0x2a, 1, 1), (0x3b, 1, 1), (0x3c, 1, 7), (0x3f, 1, 1), (0x56, 1, 1), (0x64, 1, 1)] },
   { type := 0x42, directions := [false], mandatory := [(1, 1, 1)], optional := [(0x77, 11, 11), (0x4a, 3, 45), (0x54, 7, 112), (0x15, 2, 72), (0x11, 2, 40), (0x31, 2, 144), (0x21, 1, 4), (0x50, 2, 32), (0x26, 2, 32), (0x72, 2, 512), (0x79, 10, 1712), (0xb0, 1, 1), (0x90, 1, 1), (0x27, 4, 112), (0x5e, 1, 1), (0x5d, 1, 1), (0x16, 1, 1), (0x34, 3, 48), (0x7a, 4, 65535), (0x73, 17, 65535), (0x78, 4, 1500), (0xa0, 1, 1), (0x76, 0, 8320), (0x51, 1, 1), (0xd0, 1, 1), (0x60, 2, 2), (0x6e, 1, 2), (0x6c, 1, 1), (0x6b, 1, 1), (0x6a, 1, 1), (0x67, 1, 255), (0xe0, 1, 1), (0x39, 2, 144), (0x74, 31, 65535), (0x75, 0, 65535), (0x1b, 1, 1), (0x1c, 1, 1), (0x29, 1, 1), (0x68, 3, 88), (0x7b, 1, 65535), (0x33, 1, 1), (0x35, 1, 1), (0x70, 4, 4096), (0x14, 2, 2), (0x2c, 2, 2), (0x13, 0, 255), (0x1d, 7, 112), (0x1e, 7, 112), (0x71, 0, 65535), (0x7c, 6, 3140), (0x3d, 9, 135), (0x32, 6, 6), (0x7d, 3, 65535), (0x4b, 1, 1), (0x4c, 0, 144), (0x4f, 1, 1), (0x5b, 21, 255), (0x3c, 1, 4), (0x5c, 1, 255), (0x61, 3, 208), (0x63, 2, 3), (0x64, 1, 1), (0x80, 1, 1)] },
   { type := 0x43, directions := [true], mandatory := [], optional := [(0x73, 17, 17)] },
   { type := 0x44, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x5f, 1, 1), (0x16, 1, 1), (0x78, 4, 1500), (0x69, 2, 40), (0x75, 0, 65535), (0x68, 3, 88), (0x2c, 2, 2), (0x71, 0, 65535), (0x3a, 1, 1), (0x1d, 7, 112), (0x1e, 7, 112), (0x3e, 5, 255), (0x4d, 1, 255), (0x62, 1, 1), (0x63, 2, 3), (0x3b, 7, 112), (0x3c, 7, 112)] },
   { type := 0x4f, directions := [true], mandatory := [(0, 1, 1)], optional := [(0x6f, 2, 255), (0x80, 1, 1), (0x7b, 1, 65535), (0x12, 1, 1), (0x50, 2, 32), (0xf0, 1, 1), (0x40, 2, 32), (0x71, 1, 65535), (0x24, 1, 255), (0x25, 2, 32), (0x29, 1, 1), (0x28, 1, 33)] },
   { type := 0x69, directions := [true], mandatory := [(0, 1, 1), (2, 20, 65535)] },
   { type := 0x6a, directions := [false], mandatory := [(0, 1, 1), (2, 49, 65535)], optional := [(0x78, 4, 1500)] },
   { type := 0x6b, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x78, 4, 1500)] },
   { type := 0x6c, directions := [false], mandatory := [(0, 1, 1), (2, 5, 1501)] },
   { type := 0x6d, directions := [true], mandatory := [(0, 1, 1), (2, 4, 1500)] }]
/-- The tables of the 5GSM messages: header of extended protocol discriminator, PDU session ID, PTI and message type, then the fields. PDU SESSION MODIFICATION REQUEST and COMMAND also take the IEI 0x7F of mapped EPS bearer contexts, and PDU SESSION MODIFICATION COMPLETE the IEI 0x59 of a 5GSM cause, as the NOTEs of their tables say. -/
def sessionTables : List FieldTable :=
  [{ type := 0xc1, directions := [true], mandatory := [(0, 2, 2)], optional := [(0x90, 1, 1), (0xa0, 1, 1), (0x28, 1, 13), (0x55, 2, 2), (0xb0, 1, 1), (0x39, 1, 253), (0x7b, 1, 65535), (0x66, 3, 255), (0x6e, 6, 6), (0x6f, 8, 8), (0x74, 5, 65535), (0x1f, 1, 1), (0x29, 9, 9), (0x72, 1, 65535), (0x70, 5, 65535), (0x34, 1, 1), (0x35, 1, 1), (0x36, 2, 255)] },
   { type := 0xc2, directions := [false], mandatory := [(0, 1, 1), (2, 4, 65535), (1, 6, 6)], optional := [(0x59, 1, 1), (0x29, 5, 29), (0x56, 1, 1), (0x22, 1, 8), (0x80, 1, 1), (0x75, 4, 65535), (0x78, 4, 1500), (0x79, 3, 65535), (0x7b, 1, 65535), (0x25, 1, 100), (0x17, 1, 13), (0x18, 2, 2), (0x77, 0, 65535), (0xc0, 1, 1), (0x66, 3, 255), (0x1f, 1, 1), (0x72, 1, 65535), (0x71, 6, 65535), (0x70, 6, 65535), (0x73, 3, 65535), (0x38, 0, 255)] },
   { type := 0xc3, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x37, 1, 1), (0xf0, 1, 1), (0x78, 4, 1500), (0x61, 1, 1), (0x7b, 1, 65535), (0x1d, 1, 1), (0x72, 1, 65535), (0x77, 0, 65535)] },
   { type := 0xc5, directions := [false], mandatory := [(2, 4, 1500)], optional := [(0x7b, 1, 65535)] },
   { type := 0xc6, directions := [true], mandatory := [(2, 4, 1500)], optional := [(0x7b, 1, 65535)] },
   { type := 0xc7, directions := [false], mandatory := [], optional := [(0x78, 4, 1500), (0x7b, 1, 65535)] },
   { type := 0xc9, directions := [true], mandatory := [], optional := [(0x28, 1, 13), (0x59, 1, 1), (0x55, 2, 2), (0xb0, 1, 1), (0x13, 2, 2), (0x7a, 4, 65535), (0x79, 3, 65535), (0x75, 4, 65535), (0x7b, 1, 65535), (0x74, 1, 65535), (0x66, 3, 255), (0x1f, 1, 1), (0x70, 5, 65535), (0x72, 1, 65535), (0x73, 3, 65535), (0x36, 2, 255), (0x7c, 4, 65535), (0x7f, 4, 65535)] },
   { type := 0xca, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x37, 1, 1), (0x61, 1, 1), (0x7b, 1, 65535), (0x1d, 1, 1)] },
   { type := 0xcb, directions := [false], mandatory := [], optional := [(0x59, 1, 1), (0x2a, 6, 6), (0x56, 1, 1), (0x80, 1, 1), (0x7a, 4, 65535), (0x75, 4, 65535), (0x79, 3, 65535), (0x7b, 1, 65535), (0x77, 0, 65535), (0x66, 3, 255), (0x74, 1, 65535), (0x1e, 2, 2), (0x1f, 1, 1), (0x71, 6, 65535), (0x72, 1, 65535), (0x5a, 1, 8), (0x70, 6, 65535), (0x73, 3, 65535), (0x38, 0, 255), (0x7f, 4, 65535)] },
   { type := 0xcc, directions := [true], mandatory := [], optional := [(0x7b, 1, 65535), (0x74, 1, 65535), (0x59, 1, 1)] },
   { type := 0xcd, directions := [true], mandatory := [(0, 1, 1)], optional := [(0x7b, 1, 65535)] },
   { type := 0xd1, directions := [true], mandatory := [], optional := [(0x59, 1, 1), (0x7b, 1, 65535)] },
   { type := 0xd2, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x7b, 1, 65535)] },
   { type := 0xd3, directions := [false], mandatory := [(0, 1, 1)], optional := [(0x37, 1, 1), (0x78, 4, 1500), (0x61, 1, 1), (0x7b, 1, 65535), (0xd0, 1, 1), (0x72, 1, 65535), (0x5a, 1, 8)] },
   { type := 0xd4, directions := [true], mandatory := [], optional := [(0x59, 1, 1), (0x7b, 1, 65535)] },
   { type := 0xd6, directions := [true, false], mandatory := [(0, 1, 1)] },
   { type := 0xd8, directions := [false], mandatory := [(2, 3, 65535)] },
   { type := 0xd9, directions := [true], mandatory := [(2, 3, 65535)] },
   { type := 0xda, directions := [true], mandatory := [], optional := [(0x76, 13, 65535), (0x70, 13, 65535)] },
   { type := 0xdb, directions := [false], mandatory := [] }]
/-- The IEs that a Registration accept type 6 IE container may carry, each in TLV-E: IEI, least and greatest length of the contents. -/
def typeSixRows : List (Nat × Nat × Nat) := [(1, 12, 1784), (2, 14, 38608), (3, 0, 805), (4, 0, 805)]

/-- The plain message inside a SECURITY PROTECTED 5GS NAS MESSAGE; the message itself if it is plain. -/
def plainOf (m : Message) : Message := if octetAt m 0 == 0x7e && octetAt m 1 % 16 != 0 then m.drop 7 else m
/-- The table of a plain 5GMM message of `nasTables`. -/
def nasTableOf (m : Message) : Option FieldTable := if octetAt m 0 == 0x7e && octetAt m 1 % 16 == 0 then nasTables.find? (·.type == octetAt m 2) else none
/-- The table of a 5GSM message of `sessionTables`. -/
def sessionTableOf (m : Message) : Option FieldTable := if m.isSm then sessionTables.find? (·.type == octetAt m 3) else none
/-- The table of a message of either list. -/
def writtenTableOf (m : Message) : Option FieldTable := (nasTableOf m).orElse fun _ => sessionTableOf m
/-- The messages of these tables that a message is, or carries in a payload container of N1 SM information. -/
def tabledIn (m : Message) : List Message :=
  let p := plainOf m
  (if (writtenTableOf p).isSome then [p] else []) ++ match Message.payload p with
    | some s => if (sessionTableOf s).isSome then [s] else []
    | none => []
/-- What follows the mandatory fields of a message of these tables; `none` if one of them is wrong. -/
def afterMandatory (m : Message) : Option Octets :=
  match nasTableOf m with
  | some t => afterFields t.mandatory (m.drop 3)
  | none => (sessionTableOf m).bind fun t => afterFields t.mandatory (m.drop 4)
/-- The optional IEs of a message of these tables, with the IEIs of format TV of each protocol; `none` if a mandatory field is wrong. -/
def tabledIes (m : Message) : Option (FieldTable × List (Nat × Octets)) :=
  (writtenTableOf m).bind fun t => (afterMandatory m).map fun r =>
    (t, iesWith (if t.type < 0xc0 then [(0x52, 6), (0x12, 1)] else [(0x59, 1), (0x56, 1), (0x55, 2), (0x13, 2)]) r.length r)
/-- The cleartext IEs among the optional IEs of REGISTRATION REQUEST (24.501 4.4.6): UE security capability, Additional GUTI, UE status, EPS NAS message container, NID, UE determined PLMN with disaster condition. CONTROL PLANE SERVICE REQUEST has none. -/
def cleartextIeis : List Nat := [0x2e, 0x77, 0x2b, 0x70, 0x32, 0x16]
/-- The plain REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST that the contents `c` of the NAS message container of `outer` hold; `none` if they do not read as one, for instance when they are still ciphered. A REGISTRATION REQUEST holds one, a CONTROL PLANE SERVICE REQUEST holds one or only its non-cleartext IEs, which are then read after the mandatory part of `outer`, and a SECURITY MODE COMPLETE holds either. -/
def heldRequest (outer : Message) (c : Octets) : Option Message :=
  let kind := octetAt outer 2
  if octetAt c 0 == 0x7e then (if octetAt c 1 % 16 == 0 && (octetAt c 2 == 0x41 || octetAt c 2 == 0x4f) && (kind == 0x5e || kind == octetAt c 2) then some c else none)
  else if kind == 0x4f then
    let whole := outer.take 4 ++ c
    if (tabledIes whole).any fun (t, ies) => !ies.isEmpty && ies.all fun ie => t.optional.any (·.1 == ie.1) then some whole else none
  else none
/-- The contents of the NAS message container of a plain REGISTRATION REQUEST, CONTROL PLANE SERVICE REQUEST or SECURITY MODE COMPLETE. -/
def containerOf (p : Message) : Option Octets :=
  if octetAt p 0 != 0x7e || octetAt p 1 % 16 != 0 then none
  else if octetAt p 2 == 0x5e then p.commonIes.lookup 0x71
  else if octetAt p 2 == 0x41 || octetAt p 2 == 0x4f then (tabledIes p).bind (·.2.lookup 0x71)
  else none
/-- The forms in which a plain message of these tables, or a SECURITY MODE COMPLETE, gives such a message, each with its table, its optional IEs, and the IEIs of which it tells whether the sender puts them in or leaves them out. All of them for a message that says everything. For the initial NAS messages, as 24.501 4.4.6 has them sent:
a REGISTRATION REQUEST with cleartext IEs only (`onlyCleartext`) tells of the cleartext IEs and of any other that is there: that another is not there says nothing;
one with a NAS message container tells the same, and the message inside, which is the entire one, tells of all but the container; when the container cannot be read, nothing more is told;
a CONTROL PLANE SERVICE REQUEST with a container has its own IEs and those inside, and tells of all;
the entire REGISTRATION REQUEST in the container of a SECURITY MODE COMPLETE tells of all but the container; a CONTROL PLANE SERVICE REQUEST there, which comes back without most of its IEs (5.4.2.3), only of those that it has. -/
def formsOf (onlyCleartext : Bool) (p : Message) : List (Message × FieldTable × List (Nat × Octets) × List Nat) :=
  let all (t : FieldTable) := t.optional.map (·.1)
  let held := (containerOf p).bind fun c => (heldRequest p c).bind fun h => (tabledIes h).map fun (t, ies) => (h, t, ies)
  if octetAt p 0 == 0x7e && octetAt p 2 == 0x5e then
    held.toList.map fun (h, t, ies) => (h, t, ies, (all t).filter fun i => if t.type == 0x41 then i != 0x71 else (ies.lookup i).isSome)
  else (tabledIes p).toList.flatMap fun (t, ies) =>
    let clear := (all t).filter fun i => (t.type == 0x41 && cleartextIeis.contains i) || (ies.lookup i).isSome
    match containerOf p, held with
    | none, _ => [(p, t, ies, if onlyCleartext && t.type == 0x41 then clear else all t)]
    | some _, none => [(p, t, ies, clear)]
    | some _, some (h, _, inner) =>
      if t.type == 0x4f then [(p, t, ies ++ inner.filter (·.1 != 0x71), all t)]
      else [(p, t, ies, clear), (h, t, inner, (all t).filter (· != 0x71))]
/-- The IEs of a Registration accept type 6 IE container, each with an IEI of one octet and two octets of length; 256 for what is cut. -/
def typeSixIes : Nat → Octets → List (Nat × Octets)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, i :: r =>
    let n := octetAt r 0 * 256 + octetAt r 1
    if r.length < 2 + n then [(256, i :: r)] else (i.toNat, (r.drop 2).take n) :: typeSixIes fuel (r.drop (2 + n))

/-- A message of these tables as it is written. `byUe`: a UE sends it, or else the network; `carried`: it is a 5GSM message sent in the payload container of an UL or DL NAS TRANSPORT, or a request in the NAS message container of a request or of a SECURITY MODE COMPLETE.
From: 24.501 8.2.6.1, 24.501 8.2.7.1, 24.501 8.2.8.1, 24.501 8.2.9.1, 24.501 8.2.30.1, 24.501 8.2.34.1, 24.501 8.3.1.1, 24.501 8.3.16.1
Differs: FiveG.Nas.WrittenMessage, a message of the de-registration, service request, configuration update or notification, never carried in another -/
structure TabledMessage where
  byUe : Bool
  carried : Bool
  octets : Octets
deriving DecidableEq
/-- The messages of these tables that the nodes send, as they are written, with the event. -/
def tabledMessages (es : List Event) : List (Nat × TabledMessage) :=
  let of (side : Act) (b : Bool) := (nodesOf side es).flatMap fun l => l.flatMap fun (n, _, s, a) =>
    if s == .deed && a.verb == "sends" then (tabledIn a.about ++ ((containerOf (plainOf a.about)).bind (heldRequest (plainOf a.about))).toList).map fun m => (n, (⟨b, m != plainOf a.about, m⟩ : TabledMessage)) else []
  of isUe true ++ of isNetwork false

/-! ## What a message says -/

/-- The cause of the rules on what a node puts in one of these messages: it writes it, in one of the forms of `formsOf`. -/
def writesNas : Act := { verb := "writes a message of clause 8" }
/-- The cause of the rules on how a node reads one of these messages: it receives it. -/
def readsNas : Act := { verb := "reads a message of clause 8" }
/-- The sender puts in the message of this message type the optional IE of this IEI. -/
def putsIe (t iei : Nat) : Act := { verb := "puts in the message of type the IE", about := [t.toUInt8, iei.toUInt8] }
/-- The message is of this message type. -/
def writtenType (t : Nat) : Act := { verb := "message of type", about := [t.toUInt8] }
/-- The message has this optional IE. -/
def carriesIe (iei : Nat) : Act := { verb := "message with the optional IE", about := [iei.toUInt8] }
/-- The REGISTRATION REQUEST is for initial registration: 5GS registration type initial, emergency, SNPN onboarding or disaster roaming initial registration. -/
def forInitialRegistration : Act := { verb := "message for an initial registration" }
/-- The REGISTRATION REQUEST is for mobility or periodic registration updating, disaster roaming included. -/
def forUpdating : Act := { verb := "message for a registration update" }
/-- The Payload container type IE has this value. -/
def payloadTypeIs (n : Nat) : Act := { verb := "message with the payload container type", about := [n.toUInt8] }
/-- The UE request type IE has this value: 1 NAS signalling connection release, 2 rejection of paging. -/
def ueRequestTypeIs (n : Nat) : Act := { verb := "message with the UE request type", about := [n.toUInt8] }
/-- The 5GMM cause of the message has this value. -/
def writtenMmCause (n : Nat) : Act := { verb := "message with the 5GMM cause", about := [n.toUInt8] }
/-- The 5GSM cause of the message has this value. -/
def writtenSmCause (n : Nat) : Act := { verb := "message with the 5GSM cause", about := [n.toUInt8] }
/-- The PDU session type, requested or selected: 1 IPv4, 2 IPv6, 3 IPv4v6, 4 Unstructured, 5 Ethernet. -/
def sessionTypeIs (n : Nat) : Act := { verb := "message with the PDU session type", about := [n.toUInt8] }
/-- The EPS NAS message container holds an EPS message of this type, integrity protected (security header type 1 of EPS mobility management). -/
def epsContainerHolds (t : Nat) : Act := { verb := "puts an integrity protected EPS message of type", about := [t.toUInt8] }
/-- The Registration accept type 6 IE container carries the IE of this IEI. -/
def containerCarries (iei : Nat) : Act := { verb := "puts in the type 6 IE container the IE", about := [iei.toUInt8] }
/-- The SOR transparent container of REGISTRATION COMPLETE has its ME support of SOR-CMCI indicator set. -/
def indicatesSorCmci : Act := { verb := "sets the indicator of ME support of SOR-CMCI" }
/-- The Service-level-AA container carries a service-level-AA response. -/
def givesSlaaResponse : Act := { verb := "puts a service-level-AA response in the Service-level-AA container" }
/-- The UE takes the IE as if it had come with every bit of its value part at zero. -/
def takesAsZero (iei : Nat) : Act := { verb := "takes the absent IE as all zero", about := [iei.toUInt8] }
/-- The Registration accept type 6 IE container has an IE of an IEI that its table does not list. -/
def containerHasOther : Act := { verb := "message with an unknown IE in the type 6 IE container" }

/-- The values of the 5GSM cause that the rules ask about. -/
def smCausesTold : List Nat := [26, 28, 29, 37, 39, 44, 45, 46, 50, 51, 54, 57, 58, 59, 61, 67, 68, 69, 83, 84, 86, 87]

/-- What a message of these tables says, before what is known of the node; `told`: the IEIs of which this form tells. -/
def writtenFacts (m : Message) (t : FieldTable) (ies : List (Nat × Octets)) (told : List Nat) : Facts :=
  let first (i : Nat) : Option Nat := (ies.lookup i).map (octetAt · 0)
  let tell (a : Nat → Act) (l : List Nat) (v : Option Nat) : Facts := match v with
    | some v => l.map fun n => (a n, n == v)
    | none => []
  let request := t.type == 0x41 || t.type == 0x4f
  let k := octetAt m 3 % 8
  [(writtenType t.type, true)] ++ told.map (fun i => (carriesIe i, (ies.lookup i).isSome))
    ++ (if t.type == 0x41 then [1, 2, 3, 4, 5, 6, 7].map (fun n => (registrationType n, k == n)) ++ [(forInitialRegistration, [1, 4, 5, 7].contains k), (forUpdating, [2, 3, 6].contains k)] else [])
    ++ tell payloadTypeIs (List.range' 1 15) (if request then first 0x80 else none)
    ++ tell ueRequestTypeIs [1, 2] (if request then (first 0x29).map (· % 16) else none)
    ++ tell writtenMmCause [15, 78] (if t.type == 0x44 then some (octetAt m 3) else none)
    ++ tell writtenSmCause smCausesTold (if [0xc3, 0xca, 0xd3].contains t.type then some (octetAt m 4) else none)
    ++ tell sessionTypeIs [1, 2, 3, 4, 5] (if t.type == 0xc1 then (first 0x90).map (· % 8) else if t.type == 0xc2 then some (octetAt m 4 % 8) else none)
    ++ (if t.type == 0x42 then (ies.lookup 0x7d).toList.map fun c => (containerHasOther, (typeSixIes c.length c).any fun ie => !(typeSixRows.any (·.1 == ie.1))) else [])
/-- What the sender of a message of these tables did: each optional IE that the form tells of put or left out, and what some IEs hold. -/
def writtenDeeds (t : FieldTable) (ies : List (Nat × Octets)) (told : List Nat) : List (Act × Bool) :=
  let ie (i : Nat) := ies.lookup i
  told.map (fun i => (putsIe t.type i, (ie i).isSome))
    ++ (if t.type == 0x41 then [0x48, 0x41].map fun k => (epsContainerHolds k, (ie 0x70).any fun c => octetAt c 0 == 0x17 && octetAt c 7 == k) else [])
    ++ (if t.type == 0x42 then [1, 2, 3, 4].map fun k => (containerCarries k, (ie 0x7d).any fun c => (typeSixIes c.length c).any (·.1 == k)) else [])
    ++ (if t.type == 0x43 then (ie 0x73).toList.map fun c => (indicatesSorCmci, octetAt c 0 / 2 % 2 == 1) else [])
    ++ (if t.type == 0xc3 then [(givesSlaaResponse, (ie 0x72).any fun c => ((optionalIes c.length c).lookup 0x30).isSome)] else [])

/-- The facts said of a node before each message that it sends: the event, the facts, the act. A fact said again replaces the one before. A SECURITY MODE COMPLETE gives back a request that the node wrote before: it goes with the facts of the last REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST sent over its access (`asked`), if there was one. -/
def nasMoments : Facts → List (Option Access × Facts) → List Said → List (Nat × Facts × Act)
  | _, _, [] => []
  | f, asked, (n, _, s, a) :: r =>
    if s == .fact then nasMoments (f.put a true) asked r
    else if s == .noFact then nasMoments (f.put a false) asked r
    else if s == .deed && a.verb == "sends" then
      let p := plainOf a.about
      let kind := if octetAt p 0 == 0x7e then octetAt p 2 else 0
      (n, if kind == 0x5e then (asked.lookup a.access).getD f else f, a)
        :: nasMoments f (if kind == 0x41 || kind == 0x4f then (a.access, f) :: asked.filter (·.1 != a.access) else asked) r
    else nasMoments f asked r
/-- The packets that carry a NAS message with a security header: a capture gives the plain message beside, which no longer shows it. -/
def guardedPackets (es : List Event) : Std.TreeMap Nat Unit := es.foldl (init := ∅) fun t e => match e with
  | .packet p => if octetAt p.data 0 == 0x7e && octetAt p.data 1 % 16 != 0 then t.insert p.number () else t
  | _ => t
/-- Does the UE send its REGISTRATION REQUEST with cleartext IEs only, as 24.501 4.4.6 says? Yes without a valid 5G NAS security context, and with 5G-EA0 selected on the way to another PLMN. When nothing is said of the context, a message without security header shows that the UE has none. -/
def onlyCleartextDue (f : Facts) (guarded : Bool) : Bool :=
  f.lookup hasValidContext == some false || (f.lookup usesNullCiphering == some true && f.lookup otherPlmnSelected == some true) || (!guarded && f.lookup hasValidContext != some true)
/-- The steps of the nodes of one side when they write messages of these tables, in each form of `formsOf`. -/
def writtenSteps (side : Act) (es : List Event) : List (Nat × Step writesNas) :=
  let guards := guardedPackets es
  (nodesOf side es).flatMap fun l => (nasMoments [] [] l).flatMap fun (n, f, a) =>
    let p := plainOf a.about
    let only := onlyCleartextDue f (guards.contains n || p != a.about)
    (tabledIn a.about ++ if octetAt p 0 == 0x7e && octetAt p 2 == 0x5e then [p] else []).flatMap fun m => (formsOf only m).flatMap fun (m, t, ies, told) =>
      let g := writtenFacts m t ies told ++ f ++ Access.all.map (fun x => (over x, a.access == some x))
      (writtenDeeds t ies told).map fun (d, b) => (n, ⟨g, "", d, b⟩)

/-- What a received message of these tables says; `none` for another message. -/
def readFacts (m : Message) : Option Facts :=
  (tabledIn m).head?.bind fun p => (tabledIes p).map fun (t, ies) => writtenFacts p t ies (t.optional.map (·.1))
/-- The deeds and omissions of a node after it receives a message of these tables, with what the message says and the facts said of the node. -/
def readMoments : Facts → Option Facts → List Said → List (Nat × Step readsNas)
  | _, _, [] => []
  | f, now, (n, _, s, a) :: r =>
    if s == .fact then readMoments (f.put a true) now r
    else if s == .noFact then readMoments (f.put a false) now r
    else if s == .cause then readMoments f (if a.verb == "receives" then readFacts a.about else none) r
    else if s == .settled then readMoments f none r
    else if s == .deed || s == .omission then (match now with | some g => [(n, ⟨g ++ f, "", a, s == .deed⟩)] | none => []) ++ readMoments f now r
    else readMoments f now r
/-- The steps of the nodes of one side when they read messages of these tables. -/
def readSteps (side : Act) (es : List Event) : List (Nat × Step readsNas) := (nodesOf side es).flatMap fun l => readMoments [] none l

/-! ## The facts of the rules on content -/

/-- The UE has a valid native 5G NAS security context that is not the current one. -/
def holdsNonCurrentNative := fact "holding a valid non-current native 5G NAS security context"
/-- The UE protects its REGISTRATION REQUEST with a mapped 5G NAS security context. -/
def protectsWithMapped := fact "protecting the REGISTRATION REQUEST with a mapped 5G NAS security context"
/-- The UE has a multicast MBS session that is active. -/
def activeMulticast := fact "with an active multicast MBS session"
/-- The UE has to tell which of its PDU sessions tied to the access of the message are active on its side. -/
def showsActiveSessions := fact "needing to show which PDU sessions of the access of the message are active in it"
/-- The UE has two valid native 5G-GUTIs, and the PLMN with which it registers assigned one of them. -/
def holdsTwoGutis := fact "holding two valid native 5G-GUTIs, one of them assigned by the PLMN of the registration"
/-- The UE sends the message to answer a paging that names non-3GPP access. -/
def answersPagingForNon3gpp := fact "answering a paging whose access type is non-3GPP access"
/-- The UE sends the message to answer a notification received over 3GPP access about PDU sessions tied to non-3GPP access. -/
def answersNon3gppNotice := fact "answering a notification over 3GPP access for PDU sessions of non-3GPP access"
/-- The UE wants UE specific DRX parameters, or other ones than those in use. -/
def wantsOwnDrx := fact "wanting to use or change UE specific DRX parameters"
/-- The same for NB-N1 mode. -/
def wantsOwnDrxNb := fact "wanting to use or change UE specific DRX parameters for NB-N1 mode"
/-- The requested NSSAI that the UE sends was built from its default configured NSSAI. -/
def nssaiFromDefault := fact "sending a requested NSSAI created from the default configured NSSAI"
/-- What the UE needs of SMS over NAS has changed. -/
def smsNeedChanged := fact "with a change in its requirements to use SMS over NAS"
/-- The radio capability of the UE for NG-RAN has changed. -/
def radioCapabilityChanged := fact "with a change in its radio capability for NG-RAN"
/-- The UE asks for CIoT 5GS optimizations in the registration. -/
def requestsCiotOptimizations := fact "requesting CIoT 5GS optimizations"
/-- The message is the initial NAS message of a connection. -/
def sendsAsInitial := fact "sending the message as an initial NAS message"
/-- The UE needs eDRX, or other eDRX parameters than those in use. -/
def needsEdrxChange := fact "in need of using extended DRX or of changing its parameters"
/-- While in S1 mode, the UE deactivated by itself EPS bearer contexts for which interworking to 5GS is supported, and did not tell the network. -/
def droppedBearersQuietly := fact "having locally deactivated in S1 mode, without telling the network, EPS bearer contexts that can interwork with 5GS"
/-- The UE has to give the network a UE radio capability ID. -/
def needsRacsId := fact "in need of signalling a UE radio capability ID to the network"
/-- The UE has a PDN connection or a PDU session to bring to a visited PLMN that is associated with an HPLMN S-NSSAI only. -/
def movesHomeOnlySession := fact "transferring to a visited PLMN a PDN connection or PDU session tied only to an HPLMN S-NSSAI"
/-- The UE asks for WUS assistance information in the registration, as 5.3.24 provides. -/
def wusAsIn5324 := fact "asking for WUS assistance information in the way 5.3.24 sets out"
/-- The UE asks the network to release the NAS signalling connection. -/
def asksSignallingRelease := fact "requesting the release of the NAS signalling connection"
/-- The UE refuses the paging request of the network. -/
def rejectsThisPaging := fact "rejecting the paging request from the network"
/-- The 5G-GUTI in the 5GS mobile identity IE comes from another SNPN than the one with which the UE registers. -/
def gutiFromOtherSnpn := fact "giving a 5G-GUTI assigned by an SNPN other than the one of the registration"
/-- The UE has to name the PLMN with disaster condition that it determined by 23.122. -/
def tellsDisasterPlmn := fact "in need of naming the PLMN with disaster condition that it determined as 23.122 says"
/-- Something happened in the UE that will make it unreachable for some time. -/
def goesUnavailable := fact "with an event that will make it unavailable for a period"
/-- While it moves to a new non-3GPP access, the UE wants the network to go on with the user plane resources of the former one. -/
def keepsOldNon3gppPath := fact "asking to keep the user plane resources of the old non-3GPP access while it switches to the new one"
/-- The UE has uplink small user data, an SMS or a location services message of no more than 254 octets to send, and nothing else optional to send. -/
def smallUplinkAlone := fact "in need of sending uplink small data, SMS or a location services message of at most 254 octets, with no other optional IE to send"
/-- The UE has uplink CIoT user data, an SMS or a location services message to send. -/
def needsCpPayload := fact "in need of sending uplink CIoT user data, SMS or a location services message"
/-- The UE has uplink user data waiting to go over the user plane. -/
def pendingOverUserPlane := fact "holding uplink user data pending to be sent over the user plane"
/-- The UE tells the network that it expects no more uplink or downlink data, or only one downlink transmission after its uplink data. -/
def tellsDataExpectation := fact "telling the network that no further data, or a single downlink transmission only, is expected"
/-- The ME of the UE supports SOR-CMCI. -/
def supportsSorCmciMe := fact "with an ME supporting SOR-CMCI"
/-- The AMF gives the UE a 5G-GUTI in this message. -/
def assignsGuti := fact "assigning a 5G-GUTI to the UE"
/-- The AMF gives the UE a list of equivalent PLMNs. -/
def assignsEquivalentPlmns := fact "assigning a list of equivalent PLMNs to the UE"
/-- The AMF gives the UE a TAI list. -/
def hasTaiListToGive := fact "assigning a TAI list to the UE"
/-- The AMF allows S-NSSAIs that the UE requested, and the network does not support NSSAA. -/
def allowsRequestedNoNssaa := fact "allowing S-NSSAIs of the requested NSSAI in a network without NSSAA"
/-- The AMF allows S-NSSAIs that the UE requested and that are not subject to NSSAA. -/
def allowsRequestedFreeOfNssaa := fact "allowing S-NSSAIs of the requested NSSAI that need no NSSAA"
/-- NSSAA succeeded for S-NSSAIs that the UE requested. -/
def nssaaPassedForRequested := fact "having performed NSSAA with success for S-NSSAIs of the requested NSSAI"
/-- The REGISTRATION REQUEST had no requested NSSAI, or the AMF allows none of the S-NSSAIs requested. -/
def noRequestedAllowed := fact "given no requested NSSAI in the REGISTRATION REQUEST, or allowing none of it"
/-- The network does not support NSSAA. -/
def networkWithoutNssaa := fact "in a network not supporting NSSAA"
/-- The network has default S-NSSAIs that are not subject to NSSAA. -/
def defaultFreeOfNssaa := fact "having default S-NSSAIs not subject to NSSAA"
/-- The network rejects S-NSSAIs that were in the requested NSSAI of the REGISTRATION REQUEST. -/
def rejectsRequested := fact "rejecting S-NSSAIs that the UE put in its requested NSSAI"
/-- The network has to give the UE a new configured NSSAI for the current PLMN or SNPN. -/
def hasNewConfigured := fact "in need of giving the UE a new configured NSSAI for the current PLMN or SNPN"
/-- The network tells the UE which features it supports. -/
def tellsFeatures := fact "informing the UE of the support of features"
/-- The network has to tell which PDU sessions tied to the access of the message are active on its side. -/
def showsNetworkSessions := fact "needing to show which PDU sessions of the access of the message are active in the network"
/-- The REGISTRATION REQUEST that the AMF answers had the Uplink data status IE. -/
def uplinkStatusCame := fact "given a REGISTRATION REQUEST with the Uplink data status IE"
/-- The REGISTRATION REQUEST that the AMF answers had the Allowed PDU session status IE. -/
def allowedStatusCame := fact "given a REGISTRATION REQUEST with the Allowed PDU session status IE"
/-- For at least one PDU session that the Allowed PDU session status IE names, the user-plane resources can be re-established over 3GPP access. -/
def reestablishableOver3gpp := fact "able to re-establish over 3GPP access the user-plane resources of a PDU session of the Allowed PDU session status IE"
/-- For one or more PDU sessions the user-plane resources cannot be re-established. -/
def someNotReestablished := fact "unable to re-establish the user-plane resources of some PDU sessions"
/-- In the current registration area there are valid LADN service areas for DNNs to which the UE subscribes. -/
def ladnAreasHere := fact "with valid LADN service areas for subscribed DNNs of the UE in the current registration area"
/-- The same, for the subscribed DNNs and the S-NSSAI associated with the LADN. -/
def extendedLadnAreasHere := fact "with valid LADN service areas for subscribed DNNs of the UE and the S-NSSAI of the LADN in the current registration area"
/-- The network slicing subscription of the user changed in the UDM of a PLMN or an SNPN. -/
def slicingSubscriptionChanged := fact "with the network slicing subscription of the user changed in the UDM"
/-- The AMF gives the UE new service area restrictions. -/
def assignsServiceArea := fact "assigning new service area restrictions to the UE"
/-- The network has to tell the UE registered over non-3GPP access a value for its non-3GPP de-registration timer. -/
def hasNon3gppTimer := fact "in need of giving a non-3GPP de-registration timer value to the UE registered over non-3GPP access"
/-- The network gives the UE a value for T3502. -/
def givesT3502 := fact "giving a value for T3502"
/-- The message ends a registration procedure for initial registration. -/
def initialAnswered := fact "answering an initial registration"
/-- Operator policy asks for the NSSAI inclusion mode. -/
def inclusionModeByPolicy := fact "required by operator policy to give the NSSAI inclusion mode"
/-- The network gives the UE new operator-defined access category definitions, or deletes those it has. -/
def changesAccessCategories := fact "assigning or deleting operator-defined access category definitions"
/-- The REGISTRATION REQUEST had the Requested DRX parameters IE. -/
def drxCame := fact "given a REGISTRATION REQUEST with the Requested DRX parameters IE"
/-- The REGISTRATION REQUEST had the Requested NB-N1 mode DRX parameters IE. -/
def drxNbCame := fact "given a REGISTRATION REQUEST with the Requested NB-N1 mode DRX parameters IE"
/-- The REGISTRATION REQUEST had the Requested extended DRX parameters IE. -/
def edrxCame := fact "given a REGISTRATION REQUEST with the Requested extended DRX parameters IE"
/-- During the inter-system change from S1 mode to N1 mode the network generated EPS bearer context status information for the UE. -/
def madeBearerStatus := fact "having generated EPS bearer context status information for the UE at its change from S1 mode to N1 mode"
/-- Congestion control for user data over the control plane is active. -/
def cpDataCongestion := fact "with congestion control for transport of user data via the control plane active"
/-- The AMF accepts both MICO mode and the active time. -/
def acceptsMicoAndActiveTime := fact "accepting the use of MICO mode and of the active time"
/-- The network supports RACS. -/
def networkRacs := fact "in a network supporting RACS"
/-- The network has to give the UE a UE radio capability ID that it assigns. -/
def assignsRacsId := fact "in need of assigning a network-assigned UE radio capability ID to the UE"
/-- The network has to make the UE delete all the UE radio capability IDs that the serving PLMN or SNPN assigned. -/
def wantsRacsIdsDeleted := fact "in need of making the UE delete its network-assigned UE radio capability IDs of the serving PLMN or SNPN"
/-- The network tells the UE which S-NSSAIs wait for an NSSAA that is not completed. -/
def givesPendingNssai := fact "informing the UE of S-NSSAIs pending because NSSAA is not completed"
/-- The network gives the UE a new CAG information list, or deletes the one it has. -/
def changesCagList := fact "assigning a new CAG information list to the UE or deleting it"
/-- The UE asked for control plane CIoT 5GS optimization in the 5GS update type IE of its REGISTRATION REQUEST. -/
def cpOptimizationAsked := fact "asked for control plane CIoT 5GS optimization in the 5GS update type IE"
/-- The AMF accepts the CIoT 5GS optimization that the UE asked for. -/
def acceptsAskedCiot := fact "accepting the CIoT 5GS optimization requested"
/-- The network is set to provide the truncated 5G-S-TMSI configuration for control plane CIoT 5GS optimizations. -/
def truncatedConfigured := fact "configured to give the truncated 5G-S-TMSI configuration for control plane CIoT 5GS optimizations"
/-- The AMF supports and accepts the use of WUS assistance information. -/
def networkWus := fact "supporting and accepting WUS assistance information"
/-- The UE performs the initial registration for emergency services. -/
def emergencyRegistrationAnswered := fact "answering an initial registration for emergency services"
/-- The UUAA procedure is triggered for the UE. -/
def uuaaTriggered := fact "with the UUAA procedure triggered for the UE"
/-- The network has to provide the PEIPS assistance information. -/
def givesPeipsNow := fact "in need of giving the PEIPS assistance information to the UE"
/-- The network tells the UE what became of its additional request. -/
def tellsAdditionalResult := fact "informing the UE of the result of its additional request"
/-- The network provides NSSRG information associated with the configured NSSAI. -/
def hasNssrgToGive := fact "giving NSSRG information for the configured NSSAI"
/-- The network gives the UE a new disaster roaming wait range. -/
def givesRoamingWaitRange := fact "assigning a new disaster roaming wait range"
/-- The network gives the UE a new disaster return wait range. -/
def givesReturnWaitRange := fact "assigning a new disaster return wait range"
/-- The network gives the UE a new list of PLMNs to be used in disaster condition associated with the serving PLMN. -/
def givesDisasterList := fact "assigning a new list of PLMNs to be used in disaster condition for the serving PLMN"
/-- The AMF belongs to an allowed PLMN. -/
def allowedPlmnAmf := fact "an AMF of an allowed PLMN"
/-- The network gives the UE a list of equivalent SNPNs. -/
def assignsEquivalentSnpns := fact "assigning a list of equivalent SNPNs to the UE"
/-- The serving SNPN of the UE changes. -/
def servingSnpnChanged := fact "with a change of the serving SNPN"
/-- The network knows that the UE understands the Registration accept type 6 IE container. -/
def knowsType6Understood := fact "knowing that the UE will not treat the Registration accept type 6 IE container as an unknown IE that requires comprehension"
/-- The network updates the S-NSSAI location validity information. -/
def updatesLocationValidity := fact "updating the S-NSSAI location validity information"
/-- The network gives the UE a partially allowed NSSAI. -/
def assignsPartiallyAllowed := fact "assigning a partially allowed NSSAI"
/-- The network gives the UE a partially rejected NSSAI. -/
def assignsPartiallyRejected := fact "assigning a partially rejected NSSAI"
/-- The network provides information related to RAN timing synchronization. -/
def givesRanTiming := fact "giving information about RAN timing synchronization"
/-- The network provides the alternative NSSAI. -/
def hasAlternativeNssai := fact "giving the alternative NSSAI"
/-- The network provides a discontinuous coverage maximum time offset. -/
def hasCoverageOffset := fact "giving a discontinuous coverage maximum time offset"
/-- The network updates the S-NSSAI time validity information. -/
def updatesTimeValidity := fact "updating the S-NSSAI time validity information"
/-- The network has to provide parameters related to the unavailability period. -/
def givesUnavailabilityParameters := fact "in need of giving parameters of the unavailability period"
/-- The network tells the UE which features it may use. -/
def tellsAuthorizedFeatures := fact "informing the UE of the features that it is authorized to use"
/-- The network provides the on-demand NSSAI. -/
def givesOnDemandNssai := fact "giving the on-demand NSSAI"
/-- The network has to provide the LP-WUSPS assistance information. -/
def givesLpWuspsNow := fact "in need of giving the LP-WUSPS assistance information to the UE"
/-- The network indicates the LP-WUS status. -/
def showsLpWusStatus := fact "indicating the LP-WUS status"
/-- The AMF gives a minimum lifetime for the entry that the UE puts in its list of PLMNs barred from operating where it is. -/
def givesLowerBound := fact "giving a minimum lifetime for the entry that the UE adds to its PLMNs barred where it is"
/-- The network adds information to the 5GMM cause #15 no suitable cells in tracking area. -/
def explainsCause15 := fact "adding information to the 5GMM cause #15"
/-- The AMF received an EAP-success message from the AUSF. -/
def eapSuccessFromAusf := fact "given an EAP-success message by the AUSF"
/-- The UE said in the 5GMM capability IE of its REGISTRATION REQUEST that it supports control plane CIoT 5GS optimization and IP header compression for it. -/
def ueIndicatedIpCompression := fact "having indicated in its 5GMM capability IE control plane CIoT 5GS optimization and IP header compression for it"
/-- The network said in the 5GS network feature support IE of its REGISTRATION ACCEPT that it supports control plane CIoT 5GS optimization and IP header compression for it. -/
def networkIndicatedIpCompression := fact "told in the 5GS network feature support IE of control plane CIoT 5GS optimization and IP header compression for it"
/-- The same for Ethernet header compression, on the side of the UE. -/
def ueIndicatedEthernetCompression := fact "having indicated in its 5GMM capability IE control plane CIoT 5GS optimization and Ethernet header compression for it"
/-- The same for Ethernet header compression, on the side of the network. -/
def networkIndicatedEthernetCompression := fact "told in the 5GS network feature support IE of control plane CIoT 5GS optimization and Ethernet header compression for it"
/-- The UE needs a PDU session for the UAS services. -/
def sessionForUas := fact "in need of establishing a PDU session for UAS services"
/-- The PDU session is a PDN connection set up while in S1 mode, and the UE has since changed from S1 mode to N1 mode. -/
def pdnFromS1 := fact "about a PDN connection established in S1 mode, after an inter-system change from S1 mode to N1 mode"
/-- The UE has not yet given this capability by a successful UE-requested PDU session modification. -/
def capabilityNotYetGiven := fact "not having given this capability yet by a successful UE-requested PDU session modification"
/-- The UE asks that the PDU session be an always-on PDU session in the 5GS. -/
def wantsAlwaysOnIn5gs := fact "asking for the PDU session to be always-on in the 5GS"
/-- The PDU session type is IPv4, IPv6, IPv4v6 or Ethernet. -/
def ipOrEthernetSession := fact "about a PDU session of type IPv4, IPv6, IPv4v6 or Ethernet"
/-- The node has a port management information container to convey. -/
def conveysPortInfo := fact "in need of conveying a port management information container"
/-- The UE asks for QoS differentiation of the traffic of non-3GPP devices connected through it, or for the suspension of this differentiation. -/
def asksDeviceQos := fact "asking for QoS differentiation of traffic of non-3GPP devices behind it, or for its suspension"
/-- The SMF received an S-NSSAI from the AMF with the PDU SESSION ESTABLISHMENT REQUEST. -/
def sliceFromAmf := fact "given an S-NSSAI by the AMF together with the PDU SESSION ESTABLISHMENT REQUEST"
/-- The network chooses to tell the UE if the PDU session is always-on or not. -/
def tellsAlwaysOn := fact "deciding to tell the UE whether the PDU session is always-on"
/-- The network has to give the UE the limit of uplink control plane user data for each 6 minute interval. -/
def limitsCpUplink := fact "in need of giving the most uplink control plane user data that the UE may send per 6 minutes"
/-- The network determines that the PDU session is only for control plane CIoT 5GS optimization. -/
def cpOnlyDecided := fact "finding that the PDU session is only for control plane CIoT 5GS optimization"
/-- Control plane CIoT 5GS optimization is selected for the PDU session. -/
def cpCiotSelected := fact "with control plane CIoT 5GS optimization selected"
/-- The PDU SESSION ESTABLISHMENT REQUEST had the IP header compression configuration IE. -/
def ipCompressionCame := fact "given the IP header compression configuration IE in the PDU SESSION ESTABLISHMENT REQUEST"
/-- The PDU SESSION ESTABLISHMENT REQUEST had the Ethernet header compression configuration IE. -/
def ethernetCompressionCame := fact "given the Ethernet header compression configuration IE in the PDU SESSION ESTABLISHMENT REQUEST"
/-- The external DN completed the service-level authentication and authorization with success. -/
def slaaSucceeded := fact "with the service-level authentication and authorization completed with success by the external DN"
/-- The service-level authentication and authorization completed without success. -/
def slaaFailed := fact "with the service-level authentication and authorization completed without success"
/-- The DN provided a service-level-AA response. -/
def slaaResponseFromDn := fact "given a service-level-AA response by the DN"
/-- The external DN completed the service-level authentication and authorization of a re-authentication with success. -/
def slaaReauthSucceeded := fact "with the service-level authentication and authorization for re-authentication completed with success by the external DN"
/-- The external DN completed the service-level authentication and authorization of a re-authentication without success. -/
def slaaReauthFailed := fact "with the service-level authentication and authorization for re-authentication completed without success by the external DN"
/-- The UE asked to join or to leave one or more multicast MBS sessions. -/
def joinOrLeaveAsked := fact "asked by the UE to join or leave multicast MBS sessions"
/-- The network wants to take the joined UE out of one or more multicast MBS sessions. -/
def removesFromMulticast := fact "wanting to remove the UE from multicast MBS sessions that it joined"
/-- The network asks for a minimum time interval before the UE retries the procedure. -/
def givesBackOff := fact "asking for a least time before the procedure is tried again"
/-- The network tells the UE, as 24.193 provides, why the MA PDU session establishment procedure failed. -/
def explainsMaFailure := fact "telling why the MA PDU session establishment failed, as 24.193 says"
/-- The external DN authenticated and authorized the UE with EAP, with success. -/
def dnEapSucceeded := fact "with the authentication and authorization of the UE by EAP completed with success by the external DN"
/-- The network has to provide the alternative S-NSSAI that replaces the S-NSSAI of an SSC mode 1 or SSC mode 3 PDU session. -/
def replacesSliceSsc13 := fact "in need of giving the alternative S-NSSAI that replaces the S-NSSAI of a PDU session of SSC mode 1 or 3"
/-- The network has to have the PDU session set up again, in SSC mode 2 or 1, with the alternative S-NSSAI. -/
def reestablishesWithAlternative := fact "in need of having the PDU session established again with the alternative S-NSSAI in SSC mode 2 or 1"

end FiveG.Nas
