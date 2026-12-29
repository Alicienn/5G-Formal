import FiveG.NrPdcp.Events

/-! The octets of a PDCP PDU, read as the figures of 38.323 6.2 lay them out, and what a configuration says of the PDUs of a bearer. Nothing is checked here: rules do it. -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets bitsAt)

/-! ## Bearers -/

def BearerKind.isSidelink : BearerKind → Bool
  | .srb | .drb | .mrb => false
  | _ => true
/-- An SRB of Uu or of the sidelink. -/
def BearerKind.isSrb : BearerKind → Bool
  | .drb | .mrb | .slDrb => false
  | _ => true
def BearerKind.isDrb (b : BearerKind) : Bool := b == .drb || b == .slDrb

def PdcpConfig.umDrb (c : PdcpConfig) : Bool := c.bearer.isDrb && !c.am
def PdcpConfig.amDrb (c : PdcpConfig) : Bool := c.bearer.isDrb && c.am
def PdcpConfig.umMrb (c : PdcpConfig) : Bool := c.bearer == .mrb && !c.am
def PdcpConfig.amMrb (c : PdcpConfig) : Bool := c.bearer == .mrb && c.am

/-- Sidelink groupcast and broadcast, and sidelink SRB4: their receiving entity is established by the first PDU, and its variables start from the SN of this PDU. -/
def PdcpConfig.sidelinkFromFirst (c : PdcpConfig) : Bool := c.bearer == .slSrb4 || (c.bearer == .slDrb && c.scope != .unicast)
/-- MRBs whose variables start from the SN of the first PDU: broadcast ones, and multicast ones whose PDCP COUNT is not synchronized. -/
def PdcpConfig.mrbFromFirst (c : PdcpConfig) : Bool := c.bearer == .mrb && (c.scope == .broadcast || !c.countSynchronized)
def PdcpConfig.startsFromFirst (c : PdcpConfig) : Bool := c.sidelinkFromFirst || c.mrbFromFirst
/-- Its receiving entity is established by the first PDU. For sidelink SRB0 and SRB1, 38.323 5.1.1 NOTE says so. -/
def PdcpConfig.establishedByPdu (c : PdcpConfig) : Bool := c.sidelinkFromFirst || c.bearer == .slSrb0 || c.bearer == .slSrb1

/-- The links through which the entity can send. -/
def PdcpConfig.sendingLinks (c : PdcpConfig) : List Nat := (List.range c.links.length).filter fun i => (c.links[i]?).any fun l => l.kind != .umReceiving && l.kind != .umReceivingMtch
def PdcpConfig.kindOf (c : PdcpConfig) (link : Nat) : Option LinkKind := (c.links[link]?).map (·.kind)
/-- The RLC entities through which it can send. -/
def PdcpConfig.sendingRlc (c : PdcpConfig) : List Nat := c.sendingLinks.filter fun i => c.kindOf i == some .umTransmitting || c.kindOf i == some .am
/-- The SRAP entity, or the N3C. -/
def PdcpConfig.indirectLinks (c : PdcpConfig) : List Nat := c.sendingLinks.filter fun i => c.kindOf i == some .srap || c.kindOf i == some .n3c
/-- For the sidelink, PDCP duplication is always there with two RLC entities (38.323 5.2.3). -/
def PdcpConfig.sidelinkDuplication (c : PdcpConfig) : Bool := c.bearer.isSidelink && c.sendingRlc.length == 2

/-! ## Data PDUs -/

/-- Its Data PDUs begin with a D/C bit, so that there can be Control PDUs (38.323 6.2.2). -/
def PdcpConfig.hasDc (c : PdcpConfig) : Bool := c.bearer == .drb || c.bearer == .mrb || (c.bearer == .slDrb && !c.plainSidelink)

/-- The fields of the header of a PDCP Data PDU. `dc`, `type`, `session`: `none` when the format has no such field. `reserved`: the R bits, as one number. `length`: how many octets the header takes.
From: 38.323 6.2.2
Also: PDCP PDU header -/
structure PdcpHeader where
  dc : Option Nat
  type : Option Nat
  reserved : Nat
  sn : Nat
  session : Option Nat
  length : Nat
deriving DecidableEq

/-- The header of a Data PDU of this bearer, with an SN of `bits` bits. -/
def readHeader (c : PdcpConfig) (bits : Nat) (pdu : Octets) : PdcpHeader :=
  if c.plainSidelink then ⟨none, some (bitsAt pdu 0 3), bitsAt pdu 3 1, bitsAt pdu 4 12, none, 2⟩ else match c.bearer with
  | .srb => ⟨none, none, bitsAt pdu 0 4, bitsAt pdu 4 12, none, 2⟩
  | .drb | .mrb => if bits = 12 then ⟨some (bitsAt pdu 0 1), none, bitsAt pdu 1 3, bitsAt pdu 4 12, none, 2⟩ else ⟨some (bitsAt pdu 0 1), none, bitsAt pdu 1 5, bitsAt pdu 6 18, none, 3⟩
  | .slDrb => if bits = 12 then ⟨some (bitsAt pdu 0 1), some (bitsAt pdu 1 3), 0, bitsAt pdu 4 12, some (bitsAt pdu 16 16), 4⟩
      else ⟨some (bitsAt pdu 0 1), some (bitsAt pdu 1 3), bitsAt pdu 4 2, bitsAt pdu 6 18, some (bitsAt pdu 24 16), 5⟩
  | _ => ⟨none, none, bitsAt pdu 0 4, bitsAt pdu 4 12, some (bitsAt pdu 16 16), 4⟩

/-- Its Data PDUs have a MAC-I, with this configuration of integrity protection (38.323 6.3.4, and the figures of 6.2.2). -/
def PdcpConfig.hasMac (c : PdcpConfig) (s : SecuritySet) : Bool := match c.bearer with
  | .srb => true
  | .slSrb1 | .slSrb2 | .slSrb3 | .drb => s.integrity.isSome
  | .slDrb => !c.plainSidelink && s.integrity.isSome
  | _ => false
def PdcpConfig.macLength (c : PdcpConfig) (s : SecuritySet) : Nat := if c.hasMac s then 4 else 0

/-- The security set used through this link: for a DAPS bearer, the one of the cell of the link. -/
def PdcpConfig.securityOf (c : PdcpConfig) (link : Nat) : SecuritySet := if c.daps && (c.links[link]?).any (·.target) then c.targetSecurity else c.security

/-- The Data field, between the header and the MAC-I. -/
def dataField (h : PdcpHeader) (mac : Nat) (pdu : Octets) : Octets := (pdu.take (pdu.length - mac)).drop h.length
/-- The last four octets. -/
def macField (pdu : Octets) : Octets := pdu.drop (pdu.length - 4)

/-- The SDU is an SDAP Control PDU. Only what goes up from a UE, or through the sidelink, can be one: its first bit, D/C, is 0 (37.324 6.2.3). -/
def isSdapControl (c : PdcpConfig) (sending : Bool) (data : Octets) : Bool :=
  (if sending then c.sdapSend else c.sdapReceive) && (c.bearer.isSidelink || c.atUe == sending) && bitsAt data 0 1 == 0

/-- How many octets of the Data field compression, ciphering and UDC leave alone: the SDAP header, or the whole SDAP Control PDU. -/
def sdapLength (c : PdcpConfig) (sending : Bool) (data : Octets) : Nat :=
  if isSdapControl c sending data then data.length else if (if sending then c.sdapSend else c.sdapReceive) then 1 else 0

/-! ## Control PDUs -/

def isControl (c : PdcpConfig) (pdu : Octets) : Bool := c.hasDc && bitsAt pdu 0 1 == 0
def controlKind (pdu : Octets) : Option ControlKind := ControlKind.all[bitsAt pdu 1 3]?

/-- FMC or FDC. -/
def firstCount (pdu : Octets) : Nat := bitsAt (pdu.drop 1) 0 32
def bitmapField (pdu : Octets) : Octets := pdu.drop 5
/-- The bits of a bitmap in their order: the first of them has bit position 1. -/
def bitsOf (bitmap : Octets) : List Bool := bitmap.flatMap fun o => (List.range 8).map fun i => o.toNat / 2 ^ (7 - i) % 2 == 1
/-- The COUNT values after `first` whose bit is 1: COUNT = (first + bit position) modulo 2^32. -/
def countsSet (first : Nat) (bitmap : Octets) : List Nat := (bitsOf bitmap).zipIdx.filterMap fun (b, i) => if b then some ((first + i + 1) % 2 ^ 32) else none

/-! ## Reserved and invalid values -/

/-- The PDU has a value that 38.323 reserves: a PDU type from 5 to 7, or an SDU type from 5 to 7. -/
def reservedValue (c : PdcpConfig) (pdu : Octets) : Bool :=
  if isControl c pdu then (controlKind pdu).isNone else (readHeader c c.receiveBits pdu).type.any (5 ≤ ·)
/-- The PDU is too short for the fields that its format has. -/
def tooShort (c : PdcpConfig) (link : Nat) (pdu : Octets) : Bool :=
  if pdu.isEmpty then true else if isControl c pdu then decide (pdu.length < match controlKind pdu with | some .status | some .gapReport => 5 | _ => 1) else
  decide (pdu.length < (readHeader c c.receiveBits pdu).length + c.macLength (c.securityOf link))
def invalidPdu (c : PdcpConfig) (link : Nat) (pdu : Octets) : Bool := reservedValue c pdu || tooShort c link pdu

/-- The PDU with 0 in its reserved bits, which are in the first octet: the bits of value `high` and above, and those below `low`, are not reserved. -/
def withoutReserved (c : PdcpConfig) (bits : Nat) (pdu : Octets) : Octets := match pdu with
  | [] => []
  | o :: r =>
    let (high, low) := if isControl c pdu then (if controlKind pdu == some .udcFeedback then (8, 1) else (16, 1)) else if c.plainSidelink then (32, 16) else match c.bearer with
      | .drb | .mrb => (128, if bits = 12 then 16 else 4)
      | .slDrb => (16, if bits = 12 then 16 else 4)
      | _ => (256, 16)
    (o.toNat / high * high + o.toNat % low).toUInt8 :: r

/-! ## EHC packets (38.323 A.2) -/

/-- An EHC packet, or an EHC feedback packet, for which `first` is a reserved bit. `first`: the F/C field. `rest`: what comes after the CID.
From: 38.323 A.2.1
Also: EHC FH packet, EHC CH packet, F/C, CID -/
structure EhcPacket where
  first : Nat
  cid : Nat
  rest : Octets
deriving DecidableEq

def readEhc (cidBits : Nat) (o : Octets) : Option EhcPacket :=
  if o.length < (cidBits + 1) / 8 then none else some ⟨bitsAt o 0 1, bitsAt o 1 cidBits, o.drop ((cidBits + 1) / 8)⟩

/-- How many octets the 802.1Q TAG fields take, from this place on. A tag begins with the type 0x8100, or 0x88a8 for the outer one of two. -/
def tagsLength : Nat → Octets → Nat
  | 0, _ => 0
  | n + 1, o => match o with
    | a :: b :: _ :: _ :: r => if (a == 0x81 && b == 0x00) || (a == 0x88 && b == 0xa8) then 4 + tagsLength n r else 0
    | _ => 0

/-- The length of the header of an Ethernet packet: DESTINATION ADDRESS, SOURCE ADDRESS, all 802.1Q TAG fields, LENGTH/TYPE. -/
def ethernetHeaderLength (packet : Octets) : Nat := 14 + tagsLength packet.length (packet.drop 12)

/-! ## UDC packets (38.323 B.2) -/

/-- The UDC header, and the UDC data block.
From: 38.323 B.2.1
Also: FU, FR, Checksum, UDC Data Block -/
structure UdcPacket where
  fu : Nat
  fr : Nat
  reserved : Nat
  checksum : Nat
  block : Octets
deriving DecidableEq

def readUdc (o : Octets) : Option UdcPacket := if o.isEmpty then none else some ⟨bitsAt o 0 1, bitsAt o 1 1, bitsAt o 2 2, bitsAt o 4 4, o.drop 1⟩

end FiveG.NrPdcp
