import FiveG.NrRlc.Entity

/-! What NR RLC PDUs look like (38.322 6.2), as the entity that submits them has to write them, and the SN lengths and logical channels that an entity can have. -/
namespace FiveG.NrRlc

/-- A TMD, UMD or AMD PDU submitted to the lower layer. `carried`: the octets of an SDU that it stands for; `none` when it holds nothing of an SDU of the entity.
`isNew`: something of these octets was never submitted before. `overtaken`: the first of the SDUs that arrived before this one and of which something was still never submitted, `[]` if there is none.
From: 38.322 6.1.2
Also: RLC data PDU -/
structure SubmittedData where
  kind : EntityKind
  snBits : Nat := 12
  maxDataField : Nat := 9007
  pdu : Octets
  carried : Option CarriedOctets
  isNew : Bool := true
  overtaken : List Nat := []
deriving DecidableEq

def Beat.submittedData (b : Beat) : Option SubmittedData := b.dataPdu?.map fun p =>
  let c := b.before.config; let t := b.before.tx; let x := b.carried
  { kind := c.kind, snBits := c.sendBits, maxDataField := c.maxDataField, pdu := p, carried := x, isNew := x.any fun y => newOctets t y != 0,
    overtaken := match x.bind (t.sdus.place ·.id), t.sdus.waiting c with | some p, some q => if q < p then ((t.sdus.at_ q).map (·.id)).toList else [] | _, _ => [] }

/-- Only when the SDUs of the entity are known. -/
def Beat.submittedDataKnown (b : Beat) : Option SubmittedData := if b.before.blind then none else b.submittedData

/-- What the PDU holds of the SDU: all, or its first, last or another segment. -/
def SubmittedData.holds (x : SubmittedData) : Option SegmentKind := x.carried.map fun p =>
  if p.isWhole then .whole else if p.first = 0 then .firstSegment else if p.isLast then .lastSegment else .middleSegment

/-- The number of octets of the SDU that it carries. -/
def SubmittedData.size (x : SubmittedData) : Nat := (x.carried.map (·.length)).getD 0
/-- The octets of the SDU that it carries. -/
def SubmittedData.octets (x : SubmittedData) : Octets := (x.carried.map fun p => (p.sdu.drop p.first).take p.length).getD []

def SubmittedData.header (x : SubmittedData) : DataHeader := match x.kind with
  | .am => amdHeader x.snBits x.pdu
  | .umTransmitting => umdHeader x.snBits x.pdu
  | _ => ⟨0, none, none, 0, 0⟩

/-- The Data field: all that follows the header. -/
def SubmittedData.dataField (x : SubmittedData) : Octets := x.pdu.drop x.header.length

def SubmittedData.isUmd (x : SubmittedData) : Bool := x.kind == .umTransmitting
def SubmittedData.isAmd (x : SubmittedData) : Bool := x.kind == .am

/-! ### Headers -/

/-- The header of a UMD PDU with a complete SDU has the SI and R fields only: one octet. -/
abbrev umdCompleteHeader : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.2.3"⟩, ⟨"38.322", "4.2.1.2.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.isUmd = true ∧ x.holds = some .whole
  demands x := x.pdu.length = 1 + x.size
  respected := { kind := .umTransmitting, pdu := [0, 7, 8, 9], carried := some ⟨1, 0, [7, 8, 9], 0, 3⟩ }
  broken := { kind := .umTransmitting, pdu := [0, 5, 7, 8, 9], carried := some ⟨1, 0, [7, 8, 9], 0, 3⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umdCompleteHeader.watch : Watch umdCompleteHeader where read := look (one Beat.submittedData)

/-- With the first segment of an SDU, the header has the SN and no SO. It is byte aligned: one octet with a 6 bit SN, two with a 12 bit SN. -/
abbrev umdFirstSegmentHeader : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.2.3"⟩, ⟨"38.322", "4.2.1.2.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.isUmd = true ∧ x.holds = some .firstSegment
  demands x := x.pdu.length = (if x.snBits = 6 then 1 else 2) + x.size
  respected := { kind := .umTransmitting, snBits := 6, pdu := [0x45, 7, 8], carried := some ⟨1, 5, [7, 8, 9], 0, 2⟩ }
  broken := { kind := .umTransmitting, snBits := 6, pdu := [0x45, 0, 0, 7, 8], carried := some ⟨1, 5, [7, 8, 9], 0, 2⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umdFirstSegmentHeader.watch : Watch umdFirstSegmentHeader where read := look (one Beat.submittedData)

/-- With another segment, the header has the SN, then an SO of 16 bits. -/
abbrev umdLaterSegmentHeader : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.2.3"⟩, ⟨"38.322", "4.2.1.2.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity"]
  applies x := x.isUmd = true ∧ (x.holds = some .middleSegment ∨ x.holds = some .lastSegment)
  demands x := x.pdu.length = (if x.snBits = 6 then 1 else 2) + 2 + x.size
  respected := { kind := .umTransmitting, pdu := [0x80, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .umTransmitting, pdu := [0x80, 5, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def umdLaterSegmentHeader.watch : Watch umdLaterSegmentHeader where read := look (one Beat.submittedData)

/-- With an SDU or its first segment, the header of an AMD PDU has no SO: two octets with a 12 bit SN, three with an 18 bit SN. -/
abbrev amdHeaderWithoutSo : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.2.4"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.isAmd = true ∧ (x.holds = some .whole ∨ x.holds = some .firstSegment)
  demands x := x.pdu.length = (if x.snBits = 12 then 2 else 3) + x.size
  respected := { kind := .am, pdu := [0x80, 5, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩ }
  broken := { kind := .am, pdu := [0x80, 5, 0, 0, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amdHeaderWithoutSo.watch : Watch amdHeaderWithoutSo where read := look (one Beat.submittedData)

/-- With another segment, an SO of 16 bits comes after. -/
abbrev amdHeaderWithSo : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.2.4"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.isAmd = true ∧ (x.holds = some .middleSegment ∨ x.holds = some .lastSegment)
  demands x := x.pdu.length = (if x.snBits = 12 then 2 else 3) + 2 + x.size
  respected := { kind := .am, pdu := [0xa0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, pdu := [0xa0, 5, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amdHeaderWithSo.watch : Watch amdHeaderWithSo where read := look (one Beat.submittedData)

/-! ### Fields -/

/-- The SI field, on two bits: 00 for all the bytes of an SDU, 01 for its first segment, 10 for its last, 11 for one that is neither. -/
abbrev siTellsSegment : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.4"⟩, ⟨"38.322", "4.2.1.2.2"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := (x.isUmd = true ∨ x.isAmd = true) ∧ x.carried ≠ none
  demands x :=
    (x.holds = some .whole → x.header.si = 0) ∧ (x.holds = some .firstSegment → x.header.si = 1) ∧
    (x.holds = some .lastSegment → x.header.si = 2) ∧ (x.holds = some .middleSegment → x.header.si = 3)
  respected := { kind := .am, pdu := [0xa0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, pdu := [0xb0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def siTellsSegment.watch : Watch siTellsSegment where read := look (one Beat.submittedData)

/-- The SO field is the position, in the SDU, of the first byte of the segment; the first byte of the SDU has number 0. -/
abbrev soTellsPosition : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.5"⟩, ⟨"38.322", "4.2.1.2.2"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := (x.isUmd = true ∨ x.isAmd = true) ∧ (x.holds = some .middleSegment ∨ x.holds = some .lastSegment)
  demands x := x.header.so = x.carried.map (·.first)
  respected := { kind := .am, pdu := [0xa0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, pdu := [0xa0, 5, 0, 3, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def soTellsPosition.watch : Watch soTellsPosition where read := look (one Beat.submittedData)

/-- The SN of an AMD PDU is the one of the RLC SDU of which it carries something, a segment or all. -/
abbrev amdSnIsSduSn : Rule SubmittedData where
  sources := [⟨"38.322", "5.2.3.1.1"⟩, ⟨"38.322", "6.2.3.3"⟩, ⟨"38.322", "4.2.1.3.2"⟩, ⟨"38.322", "5.3.2"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.isAmd = true ∧ x.carried ≠ none
  demands x := x.header.sn = x.carried.map (·.sn)
  respected := { kind := .am, pdu := [0xa0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, pdu := [0xa0, 6, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amdSnIsSduSn.watch : Watch amdSnIsSduSn where read := look (one Beat.submittedData)

/-- The first bit of an AMD PDU, D/C, is 1: a data PDU. -/
abbrev amdIsData : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.6"⟩]
  strength := .must
  actors := ["transmitting side of an AM RLC entity"]
  applies x := x.isAmd = true
  demands x := dcField x.pdu = 1
  respected := { kind := .am, pdu := [0xa0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, pdu := [0x20, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def amdIsData.watch : Watch amdIsData where read := look (one Beat.submittedData)

/-- Every R bit of a UMD or AMD PDU is sent as 0. -/
abbrev dataReservedZero : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.8"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := x.isUmd = true ∨ x.isAmd = true
  demands x := x.header.reserved = 0
  respected := { kind := .am, snBits := 18, pdu := [0xa0, 0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  broken := { kind := .am, snBits := 18, pdu := [0xa4, 0, 5, 0, 2, 9], carried := some ⟨1, 5, [7, 8, 9], 2, 1⟩ }
  respected_ok := by decide
  broken_ok := by decide
def dataReservedZero.watch : Watch dataReservedZero where read := look (one Beat.submittedData)

/-! ### Data field -/

/-- The Data field holds one RLC SDU or one RLC SDU segment, its octets in their order from the first, and nothing else. -/
abbrev dataIsOneSduOrSegment : Rule SubmittedData where
  sources := [⟨"38.322", "4.2.1.2.1"⟩, ⟨"38.322", "4.2.1.3.1"⟩, ⟨"38.322", "5.3.2"⟩, ⟨"38.322", "6.2.2.1"⟩, ⟨"38.322", "6.2.3.2"⟩]
  strength := .must
  actors := ["transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := x.isUmd = true ∨ x.isAmd = true
  demands x := x.carried ≠ none ∧ 0 < x.size ∧ x.octets.length = x.size ∧ x.dataField = x.octets
  respected := { kind := .am, pdu := [0xa0, 5, 0, 1, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 1, 2⟩ }
  broken := { kind := .am, pdu := [0xa0, 5, 0, 1, 9, 8], carried := some ⟨1, 5, [7, 8, 9], 1, 2⟩ }
  respected_ok := by decide
  broken_ok := by decide
def dataIsOneSduOrSegment.watch : Watch dataIsOneSduOrSegment where read := look (one Beat.submittedDataKnown)

/-- The Data field is not larger than the maximum size of a PDCP PDU. -/
abbrev dataFieldSize : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.2"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity", "transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies _ := True
  demands x := x.dataField.length ≤ x.maxDataField
  respected := { kind := .am, pdu := [0x80, 5, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩ }
  broken := { kind := .am, maxDataField := 2, pdu := [0x80, 5, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩ }
  respected_ok := by decide
  broken_ok := by decide
def dataFieldSize.watch : Watch dataFieldSize where read := look (one Beat.submittedData)

/-- SDUs and their segments go to the Data field in the order in which the SDUs arrived. Retransmissions, where these octets went there before, are not concerned. -/
abbrev dataInArrivalOrder : Rule SubmittedData where
  sources := [⟨"38.322", "6.2.3.2"⟩]
  strength := .must
  actors := ["transmitting TM RLC entity", "transmitting UM RLC entity", "transmitting side of an AM RLC entity"]
  applies x := x.carried ≠ none ∧ x.isNew = true
  demands x := x.overtaken = []
  respected := { kind := .am, pdu := [0x80, 5, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩ }
  broken := { kind := .am, pdu := [0x80, 5, 7, 8, 9], carried := some ⟨1, 5, [7, 8, 9], 0, 3⟩, overtaken := [0] }
  respected_ok := by decide
  broken_ok := by decide
def dataInArrivalOrder.watch : Watch dataInArrivalOrder where read := look (one Beat.submittedData)

/-! ## STATUS PDUs -/

/-- A STATUS PDU as it is submitted, with the length of its SNs.
From: 38.322 6.2.2.5
Also: STATUS PDU, RLC control PDU -/
structure SubmittedStatus where
  snBits : Nat
  pdu : Octets
deriving DecidableEq

def Beat.submittedStatus (b : Beat) : Option SubmittedStatus := if b.sendsStatus then b.pdu?.map fun p => ⟨b.before.config.receiveBits, p⟩ else none

/-- The first bit of a STATUS PDU, D/C, is 0: a control PDU. -/
abbrev statusIsControl : Rule SubmittedStatus where
  sources := [⟨"38.322", "6.2.2.5"⟩, ⟨"38.322", "6.2.3.6"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := dcField x.pdu = 0
  respected := ⟨12, [0, 9, 0x80, 0, 0x30]⟩
  broken := ⟨12, [0x80, 9, 0x80, 0, 0x30]⟩
  respected_ok := by decide
  broken_ok := by decide
def statusIsControl.watch : Watch statusIsControl where read := look (one Beat.submittedStatus)

/-- The CPT field, the next three bits, is 000. Any control PDU of an AM entity is read here: the STATUS PDU is the one kind that it submits. -/
abbrev statusType : Rule SubmittedStatus where
  sources := [⟨"38.322", "6.2.2.5"⟩, ⟨"38.322", "6.2.3.9"⟩, ⟨"38.322", "4.2.1.3.1"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := cptField x.pdu = 0
  respected := ⟨12, [0, 9, 0x80, 0, 0x30]⟩
  broken := ⟨12, [0x10, 9, 0x80, 0, 0x30]⟩
  respected_ok := by decide
  broken_ok := by decide
def statusType.watch : Watch statusType where read := look (one Beat.submittedStatus)

/-- After ACK_SN and E1 come exactly the fields that the extension bits announce: another set of NACK_SN, E1, E2 and E3 after an E1 of 1, SOstart and SOend for an E2 of 1, a NACK range for an E3 of 1.
None of them is missing, and nothing follows a set, or the ACK_SN, whose E1 is 0. -/
abbrev statusFieldsAnnounced : Rule SubmittedStatus where
  sources := [⟨"38.322", "6.2.2.5"⟩, ⟨"38.322", "6.2.3.11"⟩, ⟨"38.322", "6.2.3.13"⟩, ⟨"38.322", "6.2.3.16"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies _ := True
  demands x := (readStatus x.snBits x.pdu).map (·.extra) = some 0
  respected := ⟨12, [0, 9, 0x80, 0, 0x30]⟩
  broken := ⟨12, [0, 9, 0x80, 0, 0x34]⟩
  respected_ok := by decide
  broken_ok := by decide
def statusFieldsAnnounced.watch : Watch statusFieldsAnnounced where read := look (one Beat.submittedStatus)

/-- Every R bit of a STATUS PDU is sent as 0. -/
abbrev statusReservedZero : Rule SubmittedStatus where
  sources := [⟨"38.322", "6.2.3.8"⟩]
  strength := .must
  actors := ["receiving side of an AM RLC entity"]
  applies x := readStatus x.snBits x.pdu ≠ none
  demands x := ∀ s ∈ readStatus x.snBits x.pdu, ∀ r ∈ s.reserved, r = 0
  respected := ⟨12, [0, 9, 0x80, 0, 0x30]⟩
  broken := ⟨12, [0, 9, 0x80, 0, 0x31]⟩
  respected_ok := by decide
  broken_ok := by decide
def statusReservedZero.watch : Watch statusReservedZero where read := look (one Beat.submittedStatus)

/-! ## Configuration -/

def Beat.configuration (b : Beat) : Option EntityConfig := match b.act with | .configured c => some c | _ => none

/-- A UM entity has an SN of 6 or 12 bits. -/
abbrev umSnLength : Rule EntityConfig where
  sources := [⟨"38.322", "6.2.2.3"⟩, ⟨"38.322", "6.2.3.3"⟩]
  strength := .must
  actors := ["RRC"]
  applies c := c.kind = .umTransmitting ∨ c.kind = .umReceiving
  demands c := (c.kind = .umTransmitting → c.sendBits = 6 ∨ c.sendBits = 12) ∧ (c.kind = .umReceiving → c.receiveBits = 6 ∨ c.receiveBits = 12)
  respected := { kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }
  broken := { kind := .umReceiving, channel := .dtch, receiveBits := 18 }
  respected_ok := by decide
  broken_ok := by decide
def umSnLength.watch : Watch umSnLength where read := look (one Beat.configuration)

/-- An AM entity has an SN of 12 or 18 bits. -/
abbrev amSnLength : Rule EntityConfig where
  sources := [⟨"38.322", "6.2.2.4"⟩, ⟨"38.322", "6.2.3.3"⟩]
  strength := .must
  actors := ["RRC"]
  applies c := c.kind = .am
  demands c := (c.sendBits = 12 ∨ c.sendBits = 18) ∧ (c.receiveBits = 12 ∨ c.receiveBits = 18)
  respected := { kind := .am, channel := .dtch, sendBits := 18, receiveBits := 18 }
  broken := { kind := .am, channel := .dtch, sendBits := 6 }
  respected_ok := by decide
  broken_ok := by decide
def amSnLength.watch : Watch amSnLength where read := look (one Beat.configuration)

/-- For groupcast and broadcast of NR sidelink communication and for SL-SRB4, the SN has 6 bits. -/
abbrev sidelinkSnLength : Rule EntityConfig where
  sources := [⟨"38.322", "6.2.2.3"⟩]
  strength := .must
  actors := ["RRC"]
  applies c := (c.kind = .umTransmitting ∨ c.kind = .umReceiving) ∧ (c.cast = .sidelinkGroupcastOrBroadcast ∨ c.cast = .slSrb4)
  demands c := (c.kind = .umTransmitting → c.sendBits = 6) ∧ (c.kind = .umReceiving → c.receiveBits = 6)
  respected := { kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 6 }
  broken := { kind := .umReceiving, channel := .stch, cast := .slSrb4, receiveBits := 12 }
  respected_ok := by decide
  broken_ok := by decide
def sidelinkSnLength.watch : Watch sidelinkSnLength where read := look (one Beat.configuration)

/-- The logical channels through which a TM entity can be configured to submit and receive: these, and no other. -/
abbrev tmChannels : Rule EntityConfig where
  sources := [⟨"38.322", "4.2.1.1.1"⟩]
  strength := .must
  actors := ["TM RLC entity"]
  applies c := c.kind = .tmTransmitting ∨ c.kind = .tmReceiving
  demands c := c.channel ∈ [LogicalChannel.bcch, .ccch, .pcch, .sbcch]
  respected := { kind := .tmReceiving, channel := .bcch }
  broken := { kind := .tmReceiving, channel := .dtch }
  respected_ok := by decide
  broken_ok := by decide
def tmChannels.watch : Watch tmChannels where read := look (one Beat.configuration)

/-- The same for a UM entity: these channels, and no other. -/
abbrev umChannels : Rule EntityConfig where
  sources := [⟨"38.322", "4.2.1.2.1"⟩]
  strength := .must
  actors := ["UM RLC entity"]
  applies c := c.kind = .umTransmitting ∨ c.kind = .umReceiving
  demands c := c.channel ∈ [LogicalChannel.dtch, .scch, .stch, .mcch, .mtch]
  respected := { kind := .umReceiving, channel := .mtch }
  broken := { kind := .umReceiving, channel := .dcch }
  respected_ok := by decide
  broken_ok := by decide
def umChannels.watch : Watch umChannels where read := look (one Beat.configuration)

/-- The same for an AM entity: these channels, and no other. -/
abbrev amChannels : Rule EntityConfig where
  sources := [⟨"38.322", "4.2.1.3.1"⟩]
  strength := .must
  actors := ["AM RLC entity"]
  applies c := c.kind = .am
  demands c := c.channel ∈ [LogicalChannel.dcch, .dtch, .scch, .stch]
  respected := { kind := .am, channel := .dcch }
  broken := { kind := .am, channel := .ccch }
  respected_ok := by decide
  broken_ok := by decide
def amChannels.watch : Watch amChannels where read := look (one Beat.configuration)

end FiveG.NrRlc
