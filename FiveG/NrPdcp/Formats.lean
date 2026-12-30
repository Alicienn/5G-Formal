import FiveG.NrPdcp.Reporting

/-! The formats and the fields of PDCP PDUs, what a receiver does with values that it does not know, and ciphering and integrity protection (38.323 5.8, 5.9, 5.10, 6). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets bitsAt placeIn)

/-! ## Data PDUs -/

/-- The formats of a PDCP Data PDU: for SRBs; for DRBs and MRBs with an SN of 12 or 18 bits; for sidelink DRBs for groupcast and broadcast, SRB0 and SRB4; for sidelink SRB1, SRB2 and SRB3; for sidelink DRBs for unicast with an SN of 12 or 18 bits.
From: 38.323 6.2.2 -/
inductive DataFormat where
  | srb
  | drbShort
  | drbLong
  | sidelinkPlain
  | sidelinkSrb
  | sidelinkDrbShort
  | sidelinkDrbLong
deriving DecidableEq
def PdcpConfig.dataFormat (c : PdcpConfig) : DataFormat := if c.plainSidelink then .sidelinkPlain else match c.bearer with
  | .srb => .srb
  | .drb | .mrb => if c.sendBits = 12 then .drbShort else .drbLong
  | .slDrb => if c.sendBits = 12 then .sidelinkDrbShort else .sidelinkDrbLong
  | _ => .sidelinkSrb

/-- A PDCP Data PDU submitted, with its header as the format lays it out. `length`: of the PDU, in octets. `mac`: the MAC-I has to be there: always for an SRB of Uu, never for MRBs and the plain sidelink format, else when integrity protection is configured. `integrity`: it is configured, for the cell to which the PDU goes. `last`: the last four octets.
`sduLength`: length of the SDU that it carries, when no compression changes it. `type`: what the SDU is. `unprotected`: a SLRB that needs neither integrity nor ciphering protection. `sidelinkDrb`: it is for a sidelink DRB.
From: 38.323 6.2.2, 38.323 6.3 -/
structure WrittenData where
  format : DataFormat
  length : Nat
  header : PdcpHeader
  mac : Bool := false
  integrity : Bool := false
  last : Octets := []
  sduLength : Option Nat := none
  type : Option SduType := none
  unprotected : Bool := false
  sidelinkDrb : Bool := false
deriving DecidableEq
def Moment.writtenData (b : Moment) : List WrittenData := match b.data? with
  | some (l, p) => if !b.before.exists_ then [] else
    let c := b.before.config; let s := c.securityOf l; let told := b.as_.sdu.filter fun _ => b.as_.origin != .copy
    [⟨c.dataFormat, p.length, readHeader c c.sendBits p, c.hasMac s, s.integrity.isSome, macField p, (told.filter fun g => !c.transforms l || g.facts.sdapControl).map (·.sdu.length), told.map (·.facts.type), c.unprotected, c.bearer = .slDrb⟩]
  | none => []

/-- Its fields are all there: the header, and the MAC-I if there is one. -/
def WrittenData.whole (x : WrittenData) : Bool := x.header.length + (if x.mac then 4 else 0) ≤ x.length

/-- A PDCP Data PDU for an SRB has four R bits, a PDCP SN of 12 bits, the Data field and a MAC-I of four octets. -/
abbrev srbFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.1"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .srb
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.srb, 12, ⟨none, none, 0, 5, none, 2⟩, true, false, [0, 0, 0, 0], some 6, some .ip, false, false⟩
  broken := ⟨.srb, 1, ⟨none, none, 0, 5, none, 2⟩, true, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbFormat.watch : Watch srbFormat where read := observe (atOnce Moment.writtenData)

/-- For a DRB or an MRB with an SN of 12 bits, it has a D/C bit, three R bits, the SN, the Data field and, if there is one, the MAC-I. -/
abbrev shortDrbFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.2"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .drbShort
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.drbShort, 12, ⟨some 1, none, 0, 5, none, 2⟩, false, false, [0, 0, 0, 0], some 10, some .ip, false, false⟩
  broken := ⟨.drbShort, 1, ⟨some 1, none, 0, 5, none, 2⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortDrbFormat.watch : Watch shortDrbFormat where read := observe (atOnce Moment.writtenData)

/-- For a DRB or an MRB with an SN of 18 bits, it has a D/C bit, five R bits, the SN, the Data field and, if there is one, the MAC-I. -/
abbrev longDrbFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.3"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .drbLong
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.drbLong, 12, ⟨some 1, none, 0, 5, none, 3⟩, false, false, [0, 0, 0, 0], some 9, some .ip, false, false⟩
  broken := ⟨.drbLong, 1, ⟨some 1, none, 0, 5, none, 3⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longDrbFormat.watch : Watch longDrbFormat where read := observe (atOnce Moment.writtenData)

/-- For a sidelink DRB for groupcast or broadcast, for sidelink SRB0 and SRB4, it has an SDU type of three bits, an R bit, an SN of 12 bits and the Data field. -/
abbrev plainSidelinkFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.4"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .sidelinkPlain
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.sidelinkPlain, 12, ⟨none, some 0, 0, 5, none, 2⟩, false, false, [0, 0, 0, 0], some 10, some .ip, false, false⟩
  broken := ⟨.sidelinkPlain, 1, ⟨none, some 0, 0, 5, none, 2⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plainSidelinkFormat.watch : Watch plainSidelinkFormat where read := observe (atOnce Moment.writtenData)

/-- For sidelink SRB1, SRB2 and SRB3, it has four R bits, an SN of 12 bits, a KNRP-sess ID of 16 bits, the Data field and, if there is one, the MAC-I. -/
abbrev sidelinkSrbFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.5"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩, ⟨"38.323", "6.3.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .sidelinkSrb
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.sidelinkSrb, 12, ⟨none, none, 0, 5, some 9, 4⟩, false, false, [0, 0, 0, 0], some 8, some .ip, false, false⟩
  broken := ⟨.sidelinkSrb, 1, ⟨none, none, 0, 5, some 9, 4⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkSrbFormat.watch : Watch sidelinkSrbFormat where read := observe (atOnce Moment.writtenData)

/-- For a sidelink DRB for unicast with an SN of 12 bits, it has a D/C bit, an SDU type of three bits, the SN, a KNRP-sess ID of 16 bits, the Data field and, if there is one, the MAC-I. -/
abbrev shortSidelinkFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.6"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩, ⟨"38.323", "6.3.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .sidelinkDrbShort
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [0, 0, 0, 0], some 8, some .ip, false, false⟩
  broken := ⟨.sidelinkDrbShort, 1, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortSidelinkFormat.watch : Watch shortSidelinkFormat where read := observe (atOnce Moment.writtenData)

/-- For a sidelink DRB for unicast with an SN of 18 bits, it has a D/C bit, an SDU type of three bits, two R bits, the SN, a KNRP-sess ID of 16 bits, the Data field and, if there is one, the MAC-I. -/
abbrev longSidelinkFormat : Rule WrittenData where
  sources := [⟨"38.323", "6.2.2.7"⟩, ⟨"38.323", "6.2.1"⟩, ⟨"38.323", "6.3.2"⟩, ⟨"38.323", "6.3.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .sidelinkDrbLong
  demands x := x.whole = true ∧ x.header.reserved = 0 ∧ ∀ n ∈ x.sduLength, x.length = x.header.length + n + if x.mac then 4 else 0
  respected := ⟨.sidelinkDrbLong, 12, ⟨some 1, some 0, 0, 5, some 9, 5⟩, false, false, [0, 0, 0, 0], some 7, some .ip, false, false⟩
  broken := ⟨.sidelinkDrbLong, 1, ⟨some 1, some 0, 0, 5, some 9, 5⟩, false, false, [], none, none, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longSidelinkFormat.watch : Watch longSidelinkFormat where read := observe (atOnce Moment.writtenData)

/-- The reserved bits of a PDCP Data PDU are set to 0. -/
abbrev dataReservedBitsZero : Rule WrittenData where
  sources := [⟨"38.323", "6.3.6"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.header.reserved = 0
  respected := ⟨.drbShort, 12, ⟨some 1, none, 0, 5, none, 2⟩, false, false, [], some 10, some .ip, false, false⟩
  broken := ⟨.drbShort, 12, ⟨some 1, none, 1, 5, none, 2⟩, false, false, [], some 10, some .ip, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataReservedBitsZero.watch : Watch dataReservedBitsZero where read := observe (atOnce Moment.writtenData)

/-- For a sidelink DRB, the SDU Type field says what the PDCP SDU is: 0 for IP, 1 for Non-IP, 2 for Ethernet, 3 for Unstructured, 4 for ARP. The other values are reserved. -/
abbrev sduTypeIsRight : Rule WrittenData where
  sources := [⟨"38.323", "6.3.12"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sidelinkDrb = true
  demands x := ∀ t ∈ x.header.type, t < 5 ∧ ∀ s ∈ x.type, t = placeIn SduType.all s
  respected := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 2, 0, 5, some 9, 4⟩, false, false, [], some 8, some .ethernet, false, true⟩
  broken := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [], some 8, some .ethernet, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sduTypeIsRight.watch : Watch sduTypeIsRight where read := observe (atOnce Moment.writtenData)

/-- For a SLRB that does not need integrity and ciphering protection, the UE sets the KNRP-sess ID to 0. -/
abbrev unprotectedHasNoSession : Rule WrittenData where
  sources := [⟨"38.323", "6.3.13"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.unprotected = true
  demands x := ∀ s ∈ x.header.session, s = 0
  respected := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 0, 4⟩, false, false, [], some 8, some .ip, true, true⟩
  broken := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [], some 8, some .ip, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedHasNoSession.watch : Watch unprotectedHasNoSession where read := observe (atOnce Moment.writtenData)

/-- The KNRP-sess ID in a PDCP Data PDU of a SLRB for unicast that needs protection. `expected`: the one of the security context of the link.
From: 38.323 6.3.13, 33.536 5.3.3.1.5.4 -/
structure SessionWritten where
  expected : Nat
  written : Nat
deriving DecidableEq
def Moment.sessionWritten (b : Moment) : List SessionWritten := match b.data? with
  | some (l, _) => let c := b.before.config; if !b.before.exists_ || c.unprotected || c.securityOf l = {} then [] else
    match b.after.session, b.writtenData.head?.bind (·.header.session) with | some n, some s => [⟨n, s⟩] | _, _ => []
  | none => []

/-- For a SLRB that needs integrity or ciphering protection, the KNRP-sess ID field carries the KNRP-sess ID of TS 33.536. -/
abbrev protectedHasSession : Rule SessionWritten where
  sources := [⟨"38.323", "6.3.13"⟩, ⟨"33.536", "5.3.3.1.5.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies _ := True
  demands x := x.written = x.expected
  respected := ⟨77, 77⟩
  broken := ⟨77, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedHasSession.watch : Watch protectedHasSession where read := observe (atOnce Moment.sessionWritten)

/-- The MAC-I field of a PDCP Data PDU submitted, and the message authentication code calculated for it.
From: 38.323 6.3.4, 38.323 5.9 -/
structure MacWritten where
  calculated : Octets
  written : Octets
deriving DecidableEq
def Moment.macWritten (b : Moment) : List MacWritten := match b.data? with
  | some (l, p) => let c := b.before.config; let s := c.securityOf l; if !b.before.exists_ || s.integrity.isNone || !c.hasMac s then [] else b.notes.filterMap fun | .computesMacI o => some ⟨o, macField p⟩ | _ => none
  | none => []

/-- With integrity protection, the MAC-I field carries the message authentication code calculated for the PDU. -/
abbrev macIsCalculated : Rule MacWritten where
  sources := [⟨"38.323", "6.3.4"⟩, ⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies _ := True
  demands x := x.written = x.calculated
  respected := ⟨[1, 2, 3, 4], [1, 2, 3, 4]⟩
  broken := ⟨[1, 2, 3, 4], [1, 2, 3, 5]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macIsCalculated.watch : Watch macIsCalculated where read := observe (atOnce Moment.macWritten)

/-- For an SRB of Uu, the MAC-I field is always present, integrity protection configured or not. -/
abbrev srbAlwaysHasMac : Rule WrittenData where
  sources := [⟨"38.323", "6.3.4"⟩, ⟨"38.323", "6.1.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .srb
  demands x := ∀ n ∈ x.sduLength, x.length = 2 + n + 4
  respected := ⟨.srb, 12, ⟨none, none, 0, 5, none, 2⟩, true, false, [0, 0, 0, 0], some 6, some .ip, false, false⟩
  broken := ⟨.srb, 8, ⟨none, none, 0, 5, none, 2⟩, true, false, [0, 0, 0, 0], some 6, some .ip, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbAlwaysHasMac.watch : Watch srbAlwaysHasMac where read := observe (atOnce Moment.writtenData)

/-- For an SRB of Uu, if integrity protection is not configured, the MAC-I field is padded with bits set to 0. -/
abbrev macPaddedWithZeros : Rule WrittenData where
  sources := [⟨"38.323", "6.3.4"⟩]
  strength := .should
  actors := ["transmitting PDCP entity"]
  applies x := x.format = .srb ∧ x.integrity = false
  demands x := x.last = [0, 0, 0, 0]
  respected := ⟨.srb, 12, ⟨none, none, 0, 5, none, 2⟩, true, false, [0, 0, 0, 0], some 6, some .ip, false, false⟩
  broken := ⟨.srb, 12, ⟨none, none, 0, 5, none, 2⟩, true, false, [0, 0, 0, 1], some 6, some .ip, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macPaddedWithZeros.watch : Watch macPaddedWithZeros where read := observe (atOnce Moment.writtenData)

/-- For sidelink SRB1, SRB2 and SRB3, and for DRBs, sidelink ones for unicast included, the MAC-I field is present when integrity protection is configured. -/
abbrev macWhenConfigured : Rule WrittenData where
  sources := [⟨"38.323", "6.3.4"⟩, ⟨"38.323", "6.1.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format ≠ .srb ∧ x.mac = true ∧ x.integrity = true
  demands x := ∀ n ∈ x.sduLength, x.length = x.header.length + n + 4
  respected := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, true, true, [1, 2, 3, 4], some 4, some .ip, false, true⟩
  broken := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, true, true, [1, 2, 3, 4], some 8, some .ip, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macWhenConfigured.watch : Watch macWhenConfigured where read := observe (atOnce Moment.writtenData)

/-- Otherwise the MAC-I field is absent: without integrity protection, and for MRBs, sidelink groupcast and broadcast, SRB0 and SRB4, which have none. -/
abbrev noMacOtherwise : Rule WrittenData where
  sources := [⟨"38.323", "6.3.4"⟩, ⟨"38.323", "6.2.2.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.format ≠ .srb ∧ x.mac = false
  demands x := ∀ n ∈ x.sduLength, x.length = x.header.length + n
  respected := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [], some 8, some .ip, false, true⟩
  broken := ⟨.sidelinkDrbShort, 12, ⟨some 1, some 0, 0, 5, some 9, 4⟩, false, false, [], some 4, some .ip, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMacOtherwise.watch : Watch noMacOtherwise where read := observe (atOnce Moment.writtenData)

/-- The D/C field of a PDU that the course says carries an SDU, or that it is about, when the format has this field.
From: 38.323 6.3.7
Also: D/C -/
structure DataOrControl where
  carries : Bool
  bit : Nat
deriving DecidableEq
def Moment.dataOrControl (b : Moment) : List DataOrControl := match b.pdu? with
  | some (_, p) => if b.before.config.hasDc && b.before.exists_ then (b.first fun | .carries _ => some ⟨true, bitsAt p 0 1⟩ | _ => none).toList else []
  | none => []

/-- The D/C field is 1 for a PDCP Data PDU, and 0 for a PDCP Control PDU: a PDU that carries an SDU has 1. -/
abbrev dcSaysData : Rule DataOrControl where
  sources := [⟨"38.323", "6.3.7"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.carries = true
  demands x := x.bit = 1
  respected := ⟨true, 1⟩
  broken := ⟨true, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dcSaysData.watch : Watch dcSaysData where read := observe (atOnce Moment.dataOrControl)

/-! ## Control PDUs -/

/-- A PDCP Control PDU submitted. `kind`: `none` for a reserved PDU type. `reserved`: its R bits, as one number: four of them, or the three last ones for UDC feedback. `length`: in octets. `cidOctets`: the length of an EHC feedback packet.
From: 38.323 6.2.3, 38.323 6.3.8 -/
structure WrittenControl where
  bearer : BearerKind
  am : Bool := true
  scope : BearerScope := .unicast
  kind : Option ControlKind
  reserved : Nat := 0
  length : Nat
  cidOctets : Nat := 1
deriving DecidableEq
def Moment.writtenControl (b : Moment) : List WrittenControl := match b.pdu? with
  | some (_, p) => if !b.as_.control || !b.before.exists_ then [] else let c := b.before.config; let k := controlKind p
    [⟨c.bearer, c.am, c.scope, k, if k = some .udcFeedback then bitsAt p 5 3 else bitsAt p 4 4, p.length, (c.ehcCidBits + 1) / 8⟩]
  | none => []
def WrittenControl.isDrb (x : WrittenControl) : Bool := x.bearer == .drb || (x.bearer == .slDrb && x.scope == .unicast)

/-- A PDCP Control PDU for a PDCP status report has D/C, PDU type 0, four R bits, FMC in four octets and a Bitmap that may be empty. It is for UM DRBs, AM DRBs, sidelink ones for unicast included, and AM MRBs. -/
abbrev statusFormat : Rule WrittenControl where
  sources := [⟨"38.323", "6.2.3.1"⟩, ⟨"38.323", "6.1.2"⟩, ⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = some .status
  demands x := (x.isDrb = true ∨ (x.bearer = .mrb ∧ x.am = true)) ∧ 5 ≤ x.length
  respected := { bearer := .drb, kind := some .status, length := 5 }
  broken := { bearer := .drb, kind := some .status, length := 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusFormat.watch : Watch statusFormat where read := observe (atOnce Moment.writtenControl)

/-- One for interspersed ROHC feedback has D/C, PDU type 1, four R bits and one interspersed ROHC feedback, without a PDCP SN. It is for UM DRBs, AM DRBs, sidelink ones for unicast included, UM MRBs and AM MRBs. -/
abbrev rohcFeedbackFormat : Rule WrittenControl where
  sources := [⟨"38.323", "6.2.3.2"⟩, ⟨"38.323", "6.3.11"⟩, ⟨"38.323", "6.1.2"⟩, ⟨"38.323", "6.3.8"⟩, ⟨"38.323", "5.7.6.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = some .rohcFeedback
  demands x := (x.isDrb = true ∨ x.bearer = .mrb) ∧ 2 ≤ x.length
  respected := { bearer := .drb, kind := some .rohcFeedback, length := 3 }
  broken := { bearer := .drb, kind := some .rohcFeedback, length := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcFeedbackFormat.watch : Watch rohcFeedbackFormat where read := observe (atOnce Moment.writtenControl)

/-- One for EHC feedback has D/C, PDU type 2, four R bits and one EHC feedback packet: an R bit and a CID, without a PDCP SN. It is for UM DRBs, AM DRBs, UM MRBs and AM MRBs. -/
abbrev ehcFeedbackFormat : Rule WrittenControl where
  sources := [⟨"38.323", "6.2.3.3"⟩, ⟨"38.323", "A.2.1.2"⟩, ⟨"38.323", "6.1.2"⟩, ⟨"38.323", "6.3.8"⟩, ⟨"38.323", "5.12.6.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = some .ehcFeedback
  demands x := (x.bearer = .drb ∨ x.bearer = .mrb) ∧ x.length = 1 + x.cidOctets
  respected := { bearer := .drb, kind := some .ehcFeedback, length := 2 }
  broken := { bearer := .drb, kind := some .ehcFeedback, length := 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcFeedbackFormat.watch : Watch ehcFeedbackFormat where read := observe (atOnce Moment.writtenControl)

/-- One for UDC feedback is one octet: D/C, PDU type 3, the FE bit and three R bits. It is for AM DRBs. -/
abbrev udcFeedbackFormat : Rule WrittenControl where
  sources := [⟨"38.323", "6.2.3.4"⟩, ⟨"38.323", "6.3.14"⟩, ⟨"38.323", "6.1.2"⟩, ⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = some .udcFeedback
  demands x := x.bearer = .drb ∧ x.am = true ∧ x.length = 1
  respected := { bearer := .drb, kind := some .udcFeedback, length := 1 }
  broken := { bearer := .drb, kind := some .udcFeedback, length := 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcFeedbackFormat.watch : Watch udcFeedbackFormat where read := observe (atOnce Moment.writtenControl)

/-- One for a PDCP SN gap report has D/C, PDU type 4, four R bits, FDC in four octets and a Discard Bitmap that may be empty. It is for UM DRBs and AM DRBs. -/
abbrev gapReportFormat : Rule WrittenControl where
  sources := [⟨"38.323", "6.2.3.5"⟩, ⟨"38.323", "6.3.15"⟩, ⟨"38.323", "6.3.16"⟩, ⟨"38.323", "6.1.2"⟩, ⟨"38.323", "6.3.8"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind = some .gapReport
  demands x := x.bearer = .drb ∧ 5 ≤ x.length
  respected := { bearer := .drb, kind := some .gapReport, length := 6 }
  broken := { bearer := .drb, kind := some .gapReport, length := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapReportFormat.watch : Watch gapReportFormat where read := observe (atOnce Moment.writtenControl)

/-- The PDU type is one of the five that are defined: the values from 5 to 7 are reserved. -/
abbrev controlTypeNotReserved : Rule WrittenControl where
  sources := [⟨"38.323", "6.3.8"⟩, ⟨"38.323", "6.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies _ := True
  demands x := x.kind ≠ none
  respected := { bearer := .drb, kind := some .status, length := 5 }
  broken := { bearer := .drb, kind := none, length := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlTypeNotReserved.watch : Watch controlTypeNotReserved where read := observe (atOnce Moment.writtenControl)

/-- The reserved bits of a PDCP Control PDU are set to 0. -/
abbrev controlReservedBitsZero : Rule WrittenControl where
  sources := [⟨"38.323", "6.3.6"⟩, ⟨"38.323", "6.2.3.1"⟩, ⟨"38.323", "6.2.3.2"⟩, ⟨"38.323", "6.2.3.3"⟩, ⟨"38.323", "6.2.3.4"⟩, ⟨"38.323", "6.2.3.5"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.kind ≠ none
  demands x := x.reserved = 0
  respected := { bearer := .drb, kind := some .status, length := 5 }
  broken := { bearer := .drb, kind := some .status, reserved := 1, length := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlReservedBitsZero.watch : Watch controlReservedBitsZero where read := observe (atOnce Moment.writtenControl)

/-! ## What a receiver does with them -/

/-- A PDCP PDU received, for what is reserved or invalid in it. `reserved`: it has a reserved PDU type or SDU type. `short`: it is too short for its fields. `session`: its KNRP-sess ID is not a valid value. `bits`: some of its R bits are 1. `judged`: everything else in it is fine, and it is a Data PDU that has to be stored, or a Control PDU of a kind that the entity uses. The R bits are those of the PDCP header and, in the uplink with UDC, those of the UDC header.
`discarded`: the entity discards it. `acts`: it does something because of it, as storing or delivering an SDU, or giving a feedback to a protocol.
From: 38.323 5.10, 38.323 6.3.6 -/
structure OddPdu where
  reserved : Bool := false
  short : Bool := false
  session : Bool := false
  bits : Bool := false
  judged : Bool := false
  discarded : Bool := false
  acts : Bool := false
deriving DecidableEq
/-- The least that can be seen of an effect. -/
def Moment.actsOnPdu (b : Moment) : Bool := b.notes.any fun | .delivers _ | .stores | .starts | .stops | .determines _ | .givesFeedback _ _ true | .resets _ true | .considersDelivered (_ :: _) | .considersDiscarded (_ :: _) => true | _ => false
/-- Control PDUs of this kind are for this entity: status reports for an AM DRB, SN gap reports for a DRB, and the feedback of the protocols that it uses. -/
def PdcpConfig.heedsControl (c : PdcpConfig) : ControlKind → Bool
  | .status => c.amDrb
  | .gapReport => c.bearer == .drb
  | .rohcFeedback => c.rohcSend.isSome || (c.daps && c.targetRohcSend.isSome)
  | .ehcFeedback => c.ehcSend
  | .udcFeedback => c.compressesUdc
/-- The R bits of the UDC header of a PDU received are not 0. -/
def PdcpConfig.oddUdc (c : PdcpConfig) (link : Nat) (pdu : Octets) : Bool :=
  let data := dataField (readHeader c c.receiveBits pdu) (c.macLength (c.securityOf link)) pdu
  !c.atUe && c.udc.isSome && !isControl c pdu && !isSdapControl c false data && (readUdc (data.drop (sdapLength c false data))).any (·.reserved != 0)
def Moment.oddPdus (b : Moment) : List OddPdu := match b.act with
  | .receives l p => if !b.before.canReceive then [] else let c := b.before.config
    let x : OddPdu := { reserved := reservedValue c p, short := tooShort c l p, session := b.notes.contains .sessionUnknown, bits := withoutReserved c c.receiveBits p != p || c.oddUdc l p, judged := if isControl c p then (controlKind p).any c.heedsControl else b.reception.any fun d => !d.fails && !d.old, discarded := b.notes.contains .discards, acts := b.actsOnPdu }
    if x.reserved || x.short || x.session || x.bits then [x] else []
  | _ => []

/-- When a PDCP PDU that contains reserved values is received, the receiving PDCP entity discards it. -/
abbrev discardsReservedValues : Rule OddPdu where
  sources := [⟨"38.323", "5.10"⟩, ⟨"38.323", "6.3.8"⟩, ⟨"38.323", "6.3.12"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.reserved = true
  demands x := x.acts = false
  respected := { reserved := true, discarded := true }
  broken := { reserved := true, acts := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsReservedValues.watch : Watch discardsReservedValues where read := observe (atOnce Moment.oddPdus)

/-- When a PDCP PDU that contains invalid values is received, too short for its fields or, in the sidelink for unicast, with an invalid KNRP-sess ID, the receiving PDCP entity discards it. -/
abbrev discardsInvalidValues : Rule OddPdu where
  sources := [⟨"38.323", "5.10"⟩, ⟨"38.323", "6.3.13"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.short = true ∨ x.session = true
  demands x := x.acts = false
  respected := { session := true, discarded := true }
  broken := { session := true, acts := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsInvalidValues.watch : Watch discardsInvalidValues where read := observe (atOnce Moment.oddPdus)

/-- Reserved bits are ignored by the receiver: those of a Data PDU, of a Control PDU or of the UDC header are no reason to discard the PDU. -/
abbrev ignoresReservedBits : Rule OddPdu where
  sources := [⟨"38.323", "6.3.6"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.bits = true ∧ x.reserved = false ∧ x.short = false ∧ x.session = false ∧ x.judged = true
  demands x := x.discarded = false
  respected := { bits := true, judged := true, acts := true }
  broken := { bits := true, judged := true, discarded := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReservedBits.watch : Watch ignoresReservedBits where read := observe (atOnce Moment.oddPdus)

/-! ## Ciphering and integrity protection -/

/-- How ciphering or integrity protection is applied to a PDU submitted or, reversed, to one received. `sending`: which of the two. `link`: the PDU goes to the target cell (DAPS) or not, so `configured` is the algorithm and key of the right cell. `active`: the function is activated, not suspended. `control`: a PDCP Control PDU.
`command`: it carries a Direct Security Mode Command message. `same`: it is a PDU that was submitted before, already protected: a copy for another link, or for a data recovery. `sn`: its SN. `count`: the COUNT associated with its SDU, or RCVD_COUNT, when it is known. `length`, `header`, `sdap`, `mac`: the octets of the PDU, of its header, of what comes first in the Data field and is not ciphered (the SDAP header or an SDAP Control PDU), and of the MAC-I. `rekeyed`: for a sidelink bearer, the entity was re-established. `use`: what goes into the algorithm; `none`: it is not applied.
From: 38.323 5.8, 38.323 5.9 -/
structure SecurityApplied where
  config : PdcpConfig
  step : PdcpStep
  sending : Bool := true
  configured : Option KeyedAlgorithm := some ⟨1, 1⟩
  active : Bool := true
  control : Bool := false
  command : Bool := false
  same : Bool := false
  sn : Nat := 5
  count : Option Nat := some 5
  length : Nat := 12
  header : Nat := 2
  sdap : Nat := 0
  mac : Nat := 0
  rekeyed : Bool := false
  use : Option SecurityUse
deriving DecidableEq

def Moment.securityApplied (b : Moment) : List SecurityApplied :=
  let make (sending : Bool) (l : Nat) (p : Octets) : List SecurityApplied := b.notes.filterMap fun
    | .protects s u => if s ≠ .ciphering ∧ s ≠ .integrity then none else
      let c := b.before.config; let e := b.before; let k := c.securityOf l; let bits := if sending then c.sendBits else c.receiveBits; let h := readHeader c bits p; let mac := c.macLength k
      some { config := c, step := s, sending := sending, configured := if s = .ciphering then k.ciphering else k.integrity, active := if s = .ciphering then e.ciphering || b.after.ciphering else e.integrity || b.after.integrity, control := isControl c p,
             command := sending && b.as_.sdu.any (·.facts.securityCommand), same := sending && (b.as_.origin = .copy || (b.as_.origin = .again && b.before.tx.why = .recovery)), sn := h.sn, count := if sending then b.as_.sdu.bind fun g => (b.after.tx.find g.id).bind (·.count) else b.reception.bind fun d => if d.count < 0 then none else some d.count.toNat,
             length := p.length, header := h.length, sdap := sdapLength c sending (dataField h mac p), mac := mac, rekeyed := e.rekeyed && c.bearer.isSidelink, use := u }
    | _ => none
  match b.act with
  | .submits l p => make true l p
  | .receives l p => if invalidPdu b.before.config l p || !b.before.canReceive then [] else make false l p
  | _ => []

/-- Neither function is for these bearers: MRBs, sidelink SRB4, and sidelink DRBs for groupcast and broadcast, because both functions are activated for a PC5 unicast link. -/
def SecurityApplied.never (x : SecurityApplied) : Bool := x.config.bearer == .mrb || x.config.bearer == .slSrb4 || (x.config.bearer == .slDrb && x.config.scope != .unicast)
/-- It is applied, to a PDU to which it can be. When it is applied to another, another rule says so. -/
def SecurityApplied.applied (x : SecurityApplied) : Bool :=
  x.use.isSome && !x.control && !x.never && x.active && x.configured.isSome && x.config.bearer != .slSrb0 && (x.step == .integrity || !(x.command && x.config.bearer.isSidelink))
/-- Its function has to be applied to the PDU. Ciphering is not activated for sidelink SRB0, nor applied to a Direct Security Mode Command message; in the sidelink, both are for PC5 unicast links. A PDU received on sidelink SRB1 may carry this message, and the course does not say so: its deciphering is not judged. -/
def SecurityApplied.needed (x : SecurityApplied) : Bool :=
  !x.control && !x.same && !x.never && !x.config.plainSidelink && x.active && x.configured.isSome && (x.step == .integrity || !x.command && (x.sending || x.config.bearer != .slSrb1))

/-- When security is activated and not suspended, ciphering or deciphering is applied to all PDCP Data PDUs of the bearer; not, in the sidelink, to one that carries a Direct Security Mode Command message. -/
abbrev cipheringApplied : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.needed = true
  demands x := x.use ≠ none
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cipheringApplied.watch : Watch cipheringApplied where read := observe (atOnce Moment.securityApplied)

/-- When security is activated and not suspended, integrity protection or verification is applied to all PDCP Data PDUs of SRBs, of sidelink SRB1, SRB2 and SRB3, and of the DRBs for which it is configured. -/
abbrev integrityApplied : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "4.4"⟩, ⟨"38.323", "5.2.2.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.needed = true
  demands x := x.use ≠ none
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, use := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityApplied.watch : Watch integrityApplied where read := observe (atOnce Moment.securityApplied)

/-- Ciphering is not applicable to PDCP Control PDUs. -/
abbrev controlNotCiphered : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.7.6.1"⟩, ⟨"38.323", "5.7.6.2"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.12.6.1"⟩, ⟨"38.323", "5.12.6.2"⟩, ⟨"38.323", "5.14.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.control = true
  demands x := x.use = none
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, control := true, use := none }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, control := true, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlNotCiphered.watch : Watch controlNotCiphered where read := observe (atOnce Moment.securityApplied)

/-- Integrity protection is not applicable to PDCP Control PDUs. -/
abbrev controlNotProtected : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.12.6.1"⟩, ⟨"38.323", "5.12.6.2"⟩, ⟨"38.323", "5.14.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.control = true
  demands x := x.use = none
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, control := true, use := none }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, control := true, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlNotProtected.watch : Watch controlNotProtected where read := observe (atOnce Moment.securityApplied)

/-- Ciphering and deciphering are not applied to MRBs and sidelink SRB4, nor to sidelink DRBs for groupcast and broadcast: in the sidelink, ciphering is activated for a PC5 unicast link. -/
abbrev someBearersNotCiphered : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.never = true
  demands x := x.use = none
  respected := { config := { bearer := .mrb }, step := .ciphering, use := none }
  broken := { config := { bearer := .mrb }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someBearersNotCiphered.watch : Watch someBearersNotCiphered where read := observe (atOnce Moment.securityApplied)

/-- Integrity protection and verification are not applied to MRBs and sidelink SRB4, nor to sidelink DRBs for groupcast and broadcast: they are for sidelink DRBs for unicast. -/
abbrev someBearersNotProtected : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.never = true
  demands x := x.use = none
  respected := { config := { bearer := .mrb }, step := .integrity, use := none }
  broken := { config := { bearer := .mrb }, step := .integrity, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someBearersNotProtected.watch : Watch someBearersNotProtected where read := observe (atOnce Moment.securityApplied)

/-- In the sidelink, the ciphering function is not activated for SL-SRB0. -/
abbrev sidelinkSrb0NotCiphered : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.config.bearer = .slSrb0
  demands x := x.use = none
  respected := { config := { bearer := .slSrb0 }, step := .ciphering, use := none }
  broken := { config := { bearer := .slSrb0 }, step := .ciphering, use := some ⟨⟨1, 1⟩, .nrpek, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkSrb0NotCiphered.watch : Watch sidelinkSrb0NotCiphered where read := observe (atOnce Moment.securityApplied)

/-- Integrity protection is applied to sidelink SRB1, SRB2 and SRB3: not to sidelink SRB0, whose PDCP Data PDU has no MAC-I. -/
abbrev sidelinkSrb0NotProtected : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩, ⟨"38.323", "6.2.2.4"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.config.bearer = .slSrb0
  demands x := x.use = none
  respected := { config := { bearer := .slSrb0 }, step := .integrity, use := none }
  broken := { config := { bearer := .slSrb0 }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 0, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkSrb0NotProtected.watch : Watch sidelinkSrb0NotProtected where read := observe (atOnce Moment.securityApplied)

/-- In the sidelink, a PDCP Data PDU that carries a Direct Security Mode Command message is not ciphered. -/
abbrev securityCommandNotCiphered : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"33.536", "5.3.3.1.5.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.command = true ∧ x.config.bearer.isSidelink = true
  demands x := x.use = none
  respected := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .ciphering, command := true, use := none }
  broken := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .ciphering, command := true, use := some ⟨⟨1, 1⟩, .nrpek, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCommandNotCiphered.watch : Watch securityCommandNotCiphered where read := observe (atOnce Moment.securityApplied)

/-- Neither function is applied when it is not configured, or when upper layers have not activated it or have suspended it. -/
abbrev notAppliedWhenInactive : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.active = false ∨ x.configured = none
  demands x := x.use = none
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, active := false, use := none }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, active := false, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notAppliedWhenInactive.watch : Watch notAppliedWhenInactive where read := observe (atOnce Moment.securityApplied)

/-- The algorithm and the key are those that upper layers configured, at the last re-establishment if there was one; for a DAPS bearer, those configured for the cell to or from which the PDU goes. After a re-establishment of a sidelink bearer, the UE determines when to change the key, so the rule leaves this case out. -/
abbrev usesConfiguredAlgorithm : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.rekeyed = false
  demands x := x.use.map (·.algorithm) = x.configured
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, configured := some ⟨1, 2⟩, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesConfiguredAlgorithm.watch : Watch usesConfiguredAlgorithm where read := observe (atOnce Moment.securityApplied)

/-- The COUNT that goes into the algorithm is the one associated with the PDU: its last bits are the SN of the PDU. It is the one of the SDU, compressed or not, also when the SDU is submitted again after a re-establishment or for uplink data switching. -/
abbrev usesCount : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"38.323", "5.2.1"⟩, ⟨"38.323", "5.2.2.1"⟩, ⟨"38.323", "6.3.5"⟩, ⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.13"⟩, ⟨"38.323", "5.7.4"⟩, ⟨"38.323", "5.12.4"⟩, ⟨"38.323", "5.14.4"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true
  demands x := ∀ u ∈ x.use, u.count % 2 ^ (if x.sending then x.config.sendBits else x.config.receiveBits) = x.sn ∧ ∀ n ∈ x.count, u.count = n
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 4101, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesCount.watch : Watch usesCount where read := observe (atOnce Moment.securityApplied)

/-- For downlink and uplink, BEARER is the RB identity minus 1. -/
abbrev uuBearerInput : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = false
  demands x := ∀ u ∈ x.use, u.bearer = x.config.identity - 1
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 1, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuBearerInput.watch : Watch uuBearerInput where read := observe (atOnce Moment.securityApplied)

/-- For downlink and uplink, DIRECTION is 0 for uplink and 1 for downlink. -/
abbrev uuDirection : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"33.501", "D.2.1.1"⟩, ⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = false
  demands x := ∀ u ∈ x.use, u.direction = if x.config.atUe = x.sending then 0 else 1
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 1, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuDirection.watch : Watch uuDirection where read := observe (atOnce Moment.securityApplied)

/-- For downlink and uplink, KRRCenc is the ciphering key for the control plane and KUPenc that for the user plane. -/
abbrev uuCipheringKeys : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.applied = true ∧ x.config.bearer.isSidelink = false
  demands x := ∀ u ∈ x.use, u.name = if x.config.bearer = .srb then .rrcEnc else .upEnc
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, use := some ⟨⟨1, 1⟩, .rrcEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuCipheringKeys.watch : Watch uuCipheringKeys where read := observe (atOnce Moment.securityApplied)

/-- For downlink and uplink, KRRCint is the integrity protection key for the control plane and KUPint that for the user plane. -/
abbrev uuIntegrityKeys : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.applied = true ∧ x.config.bearer.isSidelink = false
  demands x := ∀ u ∈ x.use, u.name = if x.config.bearer = .srb then .rrcInt else .upInt
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, use := some ⟨⟨1, 1⟩, .rrcInt, 5, 0, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uuIntegrityKeys.watch : Watch uuIntegrityKeys where read := observe (atOnce Moment.securityApplied)

/-- For NR sidelink communication, BEARER is the 5 least significant bits of the LCID associated with the PDCP entity. -/
abbrev sidelinkBearerInput : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"33.536", "5.3.3.1.5.2"⟩, ⟨"33.536", "5.3.3.1.5.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = true ∧ x.config.relay ≠ .u2u
  demands x := ∀ u ∈ x.use, u.bearer = x.config.identity % 32
  respected := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 5, 1, 0, 12⟩ }
  broken := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 37, 1, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkBearerInput.watch : Watch sidelinkBearerInput where read := observe (atOnce Moment.securityApplied)

/-- What is said of sidelink SRB1, SRB2 and SRB3 for L2 U2U relay: 1, 2 or 3. -/
def BearerKind.sidelinkNumber : BearerKind → Option Nat
  | .slSrb1 => some 1
  | .slSrb2 => some 2
  | .slSrb3 => some 3
  | _ => none

/-- For L2 U2U relay communication, BEARER is 1, 2 or 3 for sidelink SRB1, SRB2 or SRB3, and the 5 least significant bits of slrb-PC5-ConfigIndex for a sidelink DRB. -/
abbrev u2uBearerInput : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = true ∧ x.config.relay = .u2u ∧ (x.config.bearer = .slDrb ∨ x.config.bearer.sidelinkNumber ≠ none)
  demands x := ∀ u ∈ x.use, u.bearer = (x.config.bearer.sidelinkNumber).getD (x.config.pc5Index % 32)
  respected := { config := { bearer := .slDrb, relay := .u2u, pc5Index := 35 }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 3, 0, 0, 12⟩ }
  broken := { config := { bearer := .slDrb, relay := .u2u, pc5Index := 35 }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 35, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def u2uBearerInput.watch : Watch u2uBearerInput where read := observe (atOnce Moment.securityApplied)

/-- For a PC5 unicast link, DIRECTION is 1 for the signalling that the UE that sent the Direct Security Mode Command transmits, and 0 otherwise: for the signalling of the other UE, and for the sidelink DRBs. -/
abbrev sidelinkDirection : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"33.536", "5.3.3.1.5.2"⟩, ⟨"33.536", "5.3.3.1.5.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = true
  demands x := ∀ u ∈ x.use, u.direction = if x.config.bearer.isSrb = true ∧ x.config.sentSecurityCommand = x.sending then 1 else 0
  respected := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 5, 1, 0, 12⟩ }
  broken := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 5, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkDirection.watch : Watch sidelinkDirection where read := observe (atOnce Moment.securityApplied)

/-- For NR sidelink communication, the key is NRPEK for ciphering and NRPIK for integrity protection. -/
abbrev sidelinkKeys : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "5.9"⟩, ⟨"33.536", "5.3.3.1.5.2"⟩, ⟨"33.536", "5.3.3.1.5.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.applied = true ∧ x.config.bearer.isSidelink = true
  demands x := ∀ u ∈ x.use, u.name = if x.step = .ciphering then .nrpek else .nrpik
  respected := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .nrpik, 5, 5, 1, 0, 12⟩ }
  broken := { config := { bearer := .slSrb1, identity := 37, sentSecurityCommand := true }, step := .integrity, use := some ⟨⟨1, 1⟩, .upInt, 5, 5, 1, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkKeys.watch : Watch sidelinkKeys where read := observe (atOnce Moment.securityApplied)

/-- What is ciphered is the data part of the PDU and the MAC-I, except the SDAP header and an SDAP Control PDU: from after them to the end of the PDU. -/
abbrev ciphersData : Rule SecurityApplied where
  sources := [⟨"38.323", "5.8"⟩, ⟨"38.323", "6.3.3"⟩, ⟨"38.323", "6.3.4"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .ciphering ∧ x.control = false ∧ x.applied = true
  demands x := ∀ u ∈ x.use, u.first = x.header + x.sdap ∧ u.stop = x.length
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, sdap := 1, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 3, 12⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .ciphering, sdap := 1, use := some ⟨⟨1, 1⟩, .upEnc, 5, 0, 0, 2, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ciphersData.watch : Watch ciphersData where read := observe (atOnce Moment.securityApplied)

/-- Integrity protection covers the PDU header and the data part of the PDU before ciphering, the SDAP header included: all but the MAC-I. -/
abbrev protectsHeaderAndData : Rule SecurityApplied where
  sources := [⟨"38.323", "5.9"⟩, ⟨"38.323", "6.3.3"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.step = .integrity ∧ x.control = false ∧ x.applied = true
  demands x := ∀ u ∈ x.use, u.first = 0 ∧ u.stop = x.length - x.mac
  respected := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, mac := 4, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 8⟩ }
  broken := { config := { bearer := .drb, security := ⟨some ⟨1, 1⟩, some ⟨1, 1⟩⟩ }, step := .integrity, mac := 4, use := some ⟨⟨1, 1⟩, .upInt, 5, 0, 0, 0, 12⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectsHeaderAndData.watch : Watch protectsHeaderAndData where read := observe (atOnce Moment.securityApplied)

/-- The verification of the integrity of a PDCP Data PDU received. `mac`: its MAC-I. `xMac`: the X-MAC calculated.
From: 38.323 5.9 -/
structure IntegrityVerdict where
  mac : Octets
  xMac : Octets
  success : Bool
deriving DecidableEq
def Moment.integrityVerdicts (b : Moment) : List IntegrityVerdict := match b.act with
  | .receives l p => if invalidPdu b.before.config l p || isControl b.before.config p then [] else
    match b.first (fun | .computesXMac x => some x | _ => none), b.first fun | .verified x => some x | _ => none with
    | some x, some v => [⟨macField p, x, v⟩]
    | _, _ => []
  | _ => []

/-- The integrity of a PDCP Data PDU is verified by calculating the X-MAC: it is verified successfully if the X-MAC corresponds to the received MAC-I, and only then. -/
abbrev verificationComparesMac : Rule IntegrityVerdict where
  sources := [⟨"38.323", "5.9"⟩, ⟨"38.323", "6.3.4"⟩]
  strength := .must
  actors := ["UE", "PDCP entity"]
  applies _ := True
  demands x := x.success = decide (x.xMac = x.mac)
  respected := ⟨[1, 2, 3, 4], [1, 2, 3, 4], true⟩
  broken := ⟨[1, 2, 3, 4], [1, 2, 3, 5], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verificationComparesMac.watch : Watch verificationComparesMac where read := observe (atOnce Moment.integrityVerdicts)

end FiveG.NrPdcp
