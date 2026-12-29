import FiveG.Gtpu.Events

/-! The octets of a GTP-U message and of what its extension headers carry, read as the figures of 29.281 5 and 8 and of 38.415 5.5.2 and 6.5.2 lay them out. Nothing is checked here: rules do it. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets bitsAt)

/-! ## The header -/

/-- The eight octets that every GTP-U message begins with, and what follows them. `spare`: bit 4 of the first octet. `length`: what the Length field says.
From: 29.281 5.1
Also: GTP-U header, mandatory part of the GTP header -/
structure GtpHeader where
  version : Nat
  protocolType : Nat
  spare : Nat
  e : Nat
  s : Nat
  pn : Nat
  type : Nat
  length : Nat
  teid : Nat
  rest : Octets
deriving DecidableEq

def readHeader (o : Octets) : Option GtpHeader :=
  if o.length < 8 then none else some ⟨bitsAt o 0 3, bitsAt o 3 1, bitsAt o 4 1, bitsAt o 5 1, bitsAt o 6 1, bitsAt o 7 1, bitsAt o 8 8, bitsAt o 16 16, bitsAt o 32 32, o.drop 8⟩

/-- At least one of the flags E, S and PN is set. -/
def GtpHeader.flagged (h : GtpHeader) : Bool := h.e == 1 || h.s == 1 || h.pn == 1

/-- The Sequence Number, the N-PDU Number and the Next Extension Header Type, as they are written, whatever the flags say.
From: 29.281 5.1 -/
structure OptionalFields where
  sequence : Nat
  npdu : Nat
  next : Nat
deriving DecidableEq
def GtpHeader.fields (h : GtpHeader) : Option OptionalFields := if h.flagged && 4 ≤ h.rest.length then some ⟨bitsAt h.rest 0 16, bitsAt h.rest 16 8, bitsAt h.rest 24 8⟩ else none

/-! ## Extension headers -/

/-- An extension header: its type, which the field before it gives, its length in units of four octets, its content without the length and the next type.
From: 29.281 5.2.1 -/
structure ExtensionHeader where
  type : Nat
  units : Nat
  content : Octets
deriving DecidableEq

/-- The extension headers from this type on, and what follows the last one. `none` when one has the length 0 or goes beyond the message. `fuel` is any number above the number of octets. -/
def readExtensions : Nat → Nat → Octets → Option (List ExtensionHeader × Octets)
  | 0, _, _ => none
  | fuel + 1, type, o => if type = 0 then some ([], o) else
    let n := (o.headD 0).toNat
    if n = 0 || (o.drop (4 * n - 1)).isEmpty then none else
    (readExtensions fuel ((o.drop (4 * n - 1)).headD 0).toNat (o.drop (4 * n))).map fun (l, r) => (⟨type, n, (o.drop 1).take (4 * n - 2)⟩ :: l, r)

/-- A GTP-U message. `extensions`: `none` when they cannot be read to the end. `body`: what follows the header and its extension headers: a T-PDU or information elements.
From: 29.281 5.1, 29.281 5.2.1 -/
structure GtpMessage where
  header : GtpHeader
  fields : Option OptionalFields
  extensions : Option (List ExtensionHeader)
  body : Octets
deriving DecidableEq

def readMessage (o : Octets) : Option GtpMessage := (readHeader o).map fun h =>
  let after := if h.flagged then h.rest.drop 4 else h.rest
  if h.e = 1 then match (h.fields).bind fun f => readExtensions (after.length + 1) f.next after with
    | some (l, body) => ⟨h, h.fields, some l, body⟩
    | none => ⟨h, h.fields, none, []⟩
  else ⟨h, h.fields, some [], after⟩

/-- A message of the version 1 of GTP. -/
def Datagram.message (d : Datagram) : Option GtpMessage := (readMessage d.payload).filter fun m => m.header.version == 1 && m.header.protocolType == 1
def GtpMessage.type (m : GtpMessage) : Nat := m.header.type
def GtpMessage.headers (m : GtpMessage) : List ExtensionHeader := m.extensions.getD []
def GtpMessage.header? (m : GtpMessage) (type : Nat) : Option ExtensionHeader := m.headers.find? (·.type == type)
/-- The Sequence Number, when the S flag says that it means something. -/
def GtpMessage.sequence (m : GtpMessage) : Option Nat := if m.header.s = 1 then m.fields.map (·.sequence) else none

def echoRequestType : Nat := 1
def echoResponseType : Nat := 2
def errorIndicationType : Nat := 26
def supportedHeadersType : Nat := 31
def tunnelStatusType : Nat := 253
def endMarkerType : Nat := 254
def gpduType : Nat := 255
/-- The messages of 29.281 table 6.1-1. -/
def gtpuTypes : List Nat := [1, 2, 26, 31, 253, 254, 255]

/-! ## Information elements -/

/-- An information element. `whole`: all its octets are there.
From: 29.281 8.1 -/
structure GtpElement where
  type : Nat
  value : Octets
  whole : Bool
deriving DecidableEq

/-- How many octets the length of an element takes, and how many its value: `none` for a TV element whose length this specification does not give. The length of the Extension Header Type List takes one octet, the others two. -/
def elementSizes (type : Nat) (r : Octets) : Option (Nat × Nat) :=
  if type = 14 then some (0, 1) else if type = 16 then some (0, 4) else if type < 128 then none
  else if type = 141 then some (1, bitsAt r 0 8) else some (2, bitsAt r 0 16)

/-- The elements in the order of the message. The last one is not `whole` if the message ends before it, or if its size is not known. `fuel` is any number above the number of octets. -/
def readElements : Nat → Octets → List GtpElement
  | 0, _ => []
  | _, [] => []
  | fuel + 1, t :: r => match elementSizes t.toNat r with
    | none => [⟨t.toNat, r, false⟩]
    | some (l, n) => if r.length < l + n then [⟨t.toNat, r.drop l, false⟩] else ⟨t.toNat, (r.drop l).take n, true⟩ :: readElements fuel (r.drop (l + n))

def GtpMessage.elements (m : GtpMessage) : List GtpElement := if m.type = 255 then [] else readElements (m.body.length + 1) m.body
def GtpMessage.element? (m : GtpMessage) (type : Nat) : Option Octets := (m.elements.find? (·.type == type)).map (·.value)

/-- A number written in all these octets. -/
def GtpMessage.teidDataI (m : GtpMessage) : Option Nat := (m.element? 16).map valueOf
def GtpMessage.peerAddress (m : GtpMessage) : Option Octets := m.element? 133
def GtpMessage.typeList (m : GtpMessage) : Option (List Nat) := (m.element? 141).map (·.map (·.toNat))
/-- The SPOC bit of the GTP-U Tunnel Status Information. -/
def GtpMessage.pausesCharging (m : GtpMessage) : Bool := (m.element? 230).any fun v => bitsAt v 7 1 == 1

/-! ## PDU SESSION INFORMATION and PDU SET INFORMATION frames -/

/-- The fields of a frame that take whole octets.
`flagsExtension`: an extension octet of the New IE Flags.
From: 38.415 5.5.2, 38.415 6.5.2 -/
inductive FrameField where
  | ppiOctet
  | dlSendingTimeStamp
  | dlQfiSequenceNumber
  | dlMbsQfiSequenceNumber
  | burstSize
  | timeToNextBurst
  | dlSendingTimeStampRepeated
  | dlReceivedTimeStamp
  | ulSendingTimeStamp
  | dlDelayResult
  | ulDelayResult
  | ulQfiSequenceNumber
  | n3n9DelayResult
  | newFlagsOctet
  | d1Octet
  | ulCongestion
  | dlCongestion
  | ulBitrate
  | dlBitrate
  | pduSetSize
  | flagsExtension
deriving DecidableEq

/-- A PDU SESSION INFORMATION frame. `type`: 0 for DL, 1 for UL. `first`, `second`: the two first octets. `fields`: each field that the indications announce, with its value; `none` when the frame ends before the last of them. `rest`: what follows them: padding, or a future extension.
From: 38.415 5.5.2.1, 38.415 5.5.2.2
Also: DL PDU SESSION INFORMATION, UL PDU SESSION INFORMATION, PDU Session Container -/
structure SessionFrame where
  type : Nat
  first : Nat
  second : Nat
  fields : Option (List (FrameField × Nat))
  rest : Octets
  length : Nat
deriving DecidableEq

/-- Bit `i` of an octet, bit 0 being the least significant. -/
def bitOf (n i : Nat) : Bool := n / 2 ^ i % 2 == 1

/-- Cut the fields, each with its number of octets, one after the other. -/
def cutFields : List (FrameField × Nat) → Octets → Option (List (FrameField × Nat) × Octets)
  | [], o => some ([], o)
  | (f, n) :: r, o => if o.length < n then none else (cutFields r (o.drop n)).map fun (l, e) => ((f, valueOf (o.take n)) :: l, e)

/-- The fields present, with their sizes. `third`: the octet after the two first ones, which has BSSI and TTNBI when PPP is 1. -/
def dlLayout (first second third : Nat) : List (FrameField × Nat) :=
  let ppp := bitOf second 7
  (if ppp then [(.ppiOctet, 1)] else []) ++ (if bitOf first 3 then [(.dlSendingTimeStamp, 8)] else []) ++ (if bitOf first 2 then [(.dlQfiSequenceNumber, 3)] else []) ++ (if bitOf first 1 then [(.dlMbsQfiSequenceNumber, 4)] else [])
    ++ (if ppp && bitOf third 1 then [(.burstSize, 3)] else []) ++ (if ppp && bitOf third 0 then [(.timeToNextBurst, 2)] else [])

/-- Those of the UL frame up to the New IE Flags octet. -/
def ulLayout (first second : Nat) : List (FrameField × Nat) :=
  (if bitOf first 3 then [(.dlSendingTimeStampRepeated, 8), (.dlReceivedTimeStamp, 8), (.ulSendingTimeStamp, 8)] else []) ++ (if bitOf first 2 then [(.dlDelayResult, 4)] else []) ++ (if bitOf first 1 then [(.ulDelayResult, 4)] else [])
    ++ (if bitOf first 0 then [(.ulQfiSequenceNumber, 3)] else []) ++ (if bitOf second 7 then [(.n3n9DelayResult, 4)] else []) ++ (if bitOf second 6 then [(.newFlagsOctet, 1)] else [])
/-- Those that the New IE Flags octet announces. -/
def newLayout (flags : Nat) : List (FrameField × Nat) :=
  (if bitOf flags 0 then [(.d1Octet, 1)] else []) ++ (if bitOf flags 1 then [(.ulCongestion, 2)] else []) ++ (if bitOf flags 2 then [(.dlCongestion, 2)] else []) ++ (if bitOf flags 3 then [(.ulBitrate, 4)] else []) ++ (if bitOf flags 4 then [(.dlBitrate, 4)] else [])

/-- The extension octets of the New IE Flags: another one follows as long as the last bit position is 1. `fuel` is any number above the number of octets. -/
def cutExtensions : Nat → Octets → Option (List (FrameField × Nat) × Octets)
  | 0, _ | _, [] => none
  | fuel + 1, x :: r => if x.toNat < 128 then some ([(.flagsExtension, x.toNat)], r) else (cutExtensions fuel r).map fun (l, r) => ((.flagsExtension, x.toNat) :: l, r)

def readSessionFrame (o : Octets) : Option SessionFrame := match o with
  | a :: b :: r =>
    let a := a.toNat; let b := b.toNat; let type := a / 16
    let cut := if type = 0 then cutFields (dlLayout a b (r.headD 0).toNat) r else if type = 1 then
        (cutFields (ulLayout a b) r).bind fun (l, r) => let flags := ((l.find? (·.1 == .newFlagsOctet)).map (·.2)).getD 0
          (if bitOf flags 7 then cutExtensions (r.length + 1) r else some ([], r)).bind fun (e, r) => (cutFields (newLayout flags) r).map fun (m, r) => (l ++ e ++ m, r)
      else some ([], r)
    some ⟨type, a, b, cut.map (·.1), (cut.map (·.2)).getD [], o.length⟩
  | _ => none

def SessionFrame.field (f : SessionFrame) (x : FrameField) : Option Nat := ((f.fields.getD []).find? (·.1 == x)).map (·.2)
def SessionFrame.downlink (f : SessionFrame) : Bool := f.type == 0
def SessionFrame.uplink (f : SessionFrame) : Bool := f.type == 1
def SessionFrame.qfi (f : SessionFrame) : Nat := f.second % 64
def SessionFrame.qmp (f : SessionFrame) : Bool := bitOf f.first 3
def SessionFrame.rqi (f : SessionFrame) : Bool := f.downlink && bitOf f.second 6
def SessionFrame.ppp (f : SessionFrame) : Bool := f.downlink && bitOf f.second 7
def SessionFrame.ppi (f : SessionFrame) : Option Nat := (f.field .ppiOctet).map (· / 32)
/-- The D1 UL PDCP Delay Result Ind. -/
def SessionFrame.d1 (f : SessionFrame) : Option Bool := (f.field .d1Octet).map (· % 2 == 1)
/-- The bits that the figures call spare, as one number for each group. -/
def SessionFrame.spares (f : SessionFrame) : List Nat := if f.downlink then [f.first % 2] ++ ((f.field .ppiOctet).map (· / 4 % 8)).toList else ((f.field .d1Octet).map (· / 2)).toList

/-- A DL PDU SET INFORMATION frame. `size`: PSSize, which PSSI announces. `whole`: every field is there. `spares`: the spare bits.
From: 38.415 6.5.2.1
Also: DL PDU SET INFORMATION, PDU Set Information Container, PSSN, PSN, PSI, EPDU, EDB, PSSize -/
structure SetFrame where
  type : Nat
  endOfBurst : Bool
  lastOfSet : Bool
  sizeIndicated : Bool
  qfi : Nat
  setNumber : Nat
  importance : Nat
  position : Nat
  size : Option Nat
  spares : List Nat
  whole : Bool
  rest : Octets
  length : Nat
deriving DecidableEq

def readSetFrame (o : Octets) : SetFrame :=
  let indicated := bitsAt o 6 1 == 1; let need := if indicated then 8 else 5
  ⟨bitsAt o 0 4, bitsAt o 4 1 == 1, bitsAt o 5 1 == 1, indicated, bitsAt o 8 6, bitsAt o 14 10, bitsAt o 28 4, bitsAt o 32 8, if indicated then some (bitsAt o 40 24) else none, [bitsAt o 7 1, bitsAt o 24 4], need ≤ o.length, o.drop need, o.length⟩

/-- The PDU Session Container and the PDU Set Information Container of a message, the latter with its type or the one of earlier releases. -/
def GtpMessage.sessionFrame (m : GtpMessage) : Option SessionFrame := (m.header? 0x85).bind fun h => readSessionFrame h.content
def GtpMessage.setFrame (m : GtpMessage) : Option SetFrame := (m.headers.find? fun h => h.type == 0x04 || h.type == 0x86).map fun h => readSetFrame h.content

/-! ## Examples -/

example : (readMessage (gpdu 7 [1, 2] [downlinkContainer 9 true, udpPortHeader 0x1234] (some 5))).map (fun m => ((m.header.teid, m.header.length, m.sequence), (m.headers, m.body))) =
  some ((7, 14, some 5), ([⟨0x85, 1, [0, 73]⟩, ⟨0x40, 1, [0x12, 0x34]⟩], [1, 2])) := by decide +kernel
example : (readMessage (errorIndication 7 [1, 2, 3, 4])).map (fun m => (m.elements, m.teidDataI)) = some ([⟨16, [0, 0, 0, 7], true⟩, ⟨133, [1, 2, 3, 4], true⟩], some 7) := by decide +kernel
example : (readMessage (supportedHeaders [0x85, 0x40])).bind (·.typeList) = some [0x85, 0x40] := by decide +kernel
example : ((readMessage (gpdu 7 [1] [setContainer 5 700 3 2 true false (some 4000)])).bind (·.setFrame)).map (fun f => ((f.qfi, f.setNumber, f.position, f.importance), (f.size, f.lastOfSet, f.endOfBurst, f.whole, f.rest.length))) = some ((5, 700, 3, 2), (some 4000, true, false, true, 2)) := by decide +kernel
example : (readSessionFrame [0x11, 0xc5, 0, 0, 9, 0, 0, 0, 8, 0x0a, 0, 7, 0, 0, 0, 1, 0]).map (fun f => (f.qfi, f.fields, f.rest)) =
  some (5, some [(.ulQfiSequenceNumber, 9), (.n3n9DelayResult, 8), (.newFlagsOctet, 10), (.ulCongestion, 7), (.ulBitrate, 1)], [0]) := by decide +kernel
example : (readSessionFrame [0x10, 0x45, 0x82, 0x01, 0, 7]).map (fun f => (f.fields, f.rest)) = some (some [(.newFlagsOctet, 0x82), (.flagsExtension, 1), (.ulCongestion, 7)], []) := by decide +kernel

end FiveG.Gtpu
