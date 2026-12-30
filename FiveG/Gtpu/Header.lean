import FiveG.Gtpu.Node

/-! The GTP-U header (29.281 5.1), the ports of messages (4.4.2) and the ways of 29.060 that GTP-U keeps or leaves (1, 4.5, 4.6, 6.2, 9, 10). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-! ## What is sent -/

/-- A GTP-U message that a node sends. `extensions`: the types of its extension headers, `none` when they cannot be read to the end.
From: 29.281 5.1, 29.281 4.4.2
Differs: FiveG.Ngap.SentMessage, a message of another protocol, with other contents -/
structure SentMessage where
  kind : GtpNodeKind
  targetPort : Nat
  header : GtpHeader
  fields : Option OptionalFields
  extensions : Option (List Nat)
deriving DecidableEq
def messagesSent (s : GtpuStep) : List SentMessage := s.anySent.map fun x => ⟨s.before.config.kind, x.datagram.targetPort, x.message.header, x.message.fields, x.message.extensions.map (·.map (·.type))⟩
/-- What a UPF sends with these octets. -/
def sentAs (o : Octets) (port : Nat := 2152) (kind : GtpNodeKind := .upf) : SentMessage := match readMessage o with
  | some m => ⟨kind, port, m.header, m.fields, m.extensions.map (·.map (·.type))⟩
  | none => ⟨kind, port, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩, none, none⟩

/-- The version of a GTP-U message is 1: there is no fallback to GTPv0-U. -/
abbrev versionIsOne : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩, ⟨"29.281", "1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.header.version = 1
  respected := sentAs (echoRequest 5)
  broken := sentAs (0x12 :: (echoRequest 5).drop 1)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def versionIsOne.watch : Watch versionIsOne where read := observe messagesSent

/-- The Protocol Type is 1, for GTP. -/
abbrev protocolTypeIsOne : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.header.protocolType = 1
  respected := sentAs (echoRequest 5)
  broken := sentAs (0x22 :: (echoRequest 5).drop 1)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protocolTypeIsOne.watch : Watch protocolTypeIsOne where read := observe messagesSent

/-- The spare bit of the first octet is sent as 0. -/
abbrev spareBitIsZero : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.header.spare = 0
  respected := sentAs (echoRequest 5)
  broken := sentAs (0x3a :: (echoRequest 5).drop 1)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareBitIsZero.watch : Watch spareBitIsZero where read := observe messagesSent

/-- The Message Type is one of those of GTP-U: Echo Request, Echo Response, Error Indication, Supported Extension Headers Notification, Tunnel Status, End Marker, G-PDU. -/
abbrev typeIsOfGtpu : Rule SentMessage where
  sources := [⟨"29.281", "6.1"⟩, ⟨"29.281", "5.1"⟩, ⟨"29.281", "7.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.header.type ∈ [1, 2, 26, 31, 253, 254, 255]
  respected := sentAs (echoRequest 5)
  broken := sentAs (gtpMessage 16 0 [] (some 5))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeIsOfGtpu.watch : Watch typeIsOfGtpu where read := observe messagesSent

/-- In an Echo Request, an Echo Response, an Error Indication and a Supported Extension Headers Notification, the S flag is 1. -/
abbrev numberedMessages : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.type ∈ [1, 2, 26, 31]
  demands x := x.header.s = 1
  respected := sentAs (echoRequest 5)
  broken := sentAs (gtpMessage 1 0 [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberedMessages.watch : Watch numberedMessages where read := observe messagesSent

/-- In an End Marker and in a Tunnel Status, the S flag is 0. -/
abbrev unnumberedMessages : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.type ∈ [254, 253]
  demands x := x.header.s = 0
  respected := sentAs (endMarkerMessage 7)
  broken := sentAs (gtpMessage 254 7 [] (some 5))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unnumberedMessages.watch : Watch unnumberedMessages where read := observe messagesSent

/-- The Length field counts the octets that follow the first 8, with the Sequence Number, the N-PDU Number and the extension headers. -/
abbrev lengthCountsTheRest : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.header.length = x.header.rest.length
  respected := sentAs (echoRequest 5)
  broken := sentAs ([0x32, 1, 0, 0] ++ (echoRequest 5).drop 4)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lengthCountsTheRest.watch : Watch lengthCountsTheRest where read := observe messagesSent

/-- The TEID is all zeros in an Echo Request, an Echo Response, a Supported Extension Headers Notification and an Error Indication. -/
abbrev pathMessagesHaveNoTeid : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.type ∈ [1, 2, 31, 26]
  demands x := x.header.teid = 0
  respected := sentAs (echoRequest 5)
  broken := sentAs (gtpMessage 1 7 [] (some 5))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathMessagesHaveNoTeid.watch : Watch pathMessagesHaveNoTeid where read := observe messagesSent

/-- If at least one of the flags E, S and PN is set, the Sequence Number, the N-PDU Number and the Next Extension Header Type are all there. -/
abbrev flagsAnnounceFields : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.e = 1 ∨ x.header.s = 1 ∨ x.header.pn = 1
  demands x := 4 ≤ x.header.rest.length
  respected := sentAs (echoRequest 5)
  broken := sentAs [0x32, 1, 0, 2, 0, 0, 0, 0, 0, 5]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsAnnounceFields.watch : Watch flagsAnnounceFields where read := observe messagesSent

/-- Of these three fields, those whose flag is 0 are sent with all bits at 0. -/
abbrev unusedFieldsAreZero : Rule SentMessage where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.fields.isSome = true
  demands x := ∀ g ∈ x.fields, (x.header.s = 0 → g.sequence = 0) ∧ (x.header.pn = 0 → g.npdu = 0) ∧ (x.header.e = 0 → g.next = 0)
  respected := sentAs (echoRequest 5)
  broken := sentAs [0x32, 1, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0x85]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedFieldsAreZero.watch : Watch unusedFieldsAreZero where read := observe messagesSent

/-- With the E flag, the Next Extension Header Type gives the type of the header that follows. Each extension header has a length of n times 4 octets, n being 1 or more, and gives the type of the next one, 0 when no other follows. -/
abbrev headersFollowEachOther : Rule SentMessage where
  sources := [⟨"29.281", "5.2.1"⟩, ⟨"29.281", "5.1"⟩, ⟨"29.281", "5.2.2.1"⟩, ⟨"29.281", "5.2.2.2"⟩, ⟨"29.281", "5.2.2.2A"⟩, ⟨"29.281", "5.2.2.3"⟩, ⟨"29.281", "5.2.2.4"⟩, ⟨"29.281", "5.2.2.5"⟩, ⟨"29.281", "5.2.2.6"⟩, ⟨"29.281", "5.2.2.7"⟩, ⟨"29.281", "5.2.2.8"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.e = 1
  demands x := x.extensions.isSome = true
  respected := sentAs (gpdu 7 [1] [downlinkContainer 9])
  broken := sentAs [0x34, 255, 0, 8, 0, 0, 0, 7, 0, 0, 0, 0x85, 0, 0, 9, 0]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersFollowEachOther.watch : Watch headersFollowEachOther where read := observe messagesSent

/-- The extension header types that 29.281 reserves for the control plane are not used. -/
abbrev noControlPlaneHeaders : Rule SentMessage where
  sources := [⟨"29.281", "5.2.1"⟩, ⟨"29.281", "5.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.e = 1 ∧ x.extensions.isSome = true
  demands x := ∀ l ∈ x.extensions, ∀ t ∈ l, t ∉ [0x01, 0x02, 0xc1, 0xc2]
  respected := sentAs (gpdu 7 [1] [downlinkContainer 9])
  broken := sentAs (gpdu 7 [1] [(0xc1, [0, 0])])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noControlPlaneHeaders.watch : Watch noControlPlaneHeaders where read := observe messagesSent

/-- Every GTP-U message except the Echo Response goes to the UDP port 2152: Echo Request, G-PDU, Error Indication, Supported Extension Headers Notification, End Marker and Tunnel Status. -/
abbrev portIs2152 : Rule SentMessage where
  sources := [⟨"29.281", "4.4.2.1"⟩, ⟨"29.281", "4.4.2.3"⟩, ⟨"29.281", "4.4.2.4"⟩, ⟨"29.281", "4.4.2.5"⟩, ⟨"29.281", "4.4.2.6"⟩, ⟨"29.281", "4.4.2.7"⟩, ⟨"38.414", "5.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.header.type ∈ [1, 255, 26, 31, 254, 253]
  demands x := x.targetPort = 2152
  respected := sentAs (echoRequest 5)
  broken := sentAs (echoRequest 5) 2123
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def portIs2152.watch : Watch portIs2152 where read := observe messagesSent

/-- What stands between the first 8 octets of a message sent, and its extension headers or what it carries, when what it carries is known. `octets`: how many octets.
From: 29.281 5.1 -/
structure FieldsBetween where
  flagged : Bool
  octets : Nat
deriving DecidableEq
/-- For a G-PDU whose T-PDU is known, or a signalling message without extension headers whose elements can be read with the fields or without them. -/
def fieldsBetween (s : GtpuStep) : List FieldsBetween := s.anySent.flatMap fun x => let h := x.message.header; let ends (o : Octets) := (readElements (o.length + 1) o).all (·.whole)
  if h.e = 1 then [] else if h.type = 255 then match s.cause with
    | .tpduFromAbove _ tpdu g => if x.relayed || g.innerFragment || h.rest.length < tpdu.length || h.rest.drop (h.rest.length - tpdu.length) != tpdu then [] else [⟨h.flagged, h.rest.length - tpdu.length⟩]
    | _ => []
  else if h.flagged then if 4 ≤ h.rest.length && ends (h.rest.drop 4) then [⟨true, 4⟩] else if ends h.rest then [⟨true, 0⟩] else []
  else if ends h.rest then [⟨false, 0⟩] else if ends (h.rest.drop 4) then [⟨false, 4⟩] else []

/-- The Sequence Number, the N-PDU Number and the Next Extension Header Type are present if and only if one or more of the flags E, S and PN are set. -/
abbrev fieldsOnlyWithFlags : Rule FieldsBetween where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.octets = if x.flagged then 4 else 0
  respected := ⟨false, 0⟩
  broken := ⟨false, 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fieldsOnlyWithFlags.watch : Watch fieldsOnlyWithFlags where read := observe fieldsBetween

/-! ## What a receiver uses of the header -/

/-- A field of a message received, and whether the node uses it. `type`: of the message. `flag`: the flag of this field is 1. `unknownHeader`: the message has an extension header that the node does not know, and none that it must understand.
From: 29.281 5.1 -/
structure FieldUse where
  field : UsedField
  type : Nat
  flag : Bool
  used : Bool
  unknownHeader : Bool := false
deriving DecidableEq
def fieldUses (s : GtpuStep) : List FieldUse := match s.act, s.brought with
  | .uses f b, some m =>
    let h := m.message.header; let types := (s.start.config.extensions, m.message.headers.map (·.type)); let unknown := types.2.any (!types.1.contains ·) && (s.start.notUnderstood m.datagram m.message).isEmpty
    match f with
    | .sequenceNumber => [⟨f, h.type, h.s == 1, b, unknown⟩]
    | .npduNumber => [⟨f, h.type, h.pn == 1, b, unknown⟩]
    | .nextExtension => [⟨f, h.type, h.e == 1, b, unknown⟩]
    | .spareBit | .elementSpare => [⟨f, h.type, false, b, unknown⟩]
    | .restartCounter => if m.message.elements.any (·.type == 14) then [⟨f, h.type, false, b, unknown⟩] else []
    | _ => []
  | _, _ => []

/-- The Sequence Number, the N-PDU Number and the Next Extension Header Type are not evaluated when their flag is 0. -/
abbrev unusedFieldsNotEvaluated : Rule FieldUse where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field ∈ [.sequenceNumber, .npduNumber, .nextExtension] ∧ x.flag = false
  demands x := x.used = false
  respected := ⟨.sequenceNumber, 255, false, false, false⟩
  broken := ⟨.sequenceNumber, 255, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedFieldsNotEvaluated.watch : Watch unusedFieldsNotEvaluated where read := observe fieldUses

/-- They are interpreted when their flag is 1; but the Sequence Number of a Supported Extension Headers Notification or of an Error Indication is not. -/
abbrev usedFieldsInterpreted : Rule FieldUse where
  sources := [⟨"29.281", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field ∈ [.sequenceNumber, .npduNumber, .nextExtension] ∧ x.flag = true ∧ ¬ (x.field = .sequenceNumber ∧ x.type ∈ [31, 26])
  demands x := x.used = true
  respected := ⟨.sequenceNumber, 1, true, true, false⟩
  broken := ⟨.sequenceNumber, 1, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedFieldsInterpreted.watch : Watch usedFieldsInterpreted where read := observe fieldUses

/-- The receiver ignores the Sequence Number of a Supported Extension Headers Notification and of an Error Indication, even though the S flag is 1. -/
abbrev notificationNumbersIgnored : Rule FieldUse where
  sources := [⟨"29.281", "5.1"⟩, ⟨"29.281", "4.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field = .sequenceNumber ∧ x.type ∈ [31, 26]
  demands x := x.used = false
  respected := ⟨.sequenceNumber, 26, true, false, false⟩
  broken := ⟨.sequenceNumber, 26, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationNumbersIgnored.watch : Watch notificationNumbersIgnored where read := observe fieldUses

/-- The receiver does not evaluate the spare bit of the header nor the spare bits of information elements. -/
abbrev spareNotEvaluated : Rule FieldUse where
  sources := [⟨"29.281", "5.1"⟩, ⟨"29.281", "8.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field ∈ [.spareBit, .elementSpare]
  demands x := x.used = false
  respected := ⟨.spareBit, 255, false, false, false⟩
  broken := ⟨.spareBit, 255, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareNotEvaluated.watch : Watch spareNotEvaluated where read := observe fieldUses

/-- The receiver ignores the restart counter of the Recovery element. -/
abbrev restartCounterIgnored : Rule FieldUse where
  sources := [⟨"29.281", "7.2.2"⟩, ⟨"29.281", "8.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field = .restartCounter
  demands x := x.used = false
  respected := ⟨.restartCounter, 2, false, false, false⟩
  broken := ⟨.restartCounter, 2, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartCounterIgnored.watch : Watch restartCounterIgnored where read := observe fieldUses

/-- When an extension header is of a type that the node does not know but need not understand, the node reads the type of the next one. -/
abbrev readsPastUnknownHeaders : Rule FieldUse where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.field = .nextExtension ∧ x.unknownHeader = true ∧ x.flag = true
  demands x := x.used = true
  respected := ⟨.nextExtension, 255, true, true, true⟩
  broken := ⟨.nextExtension, 255, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsPastUnknownHeaders.watch : Watch readsPastUnknownHeaders where read := observe fieldUses

/-! ## GTPv0-U -/

/-- A UDP port on which a node listens for GTP.
From: 29.281 1 -/
structure ListenedPort where
  port : Nat
deriving DecidableEq
def portsListened (s : GtpuStep) : List ListenedPort := match s.act with | .listens p => [⟨p⟩] | _ => []

/-- A GTPv1-U entity should not listen to the GTPv0 port 3386. -/
abbrev doesNotListenToGtpv0 : Rule ListenedPort where
  sources := [⟨"29.281", "1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.port ≠ 3386
  respected := ⟨2152⟩
  broken := ⟨3386⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotListenToGtpv0.watch : Watch doesNotListenToGtpv0 where read := observe portsListened

/-- A GTPv0-U message received on the port 3386. `discarded`: it is. `silent`: nothing is sent because of it.
From: 29.281 1 -/
structure OldMessage where
  discarded : Bool
  silent : Bool
deriving DecidableEq
def oldMessages (s : GtpuStep) : List OldMessage := match s.act with
  | .receives d => if d.targetPort != 3386 || !(readHeader d.payload).any (·.version == 0) then [] else match s.notes.findSome? fun | .discards b => some b | .delivers .. => some false | _ => none with
    | some b => [⟨b, !s.notes.any (·.isSending)⟩]
    | none => if s.notes.any (·.isSending) then [⟨false, false⟩] else []
  | _ => []

/-- If it listens to the GTPv0 port, it silently discards any GTPv0-U message that it receives. -/
abbrev discardsGtpv0 : Rule OldMessage where
  sources := [⟨"29.281", "1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.discarded = true ∧ x.silent = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsGtpv0.watch : Watch discardsGtpv0 where read := observe oldMessages

/-! ## What a node supports, and which documents it follows -/

/-- What a node supports on an interface.
From: 29.281 1, 29.281 4.2.3, 29.281 4.4.1, 38.414 5 -/
structure FeatureSupport where
  kind : GtpNodeKind
  feature : GtpuFeature
  interface : UserInterface
  supported : Bool
deriving DecidableEq
def featuresSupported (s : GtpuStep) : List FeatureSupport := match s.act with | .supports a i b => [⟨s.before.config.kind, a, i, b⟩] | _ => []

/-- Fallback from GTPv1-U to GTPv0-U is not supported. -/
abbrev noFallback : Rule FeatureSupport where
  sources := [⟨"29.281", "1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.feature = .fallbackToV0
  demands x := x.supported = false
  respected := ⟨.upf, .fallbackToV0, .n3, false⟩
  broken := ⟨.upf, .fallbackToV0, .n3, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFallback.watch : Watch noFallback where read := observe featuresSupported

/-- The outer packet layer supports IPv4, and UDP is the path protocol. -/
abbrev supportsIpv4AndUdp : Rule FeatureSupport where
  sources := [⟨"29.281", "4.2.3"⟩, ⟨"29.281", "4.4.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.feature = .ipv4 ∨ x.feature = .udp
  demands x := x.supported = true
  respected := ⟨.upf, .ipv4, .n3, true⟩
  broken := ⟨.upf, .ipv4, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsIpv4AndUdp.watch : Watch supportsIpv4AndUdp where read := observe featuresSupported

/-- It should support IPv6. -/
abbrev shouldSupportIpv6 : Rule FeatureSupport where
  sources := [⟨"29.281", "4.2.3"⟩, ⟨"29.281", "4.4.1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.feature = .ipv6
  demands x := x.supported = true
  respected := ⟨.upf, .ipv6, .n3, true⟩
  broken := ⟨.upf, .ipv6, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldSupportIpv6.watch : Watch shouldSupportIpv6 where read := observe featuresSupported

/-- A GTP-U entity at a GGSN should be able to use the sequence numbers that the user plane entity provides. -/
abbrev ggsnTakesGivenNumbers : Rule FeatureSupport where
  sources := [⟨"29.281", "4.3.1"⟩]
  strength := .should
  actors := ["GTP-U entity", "GGSN"]
  applies x := x.kind = .ggsn ∧ x.feature = .givenSequenceNumbers
  demands x := x.supported = true
  respected := ⟨.ggsn, .givenSequenceNumbers, .gn, true⟩
  broken := ⟨.ggsn, .givenSequenceNumbers, .gn, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ggsnTakesGivenNumbers.watch : Watch ggsnTakesGivenNumbers where read := observe featuresSupported

/-- The PDU session user plane protocol is supported over N9, N3mb and N19mb. -/
abbrev supportsSessionProtocol : Rule FeatureSupport where
  sources := [⟨"29.281", "A"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.feature = .pduSessionProtocol ∧ x.interface ∈ [.n9, .n3mb, .n19mb]
  demands x := x.supported = true
  respected := ⟨.upf, .pduSessionProtocol, .n9, true⟩
  broken := ⟨.upf, .pduSessionProtocol, .n9, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsSessionProtocol.watch : Watch supportsSessionProtocol where read := observe featuresSupported

/-- On the NG interface, GTP-U over UDP over IP is supported as the transport for data streams. -/
abbrev supportsGtpuOnNg : Rule FeatureSupport where
  sources := [⟨"38.414", "5.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies x := x.feature = .gtpu ∧ x.interface = .n3
  demands x := x.supported = true
  respected := ⟨.upf, .gtpu, .n3, true⟩
  broken := ⟨.upf, .gtpu, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsGtpuOnNg.watch : Watch supportsGtpuOnNg where read := observe featuresSupported

/-- On the NG interface, the NG-RAN node and the 5GC support fragmentation and assembly of GTP packets at the IP layer. -/
abbrev supportsFragmentationOnNg : Rule FeatureSupport where
  sources := [⟨"38.414", "5.3"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies x := (x.feature = .ipFragmentation ∨ x.feature = .ipReassembly) ∧ x.interface = .n3
  demands x := x.supported = true
  respected := ⟨.upf, .ipFragmentation, .n3, true⟩
  broken := ⟨.upf, .ipFragmentation, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsFragmentationOnNg.watch : Watch supportsFragmentationOnNg where read := observe featuresSupported

/-- On the NG interface, Diffserv code point marking is supported. -/
abbrev supportsMarkingOnNg : Rule FeatureSupport where
  sources := [⟨"38.414", "5.4"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies x := x.feature = .codePointMarking ∧ x.interface = .n3
  demands x := x.supported = true
  respected := ⟨.upf, .codePointMarking, .n3, true⟩
  broken := ⟨.upf, .codePointMarking, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsMarkingOnNg.watch : Watch supportsMarkingOnNg where read := observe featuresSupported

/-- The receiver of a frame should be able to remove an additional Future Extension field. -/
abbrev shouldRemoveFutureExtension : Rule FeatureSupport where
  sources := [⟨"38.415", "5.5.1"⟩, ⟨"38.415", "6.5.1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := x.feature = .removesFutureExtension
  demands x := x.supported = true
  respected := ⟨.upf, .removesFutureExtension, .n3, true⟩
  broken := ⟨.upf, .removesFutureExtension, .n3, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRemoveFutureExtension.watch : Watch shouldRemoveFutureExtension where read := observe featuresSupported

/-- Which IP versions a node supports on the NG interface.
From: 38.414 5.3 -/
structure NgIpVersions where
  ipv4 : Bool
  ipv6 : Bool
deriving DecidableEq
/-- At each cause after which the node says it for both versions. -/
def ngIpVersions (s : GtpuStep) : List NgIpVersions :=
  let said (v : GtpuFeature) := s.notes.findSome? fun | .supports f .n3 b => if f == v then some b else none | _ => none
  match said .ipv4, said .ipv6 with | some a, some b => [⟨a, b⟩] | _, _ => []

/-- On the NG interface, the NG-RAN node and the 5GC support IPv6 or IPv4, or both. -/
abbrev supportsAnIpVersion : Rule NgIpVersions where
  sources := [⟨"38.414", "5.3"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "5GC"]
  applies _ := True
  demands x := x.ipv4 = true ∨ x.ipv6 = true
  respected := ⟨true, false⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsAnIpVersion.watch : Watch supportsAnIpVersion where read := observe ngIpVersions

/-- The document that a node follows for something. A TS is written as five digits, an RFC as its number.
From: 29.281 4.2.3, 29.281 9 -/
structure FollowedDocument where
  kind : GtpNodeKind
  topic : FollowedTopic
  interface : UserInterface
  document : Nat
deriving DecidableEq
def documentsFollowed (s : GtpuStep) : List FollowedDocument := match s.act with | .follows t i d => [⟨s.before.config.kind, t, i, d⟩] | _ => []

/-- The TS that defines IP transport and fragmentation at a RAN node: an RNC on Iu or S12, an eNodeB on S1-U or X2, an NG-RAN node on N3 or Xn, the two parts of an ng-eNB on W1-U. -/
def ranTransport (kind : GtpNodeKind) (i : UserInterface) : Option Nat :=
  if kind = .rnc ∧ i ∈ [.iu, .s12] then some 25414 else if kind = .enb ∧ i ∈ [.s1u, .x2] then some 36300 else if kind ∈ [.gnb, .ngEnb] ∧ i ∈ [.n3, .xn] then some 38300 else if kind = .ngEnb ∧ i = .w1u then some 37470 else none

/-- At a RAN node, IP transport and fragmentation are as TS 25.414 says on Iu and S12, TS 36.300 on S1-U and X2, TS 38.300 on N3 and Xn, TS 37.470 on W1-U. -/
abbrev ranTransportIsElsewhere : Rule FollowedDocument where
  sources := [⟨"29.281", "4.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node"]
  applies x := x.topic = .ipTransport ∧ (ranTransport x.kind x.interface).isSome = true
  demands x := ranTransport x.kind x.interface = some x.document
  respected := ⟨.gnb, .ipTransport, .n3, 38300⟩
  broken := ⟨.gnb, .ipTransport, .n3, 36300⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranTransportIsElsewhere.watch : Watch ranTransportIsElsewhere where read := observe documentsFollowed

/-- The GTPv1-U endpoints of the core network. -/
def GtpNodeKind.inCore (k : GtpNodeKind) : Bool := k ∈ [.sgsn, .ggsn, .sgw, .epdg, .pgw, .mme, .upf, .mbUpf, .mbmsGw]

/-- At a core network endpoint, the fragmentation of an inner datagram interworks with RFC 791 for IPv4 and RFC 8200 for IPv6. -/
abbrev innerFragmentationInterworks : Rule FollowedDocument where
  sources := [⟨"29.281", "4.2.4"⟩, ⟨"29.281", "4.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind.inCore = true ∧ x.topic ∈ [.innerFragmentation4, .innerFragmentation6]
  demands x := x.document = if x.topic = .innerFragmentation4 then 791 else 8200
  respected := ⟨.upf, .innerFragmentation4, .n3, 791⟩
  broken := ⟨.upf, .innerFragmentation4, .n3, 8200⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def innerFragmentationInterworks.watch : Watch innerFragmentationInterworks where read := observe documentsFollowed

/-- The transmission order, the presence requirements of information elements and the handling of protocol errors are as TS 29.060 says. -/
abbrev asIn29060 : Rule FollowedDocument where
  sources := [⟨"29.281", "4.5"⟩, ⟨"29.281", "6.2"⟩, ⟨"29.281", "9.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.topic ∈ [.transmissionOrder, .elementPresence, .protocolErrors]
  demands x := x.document = 29060
  respected := ⟨.upf, .elementPresence, .n3, 29060⟩
  broken := ⟨.upf, .elementPresence, .n3, 29274⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asIn29060.watch : Watch asIn29060 where read := observe documentsFollowed

/-- Path failure, a Recovery Time Stamp and an Error Indication received are handled as TS 23.007 and TS 23.527 say. -/
abbrev restorationIsElsewhere : Rule FollowedDocument where
  sources := [⟨"29.281", "9.2"⟩, ⟨"29.281", "7.2.1"⟩, ⟨"29.281", "7.2.2"⟩, ⟨"29.281", "7.3.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.topic ∈ [.pathFailure, .recoveryTimeStamp, .errorIndication]
  demands x := x.document = 23007 ∨ x.document = 23527
  respected := ⟨.upf, .errorIndication, .n3, 23527⟩
  broken := ⟨.upf, .errorIndication, .n3, 29060⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationIsElsewhere.watch : Watch restorationIsElsewhere where read := observe documentsFollowed

/-- Network domain security is as TS 33.102 and TS 33.401 say. -/
abbrev securityIsElsewhere : Rule FollowedDocument where
  sources := [⟨"29.281", "10"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.topic = .security
  demands x := x.document = 33102 ∨ x.document = 33401
  respected := ⟨.upf, .security, .n3, 33401⟩
  broken := ⟨.upf, .security, .n3, 29060⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityIsElsewhere.watch : Watch securityIsElsewhere where read := observe documentsFollowed

/-- A RNC, an eNodeB or a gNB joins an IP multicast group as RFC 4604 and RFC 4607 say. -/
abbrev joinsAsTheRfcs : Rule FollowedDocument where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node"]
  applies x := x.topic = .groupMembership ∧ x.kind ∈ [.rnc, .enb, .gnb]
  demands x := x.document = 4604 ∨ x.document = 4607
  respected := ⟨.gnb, .groupMembership, .n3mb, 4604⟩
  broken := ⟨.gnb, .groupMembership, .n3mb, 1112⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsAsTheRfcs.watch : Watch joinsAsTheRfcs where read := observe documentsFollowed

/-- What a RAN node says it follows to join IP multicast groups, gathered at the cause after which it says so. `documents`: the RFCs, by their numbers.
From: 29.281 4.2.6.2 -/
structure RfcsForGroups where
  kind : GtpNodeKind
  documents : List Nat
deriving DecidableEq
def rfcsForGroups (s : GtpuStep) : List RfcsForGroups := if !s.act.isCause then [] else
  let l := s.notes.filterMap fun | .follows .groupMembership _ d => some d | _ => none
  if l.isEmpty then [] else [⟨s.after.config.kind, l⟩]

/-- A RNC, an eNodeB or a gNB follows the two RFCs together, 4604 and 4607, not one of them alone. -/
abbrev joinsAsBothRfcs : Rule RfcsForGroups where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node"]
  applies x := x.kind ∈ [.rnc, .enb, .gnb]
  demands x := 4604 ∈ x.documents ∧ 4607 ∈ x.documents
  respected := ⟨.gnb, [4604, 4607]⟩
  broken := ⟨.gnb, [4604]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinsAsBothRfcs.watch : Watch joinsAsBothRfcs where read := observe rfcsForGroups

/-- A function that a node adds to GTP-U with regard to the releases before Release 8, as the text lets it be defined.
From: 29.281 4.6 -/
structure AddedFunction where
  function : NewFunction
deriving DecidableEq
def functionsAdded (s : GtpuStep) : List AddedFunction := match s.act with | .adds a => [⟨a⟩] | _ => []

/-- A new function is fully compatible with nodes before Release 8. -/
abbrev newFunctionsAreCompatible : Rule AddedFunction where
  sources := [⟨"29.281", "4.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.function.worksWithOld = true
  respected := ⟨{ header := some 0x40, element := some 231 }⟩
  broken := ⟨{ header := some 0x40, worksWithOld := false }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newFunctionsAreCompatible.watch : Watch newFunctionsAreCompatible where read := observe functionsAdded

/-- If it uses an extension header, the bits 8 and 7 of the type are 0 0 or 0 1. -/
abbrev newHeadersNeedNoComprehension : Rule AddedFunction where
  sources := [⟨"29.281", "4.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.function.header.isSome = true
  demands x := ∀ t ∈ x.function.header, t < 128
  respected := ⟨{ header := some 0x40, element := some 231 }⟩
  broken := ⟨{ header := some 0x85 }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newHeadersNeedNoComprehension.watch : Watch newHeadersNeedNoComprehension where read := observe functionsAdded

/-- If it uses information elements, they are in the TLV format, whose types are from 128 up, and optional. -/
abbrev newElementsAreOptional : Rule AddedFunction where
  sources := [⟨"29.281", "4.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.function.element.isSome = true
  demands x := x.function.optional = true ∧ ∀ t ∈ x.function.element, 128 ≤ t
  respected := ⟨{ header := some 0x40, element := some 231 }⟩
  broken := ⟨{ element := some 20 }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newElementsAreOptional.watch : Watch newElementsAreOptional where read := observe functionsAdded

end FiveG.Gtpu
