import FiveG.Gtpu.ExtensionHeaders

/-! The PDU session user plane protocol (38.415 4 and 5): the frames DL and UL PDU SESSION INFORMATION. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- A PDU SESSION INFORMATION frame that a node sends in a PDU Session Container. `peerKind`, `use`, `ipType`: of the tunnel. `flow`: what is configured for its QoS flow. `facts`: what is true of the packet. `repeats`: whether its DL Sending Time Stamp Repeated is one that this NG-RAN node received for the QoS flow; `none` when there is none, or for another node.
From: 38.415 5.4, 38.415 5.5 -/
structure SessionFrameSent where
  kind : GtpNodeKind
  peerKind : Option GtpNodeKind := none
  use : TunnelUse := .normal
  ipType : Option Bool := none
  frame : SessionFrame
  flow : Option FlowSetup := none
  facts : FrameFacts := {}
  repeats : Option Bool := none
deriving DecidableEq
def GtpNodeKind.isNgRan (k : GtpNodeKind) : Bool := k == .gnb || k == .ngEnb
def GtpNodeKind.isUpf (k : GtpNodeKind) : Bool := k == .upf || k == .mbUpf
def sessionFramesSent (s : GtpuStep) : List SessionFrameSent := s.sent.flatMap fun x => x.message.sessionFrame.toList.map fun f =>
  let t := x.tunnel.or (s.asked x)
  { kind := s.before.config.kind, peerKind := t.bind (·.peerKind), use := (t.map (·.use)).getD .normal, ipType := t.bind (·.ipType), frame := f, flow := t.bind fun t => t.flows.find? (·.flow == f.qfi), facts := x.facts,
    repeats := if s.before.config.kind.isNgRan then (f.field .dlSendingTimeStampRepeated).map fun n => s.before.stampsSeen.contains (keyOf [f.qfi, n]) else none }

/-- The PDU type of a frame. In usual traffic, 1 from the NG-RAN to a UPF, 0 from a UPF to the NG-RAN; 0 between NG-RAN nodes, and between the NG-RAN and a UPF on a tunnel that forwards data. The text names no type between two UPFs. -/
def frameTypeFor (kind : GtpNodeKind) (peer : Option GtpNodeKind) (use : TunnelUse) : Option Nat := match peer with
  | none => none
  | some p => if (kind.isNgRan || kind.isUpf) && (p.isNgRan || p.isUpf) && !(kind.isUpf && p.isUpf) then if use != .normal then some 0 else if kind.isNgRan then some (if p.isUpf then 1 else 0) else if p.isNgRan then some 0 else none else none
/-- The field is there. -/
def SessionFrame.has (f : SessionFrame) (l : List FrameField) : Bool := l.any fun x => (f.field x).isSome
/-- Each of these fields has the value known for it, when it is there and a value is known. -/
def SessionFrame.tells (f : SessionFrame) (l : List (FrameField × Option Nat)) : Bool := l.all fun (x, v) => match f.field x, v with | some a, some b => a == b | _, _ => true
/-- One of these fields is there with a value known for it. -/
def SessionFrame.telling (f : SessionFrame) (l : List (FrameField × Option Nat)) : Bool := l.any fun (x, v) => (f.field x).isSome && v.isSome
def sumOf : List (Option Nat) → Option Nat
  | [] => some 0
  | a :: l => match a, sumOf l with | some n, some m => some (n + m) | _, _ => none

/-- The numbers of the packet in its QoS flow, for a PDU session and for an MBS session. -/
def FrameFacts.numbers (f : FrameFacts) : List (FrameField × Option Nat) := [(.dlQfiSequenceNumber, f.sequence), (.ulQfiSequenceNumber, f.sequence), (.dlMbsQfiSequenceNumber, f.mbsSequence)]
/-- When the frame is sent, and when the one that it answers was received. -/
def FrameFacts.times (f : FrameFacts) : List (FrameField × Option Nat) := [(.dlSendingTimeStamp, f.sentAt), (.ulSendingTimeStamp, f.sentAt), (.dlReceivedTimeStamp, f.requestReceivedAt)]
/-- Downlink: in the NG-RAN and over Uu. Uplink: in the NG-RAN, over Uu and in the UE. Then the accumulated delay on N3 and N9. -/
def FrameFacts.delays (f : FrameFacts) : List (FrameField × Option Nat) := [(.dlDelayResult, sumOf [f.dlDelayRan, f.dlDelayUu]), (.ulDelayResult, sumOf [f.ulDelayRan, f.ulDelayUu, f.ulDelayUe]), (.n3n9DelayResult, f.n3n9Delay)]
def FrameFacts.loads (f : FrameFacts) : List (FrameField × Option Nat) := [(.ulCongestion, f.ulCongestion), (.dlCongestion, f.dlCongestion), (.ulBitrate, f.ulBitrate), (.dlBitrate, f.dlBitrate)]
def FrameFacts.burst (f : FrameFacts) : List (FrameField × Option Nat) := [(.burstSize, f.burstSize), (.timeToNextBurst, f.nextBurst)]
/-- The PDU type and the bits that the figures call spare. -/
def frameOf (o : Octets) : SessionFrame := (readSessionFrame o).getD ⟨15, 0, 0, none, [], 0⟩

/-- From a UPF to a gNB, with a PPI and every optional field. -/
def fullDownlink : SessionFrameSent := { kind := .upf, peerKind := some .gnb, ipType := some true, frame := frameOf (padded ([0x0e, 0xc5, 0x63] ++ octets 8 1000 ++ octets 3 9 ++ octets 4 8 ++ octets 3 7 ++ octets 2 6)), flow := some { flow := 5, reflective := true, monitoring := true }, facts := { flow := some 5, reflective := some true, pagingPolicy := some 3, sequence := some 9, mbsSequence := some 8, sentAt := some 1000, burstSize := some 7, nextBurst := some 6 } }
/-- From a gNB to a UPF, with every optional field. -/
def fullUplink : SessionFrameSent := { kind := .gnb, peerKind := some .upf, ipType := some true, frame := frameOf (padded ([0x1f, 0x45] ++ octets 8 1000 ++ octets 8 2000 ++ octets 8 3000 ++ octets 4 11 ++ octets 4 12 ++ octets 3 9 ++ [0x1f, 1] ++ octets 2 9574 ++ octets 2 10000 ++ octets 4 4000000000 ++ octets 4 5)), flow := some { flow := 5, monitoring := true, congestion := true, bitrate := true }, facts := { flow := some 5, sequence := some 9, sentAt := some 3000, requestReceivedAt := some 2000, dlDelayRan := some 5, dlDelayUu := some 6, ulDelayRan := some 3, ulDelayUu := some 4, ulDelayUe := some 5, pdcpDelayIncluded := some true, ulCongestion := some 9574, dlCongestion := some 10000, ulBitrate := some 4000000000, dlBitrate := some 5 }, repeats := some true }
/-- From an intermediate UPF to another UPF, with the delay on N3 and N9. -/
def reportingUplink : SessionFrameSent := { kind := .upf, peerKind := some .upf, frame := frameOf (padded ([0x10, 0x85] ++ octets 4 13)), flow := some { flow := 5, monitoring := true, delayReporting := true }, facts := { flow := some 5, n3n9Delay := some 13 } }

/-- The PDU Type is 0, for DL PDU SESSION INFORMATION, or 1, for UL PDU SESSION INFORMATION. The others are reserved. -/
abbrev frameTypeIsDefined : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.1"⟩, ⟨"38.415", "5.5.2.1"⟩, ⟨"38.415", "5.5.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.frame.type ≤ 1
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf [0x20, 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameTypeIsDefined.watch : Watch frameTypeIsDefined where read := observe sessionFramesSent

/-- The NG-RAN sends UL PDU SESSION INFORMATION to a UPF; a UPF sends DL PDU SESSION INFORMATION to the NG-RAN. When data is forwarded, uplink or downlink, from the NG-RAN to a UPF, from a UPF to the NG-RAN or between NG-RAN nodes, it is DL PDU SESSION INFORMATION. -/
abbrev frameTypeForDirection : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := (frameTypeFor x.kind x.peerKind x.use).isSome = true
  demands x := frameTypeFor x.kind x.peerKind x.use = some x.frame.type
  respected := fullDownlink
  broken := { kind := .gnb, peerKind := some .upf, use := .indirectForwarding, frame := frameOf [0x10, 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameTypeForDirection.watch : Watch frameTypeForDirection where read := observe sessionFramesSent

/-- Each optional field that an indication announces is there, with its length, in the order of the figure: with PPP, the octet of the PPI; with QMP, the DL Sending Time Stamp, or the three time stamps in uplink; with SNP, MSNP, BSSI, TTNBI, the DL, UL and N3/N9 Delay Ind., the New IE Flag and the bits 0 to 4 of the New IE Flags octet, the fields that they stand for. With the bit 7 of the New IE Flags octet, extension octets follow directly after it, each with this bit but the last. -/
abbrev announcedFieldsPresent : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.2.1"⟩, ⟨"38.415", "5.5.2.2"⟩, ⟨"38.415", "5.5.3.6"⟩, ⟨"38.415", "5.5.3.8"⟩, ⟨"38.415", "5.5.3.13"⟩, ⟨"38.415", "5.5.3.15"⟩, ⟨"38.415", "5.5.3.17"⟩, ⟨"38.415", "5.5.3.20"⟩, ⟨"38.415", "5.5.3.23"⟩, ⟨"38.415", "5.5.3.29"⟩, ⟨"38.415", "5.5.3.31"⟩, ⟨"38.415", "A.1.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.type ≤ 1
  demands x := x.frame.fields.isSome = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf [0x11, 5, 0, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def announcedFieldsPresent.watch : Watch announcedFieldsPresent where read := observe sessionFramesSent

/-- After these fields come at most 3 octets of padding, when no bit that this version calls spare is set and no flags octet is unknown: otherwise a future extension can stand before the padding. -/
abbrev framePadding : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.5"⟩, ⟨"38.415", "5.5.1"⟩, ⟨"38.415", "5.5.2.1"⟩, ⟨"38.415", "5.5.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.fields.isSome = true ∧ x.frame.type ≤ 1 ∧ x.frame.has [.flagsExtension] = false ∧ (∀ n ∈ x.frame.spares, n = 0)
  demands x := x.frame.rest.length ≤ 3
  respected := fullUplink
  broken := { kind := .upf, frame := frameOf [0, 5, 0, 0, 0, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framePadding.watch : Watch framePadding where read := observe sessionFramesSent

/-- With its padding, and with a future extension if there is one, the length of the frame is n times 4, minus 2 octets. -/
abbrev frameLengthWithPadding : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.5"⟩, ⟨"38.415", "5.5.2.1"⟩, ⟨"38.415", "5.5.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.fields.isSome = true ∧ x.frame.type ≤ 1
  demands x := x.frame.length % 4 = 2
  respected := { kind := .gnb, frame := frameOf [0x10, 0x45, 0x80, 1, 9, 0] }
  broken := { kind := .gnb, frame := frameOf [0x10, 0x45, 0x80, 1, 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameLengthWithPadding.watch : Watch frameLengthWithPadding where read := observe sessionFramesSent

/-- The New IE Flags are there only if at least one new element is: a flag of the first octet or of an extension octet, other than the bit 7, is 1. -/
abbrev newFlagsOnlyIfNeeded : Rule SessionFrameSent where
  sources := [⟨"38.415", "A.1.1"⟩, ⟨"38.415", "5.5.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.has [.newFlagsOctet] = true
  demands x := ∃ g ∈ x.frame.fields.getD [], g.1 ∈ [FrameField.newFlagsOctet, .flagsExtension] ∧ g.2 % 128 ≠ 0
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded [0x10, 0x45, 0]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newFlagsOnlyIfNeeded.watch : Watch newFlagsOnlyIfNeeded where read := observe sessionFramesSent

/-- The sender should set the spare bits to 0. -/
abbrev frameSpareIsZero : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.1"⟩, ⟨"38.415", "5.5.3.2"⟩]
  strength := .should
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.type ≤ 1
  demands x := ∀ n ∈ x.frame.spares, n = 0
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf [0x01, 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameSpareIsZero.watch : Watch frameSpareIsZero where read := observe sessionFramesSent

/-- The QFI is the one of the QoS flow to which the packet belongs. -/
abbrev frameQfi : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.3"⟩, ⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.facts.flow.isSome = true
  demands x := x.facts.flow = some x.frame.qfi
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf [0, 5], facts := { flow := some 6 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameQfi.watch : Watch frameQfi where read := observe sessionFramesSent

/-- In a DL frame, the RQI is 1 if user plane reflective QoS is to be activated, 0 if not. -/
abbrev frameRqi : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.5.3.4"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.downlink = true ∧ x.facts.reflective.isSome = true
  demands x := x.facts.reflective = some x.frame.rqi
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf [0, 5], facts := { reflective := some true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameRqi.watch : Watch frameRqi where read := observe sessionFramesSent

/-- The PPI is the paging policy indicator associated with the packet. -/
abbrev framePpi : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.5.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.ppi.isSome = true ∧ x.facts.pagingPolicy.isSome = true
  demands x := x.frame.ppi = x.facts.pagingPolicy
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf (padded [0, 0x85, 0x40]), facts := { pagingPolicy := some 3 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framePpi.watch : Watch framePpi where read := observe sessionFramesSent

/-- The PPI is only for PDU sessions of IP type. -/
abbrev ppiForIpOnly : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.ppi.isSome = true ∧ x.ipType.isSome = true
  demands x := x.ipType = some true
  respected := fullDownlink
  broken := { kind := .upf, ipType := some false, frame := frameOf (padded [0, 0x85, 0x40]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ppiForIpOnly.watch : Watch ppiForIpOnly where read := observe sessionFramesSent

/-- The DL or UL QFI Sequence Number is the number that the UPF or the NG-RAN node assigned to the packet in its QoS flow; the DL MBS QFI Sequence Number, the one that the MB-UPF assigned to it in its MBS QoS flow. -/
abbrev frameSequenceNumbers : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.18"⟩, ⟨"38.415", "5.5.3.19"⟩, ⟨"38.415", "5.5.3.24"⟩, ⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.telling x.facts.numbers = true
  demands x := x.frame.tells x.facts.numbers = true
  respected := fullDownlink
  broken := { kind := .gnb, frame := frameOf (padded [0x11, 5, 0, 0, 9]), facts := { sequence := some 8 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameSequenceNumbers.watch : Watch frameSequenceNumbers where read := observe sessionFramesSent

/-- The DL or UL Sending Time Stamp is the time when the frame is sent; the DL Received Time Stamp, the time when the NG-RAN node received the DL frame with QMP at 1; as 64-bit time stamps of RFC 5905. -/
abbrev frameTimes : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.9"⟩, ⟨"38.415", "5.5.3.11"⟩, ⟨"38.415", "5.5.3.12"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.telling x.facts.times = true
  demands x := x.frame.tells x.facts.times = true
  respected := fullUplink
  broken := { kind := .upf, frame := frameOf (padded ([0x08, 5] ++ octets 8 1000)), facts := { sentAt := some 1001 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameTimes.watch : Watch frameTimes where read := observe sessionFramesSent

/-- The DL Sending Time Stamp Repeated is the DL Sending Time Stamp of a DL frame with QMP at 1 that the NG-RAN received for this QoS flow. -/
abbrev timeStampIsRepeated : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.10"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.repeats.isSome = true
  demands x := x.repeats = some true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x18, 5] ++ octets 24 1000)), repeats := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeStampIsRepeated.watch : Watch timeStampIsRepeated where read := observe sessionFramesSent

/-- The DL Delay Result is the sum of the delay in the NG-RAN and over Uu; the UL Delay Result, the sum of the delay in the NG-RAN, over Uu and in the UE; the N3/N9 Delay Result, the accumulated delay on N3 and N9; all in milliseconds. -/
abbrev frameDelays : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.14"⟩, ⟨"38.415", "5.5.3.16"⟩, ⟨"38.415", "5.5.3.21"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.telling x.facts.delays = true
  demands x := x.frame.tells x.facts.delays = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x12, 5] ++ octets 4 7)), facts := { ulDelayRan := some 3, ulDelayUu := some 4, ulDelayUe := some 5 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameDelays.watch : Watch frameDelays where read := observe sessionFramesSent

/-- With a UL Delay Result, the D1 UL PDCP Delay Result Ind is 1 if this result includes the D1 measurement, 0 if not. -/
abbrev d1IsIndicated : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.22"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.has [.ulDelayResult] = true ∧ x.frame.d1.isSome = true ∧ x.facts.pdcpDelayIncluded.isSome = true
  demands x := x.frame.d1 = x.facts.pdcpDelayIncluded
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x12, 0x45] ++ octets 4 7 ++ [1, 0])), facts := { pdcpDelayIncluded := some true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def d1IsIndicated.watch : Watch d1IsIndicated where read := observe sessionFramesSent

/-- The congestion information is a percentage of the QoS flow in hundredths of a percent, of packets to mark or of congestion level, and the available bitrate is the one of the QoS flow in kbps, for UL and for DL. -/
abbrev frameLoads : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.25"⟩, ⟨"38.415", "5.5.3.26"⟩, ⟨"38.415", "5.5.3.27"⟩, ⟨"38.415", "5.5.3.28"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.telling x.facts.loads = true
  demands x := x.frame.tells x.facts.loads = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x10, 0x45, 2] ++ octets 2 95)), facts := { ulCongestion := some 9574 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameLoads.watch : Watch frameLoads where read := observe sessionFramesSent

/-- Congestion information is at most 10000, an available bitrate at most 4,000,000,000. -/
abbrev frameValuesInRange : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.25"⟩, ⟨"38.415", "5.5.3.26"⟩, ⟨"38.415", "5.5.3.27"⟩, ⟨"38.415", "5.5.3.28"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.has [.ulCongestion, .dlCongestion, .ulBitrate, .dlBitrate] = true
  demands x := (∀ c ∈ [FrameField.ulCongestion, .dlCongestion], ∀ n ∈ x.frame.field c, n ≤ 10000) ∧ ∀ b ∈ [FrameField.ulBitrate, .dlBitrate], ∀ n ∈ x.frame.field b, n ≤ 4000000000
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x10, 0x45, 2] ++ octets 2 10001)) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameValuesInRange.watch : Watch frameValuesInRange where read := observe sessionFramesSent

/-- The BSSize is the total size of the burst, and the TTNB the approximate time to the next burst, in tenths of a millisecond. -/
abbrev frameBurst : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.5.3.30"⟩, ⟨"38.415", "5.5.3.32"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.telling x.facts.burst = true
  demands x := x.frame.tells x.facts.burst = true
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf (padded ([0, 0x85, 2] ++ octets 3 7)), facts := { burstSize := some 8 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameBurst.watch : Watch frameBurst where read := observe sessionFramesSent

/-- A frame may also have a PPI, a DL Sending Time Stamp with the QMP field, a DL, DL MBS or UL QFI Sequence Number. -/
abbrev mayHaveOptionalFields : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.frame.has [.ppiOctet, .dlSendingTimeStamp, .dlQfiSequenceNumber, .dlMbsQfiSequenceNumber, .ulQfiSequenceNumber] = true
  respected := fullDownlink
  broken := { kind := .upf, frame := frameOf [0, 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayHaveOptionalFields.watch : Watch mayHaveOptionalFields where read := observe sessionFramesSent

/-- What a UL frame reports and what must be requested for its QoS flow: with QoS monitoring, the time stamps of the QMP field and the DL and UL delay results; with N3/N9 delay reporting, the N3/N9 delay result; with congestion information reporting or ECN marking active, the congestion information; with a monitoring request on available bitrate, the bitrates. -/
def reportsOf (c : FlowSetup) : List (Bool × List FrameField) := [(c.monitoring || c.delayReporting, [.ulSendingTimeStamp, .dlDelayResult, .ulDelayResult]), (c.delayReporting, [.n3n9DelayResult]), (c.congestion, [.ulCongestion, .dlCongestion]), (c.bitrate, [.ulBitrate, .dlBitrate])]

/-- In a UL frame, time stamps and delay results are there only if QoS monitoring was requested for the QoS flow; a N3/N9 delay result only if N3/N9 delay reporting was; congestion information only if ECN marking or congestion information reporting is active; an available bitrate only if its monitoring was requested. -/
abbrev reportsOnlyIfRequested : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.uplink = true ∧ x.flow.isSome = true
  demands x := ∀ c ∈ x.flow, ∀ r ∈ reportsOf c, r.1 = false → x.frame.has r.2 = false
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x12, 5] ++ octets 4 7)), flow := some { flow := 5, congestion := true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsOnlyIfRequested.watch : Watch reportsOnlyIfRequested where read := observe sessionFramesSent

/-- If QoS monitoring was requested for the QoS flow, a UL frame may have a QMP field, which announces the three time stamps, and the delay results for UL or DL. -/
abbrev mayReportDelays : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.uplink = true ∧ ∃ c ∈ x.flow, c.monitoring = true
  demands x := x.frame.has [.dlSendingTimeStampRepeated, .dlReceivedTimeStamp, .ulSendingTimeStamp, .dlDelayResult, .ulDelayResult] = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf [0x10, 5], flow := some { flow := 5, monitoring := true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportDelays.watch : Watch mayReportDelays where read := observe sessionFramesSent

/-- If QoS monitoring with N3/N9 delay reporting was requested for the QoS flow, an intermediate UPF may put the N3/N9 delay result, with its indication, in a UL frame to another UPF. -/
abbrev mayReportN3n9Delay : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "UPF"]
  applies x := x.frame.uplink = true ∧ x.kind.isUpf = true ∧ x.use = .normal ∧ (∀ p ∈ x.peerKind, p.isUpf = true) ∧ ∃ c ∈ x.flow, c.delayReporting = true
  demands x := x.frame.has [.n3n9DelayResult] = true
  respected := reportingUplink
  broken := { kind := .upf, frame := frameOf [0x10, 5], flow := some { flow := 5, delayReporting := true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportN3n9Delay.watch : Watch mayReportN3n9Delay where read := observe sessionFramesSent

/-- If monitoring of the available bitrate was requested for the QoS flow, a UL frame may have the UL or the DL available bitrate, or both. -/
abbrev mayReportBitrate : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.uplink = true ∧ ∃ c ∈ x.flow, c.bitrate = true
  demands x := x.frame.has [.ulBitrate, .dlBitrate] = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf [0x10, 5], flow := some { flow := 5, bitrate := true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportBitrate.watch : Watch mayReportBitrate where read := observe sessionFramesSent

/-- A delay result for UL or DL that a UPF puts in a UL frame that it relays. `uplink`: which of the two. `came`: the frame that it relays has it, with the same value.
From: 38.415 5.4.2.1 -/
structure RelayedDelay where
  uplink : Bool
  came : Bool
deriving DecidableEq
def relayedDelays (s : GtpuStep) : List RelayedDelay := if !s.before.config.kind.isUpf then [] else s.sent.flatMap fun x => match x.relayed, x.message.sessionFrame with
  | true, some f => if !f.uplink then [] else [(true, FrameField.ulDelayResult), (false, FrameField.dlDelayResult)].filterMap fun (u, k) => (f.field k).map fun v => ⟨u, ((s.brought.bind (·.message.sessionFrame)).bind (·.field k)) == some v⟩
  | _, _ => []

/-- An intermediate UPF puts a delay result for UL or DL in a UL frame only if it received it from the RAN. -/
abbrev delaysComeFromTheRan : Rule RelayedDelay where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "UPF"]
  applies _ := True
  demands x := x.came = true
  respected := ⟨true, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delaysComeFromTheRan.watch : Watch delaysComeFromTheRan where read := observe relayedDelays

/-- If ECN marking or congestion information reporting is active for the QoS flow, a UL frame should have UL or DL congestion information, or both. -/
abbrev shouldReportCongestion : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .should
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.frame.uplink = true ∧ ∃ c ∈ x.flow, c.congestion = true
  demands x := x.frame.has [.ulCongestion, .dlCongestion] = true
  respected := fullUplink
  broken := { kind := .gnb, frame := frameOf [0x10, 5], flow := some { flow := 5, congestion := true } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldReportCongestion.watch : Watch shouldReportCongestion where read := observe sessionFramesSent

/-- The N3/N9 delay result is reported by an intermediate UPF. -/
abbrev n3n9DelayFromUpf : Rule SessionFrameSent where
  sources := [⟨"38.415", "5.4.2.1"⟩, ⟨"38.415", "5.5.3.21"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.frame.has [.n3n9DelayResult] = true
  demands x := x.kind = .upf
  respected := reportingUplink
  broken := { kind := .gnb, frame := frameOf (padded ([0x10, 0x85] ++ octets 4 13)) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3n9DelayFromUpf.watch : Watch n3n9DelayFromUpf where read := observe sessionFramesSent

/-! ## What a receiver does with a frame -/

/-- A field of a frame received, and whether the node uses it. `flow`: what is configured for the QoS flow of the frame, when it is known. `able`: at a UPF, it supports this use. `ulDelay`: the UL Delay Ind. is 1.
From: 38.415 5.4.1.1, 38.415 5.4.2.1, 38.415 5.5.3 -/
structure FrameFieldUse where
  kind : GtpNodeKind
  field : UsedField
  flow : Option FlowSetup := none
  able : Bool := true
  ulDelay : Bool := false
  used : Bool
deriving DecidableEq
/-- The field is in this frame. -/
def SessionFrame.shows (f : SessionFrame) (u : UsedField) : Bool := match u with
  | .frameSpare => true
  | .rqi => f.downlink
  | .qmp => f.qmp && f.downlink
  | .ppi => f.has [.ppiOctet]
  | .delays => f.has [.ulSendingTimeStamp, .dlDelayResult, .ulDelayResult, .n3n9DelayResult]
  | .d1Indication => f.has [.d1Octet]
  | .flowSequence => f.has [.dlQfiSequenceNumber, .ulQfiSequenceNumber]
  | .congestion => f.has [.ulCongestion, .dlCongestion]
  | .bitrate => f.has [.ulBitrate, .dlBitrate]
  | _ => false
def frameFieldUses (s : GtpuStep) : List FrameFieldUse := match s.act, s.brought with
  | .uses u b, some m => let c := s.start.config; if u == .setSpare then (if m.message.setFrame.isSome then [{ kind := c.kind, field := u, used := b }] else []) else
    m.message.sessionFrame.toList.flatMap fun f => if f.shows u then [⟨c.kind, u, m.tunnel.bind fun t => t.flows.find? (·.flow == f.qfi), c.canUse.contains u, f.has [.ulDelayResult], b⟩] else []
  | _, _ => []

/-- The NG-RAN takes the RQI into account if RQA is configured for the QoS flow, and ignores it if not. -/
abbrev rqiUsedIfConfigured : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.5.3.4"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.kind.isNgRan = true ∧ x.field = .rqi ∧ x.flow.isSome = true
  demands x := ∀ c ∈ x.flow, x.used = c.reflective
  respected := { kind := .gnb, field := .rqi, flow := some { flow := 5, reflective := true }, used := true }
  broken := { kind := .gnb, field := .rqi, flow := some { flow := 5 }, used := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rqiUsedIfConfigured.watch : Watch rqiUsedIfConfigured where read := observe frameFieldUses

/-- The NG-RAN uses a PPI received to determine the paging policy differentiation of the packet. -/
abbrev ppiIsUsed : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.5.3.7"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.kind.isNgRan = true ∧ x.field = .ppi
  demands x := x.used = true
  respected := { kind := .gnb, field := .ppi, used := true }
  broken := { kind := .gnb, field := .ppi, used := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ppiIsUsed.watch : Watch ppiIsUsed where read := observe frameFieldUses

/-- For a packet with QMP at 1, the NG-RAN does delay measurement and QoS monitoring if it is configured for the QoS flow, and ignores the QMP if not. -/
abbrev qmpUsedIfConfigured : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.5.3.8"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.kind.isNgRan = true ∧ x.field = .qmp ∧ x.flow.isSome = true
  demands x := ∀ c ∈ x.flow, x.used = c.monitoring
  respected := { kind := .gnb, field := .qmp, flow := some { flow := 5, monitoring := true }, used := true }
  broken := { kind := .gnb, field := .qmp, flow := some { flow := 5, monitoring := true }, used := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qmpUsedIfConfigured.watch : Watch qmpUsedIfConfigured where read := observe frameFieldUses

/-- If the QoS flow is eligible for redundant transport bearers, the NG-RAN and the UPF use the QFI Sequence Number received to find duplicated packets. -/
abbrev sequenceUsedIfRedundant : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.field = .flowSequence ∧ ∃ c ∈ x.flow, c.redundant = true
  demands x := x.used = true
  respected := { kind := .gnb, field := .flowSequence, flow := some { flow := 5, redundant := true }, used := true }
  broken := { kind := .gnb, field := .flowSequence, flow := some { flow := 5, redundant := true }, used := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sequenceUsedIfRedundant.watch : Watch sequenceUsedIfRedundant where read := observe frameFieldUses

/-- A UPF that supports it uses the time stamps and delay results received to calculate the UL, DL or RTT delay, the congestion information for ECN marking or information exposure, the available bitrate for its exposure. -/
abbrev upfUsesReports : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.4.2.1"⟩, ⟨"38.415", "5.5.3.10"⟩, ⟨"38.415", "5.5.3.11"⟩, ⟨"38.415", "5.5.3.12"⟩, ⟨"38.415", "5.5.3.14"⟩, ⟨"38.415", "5.5.3.16"⟩]
  strength := .must
  actors := ["GTP-U entity", "UPF"]
  applies x := x.kind = .upf ∧ x.field ∈ [.delays, .congestion, .bitrate] ∧ x.able = true
  demands x := x.used = true
  respected := { kind := .upf, field := .congestion, used := true }
  broken := { kind := .upf, field := .congestion, used := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfUsesReports.watch : Watch upfUsesReports where read := observe frameFieldUses

/-- The D1 UL PDCP Delay Result Ind is ignored if the UL Delay Ind. is 0. -/
abbrev d1IgnoredWithoutDelay : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.5.3.22"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.field = .d1Indication ∧ x.ulDelay = false
  demands x := x.used = false
  respected := { kind := .upf, field := .d1Indication, used := false }
  broken := { kind := .upf, field := .d1Indication, used := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def d1IgnoredWithoutDelay.watch : Watch d1IgnoredWithoutDelay where read := observe frameFieldUses

/-- The receiver should not check nor interpret the spare bits of a PDU SESSION INFORMATION or a PDU SET INFORMATION frame. -/
abbrev frameSpareNotChecked : Rule FrameFieldUse where
  sources := [⟨"38.415", "5.5.1"⟩, ⟨"38.415", "5.5.3.2"⟩, ⟨"38.415", "6.5.1"⟩, ⟨"38.415", "6.5.3.2"⟩]
  strength := .should
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.field ∈ [.frameSpare, .setSpare]
  demands x := x.used = false
  respected := { kind := .gnb, field := .frameSpare, used := false }
  broken := { kind := .gnb, field := .frameSpare, used := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameSpareNotChecked.watch : Watch frameSpareNotChecked where read := observe frameFieldUses

/-- A packet received by the NG-RAN with a DL frame of either kind. `qfi`: the one that the frame has. `treatedAs`: the QoS flow, with its QoS profile, that the node takes for the packet.
From: 38.415 5.4.1.1, 38.415 6.4.1.1 -/
structure PacketFlow where
  qfi : Nat
  treatedAs : Nat
deriving DecidableEq
def packetFlows (s : GtpuStep) : List PacketFlow := match s.act, s.brought with
  | .treatsAsFlow q, some m => if !s.start.config.kind.isNgRan then [] else (((m.message.sessionFrame.filter (·.downlink)).map (·.qfi)).toList ++ (m.message.setFrame.map (·.qfi)).toList).map (⟨·, q⟩)
  | _, _ => []

/-- The NG-RAN uses the QFI received, in a DL PDU SESSION INFORMATION or a DL PDU SET INFORMATION frame, to determine the QoS flow and the QoS profile of the packet. -/
abbrev qfiGivesTheFlow : Rule PacketFlow where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "6.4.1.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies _ := True
  demands x := x.treatedAs = x.qfi
  respected := ⟨5, 5⟩
  broken := ⟨5, 6⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qfiGivesTheFlow.watch : Watch qfiGivesTheFlow where read := observe packetFlows

/-- A packet received with the QFI Sequence Number of another one of the same QoS flow of the same PDU session, received before. `redundant`: the QoS flow is eligible for redundant transport bearers. `eliminated`: the node discards it.
From: 38.415 5.4.1.1, 38.415 5.4.2.1 -/
structure DuplicatePacket where
  redundant : Bool
  eliminated : Bool
deriving DecidableEq
def duplicatePackets (s : GtpuStep) : List DuplicatePacket := match s.brought with
  | some m => match m.tunnel, m.message.sessionFrame with
    | some t, some f => match (f.field .dlQfiSequenceNumber).or (f.field .ulQfiSequenceNumber), t.flows.find? (·.flow == f.qfi) with
      | some n, some c => if !m.arrived || !s.start.numbersSeen.contains (keyOf [(t.session.map (2 * ·)).getD (2 * t.id + 1), f.qfi, n]) then [] else match s.act with
        | .discards b => [⟨c.redundant, b⟩]
        | .delivers .. | .relays _ => [⟨c.redundant, false⟩]
        | _ => []
      | _, _ => []
    | _, _ => []
  | none => []

/-- If the QoS flow is eligible for redundant transport bearers, the NG-RAN and the UPF eliminate the packets that the QFI Sequence Number shows to be duplicated. -/
abbrev duplicatesEliminated : Rule DuplicatePacket where
  sources := [⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.redundant = true
  demands x := x.eliminated = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicatesEliminated.watch : Watch duplicatesEliminated where read := observe duplicatePackets

/-- What a NG-RAN node uses to determine the PDCP COUNT of a packet of an MBS QoS flow. `received`: the DL MBS QFI Sequence Number that came with the packet. `usedForCount`: the one from which it starts, before what 38.300 makes of it: the COUNT itself is not told.
From: 38.415 5.4.1.1 -/
structure MbsNumberUse where
  received : Nat
  usedForCount : Nat
deriving DecidableEq
def mbsNumbersUsed (s : GtpuStep) : List MbsNumberUse := match s.act, s.brought with
  | .countsFrom n, some m => if s.start.config.kind.isNgRan then ((m.message.sessionFrame.bind (·.field .dlMbsQfiSequenceNumber)).map (⟨·, n⟩)).toList else []
  | _, _ => []

/-- The NG-RAN uses the DL MBS QFI Sequence Number received to determine the PDCP COUNT of the packet over the radio. -/
abbrev usesMbsNumber : Rule MbsNumberUse where
  sources := [⟨"38.415", "5.4.1.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies _ := True
  demands x := x.usedForCount = x.received
  respected := ⟨8, 8⟩
  broken := ⟨8, 9⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesMbsNumber.watch : Watch usesMbsNumber where read := observe mbsNumbersUsed

/-- A DL PDU SESSION INFORMATION frame that a NG-RAN node receives and a peer NG-RAN node needs, or not. `propagated`: the node sends the same information on to it.
From: 38.415 5.4.1.1 -/
structure FrameForPeer where
  needed : Bool
  propagated : Bool
deriving DecidableEq
def framesForPeer (s : GtpuStep) : List FrameForPeer := match s.act, received? s.before s.act with
  | .receives _, some m => match m.message.sessionFrame, s.notes.findSome? fun | .neededByPeer b => some b | _ => none with
    | some f, some b => if !s.before.config.kind.isNgRan || !f.downlink then [] else
      if s.notes.any fun | .relays d => (d.message.bind (·.sessionFrame)) == some f | _ => false then [⟨b, true⟩] else if s.notes.contains .relaysNothing || s.notes.any (·.isSending) then [⟨b, false⟩] else []
    | _, _ => []
  | _, _ => []

/-- When needed, the NG-RAN propagates the DL PDU Session Information to a peer NG-RAN. -/
abbrev informationIsPropagated : Rule FrameForPeer where
  sources := [⟨"38.415", "5.4.1.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies x := x.needed = true
  demands x := x.propagated = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informationIsPropagated.watch : Watch informationIsPropagated where read := observe framesForPeer

/-- How many PDU sessions a PDU Session or PDU Set Information user plane protocol instance is for.
From: 38.415 4.1 -/
structure InstanceScope where
  sessions : Nat
deriving DecidableEq
def instanceScopes (s : GtpuStep) : List InstanceScope := match s.act with | .instanceServes n => [⟨n⟩] | _ => []

/-- Each PDU Session user plane protocol instance and each PDU Set Information user plane protocol instance is associated to one PDU session. -/
abbrev instanceForOneSession : Rule InstanceScope where
  sources := [⟨"38.415", "4.1"⟩, ⟨"38.415", "5.4.1.1"⟩, ⟨"38.415", "5.4.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies _ := True
  demands x := x.sessions = 1
  respected := ⟨1⟩
  broken := ⟨2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceForOneSession.watch : Watch instanceForOneSession where read := observe instanceScopes

end FiveG.Gtpu
