import FiveG.Gtpu.Elements

/-! What each extension header holds, where it goes and in which order (29.281 5.2.1, 5.2.2). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- The extension headers of a message that a node sends. `type`: of the message. `interface`, `use`: of its tunnel. `sessionQfi`, `setQfi`: the QFI in its PDU Session Container, in its PDU Set Information Container.
From: 29.281 5.2 -/
structure HeadersSent where
  kind : GtpNodeKind
  type : Nat
  interface : Option UserInterface := none
  use : TunnelUse := .normal
  relayed : Bool := false
  headers : List ExtensionHeader := []
  sessionQfi : Option Nat := none
  setQfi : Option Nat := none
deriving DecidableEq
def headersSent (s : GtpuStep) : List HeadersSent := s.sent.flatMap fun x => if x.message.extensions.isNone then [] else
  let t := x.tunnel.or (s.asked x)
  [⟨s.before.config.kind, x.message.type, t.map (·.interface), (t.map (·.use)).getD .normal, x.relayed, x.message.headers, x.message.sessionFrame.map (·.qfi), x.message.setFrame.map (·.qfi)⟩]
def HeadersSent.types (x : HeadersSent) : List Nat := x.headers.map (·.type)

/-- The length in units of 4 octets of the extension headers that have a fixed one: 1 for UDP Port, PDCP PDU Number and Service Class Indicator, 2 for Long PDCP PDU Number. -/
def fixedUnits (type : Nat) : Option Nat := if type ∈ [0x40, 0xc0, 0x20] then some 1 else if type ∈ [0x03, 0x82] then some 2 else none
/-- How many bits a PDCP PDU Number has at most when data is forwarded on this interface: 15 between eNBs, 12 between NG-RANs. -/
def pdcpNumberBits (i : Option UserInterface) : Option Nat := if i ∈ [some .x2, some .s1u] then some 15 else if i ∈ [some .xn, some .n3] then some 12 else none
/-- The interfaces for which the text says that a G-PDU may have this extension header. -/
def interfacesOf (type : Nat) : List UserInterface := match type with
  | 0x20 => [.gn, .gp, .s5, .s8, .s4]
  | 0x81 => [.x2]
  | 0x83 => [.xw]
  | 0x84 => [.x2, .xn, .f1u]
  | 0x04 => [.n3, .n9, .xn, .f1u]
  | _ => []

/-- From a gNB, on N3, for indirect forwarding: PDU Session Container, PDU Set Information Container, PDCP PDU Number. -/
def forwardedHeaders : HeadersSent := ⟨.gnb, 255, some .n3, .indirectForwarding, false, [⟨0x85, 1, [0, 5]⟩, ⟨0x04, 2, [0, 20, 1, 0, 0, 0]⟩, ⟨0xc0, 1, [0x0f, 0xff]⟩], some 5, some 5⟩
/-- The same with a Long PDCP PDU Number. -/
def longForwardedHeaders : HeadersSent := ⟨.gnb, 255, some .n3, .indirectForwarding, false, [⟨0x85, 1, [0, 5]⟩, ⟨0x04, 2, [0, 20, 1, 0, 0, 0]⟩, ⟨0x03, 2, [3, 0xff, 0xff, 0, 0, 0]⟩], some 5, some 5⟩
/-- From a PGW, on S5. -/
def classHeaders : HeadersSent := ⟨.pgw, 255, some .s5, .normal, false, [⟨0x20, 1, [0x0f, 0]⟩], none, none⟩

/-- The UDP Port, PDCP PDU Number and Service Class Indicator extension headers have the length 1, that is 4 octets; the Long PDCP PDU Number has the length 2, that is 8 octets. -/
abbrev fixedLengths : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.1"⟩, ⟨"29.281", "5.2.2.2"⟩, ⟨"29.281", "5.2.2.2A"⟩, ⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := ∃ h ∈ x.headers, (fixedUnits h.type).isSome = true
  demands x := ∀ h ∈ x.headers, ∀ n ∈ fixedUnits h.type, h.units = n
  respected := forwardedHeaders
  broken := ⟨.gnb, 255, some .n3, .indirectForwarding, false, [⟨0x03, 1, [0, 1]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fixedLengths.watch : Watch fixedLengths where read := observe headersSent

/-- When data is forwarded in a handover, the spare bits of the PDCP PDU Number extension header are 0: bit 8 of octet 2 between two eNBs, on X2 or S1; bits 5 to 8 of octet 2 between two NG-RANs, on Xn or N3. -/
abbrev pdcpNumberSpareBits : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.use ≠ .normal ∧ 0xc0 ∈ x.types ∧ (pdcpNumberBits x.interface).isSome = true
  demands x := ∀ h ∈ x.headers, h.type = 0xc0 → ∀ b ∈ pdcpNumberBits x.interface, valueOf (h.content.take 2) < 2 ^ b
  respected := forwardedHeaders
  broken := ⟨.gnb, 255, some .xn, .directForwarding, false, [⟨0xc0, 1, [0x10, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcpNumberSpareBits.watch : Watch pdcpNumberSpareBits where read := observe headersSent

/-- In a Long PDCP PDU Number extension header, the bits 8 to 3 of octet 2 and the octets 5 to 7 are 0. -/
abbrev longNumberSpareBits : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.2A"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := 0x03 ∈ x.types ∨ 0x82 ∈ x.types
  demands x := ∀ h ∈ x.headers, h.type = 0x03 ∨ h.type = 0x82 → valueOf (h.content.take 3) < 2 ^ 18 ∧ h.content.drop 3 = [0, 0, 0]
  respected := longForwardedHeaders
  broken := ⟨.gnb, 255, some .xn, .directForwarding, false, [⟨0x03, 2, [4, 0, 1, 0, 0, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longNumberSpareBits.watch : Watch longNumberSpareBits where read := observe headersSent

/-- An eNB or a gNB uses the Long PDCP PDU Number extension header to forward downlink data during a handover: between eNBs directly on X2 or indirectly on S1, between NG-RANs directly on Xn or indirectly on N3. -/
abbrev longNumberForForwarding : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.2A"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.enb, .gnb, .ngEnb] ∧ (0x03 ∈ x.types ∨ 0x82 ∈ x.types)
  demands x := (x.use = .directForwarding ∧ x.interface ∈ [some .x2, some .xn]) ∨ (x.use = .indirectForwarding ∧ x.interface ∈ [some .s1u, some .n3])
  respected := longForwardedHeaders
  broken := ⟨.gnb, 255, some .n3, .normal, false, [⟨0x03, 2, [0, 0, 1, 0, 0, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longNumberForForwarding.watch : Watch longNumberForForwarding where read := observe headersSent

/-- A G-PDU has either the PDCP PDU Number or the Long PDCP PDU Number extension header, not both. -/
abbrev oneKindOfPdcpNumber : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.2A"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := 0xc0 ∈ x.types ∨ 0x03 ∈ x.types ∨ 0x82 ∈ x.types
  demands x := ¬ (0xc0 ∈ x.types ∧ (0x03 ∈ x.types ∨ 0x82 ∈ x.types))
  respected := longForwardedHeaders
  broken := ⟨.gnb, 255, some .xn, .directForwarding, false, [⟨0xc0, 1, [0, 1]⟩, ⟨0x03, 2, [0, 0, 1, 0, 0, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneKindOfPdcpNumber.watch : Watch oneKindOfPdcpNumber where read := observe headersSent

/-- For the Long PDCP PDU Number, a source eNB or gNB uses the type 0000 0011 and not 1000 0010. -/
abbrev longNumberType : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.enb, .gnb] ∧ x.relayed = false ∧ (0x03 ∈ x.types ∨ 0x82 ∈ x.types)
  demands x := 0x82 ∉ x.types
  respected := longForwardedHeaders
  broken := ⟨.gnb, 255, some .xn, .directForwarding, false, [⟨0x82, 2, [0, 0, 1, 0, 0, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longNumberType.watch : Watch longNumberType where read := observe headersSent

/-- For the PDU Set Information Container, a UPF or a gNB uses the type 0000 0100 and not 1000 0110. -/
abbrev setContainerType : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.1"⟩, ⟨"29.281", "5.2.2.8"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.kind ∈ [.upf, .gnb] ∧ x.relayed = false ∧ (0x04 ∈ x.types ∨ 0x86 ∈ x.types)
  demands x := 0x86 ∉ x.types
  respected := forwardedHeaders
  broken := ⟨.upf, 255, some .n3, .normal, false, [⟨0x85, 1, [0, 5]⟩, ⟨0x86, 2, [0, 20, 1, 0, 0, 0]⟩], some 5, some 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setContainerType.watch : Watch setContainerType where read := observe headersSent

/-- Among several extension headers, the PDU Session Container should be the first one. -/
abbrev sessionContainerFirst : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := 2 ≤ x.headers.length ∧ 0x85 ∈ x.types
  demands x := x.types.head? = some 0x85
  respected := forwardedHeaders
  broken := ⟨.gnb, 255, some .n3, .indirectForwarding, false, [⟨0xc0, 1, [0, 1]⟩, ⟨0x85, 1, [0, 5]⟩], some 5, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionContainerFirst.watch : Watch sessionContainerFirst where read := observe headersSent

/-- Among several extension headers, the PDU Set Information Container should be the second one, after the PDU Session Container; the first one if there is no PDU Session Container. -/
abbrev setContainerNext : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .should
  actors := ["GTP-U entity"]
  applies x := 2 ≤ x.headers.length ∧ (0x04 ∈ x.types ∨ 0x86 ∈ x.types)
  demands x := x.types[if 0x85 ∈ x.types then 1 else 0]? ∈ [some 0x04, some 0x86]
  respected := forwardedHeaders
  broken := ⟨.gnb, 255, some .n3, .indirectForwarding, false, [⟨0x85, 1, [0, 5]⟩, ⟨0xc0, 1, [0, 1]⟩, ⟨0x04, 2, [0, 20, 1, 0, 0, 0]⟩], some 5, some 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setContainerNext.watch : Watch setContainerNext where read := observe headersSent

/-- The QFI is the same in the PDU Session Container and in the PDU Set Information Container. -/
abbrev sameQfiInBoth : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.sessionQfi.isSome = true ∧ x.setQfi.isSome = true
  demands x := x.sessionQfi = x.setQfi
  respected := forwardedHeaders
  broken := ⟨.upf, 255, some .n3, .normal, false, [⟨0x85, 1, [0, 5]⟩, ⟨0x04, 2, [0, 24, 1, 0, 0, 0]⟩], some 5, some 6⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameQfiInBoth.watch : Watch sameQfiInBoth where read := observe headersSent

/-- A G-PDU over N3 or N9, between the 5G-AN and a UPF or between two UPFs, or over N3mb or N19mb, from the MB-UPF, has the PDU Session Container. -/
abbrev sessionContainerPresent : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.7"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.type = 255 ∧ x.interface ∈ [some .n3, some .n9, some .n3mb, some .n19mb]
  demands x := 0x85 ∈ x.types
  respected := forwardedHeaders
  broken := ⟨.upf, 255, some .n9, .normal, false, [], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionContainerPresent.watch : Watch sessionContainerPresent where read := observe headersSent

/-- A G-PDU may have the Service Class Indicator over Gn/Gp, S5/S8 and S4; the RAN Container over X2; the Xw RAN Container over Xw; the NR RAN Container over X2-U, Xn-U and F1-U; the PDU Set Information Container over N3, N9, Xn-U and F1-U. -/
abbrev mayHaveContainer : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.3"⟩, ⟨"29.281", "5.2.2.4"⟩, ⟨"29.281", "5.2.2.5"⟩, ⟨"29.281", "5.2.2.6"⟩, ⟨"29.281", "5.2.2.8"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.type = 255
  demands x := ∃ t ∈ x.types, ∃ i ∈ x.interface, i ∈ interfacesOf t
  respected := forwardedHeaders
  broken := ⟨.gnb, 255, some .n3, .normal, false, [⟨0x85, 1, [16, 5]⟩], some 5, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayHaveContainer.watch : Watch mayHaveContainer where read := observe headersSent

/-- The octet 3 of the Service Class Indicator extension header is 0. -/
abbrev serviceClassSpareOctet : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := 0x20 ∈ x.types
  demands x := ∀ h ∈ x.headers, h.type = 0x20 → h.content.drop 1 = [0]
  respected := classHeaders
  broken := ⟨.pgw, 255, some .s5, .normal, false, [⟨0x20, 1, [1, 1]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceClassSpareOctet.watch : Watch serviceClassSpareOctet where read := observe headersSent

/-- The Service Class Indicator is operator-specific, with bit 8 at 0, from 0 to 0000 1111. The other values, and the standardised ones with bit 8 at 1, are spare for future use. -/
abbrev serviceClassValue : Rule HeadersSent where
  sources := [⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := 0x20 ∈ x.types
  demands x := ∀ h ∈ x.headers, h.type = 0x20 → valueOf (h.content.take 1) ≤ 0x0f
  respected := classHeaders
  broken := ⟨.pgw, 255, some .s5, .normal, false, [⟨0x20, 1, [0x81, 0]⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceClassValue.watch : Watch serviceClassValue where read := observe headersSent

/-- The Service Class Indicator that a node gives to a T-PDU. `before`: the one that it gave to another T-PDU whose application needs a similar radio resource management treatment in GERAN.
From: 29.281 5.2.2.3 -/
structure ServiceClassChoice where
  before : Option Nat
  value : Nat
deriving DecidableEq
def serviceClassChoices (s : GtpuStep) : List ServiceClassChoice := match s.cause with
  | .tpduFromAbove _ _ { treatment := some t, .. } => s.sent.flatMap fun x => (x.message.header? 0x20).toList.map fun h => ⟨s.before.treatments.get? t, (h.content.headD 0).toNat⟩
  | _ => []

/-- Applications with a similar radio resource management treatment in GERAN have the same Service Class Indicator. -/
abbrev sameTreatmentSameClass : Rule ServiceClassChoice where
  sources := [⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.before.isSome = true
  demands x := x.before = some x.value
  respected := ⟨some 3, 3⟩
  broken := ⟨some 3, 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameTreatmentSameClass.watch : Watch sameTreatmentSameClass where read := observe serviceClassChoices

/-- A G-PDU received with a Service Class Indicator. `used`: the node uses this information. `discarded`: it discards the G-PDU. `none`: the course does not say.
From: 29.281 5.2.2.3 -/
structure ServiceClassReceived where
  kind : GtpNodeKind
  interface : UserInterface
  used : Option Bool := none
  discarded : Option Bool := none
deriving DecidableEq
def serviceClassesReceived (s : GtpuStep) : List ServiceClassReceived := match s.brought with
  | some m => if m.message.type != 255 || (m.message.header? 0x20).isNone then [] else m.tunnel.toList.flatMap fun t => match s.act with
    | .uses .serviceClass b => [⟨s.start.config.kind, t.interface, some b, none⟩]
    | .discards b => [⟨s.start.config.kind, t.interface, none, some b⟩]
    | .delivers .. | .relays _ => [⟨s.start.config.kind, t.interface, none, some false⟩]
    | _ => []
  | none => []

/-- An eNodeB, a RNC or a MME ignores a Service Class Indicator received over S1-U, S12, Iu, S11-U or any other interface than Gn/Gp, S5/S8 and S4. -/
abbrev serviceClassIgnored : Rule ServiceClassReceived where
  sources := [⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node", "MME"]
  applies x := x.kind ∈ [.enb, .rnc, .mme] ∧ x.interface ∉ [.gn, .gp, .s5, .s8, .s4] ∧ x.used.isSome = true
  demands x := x.used = some false
  respected := ⟨.enb, .s1u, some false, some false⟩
  broken := ⟨.enb, .s1u, some true, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceClassIgnored.watch : Watch serviceClassIgnored where read := observe serviceClassesReceived

/-- It still handles the G-PDU. -/
abbrev gpduStillHandled : Rule ServiceClassReceived where
  sources := [⟨"29.281", "5.2.2.3"⟩]
  strength := .must
  actors := ["GTP-U entity", "RAN node", "MME"]
  applies x := x.kind ∈ [.enb, .rnc, .mme] ∧ x.interface ∉ [.gn, .gp, .s5, .s8, .s4] ∧ x.discarded.isSome = true
  demands x := x.discarded = some false
  respected := ⟨.enb, .s1u, some false, some false⟩
  broken := ⟨.enb, .s1u, some false, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpduStillHandled.watch : Watch gpduStillHandled where read := observe serviceClassesReceived

end FiveG.Gtpu
