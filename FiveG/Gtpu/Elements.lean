import FiveG.Gtpu.Markers

/-! Information elements of the signalling messages (29.281 7.2, 7.3, 8). -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets bitsAt)

/-- The information elements of a signalling message that a node sends, in their order. `registered`: the Extension Identifier of its Private Extension is in the list of private enterprise numbers. `startTime`: when the GTP-U entity started, in seconds since 1900. `none`: the course does not say.
From: 29.281 8.1 -/
structure ElementsSent where
  type : Nat
  elements : List GtpElement
  registered : Option Bool := none
  startTime : Option Nat := none
deriving DecidableEq
def elementsSent (s : GtpuStep) : List ElementsSent := s.sent.flatMap fun x => if x.message.type ∉ [1, 2, 26, 31, 253, 254] || x.message.extensions.isNone then [] else
  [⟨x.message.type, x.message.elements, s.notes.findSome? fun | .enterpriseRegistered b => some b | _ => none, if x.relayed then none else s.before.startTime⟩]
def ElementsSent.values (x : ElementsSent) (type : Nat) : List Octets := (x.elements.filter (·.type == type)).map (·.value)

/-- The mandatory elements of each message: Recovery in an Echo Response; Tunnel Endpoint Identifier Data I and GTP-U Peer Address in an Error Indication; Extension Header Type List in a Supported Extension Headers Notification; GTP-U Tunnel Status Information in a Tunnel Status. -/
def mandatoryElements (type : Nat) : List Nat := match type with | 2 => [14] | 26 => [16, 133] | 31 => [141] | 253 => [230] | _ => []
/-- The optional ones besides the Private Extension: Recovery Time Stamp in an Echo Request, an Echo Response and an Error Indication. -/
def optionalElements (type : Nat) : List Nat := if type ∈ [1, 2, 26] then [231] else []

def errorElements : ElementsSent := ⟨26, [⟨16, [0, 0, 0, 7], true⟩, ⟨133, [10, 0, 0, 1], true⟩, ⟨231, [0xee, 0, 0, 1], true⟩, ⟨255, [0, 9, 1], true⟩], some true, some 0xee000001⟩
def echoElements : ElementsSent := ⟨2, [⟨14, [0], true⟩, ⟨231, [0xee, 0, 0, 1], true⟩, ⟨255, [0, 9, 1], true⟩], some true, some 0xee000001⟩
def statusElements : ElementsSent := ⟨253, [⟨230, [1], true⟩, ⟨255, [0, 9, 1], true⟩], some true, some 0xee000001⟩

/-- Each message has its mandatory elements: Recovery in an Echo Response; Tunnel Endpoint Identifier Data I and GTP-U Peer Address in an Error Indication; the Extension Header Type List in a Supported Extension Headers Notification; the GTP-U Tunnel Status Information in a Tunnel Status. -/
abbrev mandatoryElementsPresent : Rule ElementsSent where
  sources := [⟨"29.281", "7.2.2"⟩, ⟨"29.281", "7.2.3"⟩, ⟨"29.281", "7.3.1"⟩, ⟨"29.281", "7.3.3"⟩, ⟨"29.281", "6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := mandatoryElements x.type ≠ []
  demands x := ∀ t ∈ mandatoryElements x.type, x.values t ≠ []
  respected := errorElements
  broken := ⟨26, [⟨16, [0, 0, 0, 7], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryElementsPresent.watch : Watch mandatoryElementsPresent where read := observe elementsSent

/-- A message has no other elements than its mandatory ones, the Private Extension, and the Recovery Time Stamp for an Echo Request, an Echo Response and an Error Indication. -/
abbrev noOtherElements : Rule ElementsSent where
  sources := [⟨"29.281", "7.2.1"⟩, ⟨"29.281", "7.2.2"⟩, ⟨"29.281", "7.2.3"⟩, ⟨"29.281", "7.3.1"⟩, ⟨"29.281", "7.3.2.1"⟩, ⟨"29.281", "7.3.3"⟩, ⟨"29.281", "8.1"⟩, ⟨"29.281", "8.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := ∀ e ∈ x.elements, e.type ∈ mandatoryElements x.type ++ optionalElements x.type ++ [255]
  respected := errorElements
  broken := ⟨254, [⟨231, [0xee, 0, 0, 1], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherElements.watch : Watch noOtherElements where read := observe elementsSent

/-- The elements are sorted, with their types in ascending order. -/
abbrev elementsInOrder : Rule ElementsSent where
  sources := [⟨"29.281", "8.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := 2 ≤ x.elements.length
  demands x := (x.elements.map (·.type)).Pairwise (· ≤ ·)
  respected := errorElements
  broken := ⟨2, [⟨231, [0xee, 0, 0, 1], true⟩, ⟨14, [0], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsInOrder.watch : Watch elementsInOrder where read := observe elementsSent

/-- Each element is in the TV or the TLV format, and its Length says how many octets its value has; for the Extension Header Type List, how many types there are. -/
abbrev elementsAreWhole : Rule ElementsSent where
  sources := [⟨"29.281", "8.1"⟩, ⟨"29.281", "8.5"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.elements ≠ []
  demands x := ∀ e ∈ x.elements, e.whole = true
  respected := errorElements
  broken := ⟨31, [⟨141, [0x85], false⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsAreWhole.watch : Watch elementsAreWhole where read := observe elementsSent

/-- The restart counter of the Recovery element is 0. -/
abbrev restartCounterIsZero : Rule ElementsSent where
  sources := [⟨"29.281", "7.2.2"⟩, ⟨"29.281", "8.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 14 ≠ []
  demands x := ∀ v ∈ x.values 14, v = [0]
  respected := echoElements
  broken := ⟨2, [⟨14, [3], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartCounterIsZero.watch : Watch restartCounterIsZero where read := observe elementsSent

/-- The GTP-U Peer Address has 4 octets for an IPv4 address or 16 for an IPv6 address. -/
abbrev peerAddressLength : Rule ElementsSent where
  sources := [⟨"29.281", "8.4"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 133 ≠ []
  demands x := ∀ v ∈ x.values 133, v.length = 4 ∨ v.length = 16
  respected := errorElements
  broken := ⟨26, [⟨16, [0, 0, 0, 7], true⟩, ⟨133, [10, 0, 1], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerAddressLength.watch : Watch peerAddressLength where read := observe elementsSent

/-- The bits 2 to 8 of the GTP-U Tunnel Status Information are 0. -/
abbrev statusSpareIsZero : Rule ElementsSent where
  sources := [⟨"29.281", "8.7"⟩, ⟨"29.281", "8.1"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 230 ≠ []
  demands x := ∀ v ∈ x.values 230, valueOf (v.take 1) ≤ 1
  respected := statusElements
  broken := ⟨253, [⟨230, [3], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusSpareIsZero.watch : Watch statusSpareIsZero where read := observe elementsSent

/-- The GTP-U Tunnel Status Information has 1 octet and the Recovery Time Stamp 4: other octets are present only if explicitly specified, and none is. -/
abbrev noExtraOctets : Rule ElementsSent where
  sources := [⟨"29.281", "8.7"⟩, ⟨"29.281", "8.8"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 230 ≠ [] ∨ x.values 231 ≠ []
  demands x := (∀ v ∈ x.values 230, v.length = 1) ∧ ∀ v ∈ x.values 231, v.length = 4
  respected := statusElements
  broken := ⟨253, [⟨230, [1, 0], true⟩], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExtraOctets.watch : Watch noExtraOctets where read := observe elementsSent

/-- The Recovery Time Stamp is the UTC time when the GTP-U entity started, in seconds since 1900. -/
abbrev timeStampIsStartTime : Rule ElementsSent where
  sources := [⟨"29.281", "8.8"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 231 ≠ [] ∧ x.startTime.isSome = true
  demands x := ∀ t ∈ x.startTime, ∀ v ∈ x.values 231, valueOf (v.take 4) = t
  respected := errorElements
  broken := ⟨1, [⟨231, [0xee, 0, 0, 2], true⟩], none, some 0xee000001⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeStampIsStartTime.watch : Watch timeStampIsStartTime where read := observe elementsSent

/-- An Echo Request, an Echo Response and an Error Indication may have a Recovery Time Stamp. -/
abbrev mayTellStartTime : Rule ElementsSent where
  sources := [⟨"29.281", "7.2.1"⟩, ⟨"29.281", "7.2.2"⟩, ⟨"29.281", "7.3.1"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.type ∈ [1, 2, 26]
  demands x := x.values 231 ≠ []
  respected := errorElements
  broken := ⟨1, [], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellStartTime.watch : Watch mayTellStartTime where read := observe elementsSent

/-- Any signalling message may have one or more Private Extensions. -/
abbrev mayExtendPrivately : Rule ElementsSent where
  sources := [⟨"29.281", "8.6"⟩, ⟨"29.281", "7.2.1"⟩, ⟨"29.281", "7.2.2"⟩, ⟨"29.281", "7.3.1"⟩, ⟨"29.281", "7.3.2.1"⟩, ⟨"29.281", "7.3.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.values 255 ≠ []
  respected := errorElements
  broken := ⟨1, [], none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayExtendPrivately.watch : Watch mayExtendPrivately where read := observe elementsSent

/-- A Private Extension begins with an Extension Identifier of 2 octets, which is a value of the list of private enterprise numbers. -/
abbrev privateExtensionIsIdentified : Rule ElementsSent where
  sources := [⟨"29.281", "8.6"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies x := x.values 255 ≠ []
  demands x := (∀ v ∈ x.values 255, 2 ≤ v.length) ∧ ∀ b ∈ x.registered, b = true
  respected := errorElements
  broken := ⟨1, [⟨255, [0, 9], true⟩], some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privateExtensionIsIdentified.watch : Watch privateExtensionIsIdentified where read := observe elementsSent

end FiveG.Gtpu
