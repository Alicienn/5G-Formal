import FiveG.Sdap.Transfer

/-! The rules that map QoS flows to DRBs and PC5 QoS flows to SL-DRBs, and the End-Marker Control PDU (37.324 5.3, 5.5, 6.2.3). -/
namespace FiveG.Sdap
open FiveG.NrRlc (Octets bitsAt)

/-- What can bear on the stored mapping rule of a flow. `configured b`, `released`: RRC configures a rule to this bearer for the flow, or releases it. `reflective b`: a DL SDAP data PDU of the flow comes from this DRB with RDI set to 1. `rdiZero`: with RDI set to 0.
`headerless`: a PDU comes from a DRB without DL SDAP header. `mrbPdu`, `sidelinkPdu`: a PDU from an MRB, or from an SL-DRB. `bearerReleased b`: RRC indicates that this bearer is released. `established`: RRC configures the entity as a whole. `other`: anything else, or one of these for another flow.
From: 37.324 5.3, 37.324 5.5 -/
inductive RuleCause where
  | configured (bearer : Nat)
  | released
  | reflective (bearer : Nat)
  | rdiZero
  | headerless
  | mrbPdu
  | sidelinkPdu
  | bearerReleased (bearer : Nat)
  | other
deriving DecidableEq

/-- The mapping rule that an entity has for a flow after something happened. `before`: the bearer that the rule gave until then. `now`: the one that it gives now; `none`: there is no rule.
From: 37.324 5.3, 37.324 5.5 -/
structure RuleKept where
  sidelink : Bool := false
  cause : RuleCause
  before : Option Nat
  now : Option Nat
deriving DecidableEq

def SdapMoment.causeFor (m : SdapMoment) (flow : Nat) : RuleCause := match m.act with
  | .ruleConfigured f b => if f = flow then .configured b else .other
  | .ruleReleased f => if f = flow then .released else .other
  | .bearerReleased b => .bearerReleased b
  | .receives b p => if m.before.scope.isSidelink then .sidelinkPdu else if (m.before.bearer b).any (·.mrb) then .mrbPdu else match m.before.downlinkHeader b p with
    | some h => if h.flow ≠ flow then .other else if h.high = 1 then .reflective b else .rdiZero
    | none => if m.before.atUe && m.before.scope == .pduSession && (m.before.bearer b).any (!·.receiveHeader) then .headerless else .other
  | _ => .other

/-- Not at the establishment nor at the release of the entity, when all rules come or go. -/
def SdapMoment.rulesKept (m : SdapMoment) : List RuleKept := match m.act with
  | .configured _ | .releaseAsked => []
  | _ => if !m.before.exists_ then [] else m.notes.filterMap fun
    | .keepsRule f b => some ⟨m.before.scope.isSidelink, m.causeFor f, m.before.rules[f]?, b⟩
    | _ => none
def RuleCause.configures : RuleCause → Option Nat | .configured b => some b | _ => none
def RuleCause.reflects : RuleCause → Option Nat | .reflective b => some b | _ => none
def RuleCause.takesAway : RuleCause → Option Nat | .bearerReleased b => some b | _ => none

/-- When RRC configures an UL QoS flow to DRB mapping rule for a QoS flow, the entity stores it. -/
abbrev storesUplinkRule : Rule RuleKept where
  sources := [⟨"37.324", "5.3.1"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = false ∧ x.cause.configures ≠ none
  demands x := x.now = x.cause.configures
  respected := ⟨false, .configured 2, some 1, some 2⟩
  broken := ⟨false, .configured 2, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesUplinkRule.watch : Watch storesUplinkRule where read := survey SdapMoment.rulesKept

/-- When RRC releases the UL QoS flow to DRB mapping rule of a QoS flow, the entity removes it. -/
abbrev removesUplinkRule : Rule RuleKept where
  sources := [⟨"37.324", "5.3.1"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = false ∧ x.cause = .released
  demands x := x.now = none
  respected := ⟨false, .released, some 1, none⟩
  broken := ⟨false, .released, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesUplinkRule.watch : Watch removesUplinkRule where read := survey SdapMoment.rulesKept

/-- For a DL SDAP data PDU with RDI set to 1, the entity stores the QoS flow to DRB mapping of the PDU as the rule for the UL. -/
abbrev storesReflectedRule : Rule RuleKept where
  sources := [⟨"37.324", "5.3.2"⟩, ⟨"37.324", "5.2.2"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.4"⟩, ⟨"37.324", "6.3.7"⟩, ⟨"37.324", "3.1"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause.reflects ≠ none
  demands x := x.now = x.cause.reflects
  respected := ⟨false, .reflective 2, some 1, some 2⟩
  broken := ⟨false, .reflective 2, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesReflectedRule.watch : Watch storesReflectedRule where read := survey SdapMoment.rulesKept

/-- For a DL SDAP data PDU with RDI set to 0, there is no action on the mapping rule. -/
abbrev rdiZeroChangesNoRule : Rule RuleKept where
  sources := [⟨"37.324", "6.3.7"⟩, ⟨"37.324", "5.3.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause = .rdiZero
  demands x := x.now = x.before
  respected := ⟨false, .rdiZero, some 1, some 1⟩
  broken := ⟨false, .rdiZero, some 1, some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rdiZeroChangesNoRule.watch : Watch rdiZeroChangesNoRule where read := survey SdapMoment.rulesKept

/-- Reflective mapping is performed only if DL SDAP header is configured: a PDU from a DRB without it changes no rule. -/
abbrev noReflectionWithoutHeader : Rule RuleKept where
  sources := [⟨"37.324", "4.2.2"⟩, ⟨"37.324", "5.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause = .headerless
  demands x := x.now = x.before
  respected := ⟨false, .headerless, some 1, some 1⟩
  broken := ⟨false, .headerless, some 1, some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReflectionWithoutHeader.watch : Watch noReflectionWithoutHeader where read := survey SdapMoment.rulesKept

/-- Reflective QoS flow to MRB mapping is not supported: a PDU from an MRB changes no rule. -/
abbrev noReflectionFromMrb : Rule RuleKept where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause = .mrbPdu
  demands x := x.now = x.before
  respected := ⟨false, .mrbPdu, none, none⟩
  broken := ⟨false, .mrbPdu, none, some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReflectionFromMrb.watch : Watch noReflectionFromMrb where read := survey SdapMoment.rulesKept

/-- Reflective PC5 QoS flow to SL-DRB mapping is not supported: a PDU from an SL-DRB changes no rule. -/
abbrev noReflectionInSidelink : Rule RuleKept where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause = .sidelinkPdu
  demands x := x.now = x.before
  respected := ⟨true, .sidelinkPdu, some 1, some 1⟩
  broken := ⟨true, .sidelinkPdu, some 1, some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReflectionInSidelink.watch : Watch noReflectionInSidelink where read := survey SdapMoment.rulesKept

/-- When RRC indicates that a DRB is released, the entity removes all the QoS flow to DRB mappings to this DRB. -/
abbrev drbReleaseRemovesRules : Rule RuleKept where
  sources := [⟨"37.324", "5.3.3"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = false ∧ x.cause.takesAway ≠ none ∧ x.before = x.cause.takesAway
  demands x := x.now = none
  respected := ⟨false, .bearerReleased 1, some 1, none⟩
  broken := ⟨false, .bearerReleased 1, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drbReleaseRemovesRules.watch : Watch drbReleaseRemovesRules where read := survey SdapMoment.rulesKept

/-- The entity stores each PC5 QoS flow to SL-DRB mapping rule that RRC configures for a PC5 QoS flow. -/
abbrev storesSidelinkRule : Rule RuleKept where
  sources := [⟨"37.324", "5.5.1"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = true ∧ x.cause.configures ≠ none
  demands x := x.now = x.cause.configures
  respected := ⟨true, .configured 2, some 1, some 2⟩
  broken := ⟨true, .configured 2, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSidelinkRule.watch : Watch storesSidelinkRule where read := survey SdapMoment.rulesKept

/-- When RRC releases the PC5 QoS flow to SL-DRB mapping rule of a PC5 QoS flow, the entity removes it. -/
abbrev removesSidelinkRule : Rule RuleKept where
  sources := [⟨"37.324", "5.5.1"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = true ∧ x.cause = .released
  demands x := x.now = none
  respected := ⟨true, .released, some 1, none⟩
  broken := ⟨true, .released, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesSidelinkRule.watch : Watch removesSidelinkRule where read := survey SdapMoment.rulesKept

/-- When RRC indicates that an SL-DRB is released, the entity removes all the PC5 QoS flow to SL-DRB mappings to this SL-DRB. -/
abbrev slDrbReleaseRemovesRules : Rule RuleKept where
  sources := [⟨"37.324", "5.5.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.sidelink = true ∧ x.cause.takesAway ≠ none ∧ x.before = x.cause.takesAway
  demands x := x.now = none
  respected := ⟨true, .bearerReleased 1, some 1, none⟩
  broken := ⟨true, .bearerReleased 1, some 1, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrbReleaseRemovesRules.watch : Watch slDrbReleaseRemovesRules where read := survey SdapMoment.rulesKept

/-- Nothing else changes a mapping rule: not what concerns another flow, nor the release of another bearer. -/
abbrev rulesStayOtherwise : Rule RuleKept where
  sources := [⟨"37.324", "5.3.1"⟩, ⟨"37.324", "5.3.2"⟩, ⟨"37.324", "5.3.3"⟩, ⟨"37.324", "5.5.1"⟩, ⟨"37.324", "5.5.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.cause = .other ∨ (x.cause.takesAway ≠ none ∧ x.before ≠ x.cause.takesAway)
  demands x := x.now = x.before
  respected := ⟨false, .other, some 1, some 1⟩
  broken := ⟨false, .bearerReleased 2, some 1, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesStayOtherwise.watch : Watch rulesStayOtherwise where read := survey SdapMoment.rulesKept

/-! ## End marker -/

/-- What makes an SDAP entity consider an end-marker control PDU for a flow.
From: 37.324 5.3.1, 37.324 5.3.2, 37.324 5.5.1 -/
inductive MarkerOccasion where
  | uplinkRule
  | reflectiveMapping
  | sidelinkRule
  | other
deriving DecidableEq

/-- The end-marker control PDUs that an entity submits after something happened. `flow`, `bearer`: of the rule configured or reflected. `stored`: the bearer that the rule stored until then gives, and `storedHeader`: that bearer has SDAP header for what the entity sends.
`sent`: the bearer and the QFI or PQFI of each end marker submitted.
From: 37.324 5.3.1, 37.324 5.3.2, 37.324 5.5.1 -/
structure MarkerDue where
  occasion : MarkerOccasion
  flow : Nat := 0
  bearer : Nat := 0
  stored : Option Nat := none
  storedHeader : Bool := false
  default : Option Nat := none
  sent : List (Nat × Nat)
deriving DecidableEq

def SdapMoment.markerDue (m : SdapMoment) : List MarkerDue :=
  let e := m.before; let sent := m.markers.map fun (b, p) => (b, bitsAt p 2 6)
  let due (o : MarkerOccasion) (f b : Nat) : List MarkerDue :=
    let s := e.rules[f]?; let headed (i : Option Nat) := (i.bind e.bearer).any (·.sendHeader)
    if m.after.hidden && s == none && e.default != none && !headed e.default then [] else [⟨o, f, b, s, headed s, e.default, sent⟩]
  let nothing : List MarkerDue := if sent.isEmpty then [] else [{ occasion := .other, sent := sent }]
  if !(e.atUe || e.scope.isSidelink) then [] else if !e.exists_ then nothing else match m.act with
    | .sduFromAbove .. => []
    | .ruleConfigured f b => if e.scope == .pduSession then due .uplinkRule f b else if e.scope == .sidelinkUnicast then due .sidelinkRule f b else nothing
    | .receives b p => match e.downlinkHeader b p with
      | some h => if h.high = 1 then due .reflectiveMapping h.flow b else nothing
      | none => nothing
    | _ => nothing

/-- The bearer that shall carry an end marker: the default one when no rule was stored; the one of the stored rule when the new rule is different and that bearer has SDAP header. -/
def MarkerDue.expected (x : MarkerDue) : Option Nat := match x.occasion, x.stored with
  | .other, _ => none
  | _, none => x.default
  | _, some b => if b ≠ x.bearer ∧ x.storedHeader = true then some b else none

/-- When RRC configures an UL QoS flow to DRB mapping rule, the entity is already established, there is no rule stored for the QoS flow and a default DRB is configured, the entity submits an end-marker control PDU for the flow on the default DRB. -/
abbrev markerUplinkRuleOnDefault : Rule MarkerDue where
  sources := [⟨"37.324", "5.3.1"⟩, ⟨"37.324", "6.1.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .uplinkRule ∧ x.stored = none ∧ x.default ≠ none
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.default = some s.1
  respected := { occasion := .uplinkRule, flow := 9, bearer := 2, default := some 1, sent := [(1, 9)] }
  broken := { occasion := .uplinkRule, flow := 9, bearer := 2, default := some 1, sent := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerUplinkRuleOnDefault.watch : Watch markerUplinkRuleOnDefault where read := survey SdapMoment.markerDue

/-- When RRC configures an UL QoS flow to DRB mapping rule, the stored rule of the QoS flow is different and its DRB has SDAP header for what the UE sends, the entity submits an end-marker control PDU for the flow on the DRB of the stored rule. -/
abbrev markerUplinkRuleOnOldBearer : Rule MarkerDue where
  sources := [⟨"37.324", "5.3.1"⟩, ⟨"37.324", "6.1.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .uplinkRule ∧ x.stored ≠ none ∧ x.stored ≠ some x.bearer ∧ x.storedHeader = true
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.stored = some s.1
  respected := { occasion := .uplinkRule, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(3, 9)] }
  broken := { occasion := .uplinkRule, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(1, 9)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerUplinkRuleOnOldBearer.watch : Watch markerUplinkRuleOnOldBearer where read := survey SdapMoment.markerDue

/-- When a DL SDAP data PDU comes with RDI set to 1, the entity is already established, there is no rule stored for the QoS flow and a default DRB is configured, the entity submits an end-marker control PDU for the flow on the default DRB. -/
abbrev markerReflectionOnDefault : Rule MarkerDue where
  sources := [⟨"37.324", "5.3.2"⟩, ⟨"37.324", "6.1.2"⟩, ⟨"37.324", "5.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .reflectiveMapping ∧ x.stored = none ∧ x.default ≠ none
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.default = some s.1
  respected := { occasion := .reflectiveMapping, flow := 9, bearer := 2, default := some 1, sent := [(1, 9)] }
  broken := { occasion := .reflectiveMapping, flow := 9, bearer := 2, default := some 1, sent := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerReflectionOnDefault.watch : Watch markerReflectionOnDefault where read := survey SdapMoment.markerDue

/-- When a DL SDAP data PDU comes with RDI set to 1, the stored rule of the QoS flow is different and its DRB has SDAP header for what the UE sends, the entity submits an end-marker control PDU for the flow on the DRB of the stored rule. -/
abbrev markerReflectionOnOldBearer : Rule MarkerDue where
  sources := [⟨"37.324", "5.3.2"⟩, ⟨"37.324", "6.1.2"⟩, ⟨"37.324", "5.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .reflectiveMapping ∧ x.stored ≠ none ∧ x.stored ≠ some x.bearer ∧ x.storedHeader = true
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.stored = some s.1
  respected := { occasion := .reflectiveMapping, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(3, 9)] }
  broken := { occasion := .reflectiveMapping, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(1, 9)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerReflectionOnOldBearer.watch : Watch markerReflectionOnOldBearer where read := survey SdapMoment.markerDue

/-- When in unicast of NR sidelink communication, RRC configures a PC5 QoS flow to SL-DRB mapping rule, the entity is already established, there is no rule stored for the PC5 QoS flow and a default SL-DRB is configured, the entity submits an end-marker control PDU for the flow on the default SL-DRB. -/
abbrev markerSidelinkRuleOnDefault : Rule MarkerDue where
  sources := [⟨"37.324", "5.5.1"⟩, ⟨"37.324", "6.1.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .sidelinkRule ∧ x.stored = none ∧ x.default ≠ none
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.default = some s.1
  respected := { occasion := .sidelinkRule, flow := 9, bearer := 2, default := some 1, sent := [(1, 9)] }
  broken := { occasion := .sidelinkRule, flow := 9, bearer := 2, default := some 1, sent := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerSidelinkRuleOnDefault.watch : Watch markerSidelinkRuleOnDefault where read := survey SdapMoment.markerDue

/-- When in unicast of NR sidelink communication, RRC configures a PC5 QoS flow to SL-DRB mapping rule, the stored rule of the PC5 QoS flow is different and its SL-DRB has SDAP header for what the UE sends, the entity submits an end-marker control PDU for the flow on the SL-DRB of the stored rule. -/
abbrev markerSidelinkRuleOnOldBearer : Rule MarkerDue where
  sources := [⟨"37.324", "5.5.1"⟩, ⟨"37.324", "6.1.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.occasion = .sidelinkRule ∧ x.stored ≠ none ∧ x.stored ≠ some x.bearer ∧ x.storedHeader = true
  demands x := x.sent.map (·.2) = [x.flow] ∧ ∀ s ∈ x.sent, x.stored = some s.1
  respected := { occasion := .sidelinkRule, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(3, 9)] }
  broken := { occasion := .sidelinkRule, flow := 9, bearer := 2, stored := some 3, storedHeader := true, default := some 1, sent := [(1, 9)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerSidelinkRuleOnOldBearer.watch : Watch markerSidelinkRuleOnOldBearer where read := survey SdapMoment.markerDue

/-- In all other cases the entity submits no end-marker control PDU: when the entity is not established yet, so that the rule comes with its first configuration; when the rule is the one already stored, when the bearer of the stored rule has no SDAP header, when there is neither a stored rule nor a default bearer, in groupcast and broadcast, and when no rule is configured or reflected, such as for a PDU from a DRB without DL SDAP header. -/
abbrev markerOnlyThen : Rule MarkerDue where
  sources := [⟨"37.324", "5.3.1"⟩, ⟨"37.324", "5.3.2"⟩, ⟨"37.324", "5.5.1"⟩, ⟨"37.324", "6.1.2"⟩, ⟨"37.324", "5.2.2"⟩, ⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies x := x.expected = none
  demands x := x.sent = []
  respected := { occasion := .uplinkRule, flow := 9, bearer := 2, stored := some 2, storedHeader := true, sent := [] }
  broken := { occasion := .uplinkRule, flow := 9, bearer := 2, stored := some 2, storedHeader := true, sent := [(2, 9)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerOnlyThen.watch : Watch markerOnlyThen where read := survey SdapMoment.markerDue

/-- An end-marker control PDU that an entity submits.
From: 37.324 6.2.3 -/
structure MarkerWritten where
  pdu : Octets
deriving DecidableEq
def SdapMoment.markersWritten (m : SdapMoment) : List MarkerWritten := match m.act with
  | .sduFromAbove .. => []
  | _ => m.markers.map fun x => ⟨x.2⟩

/-- An End-Marker Control PDU is one octet, with D/C set to 0, R, and the QFI or PQFI. -/
abbrev markerIsOneOctet : Rule MarkerWritten where
  sources := [⟨"37.324", "6.2.3"⟩, ⟨"37.324", "6.3.3"⟩, ⟨"37.324", "6.3.4"⟩, ⟨"37.324", "6.3.8"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies _ := True
  demands x := x.pdu.length = 1 ∧ bitsAt x.pdu 0 1 = 0
  respected := ⟨[9]⟩
  broken := ⟨[9, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerIsOneOctet.watch : Watch markerIsOneOctet where read := survey SdapMoment.markersWritten

/-- The reserved bit of an End-Marker Control PDU is set to 0. -/
abbrev markerReservedBitIsZero : Rule MarkerWritten where
  sources := [⟨"37.324", "6.3.5"⟩, ⟨"37.324", "6.2.3"⟩]
  strength := .must
  actors := ["SDAP entity"]
  applies _ := True
  demands x := bitsAt x.pdu 1 1 = 0
  respected := ⟨[9]⟩
  broken := ⟨[73]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def markerReservedBitIsZero.watch : Watch markerReservedBitIsZero where read := survey SdapMoment.markersWritten

end FiveG.Sdap
