import FiveG.Sdap.Entity

/-! SDAP entities, how they are configured, what they submit and what they deliver (37.324 4, 5.1, 5.2, 6). -/
namespace FiveG.Sdap
open FiveG.NrRlc (Octets bitsAt)

/-! ## Establishment, release and configuration -/

/-- Whether an SDAP entity exists after something happened. `asked`, `released`: RRC requests its establishment, its release.
From: 37.324 5.1 -/
structure SdapExistence where
  sidelink : Bool := false
  before : Bool
  asked : Bool := false
  released : Bool := false
  after_ : Bool
deriving DecidableEq
def SdapMoment.existence (m : SdapMoment) : List SdapExistence := m.notes.filterMap fun
  | .exists_ b => some ⟨m.after.scope.isSidelink, m.before.exists_, match m.act with | .configured _ => true | _ => false, m.act == .releaseAsked, b⟩
  | _ => none

/-- When RRC requests the establishment of an SDAP entity, the UE establishes one, for NR Uu and for unicast, groupcast or broadcast of NR sidelink communication. -/
abbrev establishesSdap : Rule SdapExistence where
  sources := [⟨"37.324", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.asked = true
  demands x := x.after_ = true
  respected := { before := false, asked := true, after_ := true }
  broken := { before := false, asked := true, after_ := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesSdap.watch : Watch establishesSdap where read := survey SdapMoment.existence

/-- Without such a request no SDAP entity comes into being. -/
abbrev establishesSdapOnlyThen : Rule SdapExistence where
  sources := [⟨"37.324", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.asked = false ∧ x.before = false
  demands x := x.after_ = false
  respected := { before := false, after_ := false }
  broken := { before := false, after_ := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesSdapOnlyThen.watch : Watch establishesSdapOnlyThen where read := survey SdapMoment.existence

/-- When RRC requests the release of an SDAP entity, the UE releases it, for NR Uu and for the sidelink. -/
abbrev releasesSdap : Rule SdapExistence where
  sources := [⟨"37.324", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.before = true ∧ x.asked = false ∧ x.released = true
  demands x := x.after_ = false
  respected := { before := true, released := true, after_ := false }
  broken := { before := true, released := true, after_ := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesSdap.watch : Watch releasesSdap where read := survey SdapMoment.existence

/-- Without a request to release it, an SDAP entity goes on existing. -/
abbrev keepsSdapOtherwise : Rule SdapExistence where
  sources := [⟨"37.324", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.released = false ∧ x.before = true
  demands x := x.after_ = true
  respected := { before := true, after_ := true }
  broken := { before := true, after_ := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsSdapOtherwise.watch : Watch keepsSdapOtherwise where read := survey SdapMoment.existence

/-- How many SDAP entities there are. `sessions`: how many PDU sessions, MBS sessions, or pairs of Destination Layer-2 ID and cast type the entity is for. `entities`: how many entities each of these has.
From: 37.324 4.2.2 -/
structure SdapEntityCount where
  sidelink : Bool
  sessions : Nat
  entities : Nat
deriving DecidableEq
def SdapMoment.entityCounts (m : SdapMoment) : List SdapEntityCount := m.notes.filterMap fun | .serves a b => some ⟨m.after.scope.isSidelink, a, b⟩ | _ => none

/-- How many SDAP entities a UE has in all.
From: 37.324 4.2.2 -/
structure SdapEntitiesOfUe where
  entities : Nat
deriving DecidableEq
def SdapMoment.entitiesOfUe (m : SdapMoment) : List SdapEntitiesOfUe := if !m.after.atUe then [] else m.notes.filterMap fun | .amongEntities n => some ⟨n⟩ | _ => none

/-- A UE may have several SDAP entities. -/
abbrev mayHaveSeveralSdap : Rule SdapEntitiesOfUe where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .may
  actors := ["RRC"]
  applies _ := True
  demands x := 2 ≤ x.entities
  respected := ⟨2⟩
  broken := ⟨1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayHaveSeveralSdap.watch : Watch mayHaveSeveralSdap where read := survey SdapMoment.entitiesOfUe

/-- How an entity is configured after RRC configures something of it. -/
def SdapMoment.setup (m : SdapMoment) : List SdapConfig :=
  let s (rules : List FlowRule) : SdapConfig := ⟨m.after.scope, m.after.atUe, m.after.bearers, m.after.default, rules⟩
  match m.act with
  | .configured c => [s c.rules]
  | .bearerAdded _ | .defaultIs _ | .ruleConfigured .. => [s (m.after.rules.toList.map fun (f, b) => ⟨f, b⟩)]
  | _ => []

/-- There is one SDAP entity for each individual PDU session or MBS session in NR Uu. -/
abbrev oneSdapPerSession : Rule SdapEntityCount where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.sidelink = false
  demands x := x.sessions = 1 ∧ x.entities = 1
  respected := ⟨false, 1, 1⟩
  broken := ⟨false, 2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSdapPerSession.watch : Watch oneSdapPerSession where read := survey SdapMoment.entityCounts

/-- In NR sidelink communication the UE has one SDAP entity for each Destination Layer-2 ID and cast type. -/
abbrev oneSdapPerDestination : Rule SdapEntityCount where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.sidelink = true
  demands x := x.sessions = 1 ∧ x.entities = 1
  respected := ⟨true, 1, 1⟩
  broken := ⟨true, 1, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSdapPerDestination.watch : Watch oneSdapPerDestination where read := survey SdapMoment.entityCounts

/-- One QoS flow is mapped onto only one DRB at a time in the uplink, and one PC5 QoS flow onto only one SL-DRB at a time for transmission. -/
abbrev oneBearerPerFlow : Rule SdapConfig where
  sources := [⟨"37.324", "4.2.1"⟩, ⟨"37.324", "3.1"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.atUe = true ∧ x.scope ≠ .mbsSession
  demands x := ∀ a ∈ x.rules, ∀ b ∈ x.rules, a.flow = b.flow → a.bearer = b.bearer
  respected := { bearers := [⟨1, false, true, true⟩, ⟨2, false, true, true⟩], rules := [⟨5, 1⟩, ⟨6, 1⟩] }
  broken := { bearers := [⟨1, false, true, true⟩, ⟨2, false, true, true⟩], rules := [⟨5, 1⟩, ⟨5, 2⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneBearerPerFlow.watch : Watch oneBearerPerFlow where read := survey SdapMoment.setup

/-- Several QoS flows may be mapped onto one DRB, several MBS QoS flows onto one MRB, and several PC5 QoS flows onto one SL-DRB. -/
abbrev mayShareBearer : Rule SdapConfig where
  sources := [⟨"37.324", "4.2.1"⟩]
  strength := .may
  actors := ["RRC"]
  applies x := 2 ≤ x.rules.length
  demands x := ∃ a ∈ x.rules, ∃ b ∈ x.rules, a.flow ≠ b.flow ∧ a.bearer = b.bearer
  respected := { bearers := [⟨1, false, true, true⟩], rules := [⟨5, 1⟩, ⟨6, 1⟩] }
  broken := { bearers := [⟨1, false, true, true⟩, ⟨2, false, true, true⟩], rules := [⟨5, 1⟩, ⟨6, 2⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayShareBearer.watch : Watch mayShareBearer where read := survey SdapMoment.setup

/-- For an MBS session, SDAP maps MBS QoS flows to MRBs. -/
abbrev mbsUsesMrbs : Rule SdapConfig where
  sources := [⟨"37.324", "4.2.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.scope = .mbsSession
  demands x := ∀ b ∈ x.bearers, b.mrb = true
  respected := { scope := .mbsSession, bearers := [{ id := 1, mrb := true }] }
  broken := { scope := .mbsSession, bearers := [{ id := 1 }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsUsesMrbs.watch : Watch mbsUsesMrbs where read := survey SdapMoment.setup

/-- For a PDU session, SDAP maps QoS flows to DRBs, and in the sidelink PC5 QoS flows to SL-DRBs: to no MRB. -/
abbrev othersUseNoMrb : Rule SdapConfig where
  sources := [⟨"37.324", "4.2.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.scope ≠ .mbsSession
  demands x := ∀ b ∈ x.bearers, b.mrb = false
  respected := { bearers := [{ id := 1 }] }
  broken := { bearers := [{ id := 1, mrb := true }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def othersUseNoMrb.watch : Watch othersUseNoMrb where read := survey SdapMoment.setup

/-- There is no SDAP header for an MRB, in neither direction, whatever the session of the entity: that of an MBS session, or a PDU session. -/
abbrev noHeaderForMrb : Rule SdapBearer where
  sources := [⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.mrb = true
  demands x := x.sendHeader = false ∧ x.receiveHeader = false
  respected := { id := 1, mrb := true }
  broken := { id := 1, mrb := true, receiveHeader := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noHeaderForMrb.watch : Watch noHeaderForMrb where read := survey fun m => m.setup.flatMap (·.bearers)

/-- For groupcast and broadcast of NR sidelink communication, only SDAP data PDUs without SDAP header are supported. -/
abbrev noHeaderInGroupcast : Rule SdapConfig where
  sources := [⟨"37.324", "6.2.1"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.scope = .sidelinkGroupcast ∨ x.scope = .sidelinkBroadcast
  demands x := ∀ b ∈ x.bearers, b.sendHeader = false ∧ b.receiveHeader = false
  respected := { scope := .sidelinkGroupcast, bearers := [{ id := 1 }] }
  broken := { scope := .sidelinkBroadcast, bearers := [{ id := 1, sendHeader := true }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noHeaderInGroupcast.watch : Watch noHeaderInGroupcast where read := survey SdapMoment.setup

/-- The default DRB is always configured with UL SDAP header (sdap-HeaderUL). -/
abbrev defaultHasUplinkHeader : Rule SdapConfig where
  sources := [⟨"38.331", "SDAP-Config"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.scope = .pduSession ∧ x.default ≠ none
  demands x := ∀ b ∈ x.bearers, x.default = some b.id → (if x.atUe = true then b.sendHeader else b.receiveHeader) = true
  respected := { bearers := [{ id := 1, sendHeader := true }], default := some 1 }
  broken := { bearers := [{ id := 1, receiveHeader := true }], default := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultHasUplinkHeader.watch : Watch defaultHasUplinkHeader where read := survey SdapMoment.setup

/-! ## Sending -/

/-- What an entity has to submit because it is given an SDAP SDU. `stored`: the bearer that the mapping rule stored for the flow gives. `bearers`: those of the PDUs that it submits.
From: 37.324 5.2.1, 37.324 5.2.3 -/
structure SduMapping where
  sidelink : Bool := false
  maps : Bool := true
  stored : Option Nat
  default : Option Nat
  bearers : List Nat
deriving DecidableEq

/-- The rules on mapping are for what a UE sends for a PDU session or in the sidelink: `maps`. 37.324 does not say how the network maps a QoS flow in the downlink. -/
def SdapMoment.mapping (m : SdapMoment) : List SduMapping := match m.act with
  | .sduFromAbove f _ => if !m.before.exists_ then [] else [⟨m.before.scope.isSidelink, (m.before.atUe && m.before.scope == .pduSession) || m.before.scope.isSidelink, m.before.rules[f]?, m.before.default, m.submitted.map (·.1)⟩]
  | _ => []

/-- For an SDAP SDU from upper layers, the entity constructs one SDAP data PDU and submits it to lower layers. When a UE has neither a mapping rule nor a default bearer for the flow, its behaviour is not defined. -/
abbrev submitsEachSdu : Rule SduMapping where
  sources := [⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.3.1"⟩, ⟨"37.324", "4.4"⟩, ⟨"37.324", "5.2.1"⟩, ⟨"37.324", "5.2.3"⟩, ⟨"37.324", "6.1.1"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.maps = false ∨ x.stored ≠ none ∨ x.default ≠ none
  demands x := x.bearers.length = 1
  respected := ⟨false, true, none, some 1, [1]⟩
  broken := ⟨false, true, none, some 1, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def submitsEachSdu.watch : Watch submitsEachSdu where read := survey SdapMoment.mapping

/-- An SDAP SDU of a QoS flow without stored QoS flow to DRB mapping rule is mapped to the default DRB. -/
abbrev unruledGoesToDefaultDrb : Rule SduMapping where
  sources := [⟨"37.324", "5.2.1"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.maps = true ∧ x.sidelink = false ∧ x.stored = none ∧ x.default ≠ none
  demands x := ∀ b ∈ x.bearers, x.default = some b
  respected := ⟨false, true, none, some 1, [1]⟩
  broken := ⟨false, true, none, some 1, [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unruledGoesToDefaultDrb.watch : Watch unruledGoesToDefaultDrb where read := survey SdapMoment.mapping

/-- An SDAP SDU of a QoS flow with a stored QoS flow to DRB mapping rule is mapped to the DRB of the rule. -/
abbrev ruledGoesToItsDrb : Rule SduMapping where
  sources := [⟨"37.324", "5.2.1"⟩, ⟨"37.324", "3.1"⟩, ⟨"37.324", "4.2.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.maps = true ∧ x.sidelink = false ∧ x.stored ≠ none
  demands x := ∀ b ∈ x.bearers, x.stored = some b
  respected := ⟨false, true, some 2, some 1, [2]⟩
  broken := ⟨false, true, some 2, some 1, [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruledGoesToItsDrb.watch : Watch ruledGoesToItsDrb where read := survey SdapMoment.mapping

/-- In the sidelink, an SDAP SDU of a PC5 QoS flow without stored PC5 QoS flow to SL-DRB mapping rule is mapped to the default SL-DRB. -/
abbrev unruledGoesToDefaultSlDrb : Rule SduMapping where
  sources := [⟨"37.324", "5.2.3"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.maps = true ∧ x.sidelink = true ∧ x.stored = none ∧ x.default ≠ none
  demands x := ∀ b ∈ x.bearers, x.default = some b
  respected := ⟨true, true, none, some 1, [1]⟩
  broken := ⟨true, true, none, some 1, [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unruledGoesToDefaultSlDrb.watch : Watch unruledGoesToDefaultSlDrb where read := survey SdapMoment.mapping

/-- In the sidelink, an SDAP SDU of a PC5 QoS flow with a stored PC5 QoS flow to SL-DRB mapping rule is mapped to the SL-DRB of the rule. -/
abbrev ruledGoesToItsSlDrb : Rule SduMapping where
  sources := [⟨"37.324", "5.2.3"⟩, ⟨"37.324", "3.1"⟩, ⟨"37.324", "4.2.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.maps = true ∧ x.sidelink = true ∧ x.stored ≠ none
  demands x := ∀ b ∈ x.bearers, x.stored = some b
  respected := ⟨true, true, some 2, some 1, [2]⟩
  broken := ⟨true, true, some 2, some 1, [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruledGoesToItsSlDrb.watch : Watch ruledGoesToItsSlDrb where read := survey SdapMoment.mapping

/-- The formats of an SDAP Data PDU: without SDAP header, or with the one of the downlink, the uplink, or unicast in the sidelink.
From: 37.324 6.2.2 -/
inductive SdapFormat where
  | plain
  | downlink
  | uplink
  | sidelink
deriving DecidableEq

/-- The format of the data PDUs that an entity sends on this bearer, or receives from it. In groupcast and broadcast, it is the one without SDAP header, whatever is configured. -/
def SdapEntity.format (e : SdapEntity) (sending : Bool) (bearer : Nat) : Option SdapFormat := (e.bearer bearer).map fun b =>
  if e.neverHeaded || !(if sending then b.sendHeader else b.receiveHeader) then .plain else if e.scope.isSidelink then .sidelink else if e.atUe == sending then .uplink else .downlink

/-- A data PDU that an entity submits for an SDAP SDU of a flow.
From: 37.324 6.2.2, 37.324 6.3 -/
structure SentDataPdu where
  format : SdapFormat
  flow : Nat
  sdu : Octets
  pdu : Octets
deriving DecidableEq
def SdapMoment.sentData (m : SdapMoment) : List SentDataPdu := match m.act with
  | .sduFromAbove f s => m.submitted.filterMap fun (b, p) => (m.before.format true b).map (⟨·, f, s, p⟩)
  | _ => []

/-- On a bearer without SDAP header, and always in groupcast and broadcast of NR sidelink communication, the data PDU consists only of a data field: the SDAP SDU. It carries no QFI and no PQFI. -/
abbrev plainPdu : Rule SentDataPdu where
  sources := [⟨"37.324", "6.2.2.1"⟩, ⟨"37.324", "5.2.1"⟩, ⟨"37.324", "5.2.3"⟩, ⟨"37.324", "6.3.2"⟩, ⟨"37.324", "6.2.1"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .plain
  demands x := x.pdu = x.sdu
  respected := ⟨.plain, 9, [1, 2], [1, 2]⟩
  broken := ⟨.plain, 9, [1, 2], [137, 1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plainPdu.watch : Watch plainPdu where read := survey SdapMoment.sentData

/-- On a DRB with DL SDAP header, a DL data PDU is one octet with RDI, RQI and QFI, then the SDAP SDU. -/
abbrev downlinkPdu : Rule SentDataPdu where
  sources := [⟨"37.324", "6.2.2.2"⟩, ⟨"37.324", "6.3.2"⟩, ⟨"37.324", "6.2.1"⟩, ⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .downlink
  demands x := x.pdu.length = 1 + x.sdu.length ∧ x.pdu.drop 1 = x.sdu
  respected := ⟨.downlink, 9, [1, 2], [9, 1, 2]⟩
  broken := ⟨.downlink, 9, [1, 2], [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkPdu.watch : Watch downlinkPdu where read := survey SdapMoment.sentData

/-- On a DRB with UL SDAP header, an UL data PDU is one octet with D/C, R and QFI, then the SDAP SDU. -/
abbrev uplinkPdu : Rule SentDataPdu where
  sources := [⟨"37.324", "6.2.2.3"⟩, ⟨"37.324", "5.2.1"⟩, ⟨"37.324", "6.3.2"⟩, ⟨"37.324", "6.2.1"⟩, ⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .uplink
  demands x := x.pdu.length = 1 + x.sdu.length ∧ x.pdu.drop 1 = x.sdu
  respected := ⟨.uplink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.uplink, 9, [1, 2], [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkPdu.watch : Watch uplinkPdu where read := survey SdapMoment.sentData

/-- On an SL-DRB with SDAP header, for unicast, a data PDU is one octet with D/C, R and PQFI, then the SDAP SDU. -/
abbrev sidelinkPdu : Rule SentDataPdu where
  sources := [⟨"37.324", "6.2.2.4"⟩, ⟨"37.324", "5.2.3"⟩, ⟨"37.324", "6.3.2"⟩, ⟨"37.324", "6.2.1"⟩, ⟨"37.324", "4.2.2"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .sidelink
  demands x := x.pdu.length = 1 + x.sdu.length ∧ x.pdu.drop 1 = x.sdu
  respected := ⟨.sidelink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.sidelink, 9, [1, 2], [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkPdu.watch : Watch sidelinkPdu where read := survey SdapMoment.sentData

/-- In the uplink and in the sidelink, the D/C bit of a data PDU is 1. -/
abbrev dcTellsData : Rule SentDataPdu where
  sources := [⟨"37.324", "6.3.3"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .uplink ∨ x.format = .sidelink
  demands x := bitsAt x.pdu 0 1 = 1
  respected := ⟨.uplink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.uplink, 9, [1, 2], [9, 1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dcTellsData.watch : Watch dcTellsData where read := survey SdapMoment.sentData

/-- The reserved bit of a data PDU is set to 0. -/
abbrev reservedBitIsZero : Rule SentDataPdu where
  sources := [⟨"37.324", "6.3.5"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .uplink ∨ x.format = .sidelink
  demands x := bitsAt x.pdu 1 1 = 0
  respected := ⟨.uplink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.uplink, 9, [1, 2], [201, 1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedBitIsZero.watch : Watch reservedBitIsZero where read := survey SdapMoment.sentData

/-- In the uplink and the downlink, the QFI, 6 bits with the most significant first, is the ID of the QoS flow of the SDU. -/
abbrev qfiIsTheFlow : Rule SentDataPdu where
  sources := [⟨"37.324", "6.3.4"⟩, ⟨"37.324", "6.3.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .uplink ∨ x.format = .downlink
  demands x := bitsAt x.pdu 2 6 = x.flow
  respected := ⟨.uplink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.uplink, 9, [1, 2], [136, 1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qfiIsTheFlow.watch : Watch qfiIsTheFlow where read := survey SdapMoment.sentData

/-- In the sidelink, the PQFI, 6 bits with the most significant first, is the ID of the PC5 QoS flow of the SDU. -/
abbrev pqfiIsTheFlow : Rule SentDataPdu where
  sources := [⟨"37.324", "6.3.8"⟩, ⟨"37.324", "6.3.1"⟩, ⟨"37.324", "4.4"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies x := x.format = .sidelink
  demands x := bitsAt x.pdu 2 6 = x.flow
  respected := ⟨.sidelink, 9, [1, 2], [137, 1, 2]⟩
  broken := ⟨.sidelink, 9, [1, 2], [136, 1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pqfiIsTheFlow.watch : Watch pqfiIsTheFlow where read := survey SdapMoment.sentData

/-- A PDU submitted when no SDAP SDU came from upper layers. `data`: it is not a Control PDU.
From: 37.324 4.2.2 -/
structure UnaskedPdu where
  data : Bool
deriving DecidableEq
def SdapMoment.unasked (m : SdapMoment) : List UnaskedPdu := match m.act with
  | .sduFromAbove .. => []
  | _ => if m.after.hidden then [] else m.submitted.map fun x => ⟨!m.markers.contains x⟩

/-- An entity constructs an SDAP data PDU when it receives an SDAP SDU from upper layers, and at no other time. -/
abbrev dataOnlyForSdus : Rule UnaskedPdu where
  sources := [⟨"37.324", "4.2.2"⟩, ⟨"37.324", "6.1.1"⟩]
  strength := .must
  actors := ["transmitting SDAP entity"]
  applies _ := True
  demands x := x.data = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOnlyForSdus.watch : Watch dataOnlyForSdus where read := survey SdapMoment.unasked

/-! ## Receiving -/

/-- What an entity delivers after something happened. `format`: that of the SDAP data PDU received, `none` when it received none: something else happened, or it is a Control PDU. `mrb`: it comes from an MRB.
From: 37.324 5.2.2, 37.324 5.2.4 -/
structure SduRetrieval where
  format : Option SdapFormat
  sidelink : Bool := false
  mrb : Bool := false
  pdu : Octets := []
  delivered : List Octets
deriving DecidableEq

/-- A PDU of no octets on a bearer with SDAP header is not judged: 37.324 does not say what to do with it. -/
def SdapMoment.retrieval (m : SdapMoment) : List SduRetrieval := if m.after.hidden then [] else match m.act with
  | .receives b p => if !m.before.exists_ then [] else match m.before.format false b with
    | none => []
    | some g => if g != .plain && p.isEmpty then [] else if m.before.receivesControl b p then [⟨none, m.before.scope.isSidelink, false, p, m.delivered⟩]
      else [⟨some g, m.before.scope.isSidelink, (m.before.bearer b).any (·.mrb), p, m.delivered⟩]
  | _ => if m.delivered.isEmpty then [] else [⟨none, m.before.scope.isSidelink, false, [], m.delivered⟩]

/-- The SDU of a data PDU from an MRB is the whole PDU, and it is delivered to upper layers. -/
abbrev deliversFromMrb : Rule SduRetrieval where
  sources := [⟨"37.324", "5.2.2"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "6.2.2.1"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.mrb = true ∧ x.format = some .plain
  demands x := x.delivered = [x.pdu]
  respected := ⟨some .plain, false, true, [1, 2], [[1, 2]]⟩
  broken := ⟨some .plain, false, true, [1, 2], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversFromMrb.watch : Watch deliversFromMrb where read := survey SdapMoment.retrieval

/-- The SDU of a data PDU from a DRB without SDAP header is the whole PDU, and it is delivered to upper layers. -/
abbrev deliversPlain : Rule SduRetrieval where
  sources := [⟨"37.324", "5.2.2"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.3.1"⟩, ⟨"37.324", "4.4"⟩, ⟨"37.324", "6.2.2.1"⟩, ⟨"37.324", "6.3.2"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.mrb = false ∧ x.sidelink = false ∧ x.format = some .plain
  demands x := x.delivered = [x.pdu]
  respected := ⟨some .plain, false, false, [1, 2], [[1, 2]]⟩
  broken := ⟨some .plain, false, false, [1, 2], [[2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversPlain.watch : Watch deliversPlain where read := survey SdapMoment.retrieval

/-- The SDU of a DL data PDU with SDAP header is what follows the first octet, and it is delivered to upper layers. -/
abbrev deliversFromDownlink : Rule SduRetrieval where
  sources := [⟨"37.324", "5.2.2"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.3.1"⟩, ⟨"37.324", "4.4"⟩, ⟨"37.324", "6.2.2.2"⟩, ⟨"37.324", "6.3.2"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.format = some .downlink
  demands x := x.delivered = [x.pdu.drop 1]
  respected := ⟨some .downlink, false, false, [9, 2], [[2]]⟩
  broken := ⟨some .downlink, false, false, [9, 2], [[9, 2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversFromDownlink.watch : Watch deliversFromDownlink where read := survey SdapMoment.retrieval

/-- In the network, the SDU of an UL data PDU with SDAP header is what follows the first octet, and it is delivered to upper layers. -/
abbrev deliversFromUplink : Rule SduRetrieval where
  sources := [⟨"37.324", "4.2.2"⟩, ⟨"37.324", "4.3.1"⟩, ⟨"37.324", "4.4"⟩, ⟨"37.324", "6.2.2.3"⟩, ⟨"37.324", "6.3.2"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.format = some .uplink
  demands x := x.delivered = [x.pdu.drop 1]
  respected := ⟨some .uplink, false, false, [137, 2], [[2]]⟩
  broken := ⟨some .uplink, false, false, [137, 2], [[137, 2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversFromUplink.watch : Watch deliversFromUplink where read := survey SdapMoment.retrieval

/-- The SDU of a data PDU from an SL-DRB without SDAP header, and of any in groupcast and broadcast, is the whole PDU, and it is delivered to upper layers. -/
abbrev deliversPlainSidelink : Rule SduRetrieval where
  sources := [⟨"37.324", "5.2.4"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "6.2.2.1"⟩, ⟨"37.324", "6.3.2"⟩, ⟨"37.324", "6.2.1"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.sidelink = true ∧ x.format = some .plain
  demands x := x.delivered = [x.pdu]
  respected := ⟨some .plain, true, false, [1, 2], [[1, 2]]⟩
  broken := ⟨some .plain, true, false, [1, 2], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversPlainSidelink.watch : Watch deliversPlainSidelink where read := survey SdapMoment.retrieval

/-- The SDU of an SL data PDU with SDAP header is what follows the first octet, and it is delivered to upper layers. -/
abbrev deliversFromSidelink : Rule SduRetrieval where
  sources := [⟨"37.324", "5.2.4"⟩, ⟨"37.324", "4.2.2"⟩, ⟨"37.324", "6.2.2.4"⟩, ⟨"37.324", "6.3.2"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.format = some .sidelink
  demands x := x.delivered = [x.pdu.drop 1]
  respected := ⟨some .sidelink, true, false, [137, 2], [[2]]⟩
  broken := ⟨some .sidelink, true, false, [137, 2], [[137, 2]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversFromSidelink.watch : Watch deliversFromSidelink where read := survey SdapMoment.retrieval

/-- The receiver ignores the reserved bit: a data PDU where it is 1 is treated as if it were 0. -/
abbrev ignoresReservedBit : Rule SduRetrieval where
  sources := [⟨"37.324", "6.3.5"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := (x.format = some .uplink ∨ x.format = some .sidelink) ∧ bitsAt x.pdu 1 1 = 1
  demands x := x.delivered = [x.pdu.drop 1]
  respected := ⟨some .uplink, false, false, [201, 2], [[2]]⟩
  broken := ⟨some .uplink, false, false, [201, 2], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReservedBit.watch : Watch ignoresReservedBit where read := survey SdapMoment.retrieval

/-- An entity delivers an SDAP SDU when it receives an SDAP data PDU, and at no other time: not for a Control PDU, whose D/C bit is 0. -/
abbrev deliversOnlyData : Rule SduRetrieval where
  sources := [⟨"37.324", "4.2.2"⟩, ⟨"37.324", "6.1.2"⟩, ⟨"37.324", "6.3.3"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.format = none
  demands x := x.delivered = []
  respected := ⟨none, false, false, [9], []⟩
  broken := ⟨none, false, false, [9], [[]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversOnlyData.watch : Watch deliversOnlyData where read := survey SdapMoment.retrieval

/-! ## RQI -/

/-- What the entity tells the NAS layer after something happened. `rqi`: a DL SDAP data PDU was received with RQI set to 1. `flow`: its QFI. `told`: the QFIs of which it informs NAS, with `false` for those of which it does not.
From: 37.324 5.4 -/
structure NasInformed where
  rqi : Bool
  flow : Nat
  told : List (Nat × Bool)
deriving DecidableEq
def SdapMoment.nasInformed (m : SdapMoment) : List NasInformed :=
  let told := m.notes.filterMap fun | .informsNas f b => some (f, b) | _ => none
  if told.isEmpty then [] else match m.act with
    | .receives b p => match m.before.downlinkHeader b p with
      | some h => [⟨h.low == 1, h.flow, told⟩]
      | none => [⟨false, 0, told⟩]
    | _ => [⟨false, 0, told⟩]

/-- A DL SDAP data PDU received from a DRB with SDAP header. `rqi`: its RQI is 1. `flow`: its QFI. `informed`: the QFIs of which the entity then informs the NAS layer, none when it stays silent.
From: 37.324 5.4, 37.324 5.2.2
Differs: FiveG.Sdap.NasInformed, which is only there when the entity said something of NAS -/
structure HeaderForNas where
  rqi : Bool
  flow : Nat
  informed : List Nat
deriving DecidableEq
/-- Nothing when nobody sees what goes to the upper layers. -/
def SdapMoment.headerForNas (m : SdapMoment) : List HeaderForNas := match m.act with
  | .receives b p => if m.before.hidden then [] else (m.before.downlinkHeader b p).toList.map fun h => ⟨h.low == 1, h.flow, m.notes.filterMap fun | .informsNas f true => some f | _ => none⟩
  | _ => []

/-- For each DL SDAP data PDU received with RQI set to 1, the entity informs the NAS layer of the RQI and the QFI: to say nothing breaks the rule. -/
abbrev informsNasOfRqi : Rule HeaderForNas where
  sources := [⟨"37.324", "5.4"⟩, ⟨"37.324", "5.2.2"⟩, ⟨"37.324", "6.3.6"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.rqi = true
  demands x := x.flow ∈ x.informed
  respected := ⟨true, 9, [9]⟩
  broken := ⟨true, 9, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsNasOfRqi.watch : Watch informsNasOfRqi where read := survey SdapMoment.headerForNas

/-- When RQI is 0, and when no DL SDAP data PDU with SDAP header is received, there is nothing to tell NAS. -/
abbrev informsNasOnlyThen : Rule NasInformed where
  sources := [⟨"37.324", "6.3.6"⟩, ⟨"37.324", "5.4"⟩, ⟨"37.324", "5.2.2"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.rqi = false
  demands x := ∀ t ∈ x.told, t.2 = false
  respected := ⟨false, 9, [(9, false)]⟩
  broken := ⟨false, 9, [(9, true)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsNasOnlyThen.watch : Watch informsNasOnlyThen where read := survey SdapMoment.nasInformed

/-- The QFI told to NAS is that of the PDU, and no other. -/
abbrev informsNasOfThatFlow : Rule NasInformed where
  sources := [⟨"37.324", "5.4"⟩]
  strength := .must
  actors := ["receiving SDAP entity"]
  applies x := x.rqi = true
  demands x := ∀ t ∈ x.told, t.2 = true → t.1 = x.flow
  respected := ⟨true, 9, [(9, true)]⟩
  broken := ⟨true, 9, [(9, true), (8, true)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsNasOfThatFlow.watch : Watch informsNasOfThatFlow where read := survey SdapMoment.nasInformed

end FiveG.Sdap
