import FiveG.NrPdcp.Receiving

/-! How a PDCP entity is configured, established, re-established, suspended, released and reconfigured, and its state variables (38.323 4.2, 4.3, 5.1, 7). -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets LogicalChannel TimerStory)

/-! ## What upper layers configure -/

def PdcpConfig.count (c : PdcpConfig) (k : LinkKind) : Nat := c.links.countP (·.kind == k)
/-- The numbers of its RLC entities: UM ones that send, UM ones that receive (from MTCH left out), those of MTCH, AM ones. -/
def PdcpConfig.rlcCounts (c : PdcpConfig) : List Nat := [c.count .umTransmitting, c.count .umReceiving, c.count .umReceivingMtch, c.count .am]
/-- How many RLC entities it has. -/
def PdcpConfig.rlcTotal (c : PdcpConfig) : Nat := c.rlcCounts.foldl (· + ·) 0
/-- One direct path with RLC entities, and an indirect path. -/
def PdcpConfig.multiPathSplit (c : PdcpConfig) : Bool := c.split && (c.relay == .multiPathSl || c.relay == .multiPathN3c)
/-- Neither relay nor multi-path. -/
def PdcpConfig.direct (c : PdcpConfig) : Bool := c.relay == .none

/-- Every configuration that upper layers give, whatever for. -/
def Moment.configGiven (b : Moment) : List PdcpConfig := match b.act with | .configured c | .reconfigured c | .reestablishmentAsked c => [c] | _ => []

/-- PDCP is used for RBs mapped on DCCH, DTCH, MTCH, SCCH and STCH, and for no other logical channel. -/
abbrev pdcpChannels : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies _ := True
  demands x := x.channel ∈ [.dcch, .dtch, .mtch, .scch, .stch]
  respected := { bearer := .drb }
  broken := { bearer := .srb, channel := .ccch }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcpChannels.watch : Watch pdcpChannels where read := observe (atOnce Moment.configGiven)

/-- The entity of a split bearer is associated with two UM RLC entities for the same direction, four UM RLC entities, two for each direction, or two AM RLC entities. -/
abbrev splitBearerLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.split = true ∧ x.bearer ≠ .mrb ∧ x.direct = true ∧ x.duplication = false
  demands x := x.links.length = x.rlcTotal ∧ x.rlcCounts ∈ [[2, 0, 0, 0], [0, 2, 0, 0], [2, 2, 0, 0], [0, 0, 0, 2]]
  respected := { bearer := .drb, split := true, links := [{ kind := .am }, { kind := .am }], splitSecondary := some 1 }
  broken := { bearer := .drb, split := true, links := [{ kind := .am }, { kind := .umTransmitting }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitBearerLinks.watch : Watch splitBearerLinks where read := observe (atOnce Moment.configGiven)

/-- With PDCP duplication, it is associated with N UM RLC entities for the same direction, 2 × N UM RLC entities, N for each direction, or N AM RLC entities, where N is from 2 to 4. -/
abbrev duplicationLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.duplication = true ∧ x.bearer ≠ .mrb ∧ x.direct = true
  demands x := x.links.length = x.rlcTotal ∧ ∃ n ∈ [2, 3, 4], x.rlcCounts ∈ [[n, 0, 0, 0], [0, n, 0, 0], [n, n, 0, 0], [0, 0, 0, n]]
  respected := { bearer := .srb, channel := .dcch, duplication := true, links := [{ kind := .am }, { kind := .am }] }
  broken := { bearer := .srb, channel := .dcch, duplication := true, links := [{ kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicationLinks.watch : Watch duplicationLinks where read := observe (atOnce Moment.configGiven)

/-- The entity of a DAPS bearer is associated with two UM RLC entities for the same direction, one for the source and one for the target cell, four UM RLC entities, two for each direction on the two cells, or two AM RLC entities, one for each cell. -/
abbrev dapsLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.daps = true ∧ x.bearer = .drb ∧ x.direct = true
  demands x := x.links.length = x.rlcTotal ∧ x.rlcCounts ∈ [[2, 0, 0, 0], [0, 2, 0, 0], [2, 2, 0, 0], [0, 0, 0, 2]] ∧ ∀ l ∈ x.links, x.links.count { l with target := !l.target } = 1
  respected := { bearer := .drb, daps := true, links := [{ kind := .am }, { kind := .am, target := true }] }
  broken := { bearer := .drb, daps := true, links := [{ kind := .am }, { kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsLinks.watch : Watch dapsLinks where read := observe (atOnce Moment.configGiven)

/-- The entity of a UM MRB is associated with one UM RLC entity (MTCH or downlink DTCH), two (MTCH and downlink DTCH, or downlink and uplink DTCH), or three (MTCH, downlink DTCH and uplink DTCH). Seen from the UE. -/
abbrev umMrbLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer = .mrb ∧ x.am = false ∧ x.atUe = true ∧ x.direct = true
  demands x := x.links.length = x.rlcTotal ∧ x.rlcCounts ∈ [[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0], [1, 1, 0, 0], [1, 1, 1, 0]]
  respected := { bearer := .mrb, am := false, channel := .mtch, scope := .groupcast, links := [{ kind := .umReceivingMtch }, { kind := .umReceiving }] }
  broken := { bearer := .mrb, am := false, links := [{ kind := .umTransmitting }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def umMrbLinks.watch : Watch umMrbLinks where read := observe (atOnce Moment.configGiven)

/-- The entity of an AM MRB is associated with one AM RLC entity, or with one UM RLC entity for MTCH and one AM RLC entity. -/
abbrev amMrbLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer = .mrb ∧ x.am = true ∧ x.atUe = true ∧ x.direct = true
  demands x := x.links.length = x.rlcTotal ∧ x.rlcCounts ∈ [[0, 0, 0, 1], [0, 0, 1, 1]]
  respected := { bearer := .mrb, scope := .groupcast, links := [{ kind := .umReceivingMtch }, { kind := .am }] }
  broken := { bearer := .mrb, links := [{ kind := .am }, { kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amMrbLinks.watch : Watch amMrbLinks where read := observe (atOnce Moment.configGiven)

/-- The entity of a multi-path split bearer with SL indirect path is associated with one or more Uu RLC entities and one SRAP entity. -/
abbrev indirectSrapLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.multiPathSplit = true ∧ x.relay = .multiPathSl
  demands x := 1 ≤ x.rlcTotal ∧ x.count .srap = 1 ∧ x.count .n3c = 0
  respected := { bearer := .drb, split := true, relay := .multiPathSl, links := [{ kind := .am }, { kind := .srap }] }
  broken := { bearer := .drb, split := true, relay := .multiPathSl, links := [{ kind := .srap }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectSrapLinks.watch : Watch indirectSrapLinks where read := observe (atOnce Moment.configGiven)

/-- The entity of a multi-path split bearer with N3C indirect path is associated with one or more Uu RLC entities and the N3C. -/
abbrev indirectN3cLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.multiPathSplit = true ∧ x.relay = .multiPathN3c
  demands x := 1 ≤ x.rlcTotal ∧ x.count .n3c = 1 ∧ x.count .srap = 0
  respected := { bearer := .drb, split := true, relay := .multiPathN3c, links := [{ kind := .am }, { kind := .n3c }] }
  broken := { bearer := .drb, split := true, relay := .multiPathN3c, links := [{ kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectN3cLinks.watch : Watch indirectN3cLinks where read := observe (atOnce Moment.configGiven)

/-- For L2 U2N relay, L2 U2U relay and the SL indirect path of multi-path, a PDCP entity is associated with one SRAP entity. -/
abbrev relayHasSrap : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.relay = .u2n ∨ x.relay = .u2u ∨ x.relay = .multiPathSl
  demands x := x.count .srap = 1
  respected := { bearer := .drb, relay := .u2n, links := [{ kind := .srap }] }
  broken := { bearer := .drb, relay := .u2n, links := [{ kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayHasSrap.watch : Watch relayHasSrap where read := observe (atOnce Moment.configGiven)

/-- For the N3C indirect path of multi-path, a PDCP entity of the remote UE is associated with the N3C. -/
abbrev n3cForAll : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.relay = .multiPathN3c ∧ x.atUe = true
  demands x := x.count .n3c = 1
  respected := { bearer := .drb, relay := .multiPathN3c, links := [{ kind := .n3c }] }
  broken := { bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3cForAll.watch : Watch n3cForAll where read := observe (atOnce Moment.configGiven)

/-- Otherwise it is associated with one UM RLC entity, two UM RLC entities, one for each direction, or one AM RLC entity. Sidelink bearers, for which two RLC entities mean duplication, are left out. -/
abbrev otherLinks : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.split = false ∧ x.duplication = false ∧ x.daps = false ∧ x.bearer ≠ .mrb ∧ x.direct = true ∧ x.bearer.isSidelink = false
  demands x := x.links.length = x.rlcTotal ∧ x.rlcCounts ∈ [[1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 0, 1]]
  respected := { bearer := .drb }
  broken := { bearer := .drb, links := [{ kind := .umTransmitting }, { kind := .umTransmitting }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherLinks.watch : Watch otherLinks where read := observe (atOnce Moment.configGiven)

/-- Only the entities of DRBs, sidelink ones included, and of MRBs are configured to use ROHC. -/
abbrev rohcOnlyForData : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.7.2"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer.isSrb = true
  demands x := x.rohcSend = none ∧ x.rohcReceive = none
  respected := { bearer := .srb, channel := .dcch }
  broken := { bearer := .srb, channel := .dcch, rohcSend := some {} }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rohcOnlyForData.watch : Watch rohcOnlyForData where read := observe (atOnce Moment.configGiven)

/-- Only the entities of DRBs and MRBs are configured to use EHC. -/
abbrev ehcOnlyForData : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.12.2"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer ≠ .drb ∧ x.bearer ≠ .mrb
  demands x := x.ehcSend = false ∧ x.ehcReceive = false
  respected := { bearer := .slDrb, channel := .stch }
  broken := { bearer := .slDrb, channel := .stch, ehcSend := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcOnlyForData.watch : Watch ehcOnlyForData where read := observe (atOnce Moment.configGiven)

/-- Only the entities of DRBs are configured to use UDC. -/
abbrev udcOnlyForDrb : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.14.2"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer ≠ .drb
  demands x := x.udc = none
  respected := { bearer := .mrb }
  broken := { bearer := .mrb, udc := some { bufferSize := 8 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udcOnlyForDrb.watch : Watch udcOnlyForDrb where read := observe (atOnce Moment.configGiven)

/-- Upper layers can configure the entity of a DRB or an MRB to use ROHC, for IP SDUs in the sidelink. -/
abbrev mayUseRohc : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.7.2"⟩]
  strength := .may
  actors := ["upper layers"]
  applies x := x.bearer.isSrb = false
  demands x := x.rohcSend.isSome = true ∨ x.rohcReceive.isSome = true
  respected := { bearer := .drb, rohcSend := some {}, rohcReceive := some {} }
  broken := { bearer := .drb }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseRohc.watch : Watch mayUseRohc where read := observe (atOnce Moment.configGiven)

/-- Upper layers can configure the entity of a DRB or an MRB to use EHC. -/
abbrev mayUseEhc : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.12.2"⟩]
  strength := .may
  actors := ["upper layers"]
  applies x := x.bearer = .drb ∨ x.bearer = .mrb
  demands x := x.ehcSend = true ∨ x.ehcReceive = true
  respected := { bearer := .drb, ehcSend := true, ehcReceive := true }
  broken := { bearer := .drb }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseEhc.watch : Watch mayUseEhc where read := observe (atOnce Moment.configGiven)

/-- Upper layers can configure the entity of a DRB to use UDC. -/
abbrev mayUseUdc : Rule PdcpConfig where
  sources := [⟨"38.323", "4.2.2"⟩, ⟨"38.323", "5.14.2"⟩]
  strength := .may
  actors := ["upper layers"]
  applies x := x.bearer = .drb
  demands x := x.udc.isSome = true
  respected := { bearer := .drb, udc := some { bufferSize := 8 } }
  broken := { bearer := .drb }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseUdc.watch : Watch mayUseUdc where read := observe (atOnce Moment.configGiven)

/-- discardTimer and discardTimerForLowImportance are configured only for DRBs. -/
abbrev discardTimersOnlyForDrbs : Rule PdcpConfig where
  sources := [⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer.isDrb = false
  demands x := x.discardTimer = false ∧ x.lowImportanceTimer = false
  respected := { bearer := .srb, channel := .dcch }
  broken := { bearer := .srb, channel := .dcch, discardTimer := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardTimersOnlyForDrbs.watch : Watch discardTimersOnlyForDrbs where read := observe (atOnce Moment.configGiven)

/-- The PDCP SN has 12 bits or 18 bits. -/
abbrev snLengths : Rule PdcpConfig where
  sources := [⟨"38.323", "6.3.2"⟩]
  strength := .must
  actors := ["upper layers"]
  applies _ := True
  demands x := (x.sendBits = 12 ∨ x.sendBits = 18) ∧ (x.receiveBits = 12 ∨ x.receiveBits = 18)
  respected := { bearer := .drb }
  broken := { bearer := .drb, sendBits := 5 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snLengths.watch : Watch snLengths where read := observe (atOnce Moment.configGiven)

/-- The length of the CID field of EHC, as configured by upper layers, is 7 bits or 15 bits. -/
abbrev ehcCidLengths : Rule PdcpConfig where
  sources := [⟨"38.323", "A.2.2.2"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := (x.bearer = .drb ∨ x.bearer = .mrb) ∧ (x.ehcSend = true ∨ x.ehcReceive = true)
  demands x := x.ehcCidBits = 7 ∨ x.ehcCidBits = 15
  respected := { bearer := .drb, ehcSend := true, ehcCidBits := 15 }
  broken := { bearer := .drb, ehcSend := true, ehcCidBits := 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ehcCidLengths.watch : Watch ehcCidLengths where read := observe (atOnce Moment.configGiven)

/-- It has 12 bits for SRBs, sidelink ones included, and for sidelink DRBs for groupcast and broadcast. -/
abbrev shortSnForSrbs : Rule PdcpConfig where
  sources := [⟨"38.323", "6.3.2"⟩, ⟨"38.323", "6.2.2.1"⟩, ⟨"38.323", "6.2.2.4"⟩, ⟨"38.323", "6.2.2.5"⟩]
  strength := .must
  actors := ["upper layers"]
  applies x := x.bearer.isSrb = true ∨ (x.bearer = .slDrb ∧ x.scope ≠ .unicast)
  demands x := x.sendBits = 12 ∧ x.receiveBits = 12
  respected := { bearer := .srb, channel := .dcch }
  broken := { bearer := .srb, channel := .dcch, sendBits := 18 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortSnForSrbs.watch : Watch shortSnForSrbs where read := observe (atOnce Moment.configGiven)

/-! ## What an entity has -/

/-- What an entity says that it has: the number of radio bearers of which it carries data, and of PDCP entities for each of them.
From: 38.323 4.2.1, 38.323 4.2.2 -/
structure BearerService where
  bearers : Nat
  entities : Nat
deriving DecidableEq
def Moment.bearerService (b : Moment) : List BearerService := b.notes.filterMap fun | .serves n m => some ⟨n, m⟩ | _ => none

/-- Each PDCP entity carries the data of one radio bearer. -/
abbrev oneBearerEach : Rule BearerService where
  sources := [⟨"38.323", "4.2.2"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies _ := True
  demands x := x.bearers = 1
  respected := ⟨1, 1⟩
  broken := ⟨2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneBearerEach.watch : Watch oneBearerEach where read := observe (atOnce Moment.bearerService)

/-- Each RB, except SRB0 of Uu, is associated with one PDCP entity. -/
abbrev oneEntityEach : Rule BearerService where
  sources := [⟨"38.323", "4.2.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies _ := True
  demands x := x.entities = 1
  respected := ⟨1, 1⟩
  broken := ⟨1, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneEntityEach.watch : Watch oneEntityEach where read := observe (atOnce Moment.bearerService)

/-- The sets of ciphering functions, of integrity protection functions and of header compression protocols that an entity has. `configures`, `releases`: DAPS was just configured, or released. `compression`: header compression is configured.
From: 38.323 4.2.2, 38.323 5.1.5 -/
structure FunctionSets where
  daps : Bool
  configures : Bool := false
  releases : Bool := false
  compression : Bool := true
  ciphering : Nat
  integrity : Nat
  protocols : Nat
deriving DecidableEq
def Moment.functionSets (b : Moment) : List FunctionSets := b.notes.filterMap fun
  | .hasSets x y z => let c := b.after.config; let now := match b.act with | .reconfigured _ => true | _ => false
    some ⟨c.daps, now && c.daps && !b.before.config.daps, now && !c.daps && b.before.config.daps, c.rohcSend.isSome || c.rohcReceive.isSome || c.targetRohcSend.isSome || c.targetRohcReceive.isSome, x, y, z⟩
  | _ => none

/-- How many compressors, or decompressors, of a protocol an entity uses.
From: 38.323 5.7.2, 38.323 5.12.2 -/
structure InstancesUsed where
  daps : Bool
  part : CompressionPart
  number : Nat
deriving DecidableEq
def Moment.instancesUsed (b : Moment) : List InstancesUsed := b.notes.filterMap fun | .hasInstances p n => some ⟨b.after.config.daps, p, n⟩ | _ => none

/-- For a DAPS bearer, the entity has two sets of security functions and keys, and two sets of header compression protocols if header compression is configured. -/
abbrev dapsHasTwoSets : Rule FunctionSets where
  sources := [⟨"38.323", "4.2.2"⟩]
  strength := .must
  actors := ["PDCP entity", "UE"]
  applies x := x.daps = true
  demands x := x.ciphering = 2 ∧ x.integrity = 2 ∧ (x.compression = true → x.protocols = 2)
  respected := ⟨true, true, false, true, 2, 2, 2⟩
  broken := ⟨true, false, false, true, 1, 2, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsHasTwoSets.watch : Watch dapsHasTwoSets where read := observe (atOnce Moment.functionSets)

/-- When upper layers reconfigure the entity to configure DAPS, the UE establishes a ciphering function, an integrity protection function and a header compression protocol for the bearer, besides those that it has. -/
abbrev dapsConfigurationAdds : Rule FunctionSets where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.configures = true ∧ x.daps = true
  demands x := x.ciphering = 2 ∧ x.integrity = 2 ∧ (x.compression = true → x.protocols = 2)
  respected := ⟨true, true, false, true, 2, 2, 2⟩
  broken := ⟨true, true, false, true, 2, 2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsConfigurationAdds.watch : Watch dapsConfigurationAdds where read := observe (atOnce Moment.functionSets)

/-- When upper layers reconfigure it to release DAPS, the UE releases the ciphering function, the integrity protection function and the header compression protocol of the released RLC entity: one of each is left. -/
abbrev dapsReleaseRemoves : Rule FunctionSets where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.releases = true ∧ x.daps = false
  demands x := x.ciphering = 1 ∧ x.integrity = 1 ∧ x.protocols ≤ 1
  respected := ⟨false, false, true, true, 1, 1, 1⟩
  broken := ⟨false, false, true, true, 2, 1, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsReleaseRemoves.watch : Watch dapsReleaseRemoves where read := observe (atOnce Moment.functionSets)

/-- The entity uses at most one ROHC compressor instance, for DAPS bearers too. -/
abbrev oneRohcCompressor : Rule InstancesUsed where
  sources := [⟨"38.323", "5.7.2"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.part = .rohcSend
  demands x := x.number ≤ 1
  respected := ⟨true, .rohcSend, 1⟩
  broken := ⟨true, .rohcSend, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneRohcCompressor.watch : Watch oneRohcCompressor where read := observe (atOnce Moment.instancesUsed)

/-- Except for DAPS bearers, it uses at most one ROHC decompressor instance. -/
abbrev oneRohcDecompressor : Rule InstancesUsed where
  sources := [⟨"38.323", "5.7.2"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.daps = false
  demands x := x.number ≤ 1
  respected := ⟨false, .rohcReceive, 1⟩
  broken := ⟨false, .rohcReceive, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneRohcDecompressor.watch : Watch oneRohcDecompressor where read := observe (atOnce Moment.instancesUsed)

/-- For a DAPS bearer, it uses at most two ROHC decompressor instances. -/
abbrev twoRohcDecompressors : Rule InstancesUsed where
  sources := [⟨"38.323", "5.7.2"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.daps = true
  demands x := x.number ≤ 2
  respected := ⟨true, .rohcReceive, 2⟩
  broken := ⟨true, .rohcReceive, 3⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoRohcDecompressors.watch : Watch twoRohcDecompressors where read := observe (atOnce Moment.instancesUsed)

/-- It uses at most one EHC compressor instance and at most one EHC decompressor instance. -/
abbrev oneEhcInstance : Rule InstancesUsed where
  sources := [⟨"38.323", "5.12.2"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.part = .ehcSend ∨ x.part = .ehcReceive
  demands x := x.number ≤ 1
  respected := ⟨false, .ehcSend, 1⟩
  broken := ⟨false, .ehcReceive, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneEhcInstance.watch : Watch oneEhcInstance where read := observe (atOnce Moment.instancesUsed)

/-! ## State variables and timers -/

/-- The variables and the timers that an entity maintains. `sends`, `receives`: it has a transmitting side, a receiving side. `discard`, `lowImportance`: these timers are configured.
From: 38.323 7.1, 38.323 7.3 -/
structure MaintainedState where
  sends : Bool
  receives : Bool
  discard : Bool := false
  lowImportance : Bool := false
  variables : Option (List CountVariable) := none
  timers : Option (List PdcpTimer) := none
deriving DecidableEq
def PdcpConfig.receivesToo (c : PdcpConfig) : Bool := c.links.any fun l => l.kind != .umTransmitting
def Moment.maintained (b : Moment) : List MaintainedState := b.notes.filterMap fun
  | .maintains vs => let c := b.after.config; some ⟨!c.sendingLinks.isEmpty, c.receivesToo, c.discardTimer, c.lowImportanceTimer, some vs, none⟩
  | .maintainsTimers ts => let c := b.after.config; some ⟨!c.sendingLinks.isEmpty, c.receivesToo, c.discardTimer, c.lowImportanceTimer, none, some ts⟩
  | _ => none

/-- The transmitting PDCP entity maintains TX_NEXT. -/
abbrev maintainsTxNext : Rule MaintainedState where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "4.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sends = true
  demands x := ∀ l ∈ x.variables, .txNext ∈ l
  respected := { sends := true, receives := true, discard := true, lowImportance := true, variables := some [.txNext, .rxNext, .rxDeliv, .rxReord], timers := some [.discard, .discardLowImportance, .reordering] }
  broken := { sends := true, receives := false, variables := some [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintainsTxNext.watch : Watch maintainsTxNext where read := observe (atOnce Moment.maintained)

/-- The receiving PDCP entity maintains RX_NEXT, RX_DELIV and RX_REORD. -/
abbrev maintainsReceiveVariables : Rule MaintainedState where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.receives = true
  demands x := ∀ l ∈ x.variables, .rxNext ∈ l ∧ .rxDeliv ∈ l ∧ .rxReord ∈ l
  respected := { sends := true, receives := true, discard := true, lowImportance := true, variables := some [.txNext, .rxNext, .rxDeliv, .rxReord], timers := some [.discard, .discardLowImportance, .reordering] }
  broken := { sends := false, receives := true, variables := some [.rxNext] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintainsReceiveVariables.watch : Watch maintainsReceiveVariables where read := observe (atOnce Moment.maintained)

/-- The transmitting PDCP entity maintains discardTimer and discardTimerForLowImportance, when they are configured. -/
abbrev maintainsDiscardTimers : Rule MaintainedState where
  sources := [⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sends = true
  demands x := ∀ l ∈ x.timers, (x.discard = true → .discard ∈ l) ∧ (x.lowImportance = true → .discardLowImportance ∈ l)
  respected := { sends := true, receives := true, discard := true, lowImportance := true, variables := some [.txNext, .rxNext, .rxDeliv, .rxReord], timers := some [.discard, .discardLowImportance, .reordering] }
  broken := { sends := true, receives := false, discard := true, timers := some [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintainsDiscardTimers.watch : Watch maintainsDiscardTimers where read := observe (atOnce Moment.maintained)

/-- The receiving PDCP entity maintains t-Reordering. -/
abbrev maintainsReordering : Rule MaintainedState where
  sources := [⟨"38.323", "7.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.receives = true
  demands x := ∀ l ∈ x.timers, .reordering ∈ l
  respected := { sends := true, receives := true, discard := true, lowImportance := true, variables := some [.txNext, .rxNext, .rxDeliv, .rxReord], timers := some [.discard, .discardLowImportance, .reordering] }
  broken := { sends := false, receives := true, timers := some [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintainsReordering.watch : Watch maintainsReordering where read := observe (atOnce Moment.maintained)

/-- A value that the course gives to a state variable.
From: 38.323 7.1 -/
structure CountGiven where
  v : CountVariable
  value : Nat
deriving DecidableEq
def Moment.countsGiven (b : Moment) : List CountGiven := b.notes.filterMap fun | .has v n | .initially v n => some ⟨v, n⟩ | _ => none

/-- State variables take values from 0 to 2^32 - 1. -/
abbrev variableIn32Bits : Rule CountGiven where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "6.3.5"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies _ := True
  demands x := x.value < 2 ^ 32
  respected := ⟨.txNext, 0⟩
  broken := ⟨.txNext, 4294967296⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def variableIn32Bits.watch : Watch variableIn32Bits where read := observe (atOnce Moment.countsGiven)

/-- The initial value of a state variable, given when the entity is established or receives its first PDU. `first`: the SN of this PDU, when this is what establishes the entity or starts its variables. `bits`: length of the SN.
From: 38.323 7.1, 38.323 5.1.1 -/
structure InitialCount where
  config : PdcpConfig
  v : CountVariable
  bits : Nat := 12
  first : Option Nat := none
  value : Nat
deriving DecidableEq

/-- The value stored in the entity of the corresponding source or target SRB. -/
def KeptVariables.of (k : KeptVariables) : CountVariable → Nat
  | .txNext => k.txNext
  | .rxNext => k.rxNext
  | .rxDeliv => k.rxDeliv
  | .rxReord => k.rxReord
/-- An SRB configured with state variables continuation. -/
def InitialCount.continued (x : InitialCount) : Bool := x.config.bearer.isSrb && x.config.continuation.isSome

def Moment.initialCounts (b : Moment) : List InitialCount :=
  let c := b.after.config
  let values (first : Option Nat) := b.notes.filterMap fun | .initially v n => if first.isSome && v = .txNext then none else some ⟨c, v, if v = .txNext then c.sendBits else c.receiveBits, first, n⟩ | _ => none
  match b.act with
  | .configured _ | .establishmentAsked => values none
  | .receives l p => if b.before.rx.fresh && b.before.canReceive && !invalidPdu c l p && !isControl c p then values (some (readHeader c c.receiveBits p).sn) else []
  | _ => []

/-- The initial value of TX_NEXT is 0, except for an SRB with state variables continuation. -/
abbrev txNextFromZero : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "5.1.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.v = .txNext ∧ x.continued = false
  demands x := x.value = 0
  respected := { config := { bearer := .drb }, v := .txNext, value := 0 }
  broken := { config := { bearer := .drb }, v := .txNext, value := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def txNextFromZero.watch : Watch txNextFromZero where read := observe (atOnce Moment.initialCounts)

/-- The initial value of RX_NEXT is 0, except for sidelink broadcast and groupcast and SRB4, for an SRB with state variables continuation, for a multicast MRB whose PDCP COUNT is not synchronized and for a broadcast MRB. -/
abbrev rxNextFromZero : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "5.1.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity", "UE"]
  applies x := x.v = .rxNext ∧ x.continued = false ∧ x.config.startsFromFirst = false
  demands x := x.value = 0
  respected := { config := { bearer := .drb }, v := .rxNext, value := 0 }
  broken := { config := { bearer := .drb }, v := .rxNext, value := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxNextFromZero.watch : Watch rxNextFromZero where read := observe (atOnce Moment.initialCounts)

/-- The initial value of RX_DELIV is 0, except for sidelink broadcast and groupcast and SRB4, for an SRB with state variables continuation, and for MRBs. -/
abbrev rxDelivFromZero : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩, ⟨"38.323", "5.1.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity", "UE"]
  applies x := x.v = .rxDeliv ∧ x.continued = false ∧ x.config.sidelinkFromFirst = false ∧ x.config.bearer ≠ .mrb
  demands x := x.value = 0
  respected := { config := { bearer := .drb }, v := .rxDeliv, value := 0 }
  broken := { config := { bearer := .drb }, v := .rxDeliv, value := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxDelivFromZero.watch : Watch rxDelivFromZero where read := observe (atOnce Moment.initialCounts)

/-- For an SRB with state variables continuation, source or target, the initial value of each state variable is the one stored for the corresponding target or source SRB. -/
abbrev continuedVariables : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "receiving PDCP entity"]
  applies x := x.continued = true
  demands x := ∀ k ∈ x.config.continuation, x.value = k.of x.v
  respected := { config := { bearer := .srb, continuation := some ⟨5, 7, 6, 7⟩ }, v := .rxDeliv, value := 6 }
  broken := { config := { bearer := .srb, continuation := some ⟨5, 7, 6, 7⟩ }, v := .txNext, value := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def continuedVariables.watch : Watch continuedVariables where read := observe (atOnce Moment.initialCounts)

/-- For sidelink broadcast and groupcast and SRB4, for a multicast MRB whose PDCP COUNT is not synchronized and for a broadcast MRB, the SN part of the initial RX_NEXT is (x + 1) modulo 2^length, where x is the SN of the first PDCP Data PDU received. The HFN part is left to the UE. -/
abbrev rxNextFromFirstPdu : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.v = .rxNext ∧ x.first ≠ none ∧ x.config.startsFromFirst = true
  demands x := ∀ s ∈ x.first, snOf x.bits x.value = (s + 1) % 2 ^ x.bits
  respected := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxNext, first := some 4095, value := 8192 }
  broken := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxNext, first := some 7, value := 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxNextFromFirstPdu.watch : Watch rxNextFromFirstPdu where read := observe (atOnce Moment.initialCounts)

/-- For the same, except for a multicast MRB for which initialRX-DELIV is provided, the SN part of the initial RX_DELIV is (x - 0.5 × 2^(length - 1)) modulo 2^length. -/
abbrev rxDelivFromFirstPdu : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.v = .rxDeliv ∧ x.first ≠ none ∧ x.config.startsFromFirst = true ∧ x.config.initialDeliv = none
  demands x := ∀ s ∈ x.first, snOf x.bits x.value = (s + 2 ^ x.bits - 2 ^ (x.bits - 2)) % 2 ^ x.bits
  respected := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxDeliv, first := some 7, value := 7168 - 4096 + 7 }
  broken := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxDeliv, first := some 7, value := 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxDelivFromFirstPdu.watch : Watch rxDelivFromFirstPdu where read := observe (atOnce Moment.initialCounts)

/-- For sidelink broadcast and groupcast and SRB4, the UE selects the HFN part of RX_NEXT so that the initial RX_DELIV is a positive value. -/
abbrev rxDelivIsPositive : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.v = .rxDeliv ∧ x.first ≠ none ∧ x.config.sidelinkFromFirst = true
  demands x := 0 < x.value
  respected := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxDeliv, first := some 7, value := 7168 - 4096 + 7 }
  broken := { config := { bearer := .slDrb, scope := .broadcast }, v := .rxDeliv, first := some 1024, value := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxDelivIsPositive.watch : Watch rxDelivIsPositive where read := observe (atOnce Moment.initialCounts)

/-- For a multicast MRB, the initial RX_DELIV is initialRX-DELIV, if it is provided. -/
abbrev rxDelivAsConfigured : Rule InitialCount where
  sources := [⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.v = .rxDeliv ∧ x.config.bearer = .mrb ∧ x.config.scope = .groupcast ∧ x.config.initialDeliv ≠ none
  demands x := ∀ n ∈ x.config.initialDeliv, x.value = n
  respected := { config := { bearer := .mrb, scope := .groupcast, initialDeliv := some 9 }, v := .rxDeliv, value := 9 }
  broken := { config := { bearer := .mrb, scope := .groupcast, initialDeliv := some 9 }, v := .rxDeliv, value := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rxDelivAsConfigured.watch : Watch rxDelivAsConfigured where read := observe (atOnce Moment.initialCounts)

/-! ## Establishment and release -/

/-- Whether an entity exists after something happened. `asked`: upper layers asked for its establishment. `firstPdu`: it is one that the first PDU received establishes, and this is a PDU. `released`: they asked for its release.
From: 38.323 5.1.1, 38.323 5.1.3 -/
structure ExistenceTold where
  before : Bool
  asked : Bool := false
  firstPdu : Bool := false
  released : Bool := false
  after_ : Bool
deriving DecidableEq
def Moment.existenceTold (b : Moment) : List ExistenceTold := b.notes.filterMap fun
  | .exists_ x =>
    let e := b.before; let pdu := match b.act with | .receives .. => e.config.establishedByPdu && (!e.receiving || !e.exists_) | _ => false
    some ⟨if pdu then false else e.exists_, match b.act with | .configured _ | .establishmentAsked => true | _ => false, pdu, b.act == .releaseAsked, x⟩
  | _ => none

/-- When upper layers request it, or when the first PDCP PDU is received for sidelink groupcast, broadcast, SRB4, SRB0 or SRB1, and there is no such entity yet, the UE establishes a PDCP entity for the radio bearer. -/
abbrev establishes : Rule ExistenceTold where
  sources := [⟨"38.323", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.before = false ∧ (x.asked = true ∨ x.firstPdu = true)
  demands x := x.after_ = true
  respected := { before := false, asked := true, after_ := true }
  broken := { before := false, firstPdu := true, after_ := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishes.watch : Watch establishes where read := observe (atOnce Moment.existenceTold)

/-- Otherwise no entity comes into being. -/
abbrev establishesOnlyThen : Rule ExistenceTold where
  sources := [⟨"38.323", "5.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.before = false ∧ x.asked = false ∧ x.firstPdu = false
  demands x := x.after_ = false
  respected := { before := false, after_ := false }
  broken := { before := false, after_ := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesOnlyThen.watch : Watch establishesOnlyThen where read := observe (atOnce Moment.existenceTold)

/-- When upper layers request a PDCP entity release, the UE releases the entity. -/
abbrev releases : Rule ExistenceTold where
  sources := [⟨"38.323", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.before = true ∧ x.released = true
  demands x := x.after_ = false
  respected := { before := true, released := true, after_ := false }
  broken := { before := true, released := true, after_ := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releases.watch : Watch releases where read := observe (atOnce Moment.existenceTold)

/-- What makes an entity give up what it was doing: a re-establishment, a suspend, a release.
From: 38.323 5.1 -/
inductive ResetOccasion where
  | reestablishment
  | suspend
  | release
deriving DecidableEq
def PdcpAct.resetOccasion : PdcpAct → Option ResetOccasion
  | .reestablishmentAsked _ => some .reestablishment
  | .suspendAsked => some .suspend
  | .releaseAsked => some .release
  | _ => none

/-- What the transmitting side still has after a re-establishment, a suspend or a release. `config`: the one that holds from then on. `inAll`: how many SDUs and PDUs; `pdus`: how many PDUs.
From: 38.323 5.1.2, 38.323 5.1.3, 38.323 5.1.4 -/
structure LeftToSend where
  occasion : ResetOccasion
  bearer : BearerKind
  inAll : Option Nat := none
  pdus : Option Nat := none
deriving DecidableEq
def Moment.leftToSend (b : Moment) : List LeftToSend := match b.act.resetOccasion with
  | some o => b.notes.filterMap fun | .keepsInAll n => some ⟨o, b.after.config.bearer, some n, none⟩ | .keepsPdus n => some ⟨o, b.after.config.bearer, none, some n⟩ | _ => none
  | none => []

/-- At a re-establishment, for an SRB, the transmitting PDCP entity discards all stored PDCP SDUs and PDUs. -/
abbrev srbForgetsAll : Rule LeftToSend where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.bearer.isSrb = true
  demands x := ∀ n ∈ x.inAll, n = 0
  respected := ⟨.reestablishment, .srb, some 0, none⟩
  broken := ⟨.reestablishment, .srb, some 1, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbForgetsAll.watch : Watch srbForgetsAll where read := observe (atOnce Moment.leftToSend)

/-- At a release, the UE discards all stored PDCP SDUs and PDUs in the transmitting PDCP entity. -/
abbrev releaseForgetsAll : Rule LeftToSend where
  sources := [⟨"38.323", "5.1.3"⟩]
  strength := .must
  actors := ["transmitting PDCP entity", "UE"]
  applies x := x.occasion = .release
  demands x := ∀ n ∈ x.inAll, n = 0
  respected := ⟨.release, .drb, some 0, none⟩
  broken := ⟨.release, .drb, some 1, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseForgetsAll.watch : Watch releaseForgetsAll where read := observe (atOnce Moment.leftToSend)

/-- How many received SDUs and PDUs the receiving side still stores after a re-establishment.
From: 38.323 5.1.2 -/
structure LeftReceived where
  occasion : ResetOccasion
  bearer : BearerKind
  number : Nat
deriving DecidableEq
def Moment.leftReceived (b : Moment) : List LeftReceived := match b.act.resetOccasion with
  | some o => b.notes.filterMap fun | .storesInAll n => some ⟨o, b.after.config.bearer, n⟩ | _ => none
  | none => []

/-- At a re-establishment, for an SRB, the receiving PDCP entity discards all stored PDCP SDUs and PDUs. -/
abbrev srbForgetsReceived : Rule LeftReceived where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.bearer.isSrb = true
  demands x := x.number = 0
  respected := ⟨.reestablishment, .srb, 0⟩
  broken := ⟨.reestablishment, .srb, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srbForgetsReceived.watch : Watch srbForgetsReceived where read := observe (atOnce Moment.leftReceived)

/-- At a suspend, the transmitting PDCP entity discards all stored PDCP PDUs. -/
abbrev suspendForgetsPdus : Rule LeftToSend where
  sources := [⟨"38.323", "5.1.4"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.occasion = .suspend
  demands x := ∀ n ∈ x.pdus, n = 0
  respected := ⟨.suspend, .drb, none, some 0⟩
  broken := ⟨.suspend, .drb, none, some 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendForgetsPdus.watch : Watch suspendForgetsPdus where read := observe (atOnce Moment.leftToSend)

/-- The value given to a state variable at a re-establishment or a suspend. `before`: its value until then.
From: 38.323 5.1.2, 38.323 5.1.4 -/
structure CountVariableReset where
  occasion : ResetOccasion
  config : PdcpConfig
  v : CountVariable
  before : Nat
  value : Nat
deriving DecidableEq

/-- The initial value of the variable (38.323 7.1), when it is known without the first PDU. -/
def CountVariableReset.initial (x : CountVariableReset) : Option Nat := match x.config.continuation, x.v with
  | some k, v => if x.config.bearer.isSrb then some (k.of v) else some 0
  | none, .rxDeliv => if x.config.startsFromFirst then x.config.initialDeliv else if x.config.bearer = .mrb then x.config.initialDeliv else some 0
  | none, .rxNext => if x.config.startsFromFirst then none else some 0
  | none, _ => some 0

def Moment.countResets (b : Moment) : List CountVariableReset := match b.act.resetOccasion with
  | some .release | none => []
  | some o => b.notes.filterMap fun | .initially v n => some ⟨o, b.after.config, v, if v = .txNext then b.before.tx.next else b.before.rx.value v, n⟩ | _ => none

/-- At a re-establishment, for SRBs and UM DRBs, TX_NEXT is set to its initial value. -/
abbrev reestablishResetsTxNext : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.v = .txNext ∧ (x.config.bearer.isSrb = true ∨ x.config.umDrb = true)
  demands x := ∀ n ∈ x.initial, x.value = n
  respected := ⟨.reestablishment, { bearer := .drb, am := false }, .txNext, 5, 0⟩
  broken := ⟨.reestablishment, { bearer := .drb, am := false }, .txNext, 5, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsTxNext.watch : Watch reestablishResetsTxNext where read := observe (atOnce Moment.countResets)

/-- For the other bearers, it is not. -/
abbrev reestablishKeepsTxNext : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.v = .txNext ∧ x.config.bearer.isSrb = false ∧ x.config.umDrb = false
  demands x := x.value = x.before
  respected := ⟨.reestablishment, { bearer := .drb }, .txNext, 5, 5⟩
  broken := ⟨.reestablishment, { bearer := .drb }, .txNext, 5, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishKeepsTxNext.watch : Watch reestablishKeepsTxNext where read := observe (atOnce Moment.countResets)

/-- At a re-establishment, RX_NEXT and RX_DELIV are set to their initial values for SRBs and UM DRBs, and for MRBs if initialRX-DELIV is configured. -/
abbrev reestablishResetsReceive : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ (x.v = .rxNext ∨ x.v = .rxDeliv) ∧ (x.config.bearer.isSrb = true ∨ x.config.umDrb = true ∨ (x.config.bearer = .mrb ∧ x.config.initialDeliv ≠ none))
  demands x := ∀ n ∈ x.initial, x.value = n
  respected := ⟨.reestablishment, { bearer := .drb, am := false }, .rxNext, 5, 0⟩
  broken := ⟨.reestablishment, { bearer := .drb, am := false }, .rxDeliv, 5, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsReceive.watch : Watch reestablishResetsReceive where read := observe (atOnce Moment.countResets)

/-- For AM DRBs, and for MRBs without initialRX-DELIV, they are not. -/
abbrev reestablishKeepsReceive : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ (x.v = .rxNext ∨ x.v = .rxDeliv) ∧ (x.config.amDrb = true ∨ (x.config.bearer = .mrb ∧ x.config.initialDeliv = none))
  demands x := x.value = x.before
  respected := ⟨.reestablishment, { bearer := .drb }, .rxNext, 5, 5⟩
  broken := ⟨.reestablishment, { bearer := .drb }, .rxDeliv, 5, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishKeepsReceive.watch : Watch reestablishKeepsReceive where read := observe (atOnce Moment.countResets)

/-- At a suspend, TX_NEXT is set to its initial value. -/
abbrev suspendResetsTxNext : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.4"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.occasion = .suspend ∧ x.v = .txNext
  demands x := ∀ n ∈ x.initial, x.value = n
  respected := ⟨.suspend, { bearer := .drb }, .txNext, 5, 0⟩
  broken := ⟨.suspend, { bearer := .drb }, .txNext, 5, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendResetsTxNext.watch : Watch suspendResetsTxNext where read := observe (atOnce Moment.countResets)

/-- At a suspend, RX_NEXT and RX_DELIV are set to their initial values, except for MRBs. -/
abbrev suspendResetsReceive : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.4"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .suspend ∧ (x.v = .rxNext ∨ x.v = .rxDeliv) ∧ x.config.bearer ≠ .mrb
  demands x := ∀ n ∈ x.initial, x.value = n
  respected := ⟨.suspend, { bearer := .drb }, .rxNext, 5, 0⟩
  broken := ⟨.suspend, { bearer := .drb }, .rxDeliv, 5, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendResetsReceive.watch : Watch suspendResetsReceive where read := observe (atOnce Moment.countResets)

/-- At a suspend, for MRBs, RX_NEXT and RX_DELIV are not set to their initial values. -/
abbrev suspendKeepsMrb : Rule CountVariableReset where
  sources := [⟨"38.323", "5.1.4"⟩, ⟨"38.323", "7.1"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .suspend ∧ (x.v = .rxNext ∨ x.v = .rxDeliv) ∧ x.config.bearer = .mrb
  demands x := x.value = x.before
  respected := ⟨.suspend, { bearer := .mrb }, .rxNext, 5, 5⟩
  broken := ⟨.suspend, { bearer := .mrb }, .rxDeliv, 5, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendKeepsMrb.watch : Watch suspendKeepsMrb where read := observe (atOnce Moment.countResets)

/-- What the receiving side does with its stored SDUs and with t-Reordering at a re-establishment, a suspend or a release. `stored`: the SDUs in ascending order of COUNT. `delivered`: `none` when nobody sees what goes to upper layers. `timer`: what is said of t-Reordering.
From: 38.323 5.1.2, 38.323 5.1.3, 38.323 5.1.4 -/
structure ReceptionReset where
  occasion : ResetOccasion
  bearer : BearerKind
  am : Bool
  running : Bool
  stored : List StoredSdu := []
  delivered : Option (List Octets) := none
  timer : Option TimerStory := none
deriving DecidableEq

/-- The cases in which all that is stored goes to upper layers. -/
def ReceptionReset.empties (x : ReceptionReset) : Bool := match x.occasion with
  | .reestablishment => x.running && !x.am && !x.bearer.isSrb
  | .suspend => x.running
  | .release => !x.bearer.isSrb

/-- Not for a release that nothing is said of: what comes from the first PDU is released when the UE wants. -/
def Moment.receptionReset (b : Moment) : Option ReceptionReset := (b.act.resetOccasion).bind fun o => if !b.before.exists_ then none else
  let c := b.after.config; let r := b.before.rx
  some ⟨o, c.bearer, c.am, r.running, r.stored.values, if b.silent then none else some b.delivered, b.timer r.running⟩
def Moment.resetDelivery (b : Moment) : List ReceptionReset := b.receptionReset.toList.filter (·.delivered.isSome)
def Moment.resetTimer (b : Moment) : List ReceptionReset := b.receptionReset.toList.filter (·.timer.isSome)

/-- At a re-establishment, for UM DRBs and UM MRBs, if t-Reordering is running, it delivers all stored PDCP SDUs in ascending order of COUNT, after header decompression. -/
abbrev reestablishDelivers : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.empties = true
  demands x := ∀ l ∈ x.delivered, areDelivered x.stored l = true
  respected := ⟨.reestablishment, .drb, false, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], some ⟨true, true, false⟩⟩
  broken := ⟨.reestablishment, .drb, false, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[2], [1]], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishDelivers.watch : Watch reestablishDelivers where read := observe (atOnce Moment.resetDelivery)

/-- At a suspend, if t-Reordering is running, it delivers all stored PDCP SDUs in ascending order of COUNT, after header decompression. -/
abbrev suspendDelivers : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .suspend ∧ x.empties = true
  demands x := ∀ l ∈ x.delivered, areDelivered x.stored l = true
  respected := ⟨.suspend, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], some ⟨true, true, false⟩⟩
  broken := ⟨.suspend, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendDelivers.watch : Watch suspendDelivers where read := observe (atOnce Moment.resetDelivery)

/-- At a release, for DRBs and MRBs, it delivers the PDCP SDUs stored in ascending order of COUNT, after header decompression. -/
abbrev releaseDelivers : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.3"⟩]
  strength := .must
  actors := ["receiving PDCP entity", "UE"]
  applies x := x.occasion = .release ∧ x.empties = true
  demands x := ∀ l ∈ x.delivered, areDelivered x.stored l = true
  respected := ⟨.release, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], none⟩
  broken := ⟨.release, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseDelivers.watch : Watch releaseDelivers where read := observe (atOnce Moment.resetDelivery)

/-- Otherwise it delivers nothing: neither for an SRB that is re-established or released, whose stored SDUs are discarded, nor for an AM DRB or AM MRB that is re-established, nor when t-Reordering is not running. -/
abbrev otherwiseKeepsStored : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.1.3"⟩, ⟨"38.323", "5.1.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity", "UE"]
  applies x := x.empties = false
  demands x := ∀ l ∈ x.delivered, l = []
  respected := ⟨.reestablishment, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [], some ⟨true, false, false⟩⟩
  broken := ⟨.reestablishment, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherwiseKeepsStored.watch : Watch otherwiseKeepsStored where read := observe (atOnce Moment.resetDelivery)

/-- If t-Reordering is running, it is stopped and reset at a suspend, and at a re-establishment for SRBs, UM DRBs and UM MRBs. -/
abbrev resetStopsReordering : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.2"⟩, ⟨"38.323", "5.1.4"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.running = true ∧ (x.occasion = .suspend ∨ (x.occasion = .reestablishment ∧ (x.bearer.isSrb = true ∨ x.am = false)))
  demands x := ∀ t ∈ x.timer, t.stopped = true ∧ t.started = false
  respected := ⟨.suspend, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], some ⟨true, true, false⟩⟩
  broken := ⟨.suspend, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [[1], [2]], some ⟨true, false, false⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetStopsReordering.watch : Watch resetStopsReordering where read := observe (atOnce Moment.resetTimer)

/-- At a re-establishment for AM DRBs and AM MRBs, t-Reordering is neither stopped nor started. -/
abbrev reestablishKeepsReordering : Rule ReceptionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.occasion = .reestablishment ∧ x.bearer.isSrb = false ∧ x.am = true
  demands x := ∀ t ∈ x.timer, t.stopped = false ∧ t.started = false
  respected := ⟨.reestablishment, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [], some ⟨true, false, false⟩⟩
  broken := ⟨.reestablishment, .drb, true, true, [⟨some [1], false, false⟩, ⟨some [2], false, false⟩], some [], some ⟨true, true, false⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishKeepsReordering.watch : Watch reestablishKeepsReordering where read := observe (atOnce Moment.resetTimer)

/-- What a re-establishment does to a compression protocol. `kept`: drb-ContinueROHC, drb-ContinueEHC-UL, drb-ContinueEHC-DL or drb-ContinueUDC is configured, whichever is about this part. `reset`: the entity resets it, or not.
From: 38.323 5.1.2 -/
structure CompressionReset where
  bearer : BearerKind
  am : Bool
  part : CompressionPart
  kept : Bool
  reset : Bool
deriving DecidableEq

def PdcpConfig.keeps (c : PdcpConfig) : CompressionPart → Bool
  | .rohcSend | .rohcReceive => c.continueRohc
  | .ehcSend => c.continueEhcSend
  | .ehcReceive => c.continueEhcReceive
  | .udcBuffer => c.continueUdc
def PdcpConfig.uses (c : PdcpConfig) : CompressionPart → Bool
  | .rohcSend => c.rohcSend.isSome
  | .rohcReceive => c.rohcReceive.isSome
  | .ehcSend => c.ehcSend
  | .ehcReceive => c.ehcReceive
  | .udcBuffer => c.udc.isSome
def Moment.compressionReset (b : Moment) : List CompressionReset := match b.act with
  | .reestablishmentAsked c => b.notes.filterMap fun | .resets p x => if c.uses p then some ⟨c.bearer, c.am, p, c.keeps p, x⟩ else none | _ => none
  | _ => []

/-- A re-establishment resets the ROHC protocol for uplink, for UM DRBs and AM DRBs, if drb-ContinueROHC is not configured. -/
abbrev reestablishResetsRohcSend : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .rohcSend ∧ x.bearer.isDrb = true ∧ x.kept = false
  demands x := x.reset = true
  respected := ⟨.drb, true, .rohcSend, false, true⟩
  broken := ⟨.drb, true, .rohcSend, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsRohcSend.watch : Watch reestablishResetsRohcSend where read := observe (atOnce Moment.compressionReset)

/-- If drb-ContinueROHC is configured, it does not reset the ROHC protocol for uplink. -/
abbrev reestablishContinuesRohcSend : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .rohcSend ∧ x.kept = true
  demands x := x.reset = false
  respected := ⟨.drb, true, .rohcSend, true, false⟩
  broken := ⟨.drb, true, .rohcSend, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishContinuesRohcSend.watch : Watch reestablishContinuesRohcSend where read := observe (atOnce Moment.compressionReset)

/-- A re-establishment resets the EHC protocol for uplink, for UM DRBs and AM DRBs, if drb-ContinueEHC-UL is not configured. -/
abbrev reestablishResetsEhcSend : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .ehcSend ∧ x.bearer.isDrb = true ∧ x.kept = false
  demands x := x.reset = true
  respected := ⟨.drb, true, .ehcSend, false, true⟩
  broken := ⟨.drb, true, .ehcSend, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsEhcSend.watch : Watch reestablishResetsEhcSend where read := observe (atOnce Moment.compressionReset)

/-- If drb-ContinueEHC-UL is configured, it does not reset the EHC protocol for uplink. -/
abbrev reestablishContinuesEhcSend : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .ehcSend ∧ x.kept = true
  demands x := x.reset = false
  respected := ⟨.drb, true, .ehcSend, true, false⟩
  broken := ⟨.drb, true, .ehcSend, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishContinuesEhcSend.watch : Watch reestablishContinuesEhcSend where read := observe (atOnce Moment.compressionReset)

/-- A re-establishment resets the UDC compression buffer, for AM DRBs, if drb-ContinueUDC is not configured. -/
abbrev reestablishResetsUdc : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .udcBuffer ∧ x.bearer.isDrb = true ∧ x.am = true ∧ x.kept = false
  demands x := x.reset = true
  respected := ⟨.drb, true, .udcBuffer, false, true⟩
  broken := ⟨.drb, true, .udcBuffer, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsUdc.watch : Watch reestablishResetsUdc where read := observe (atOnce Moment.compressionReset)

/-- If drb-ContinueUDC is configured, it does not reset the UDC compression buffer. -/
abbrev reestablishContinuesUdc : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.part = .udcBuffer ∧ x.kept = true
  demands x := x.reset = false
  respected := ⟨.drb, true, .udcBuffer, true, false⟩
  broken := ⟨.drb, true, .udcBuffer, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishContinuesUdc.watch : Watch reestablishContinuesUdc where read := observe (atOnce Moment.compressionReset)

/-- A re-establishment resets the ROHC protocol for downlink, for DRBs and MRBs, if drb-ContinueROHC is not configured. -/
abbrev reestablishResetsRohcReceive : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.bearer.isSrb = false ∧ x.kept = false
  demands x := x.reset = true
  respected := ⟨.drb, true, .rohcReceive, false, true⟩
  broken := ⟨.drb, true, .rohcReceive, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsRohcReceive.watch : Watch reestablishResetsRohcReceive where read := observe (atOnce Moment.compressionReset)

/-- If drb-ContinueROHC is configured, it does not reset the ROHC protocol for downlink. -/
abbrev reestablishContinuesRohcReceive : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.kept = true
  demands x := x.reset = false
  respected := ⟨.drb, true, .rohcReceive, true, false⟩
  broken := ⟨.drb, true, .rohcReceive, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishContinuesRohcReceive.watch : Watch reestablishContinuesRohcReceive where read := observe (atOnce Moment.compressionReset)

/-- A re-establishment resets the EHC protocol for downlink, for DRBs and MRBs, if drb-ContinueEHC-DL is not configured. -/
abbrev reestablishResetsEhcReceive : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .ehcReceive ∧ x.bearer.isSrb = false ∧ x.kept = false
  demands x := x.reset = true
  respected := ⟨.drb, true, .ehcReceive, false, true⟩
  broken := ⟨.drb, true, .ehcReceive, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishResetsEhcReceive.watch : Watch reestablishResetsEhcReceive where read := observe (atOnce Moment.compressionReset)

/-- If drb-ContinueEHC-DL is configured, it does not reset the EHC protocol for downlink. -/
abbrev reestablishContinuesEhcReceive : Rule CompressionReset where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .ehcReceive ∧ x.kept = true
  demands x := x.reset = false
  respected := ⟨.drb, true, .ehcReceive, true, false⟩
  broken := ⟨.drb, true, .ehcReceive, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishContinuesEhcReceive.watch : Watch reestablishContinuesEhcReceive where read := observe (atOnce Moment.compressionReset)

/-- The state in which ROHC starts after a re-establishment that resets it.
From: 38.323 5.1.2 -/
structure RohcRestart where
  sending : Bool
  state : RohcState
  uMode : Bool
deriving DecidableEq
def Moment.rohcRestart (b : Moment) : List RohcRestart := match b.act with
  | .reestablishmentAsked c => if c.continueRohc || c.bearer.isSrb then [] else b.notes.filterMap fun | .rohcIn s x u => if c.uses (if s then .rohcSend else .rohcReceive) then some ⟨s, x, u⟩ else none | _ => none
  | _ => []

/-- Whether an entity that is re-established decompresses first the SDUs that it has stored. `sidelink`: for PC5, not Uu. `kept`: as in `CompressionReset`.
From: 38.323 5.1.2 -/
structure StoredDecompression where
  bearer : BearerKind
  am : Bool
  part : CompressionPart
  kept : Bool
  done : Bool
deriving DecidableEq
def Moment.storedDecompression (b : Moment) : List StoredDecompression := match b.act with
  | .reestablishmentAsked c => b.notes.filterMap fun | .decompressesStored p x => if b.before.config.uses p then some ⟨c.bearer, c.am, p, c.keeps p, x⟩ else none | _ => none
  | _ => []

/-- After the reset, ROHC for uplink starts with an IR state in U-mode. -/
abbrev compressorStartsInIr : Rule RohcRestart where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["transmitting PDCP entity"]
  applies x := x.sending = true
  demands x := x.state = .ir ∧ x.uMode = true
  respected := ⟨true, .ir, true⟩
  broken := ⟨true, .other, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressorStartsInIr.watch : Watch compressorStartsInIr where read := observe (atOnce Moment.rohcRestart)

/-- After the reset, ROHC for downlink starts with NC state in U-mode. -/
abbrev decompressorStartsInNc : Rule RohcRestart where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.sending = false
  demands x := x.state = .nc ∧ x.uMode = true
  respected := ⟨false, .nc, true⟩
  broken := ⟨false, .nc, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decompressorStartsInNc.watch : Watch decompressorStartsInNc where read := observe (atOnce Moment.rohcRestart)

/-- For AM DRBs and AM MRBs of Uu, it performs header decompression using ROHC for all stored PDCP SDUs if drb-ContinueROHC is not configured. -/
abbrev decompressesStoredRohc : Rule StoredDecompression where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.am = true ∧ (x.bearer = .drb ∨ x.bearer = .mrb) ∧ x.kept = false
  demands x := x.done = true
  respected := ⟨.drb, true, .rohcReceive, false, true⟩
  broken := ⟨.drb, true, .rohcReceive, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decompressesStoredRohc.watch : Watch decompressesStoredRohc where read := observe (atOnce Moment.storedDecompression)

/-- For AM DRBs of PC5, it performs header decompression using ROHC for all stored PDCP IP SDUs. -/
abbrev decompressesStoredSidelink : Rule StoredDecompression where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .rohcReceive ∧ x.am = true ∧ x.bearer = .slDrb
  demands x := x.done = true
  respected := ⟨.slDrb, true, .rohcReceive, false, true⟩
  broken := ⟨.slDrb, true, .rohcReceive, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decompressesStoredSidelink.watch : Watch decompressesStoredSidelink where read := observe (atOnce Moment.storedDecompression)

/-- For AM DRBs and AM MRBs of Uu, it performs header decompression using EHC for all stored PDCP SDUs if drb-ContinueEHC-DL is not configured. -/
abbrev decompressesStoredEhc : Rule StoredDecompression where
  sources := [⟨"38.323", "5.1.2"⟩]
  strength := .must
  actors := ["receiving PDCP entity"]
  applies x := x.part = .ehcReceive ∧ x.am = true ∧ (x.bearer = .drb ∨ x.bearer = .mrb) ∧ x.kept = false
  demands x := x.done = true
  respected := ⟨.drb, true, .ehcReceive, false, true⟩
  broken := ⟨.drb, true, .ehcReceive, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decompressesStoredEhc.watch : Watch decompressesStoredEhc where read := observe (atOnce Moment.storedDecompression)

/-- What a reconfiguration for DAPS does to a state variable, or to t-Reordering. `value`: before, and after. `runs`: whether t-Reordering ran before, and what is said of it.
From: 38.323 5.1.5 -/
structure ReconfigurationEffect where
  value : Option (Nat × Nat) := none
  timer : Option TimerStory := none
deriving DecidableEq
def Moment.reconfigurationEffects (b : Moment) : List ReconfigurationEffect := match b.act with
  | .reconfigured d => if d.daps = b.before.config.daps then [] else
    (b.notes.filterMap fun | .has v n | .initially v n => some { value := some (if v = .txNext then b.before.tx.next else b.before.rx.value v, n) } | _ => none) ++ ((b.timer b.before.rx.running).map fun t => { timer := some t }).toList
  | _ => []

/-- A reconfiguration to configure or release DAPS does not reset the state variables. -/
abbrev reconfigurationKeepsVariables : Rule ReconfigurationEffect where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .should
  actors := ["UE", "PDCP entity"]
  applies x := x.value ≠ none
  demands x := ∀ v ∈ x.value, v.1 ≤ v.2
  respected := { value := some (5, 5) }
  broken := { value := some (5, 0) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfigurationKeepsVariables.watch : Watch reconfigurationKeepsVariables where read := observe (atOnce Moment.reconfigurationEffects)

/-- During such a reconfiguration, t-Reordering keeps running. -/
abbrev reconfigurationKeepsTimers : Rule ReconfigurationEffect where
  sources := [⟨"38.323", "5.1.5"⟩]
  strength := .should
  actors := ["UE", "PDCP entity"]
  applies x := x.timer.any (·.was) = true
  demands x := ∀ t ∈ x.timer, t.stopped = false ∧ t.started = false
  respected := { timer := some ⟨true, false, false⟩ }
  broken := { timer := some ⟨true, true, false⟩ }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfigurationKeepsTimers.watch : Watch reconfigurationKeepsTimers where read := observe (atOnce Moment.reconfigurationEffects)

/-! ## Sizes -/

/-- The size of a PDCP SDU that goes through an entity, or of a PDCP Control PDU that it submits.
From: 38.323 4.3.1 -/
structure SizeSeen where
  control : Bool
  length : Nat
deriving DecidableEq
def Moment.sizes (b : Moment) : List SizeSeen := (match b.act with
  | .sduFromAbove _ s _ => [⟨false, s.length⟩]
  | .submits _ p => if b.as_.control then [⟨true, p.length⟩] else []
  | _ => []) ++ b.delivered.map fun s => ⟨false, s.length⟩

/-- The maximum supported size of a PDCP SDU is 9000 bytes. -/
abbrev sduSize : Rule SizeSeen where
  sources := [⟨"38.323", "4.3.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.control = false
  demands x := x.length ≤ 9000
  respected := ⟨false, 9000⟩
  broken := ⟨false, 9001⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sduSize.watch : Watch sduSize where read := observe (atOnce Moment.sizes)

/-- The maximum supported size of a PDCP Control PDU is 9000 bytes. -/
abbrev controlPduSize : Rule SizeSeen where
  sources := [⟨"38.323", "4.3.1"⟩]
  strength := .must
  actors := ["PDCP entity"]
  applies x := x.control = true
  demands x := x.length ≤ 9000
  respected := ⟨true, 9000⟩
  broken := ⟨true, 9001⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPduSize.watch : Watch controlPduSize where read := observe (atOnce Moment.sizes)

end FiveG.NrPdcp
