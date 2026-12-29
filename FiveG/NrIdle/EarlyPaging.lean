import FiveG.NrIdle.Paging

/-! The early signals before a paging occasion: PEI, LP-WUS where it follows the same rules, and the subgroups of both (38.304 7.2, 7.3, 7.5.0, 7.6). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas
open FiveG.Gtpu (unpack)

/-! ## Whether the UE monitors PEI (7.2.1) -/

/-- The UE can monitor PEI in this cell: it supports it and the configuration is provided; it does not expect MBS group notification; if lastUsedCellOnly is configured, its most recent RRCRelease without noLastCellUpdate came in this cell. -/
def mayUsePei (known : List Act) : Bool := (known.contains rrcIdle || known.contains inactive) && known.contains supportsPei && known.contains peiConfigured && !known.contains expectsGroupNotification && (!known.contains lastUsedCellOnly || known.contains releasedInThisCell)

/-- To reduce its power consumption, a UE in RRC_IDLE or RRC_INACTIVE that supports PEI, and does not expect MBS group notification, can monitor PEI if its configuration is provided in system information; and, if lastUsedCellOnly is configured, if it most recently received RRCRelease without noLastCellUpdate in this cell. -/
abbrev mayMonitorPei : Rule (IdleDeed [monitorsPei]) where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := mayUsePei x.known = true
  demands x := x.done = true
  respected := { deed := monitorsPei, known := [supportsPei, peiConfigured, rrcIdle] }
  broken := { deed := monitorsPei, done := false, known := [supportsPei, peiConfigured, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayMonitorPei.watch : Watch mayMonitorPei where read := occasions [monitorsPei]

/-- The UE monitors PEI only under these conditions. -/
abbrev peiOnlyThen : Rule (IdleDeed [monitorsPei]) where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := mayUsePei x.known = true
  respected := { deed := monitorsPei, known := [supportsPei, peiConfigured, lastUsedCellOnly, releasedInThisCell, inactive] }
  broken := { deed := monitorsPei, known := [supportsPei, peiConfigured, lastUsedCellOnly, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiOnlyThen.watch : Watch peiOnlyThen where read := occasions [monitorsPei]

/-- The UE monitors PEI in a cell. `camped`: the cell on which it camps.
From: 38.304 7.2.1 -/
structure PeiCell where
  cell : Nat
  camped : Nat
deriving DecidableEq

/-- The UE monitors PEI in the cell on which it camps. -/
abbrev peiInCampedCell : Rule PeiCell where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.cell = x.camped
  respected := ⟨1, 1⟩
  broken := ⟨2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiInCampedCell.watch : Watch peiInCampedCell where read := observe fun s => if s.deed? "monitors PEI in the cell" then s.before.serving.toList.map fun c => ⟨unpack s.act.about, c⟩ else []

/-- The configuration for paging adaptation, or for a UE that supports it the ordinary one, is there for this deed. -/
def IdleDeed.adaptationGiven {l : List Act} (x : IdleDeed l) : Bool := x.is supportsPagingAdaptation && ((x.deed == peiByAdaptation && x.is supportsPei && x.is adaptedPeiSignalled) || (x.deed == peiByOrdinary && x.is supportsPei && x.is peiConfigured && !x.is adaptedPeiSignalled) || (x.deed == wakeUpByAdaptation && x.is supportsLpWus && x.is adaptedLoListSignalled))

/-- In RRC_IDLE or RRC_INACTIVE, a UE that supports paging adaptation and PEI can monitor the PEI occasion according to pagingAdaptPEI-Config, pei-FrameOffset-r19 and pagingAdaptFirstPDCCH-MonitoringOccasionOfPEI-O if pagingAdaptPEI-Config is signalled, and according to pei-Config-r17 if this is configured and the other is absent. One that supports paging adaptation and LP-WUS can monitor the LP-WUS occasion according to lpwus-LO-FrameOffsetListForPagingAdapt if this is signalled. -/
abbrev adaptedOccasions : Rule (IdleDeed [peiByAdaptation, peiByOrdinary, wakeUpByAdaptation]) where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is rrcIdle ∨ x.is inactive) ∧ x.adaptationGiven = true
  demands x := x.done = true
  respected := { deed := peiByAdaptation, known := [supportsPagingAdaptation, supportsPei, adaptedPeiSignalled, rrcIdle] }
  broken := { deed := peiByAdaptation, done := false, known := [supportsPagingAdaptation, supportsPei, adaptedPeiSignalled, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adaptedOccasions.watch : Watch adaptedOccasions where read := occasions [peiByAdaptation, peiByOrdinary, wakeUpByAdaptation]

/-- The UE uses the configurations for paging adaptation only if it supports this and PEI, or LP-WUS, and they are signalled. If it supports paging adaptation and PEI, it does not use pei-Config-r17 when pagingAdaptPEI-Config is signalled. -/
abbrev adaptedOccasionsOnlyThen : Rule (IdleDeed [peiByAdaptation, peiByOrdinary, wakeUpByAdaptation]) where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (x.deed ≠ peiByOrdinary ∨ (x.is supportsPagingAdaptation ∧ x.is supportsPei))
  demands x := x.adaptationGiven = true
  respected := { deed := peiByOrdinary, known := [supportsPagingAdaptation, supportsPei, peiConfigured, rrcIdle] }
  broken := { deed := peiByOrdinary, known := [supportsPagingAdaptation, supportsPei, peiConfigured, adaptedPeiSignalled, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adaptedOccasionsOnlyThen.watch : Watch adaptedOccasionsOnlyThen where read := occasions [peiByAdaptation, peiByOrdinary, wakeUpByAdaptation]

/-! ## Where the early occasion is (7.2.1, 7.5.0) -/

/-- The UE monitors a PEI-O or an LO. `view`: what decides when it is paged.
From: 38.304 7.2.1, 38.304 7.5.0 -/
structure EarlyMonitored where
  view : PagingView
  use : EarlyUse
deriving DecidableEq
def earlyMonitored (es : List Event) : List (Nat × EarlyMonitored) := observe (fun s => if !s.deed? "monitors the early occasion" then [] else
  let u : EarlyUse := unpack s.act.about
  (s.before.pagingView u.setup).toList.map fun v => ⟨v, u⟩) es
/-- The frame-level offset: pei-FrameOffset, or in the list for LP-WUS, if lpwus-PO-NumPerLO is less than Ns, the (floor (i_s/lpwus-PO-NumPerLO) + 1)th value. Otherwise the text does not say which one, and it is known only if there is one alone. -/
def EarlyMonitored.offset (x : EarlyMonitored) : Option Nat :=
  if x.use.channel = wakeUpChannel ∧ x.use.posPerOccasion < x.view.frames.ns then x.use.offsets[x.use.index / x.use.posPerOccasion]?
  else match x.use.offsets with | [o] => some o | _ => none
/-- The first of the PFs associated with the occasion. -/
def EarlyMonitored.firstFrame (x : EarlyMonitored) : Option Nat := match x.view.poIndex x.use.posPerOccasion, x.view.cycle with
  | some i, some t => some (x.view.firstFrame x.use.sfn i t)
  | _, _ => none
def EarlyMonitored.sound (x : EarlyMonitored) : Bool := x.view.sound && x.use.channel ∈ [peiChannel, wakeUpChannel] && decide (0 < x.use.posPerOccasion)

/-- A PEI-O for the POs of two PFs: iPO is 3, so the first PF is the one before that of the UE, 2 frames earlier. -/
def peiExample : EarlyUse := { channel := peiChannel, setup := setupExample, sfn := 9, index := 1, posPerOccasion := 4, offsets := [2], poIndex := some 3, frame := some 5, frames := [7, 9], symbol := some 14, symbols := [0, 14], occasions := [⟨0, 1⟩, ⟨2, 2⟩, ⟨3, 1⟩, ⟨4, 2⟩], overlapping := [1] }
/-- An LO for one PO. -/
def loExample : EarlyUse := { channel := wakeUpChannel, setup := setupExample, sfn := 9, index := 1, posPerOccasion := 1, offsets := [10, 20], poIndex := some 0, frame := some 1013 }
def earlyOf (u : EarlyUse) : EarlyMonitored := { view := { setup := u.setup }, use := u }

/-- iPO, the index of the PO among those of the PEI-O, or of the LO, is that of 38.213 10.4A, or 10.4C. In RRC_INACTIVE, when the UE uses the same i_s as for RRC_IDLE, it uses the same iPO as for RRC_IDLE; otherwise it determines it with the i_s for RRC_INACTIVE. -/
abbrev poIndexOfEarlyOccasion : Rule EarlyMonitored where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.sound = true ∧ x.use.poIndex.isSome ∧ (x.view.poIndex x.use.posPerOccasion).isSome
  demands x := x.use.poIndex = x.view.poIndex x.use.posPerOccasion
  respected := earlyOf peiExample
  broken := earlyOf { peiExample with poIndex := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poIndexOfEarlyOccasion.watch : Watch poIndexOfEarlyOccasion where read := earlyMonitored

/-- The time of the PEI-O, or of the LO, is given by a frame at a frame-level offset before the start of the first PF of the PFs associated with it: (SFN for PF) - floor (iPO/Ns)*T/N. The offset is pei-FrameOffset, whatever the SearchSpaceId of pei-SearchSpace, or a value of the list of lpwus-LO-FrameOffsetList that the UE uses: the (floor (i_s/lpwus-PO-NumPerLO) + 1)th if lpwus-PO-NumPerLO is less than Ns. -/
abbrev frameOfEarlyOccasion : Rule EarlyMonitored where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.sound = true ∧ x.use.frame.isSome ∧ x.offset.isSome ∧ x.firstFrame.isSome
  demands x := ∃ o ∈ x.offset, ∃ f ∈ x.firstFrame, x.use.frame = some (framesBefore f o)
  respected := earlyOf loExample
  broken := earlyOf { loExample with frame := some 1023 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frameOfEarlyOccasion.watch : Watch frameOfEarlyOccasion where read := earlyMonitored

/-- If a PEI-O is associated with the POs of two PFs, these are consecutive PFs, the first being the one with SFN (SFN for PF) - floor (iPO/Ns)*T/N. -/
abbrev peiOfTwoFrames : Rule EarlyMonitored where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.sound = true ∧ x.use.channel = peiChannel ∧ x.use.posPerOccasion = 2 * x.view.frames.ns ∧ x.use.frames ≠ [] ∧ x.firstFrame.isSome
  demands x := ∃ f ∈ x.firstFrame, ∃ t ∈ x.view.cycle, x.use.frames = [f, (f + t / x.view.framesIn t) % 1024]
  respected := earlyOf peiExample
  broken := earlyOf { peiExample with frames := [9, 11] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiOfTwoFrames.watch : Watch peiOfTwoFrames where read := earlyMonitored

/-- The first PDCCH monitoring occasion of the PEI-O starts at a symbol-level offset from the start of the reference frame that firstPDCCH-MonitoringOccasionOfPEI-O provides, whatever the SearchSpaceId of pei-SearchSpace. -/
abbrev symbolOfPei : Rule EarlyMonitored where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.use.channel = peiChannel ∧ x.use.symbol.isSome ∧ x.use.symbols ≠ []
  demands x := ∃ o ∈ x.use.symbol, o ∈ x.use.symbols
  respected := earlyOf peiExample
  broken := earlyOf { peiExample with symbol := some 7 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def symbolOfPei.watch : Watch symbolOfPei where read := earlyMonitored

/-- A PEI occasion is a set of S*X consecutive PDCCH monitoring occasions, the [x*S+K]th for the Kth transmitted SSB. Those that do not overlap with UL symbols are numbered from zero from the first one for PEI in the PEI-O. X is nrofPDCCH-MonitoringOccasionPerSSB-InPO, or 1 if it is not configured. -/
abbrev monitoringOccasionsOfPei : Rule EarlyMonitored where
  sources := [⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.use.channel = peiChannel ∧ x.use.occasions ≠ []
  demands x := x.use.occasions = consecutiveOccasions x.use.overlapping 0 x.use.setup
  respected := earlyOf peiExample
  broken := earlyOf { peiExample with occasions := [⟨0, 1⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨4, 2⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringOccasionsOfPei.watch : Watch monitoringOccasionsOfPei where read := earlyMonitored

/-! ## What the UE does then (7.2.1, 7.3.0, 7.5.0, 7.6.0) -/

/-- What the UE does about its PO: `poWay`, `peiWay` or `noWay`. `known`: the last cause, and the facts that hold.
From: 38.304 7.2.1, 38.304 7.5.0 -/
structure PagingWay where
  way : String
  known : List Act := []
deriving DecidableEq
def PagingWay.is (x : PagingWay) (a : Act) : Bool := x.known.contains a
/-- The UE has a subgroup for this channel: a CN assigned one that it supports, or the cell has UE_ID based ones. -/
def PagingWay.hasSubgroup (x : PagingWay) (channel : String) : Bool := (x.is (forChannel hasCnSubgroup channel) && x.is (forChannel supportsCnSubgroups channel)) || x.is (forChannel identitySubgroupsConfigured channel)
/-- After PEI, or without a subgroup for it, the UE has to monitor its PO, unless LP-WUS relieved it. -/
def PagingWay.poAfterPei (x : PagingWay) : Bool := x.is peiForIt || x.is peiMissed || (!x.hasSubgroup peiChannel && !x.is noWakeUpForIt)
/-- After LP-WUS, or without a subgroup for it, the UE has to monitor its PO or PEI, unless PEI relieved it. -/
def PagingWay.poAfterWakeUp (x : PagingWay) : Bool := x.is wakeUpForIt || x.is wakeUpMissed || x.is loTooLate || (!x.hasSubgroup wakeUpChannel && !x.is noPeiForIt)
def pagingWays (es : List Event) : List (Nat × PagingWay) := observe (fun s => if s.deed? "goes on with" && (s.before.is rrcIdle || s.before.is inactive) then [⟨s.act.value, s.before.known⟩] else []) es

/-- The UE monitors the associated PO as clause 7.1 says if it detects a PEI that indicates its subgroup to monitor it, that is if the bit for this subgroup is 1; if it is unable to monitor the PEI occasion corresponding to its PO; and if it has no CN assigned subgroup ID, or does not support CN assigned subgrouping, and subgroupsNumForUEID is not configured, unless LP-WUS relieved it. -/
abbrev poAfterPei : Rule PagingWay where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.3.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.poAfterPei = true
  demands x := x.way = poWay
  respected := { way := poWay, known := [peiForIt] }
  broken := { way := noWay, known := [peiMissed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poAfterPei.watch : Watch poAfterPei where read := pagingWays

/-- The UE monitors the associated PO as clause 7.1 says, or, if PEI is supported and its configuration is provided, PEI as clause 7.2 says: if it detects an LP-WUS that is associated with it; if it is unable to monitor the LP-WUS occasion in all MOs corresponding to its PO; if the gap is too short for every configured offset; and if it has no CN assigned subgroup ID for LP-WUS, or does not support this, and lp-SubgroupsNumForUEID is not configured, unless PEI relieved it. -/
abbrev pagingAfterWakeUp : Rule PagingWay where
  sources := [⟨"38.304", "7.5.0"⟩, ⟨"38.304", "7.6.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.poAfterWakeUp = true
  demands x := x.way = poWay ∨ (x.way = peiWay ∧ x.is supportsPei = true ∧ x.is peiConfigured = true)
  respected := { way := peiWay, known := [wakeUpForIt, supportsPei, peiConfigured, forChannel identitySubgroupsConfigured peiChannel] }
  broken := { way := peiWay, known := [wakeUpForIt] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingAfterWakeUp.watch : Watch pagingAfterWakeUp where read := pagingWays

/-- The UE is not required to monitor the associated PO if it does not detect PEI on the monitored PEI occasion, or the PEI does not indicate its subgroup; nor if it does not detect an LP-WUS on the monitored LO, or the LP-WUS is not associated with it. -/
abbrev needNotMonitorPo : Rule PagingWay where
  sources := [⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is noPeiForIt ∨ x.is noWakeUpForIt) ∧ x.poAfterPei = false ∧ x.poAfterWakeUp = false
  demands x := x.way = noWay
  respected := { way := noWay, known := [noPeiForIt, forChannel identitySubgroupsConfigured peiChannel] }
  broken := { way := poWay, known := [noPeiForIt, forChannel identitySubgroupsConfigured peiChannel] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def needNotMonitorPo.watch : Watch needNotMonitorPo where read := pagingWays

/-! ## Subgroups (7.3, 7.6) -/

/-- UEs that monitor the same PO can be divided into one or more subgroups: for PEI, if PEI and subgrouping are configured; for LP-WUS, with LP-WUS monitoring. -/
abbrev subgroupsOfAPo : Rule (IdleDeed [dividesPo peiChannel, dividesPo wakeUpChannel]) where
  sources := [⟨"38.304", "7.3.0"⟩, ⟨"38.304", "7.6.0"⟩]
  strength := .may
  actors := ["network"]
  applies x := (x.deed = dividesPo peiChannel ∧ x.is peiConfigured ∧ x.is subgroupingConfigured) ∨ (x.deed = dividesPo wakeUpChannel ∧ x.is wakeUpConfigured)
  demands x := x.done = true
  respected := { deed := dividesPo peiChannel, known := [peiConfigured, subgroupingConfigured] }
  broken := { deed := dividesPo peiChannel, done := false, known := [peiConfigured, subgroupingConfigured] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subgroupsOfAPo.watch : Watch subgroupsOfAPo where read := occasions [dividesPo peiChannel, dividesPo wakeUpChannel]

/-- The UE looks for the indication of a subgroup. `view`: what decides when it is paged. `supportsPei`: it supports PEI.
From: 38.304 7.3.0, 38.304 7.6.0 -/
structure SubgroupTaken where
  view : PagingView
  use : SubgroupUse
  supportsPei : Bool := false
deriving DecidableEq
/-- Np: subgroupsNumForUEID if it is broadcast and the UE supports PEI, otherwise 1; it only counts for LP-WUS. -/
def SubgroupTaken.np (x : SubgroupTaken) : Nat := if x.use.channel = wakeUpChannel ∧ x.supportsPei then x.use.peiByIdentity.getD 1 else 1
/-- The subgroup ID that the UE uses in the cell: `some none` if it has none, `none` if the text does not say. -/
def SubgroupTaken.subgroup (x : SubgroupTaken) : Option (Option Nat) := match x.use.total, x.use.byIdentity with
  | _, none => some x.use.assigned
  | none, some _ => none
  | some total, some n =>
    let own := x.view.identitySubgroup x.use.channel total n x.np
    if n = 0 ∨ n > total then none else if n = total then own.map some else if x.use.assigned.isSome then some x.use.assigned else own.map some
/-- N is 64 and Ns 2: floor (UE_ID/128) is 5, or with an Np of 2 it is 2. -/
def subgroupExample (channel : String) (used : Option Nat) : SubgroupTaken :=
  let s := { setupExample with tmsi := some [0, 0, 0, 0, 2, 138] }
  { view := { setup := s }, use := { channel, setup := s, total := some 8, byIdentity := some 4, peiByIdentity := some 2, used }, supportsPei := true }

/-- For PEI, and in the same way for LP-WUS with its own parameters, the UE monitors for the paged indication of this subgroup. If the number of UE_ID based subgroups is absent, the CN assigned one, if available for the UE. If it is configured and equal to the total number, the UE_ID based one. If it is less than the total number, the CN assigned one if available, else the UE_ID based one. The UE_ID based one is (floor (UE_ID/(N*Ns)) mod subgroupsNumForUEID) + (subgroupsNumPerPO - subgroupsNumForUEID) with UE_ID = 5G-S-TMSI mod 32768 if eDRX is applied, else mod 8192; for LP-WUS it is divided by N*Ns*Np instead, with UE_ID = 5G-S-TMSI mod 1048576. N is that of the DRX cycle of RRC_IDLE, and the subgroup is the same outside the CN PTW as inside. -/
abbrev subgroupInUse : Rule SubgroupTaken where
  sources := [⟨"38.304", "7.3.0"⟩, ⟨"38.304", "7.3.1"⟩, ⟨"38.304", "7.3.2"⟩, ⟨"38.304", "7.6.0"⟩, ⟨"38.304", "7.6.1"⟩, ⟨"38.304", "7.6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.use.channel ∈ [peiChannel, wakeUpChannel] ∧ x.view.sound = true ∧ x.subgroup.isSome
  demands x := x.subgroup = some x.use.used
  respected := subgroupExample peiChannel (some 5)
  broken := subgroupExample wakeUpChannel (some 5)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subgroupInUse.watch : Watch subgroupInUse where read := observe fun s => if !s.deed? "looks for the subgroup" then [] else (
    let u : SubgroupUse := unpack s.act.about
    (s.before.pagingView u.setup).toList.map fun v => ⟨v, u, s.before.is supportsPei⟩)

/-- The AMF assigns a subgroup ID to the UE, or does not. `supported`: the UE supports CN assigned subgrouping for this channel.
From: 38.304 7.3.1, 38.304 7.6.1 -/
structure SubgroupAssigned where
  channel : String
  id : Nat
  supported : Bool := true
  done : Bool := true
deriving DecidableEq
/-- The greatest subgroup ID that CN assigns: 7 for PEI, 30 for LP-WUS. -/
def greatestSubgroup (channel : String) : Nat := if channel = wakeUpChannel then 30 else 7
def subgroupsAssigned (es : List Event) : List (Nat × SubgroupAssigned) := observe (fun s => if s.judged? "is assigned the subgroup" then [⟨s.act.name, unpack s.act.about, s.before.is (forChannel supportsCnSubgroups s.act.name), s.saying == .deed⟩] else []) es

/-- The AMF can assign, through NAS signalling, a subgroup ID to a UE that supports CN assigned subgrouping in RRC_IDLE or RRC_INACTIVE: from 0 to 7 for PEI, from 0 to 30 for LP-WUS. -/
abbrev amfMayAssignSubgroup : Rule SubgroupAssigned where
  sources := [⟨"38.304", "7.3.1"⟩, ⟨"38.304", "7.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.channel ∈ [peiChannel, wakeUpChannel] ∧ x.supported = true ∧ x.id ≤ greatestSubgroup x.channel
  demands x := x.done = true
  respected := { channel := peiChannel, id := 7 }
  broken := { channel := peiChannel, id := 7, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayAssignSubgroup.watch : Watch amfMayAssignSubgroup where read := subgroupsAssigned

/-- A subgroup ID that the AMF assigns is from 0 to 7 for PEI and from 0 to 30 for LP-WUS, and only given to a UE that supports CN assigned subgrouping for it. -/
abbrev assignedSubgroupInRange : Rule SubgroupAssigned where
  sources := [⟨"38.304", "7.3.1"⟩, ⟨"38.304", "7.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.channel ∈ [peiChannel, wakeUpChannel] ∧ x.done = true
  demands x := x.supported = true ∧ x.id ≤ greatestSubgroup x.channel
  respected := { channel := wakeUpChannel, id := 30 }
  broken := { channel := peiChannel, id := 8 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignedSubgroupInRange.watch : Watch assignedSubgroupInRange where read := subgroupsAssigned

/-- One UE for each situation that puts a rule above at work, in the order of the rules. -/
def earlyPagingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsPei), (.fact, peiConfigured), (.fact, rrcIdle), (.deed, monitorsPei)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, supportsPei), (.fact, peiConfigured), (.fact, lastUsedCellOnly), (.fact, releasedInThisCell), (.fact, inactive), (.deed, monitorsPei)] ++
  story 13 "ue 3" [(.fact, isUe), (.deed, campsOn 1 true), (.deed, monitorsPeiIn 1)] ++
  story 16 "ue 4" [(.fact, isUe), (.fact, supportsPagingAdaptation), (.fact, supportsPei), (.fact, adaptedPeiSignalled), (.fact, rrcIdle), (.deed, peiByAdaptation)] ++
  story 22 "ue 5" [(.fact, isUe), (.fact, supportsPagingAdaptation), (.fact, supportsPei), (.fact, peiConfigured), (.fact, rrcIdle), (.deed, peiByOrdinary)] ++
  story 28 "ue 6" [(.fact, isUe), (.fact, rrcIdle), (.deed, monitorsEarly peiExample), (.deed, monitorsEarly loExample)] ++
  story 32 "ue 7" [(.fact, isUe), (.fact, rrcIdle), (.cause, peiForIt), (.deed, goesOnWith poWay)] ++
  story 36 "ue 8" [(.fact, isUe), (.fact, supportsPei), (.fact, peiConfigured), (.fact, forChannel identitySubgroupsConfigured peiChannel), (.fact, inactive), (.cause, wakeUpForIt), (.deed, goesOnWith peiWay)] ++
  story 43 "ue 9" [(.fact, isUe), (.fact, forChannel identitySubgroupsConfigured peiChannel), (.fact, rrcIdle), (.cause, noPeiForIt), (.deed, goesOnWith noWay)] ++
  story 48 "ue 10" [(.fact, isUe), (.fact, peiConfigured), (.fact, subgroupingConfigured), (.deed, dividesPo peiChannel)] ++
  story 52 "ue 11" [(.fact, isUe), (.fact, supportsPei), (.fact, rrcIdle), (.deed, usesSubgroup (subgroupExample peiChannel (some 5)).use), (.deed, usesSubgroup (subgroupExample wakeUpChannel (some 6)).use)] ++
  story 57 "ue 12" [(.fact, isUe), (.fact, forChannel supportsCnSubgroups wakeUpChannel), (.deed, assignsSubgroup wakeUpChannel 30)]

def earlyPagingSubject : Subject where
  title := "38.304: paging early indication and subgroups"
  members := [⟨mayMonitorPei.watch⟩, ⟨peiOnlyThen.watch⟩, ⟨peiInCampedCell.watch⟩, ⟨adaptedOccasions.watch⟩,
    ⟨adaptedOccasionsOnlyThen.watch⟩, ⟨poIndexOfEarlyOccasion.watch⟩, ⟨frameOfEarlyOccasion.watch⟩, ⟨peiOfTwoFrames.watch⟩,
    ⟨symbolOfPei.watch⟩, ⟨monitoringOccasionsOfPei.watch⟩, ⟨poAfterPei.watch⟩, ⟨pagingAfterWakeUp.watch⟩,
    ⟨needNotMonitorPo.watch⟩, ⟨subgroupsOfAPo.watch⟩, ⟨subgroupInUse.watch⟩, ⟨amfMayAssignSubgroup.watch⟩,
    ⟨assignedSubgroupInRange.watch⟩]
  scenario := earlyPagingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
