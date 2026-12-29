import FiveG.NrIdle.PagingFormulas

/-! Discontinuous reception for paging: when a UE monitors which paging occasion, and what it does when it is paged (38.304 7.1), with the eDRX of 7.4 where it decides this. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas
open FiveG.Gtpu (unpack)

/-! ## Options and answers -/

/-- The UE may use DRX in RRC_IDLE and RRC_INACTIVE. -/
abbrev mayUseDrx : Rule (IdleDeed [usesDrx]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is rrcIdle ∨ x.is inactive)
  demands x := x.done = true
  respected := { deed := usesDrx, known := [rrcIdle] }
  broken := { deed := usesDrx, done := false, known := [rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseDrx.watch : Watch mayUseDrx where read := occasions [usesDrx]

/-- An L2 U2N Relay UE monitors the paging occasions of its PC5-RRC connected L2 U2N Remote UEs, and an L2 Last U2N Relay UE those of its downstream L2 U2N Remote UEs. The DRX cycle and the UE_ID are then those of the Remote UE, as the rules below say for a setup with `remote`. -/
abbrev relayMonitorsForRemote : Rule (IdleDeed [monitorsRemotePos]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is l2RelayUe ∧ x.is hasConnectedRemote) ∨ (x.is l2LastRelayUe ∧ x.is hasDownstreamRemote)
  demands x := x.done = true
  respected := { deed := monitorsRemotePos, known := [l2RelayUe, hasConnectedRemote] }
  broken := { deed := monitorsRemotePos, done := false, known := [l2RelayUe, hasConnectedRemote] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayMonitorsForRemote.watch : Watch relayMonitorsForRemote where read := occasions [monitorsRemotePos]

/-- With several beams, the UE takes it that every transmitted beam repeats one paging message and one Short Message, and so for the same PEI, and for the same LP-WUS in those of them for which LP-WUS is configured. -/
abbrev repeatedInAllBeams : Rule (IdleDeed [assumesRepeated pagingMessage, assumesRepeated shortMessage, assumesRepeated peiChannel, assumesRepeated wakeUpChannel]) where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is multiBeam
  demands x := x.done = true
  respected := { deed := assumesRepeated pagingMessage, known := [multiBeam] }
  broken := { deed := assumesRepeated pagingMessage, done := false, known := [multiBeam] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatedInAllBeams.watch : Watch repeatedInAllBeams where read := occasions [assumesRepeated pagingMessage, assumesRepeated shortMessage, assumesRepeated peiChannel, assumesRepeated wakeUpChannel]

/-- In multi-beam operations, the choice of the beams for the reception of the paging message, the Short Message, the PEI and the LP-WUS is up to the UE. -/
abbrev beamsAreItsChoice : Rule (IdleDeed [choosesBeams pagingMessage, choosesBeams shortMessage, choosesBeams peiChannel, choosesBeams wakeUpChannel]) where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is multiBeam
  demands x := x.done = true
  respected := { deed := choosesBeams pagingMessage, known := [multiBeam] }
  broken := { deed := choosesBeams pagingMessage, done := false, known := [multiBeam] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def beamsAreItsChoice.watch : Watch beamsAreItsChoice where read := occasions [choosesBeams pagingMessage, choosesBeams shortMessage, choosesBeams peiChannel, choosesBeams wakeUpChannel]

/-- The paging message is the same for RAN initiated and for CN initiated paging. -/
abbrev onePagingMessage : Rule (IdleDeed [usesSamePagingMessage]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := usesSamePagingMessage }
  broken := { deed := usesSamePagingMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onePagingMessage.watch : Watch onePagingMessage where read := occasions [usesSamePagingMessage]

/-- The UE initiates the RRC Connection Resume procedure upon receiving RAN initiated paging. -/
abbrev resumesOnRanPaging : Rule (IdleDeed [resumesConnection]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is ranPaging
  demands x := x.done = true
  respected := { deed := resumesConnection, known := [ranPaging, inactive] }
  broken := { deed := resumesConnection, done := false, known := [ranPaging, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumesOnRanPaging.watch : Watch resumesOnRanPaging where read := occasions [resumesConnection]

/-- A UE in RRC_INACTIVE that receives a CN initiated paging for itself moves to RRC_IDLE and informs NAS. -/
abbrev idleOnCnPaging : Rule (IdleDeed [entersRrcIdle, informsNasOfPaging]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is cnPaging ∧ x.is inactive
  demands x := x.done = true
  respected := { deed := entersRrcIdle, known := [cnPaging, inactive] }
  broken := { deed := entersRrcIdle, done := false, known := [cnPaging, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleOnCnPaging.watch : Watch idleOnCnPaging where read := occasions [entersRrcIdle, informsNasOfPaging]

/-- An L2 U2N Relay UE in RRC_INACTIVE that receives a CN initiated paging for an L2 U2N Remote UE, and not for itself, does not move to RRC_IDLE because of it. -/
abbrev relayStaysInactive : Rule (IdleDeed [entersRrcIdle, informsNasOfPaging]) where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = entersRrcIdle ∧ x.is cnPagingForRemote ∧ ¬ x.is cnPaging ∧ x.is inactive ∧ x.is l2RelayUe
  demands x := x.done = false
  respected := { deed := entersRrcIdle, done := false, known := [cnPagingForRemote, l2RelayUe, inactive] }
  broken := { deed := entersRrcIdle, known := [cnPagingForRemote, l2RelayUe, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayStaysInactive.watch : Watch relayStaysInactive where read := occasions [entersRrcIdle, informsNasOfPaging]

/-- The PDCCH monitoring occasions for paging and for PEI are determined as 38.213 says. With SearchSpaceId 0 for pagingSearchSpace, or for pei-SearchSpace, they are the same as for RMSI, as 38.213 clause 13 defines them. -/
abbrev occasionsAsElsewhere : Rule (IdleDeed [follows (occasionsFor pagingOccasion) "38.213", follows (occasionsFor peiOccasion) "38.213", occasionsAsForRmsi pagingOccasion, occasionsAsForRmsi peiOccasion]) where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.deed ∈ [follows (occasionsFor pagingOccasion) "38.213", follows (occasionsFor peiOccasion) "38.213"]) ∨ (x.deed = occasionsAsForRmsi pagingOccasion ∧ x.is pagingSearchSpaceZero) ∨ (x.deed = occasionsAsForRmsi peiOccasion ∧ x.is peiSearchSpaceZero)
  demands x := x.done = true
  respected := { deed := occasionsAsForRmsi pagingOccasion, known := [pagingSearchSpaceZero] }
  broken := { deed := occasionsAsForRmsi pagingOccasion, done := false, known := [pagingSearchSpaceZero] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionsAsElsewhere.watch : Watch occasionsAsElsewhere where read := occasions [follows (occasionsFor pagingOccasion) "38.213", follows (occasionsFor peiOccasion) "38.213", occasionsAsForRmsi pagingOccasion, occasionsAsForRmsi peiOccasion]

/-- The UE need not monitor the subsequent PDCCH monitoring occasions of a PO in which it has detected a PDCCH transmission addressed to P-RNTI, if X > 1, nor those of a PEI-O in which it has detected a PEI. -/
abbrev needNotMonitorTheRest : Rule (IdleDeed [skipsRestOfPo, skipsRestOfPei]) where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.deed = skipsRestOfPo ∧ x.is pagingPdcchDetected ∧ x.is severalOccasionsPerSsb) ∨ (x.deed = skipsRestOfPei ∧ x.is peiDetected)
  demands x := x.done = true
  respected := { deed := skipsRestOfPo, known := [pagingPdcchDetected, severalOccasionsPerSsb] }
  broken := { deed := skipsRestOfPo, done := false, known := [pagingPdcchDetected, severalOccasionsPerSsb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def needNotMonitorTheRest.watch : Watch needNotMonitorTheRest where read := occasions [skipsRestOfPo, skipsRestOfPei]

/-! ## What is signalled where -/

/-- Where the network signals a parameter. `otherBwp`: for paging in a DL BWP other than the one configured by initialDownlinkBWP.
From: 38.304 7.1, 38.304 7.2.1, 38.304 7.3.0, 38.304 7.5.0, 38.304 7.6.0 -/
structure SignalledParameter where
  parameter : String
  place : String
  otherBwp : Bool := false
deriving DecidableEq
/-- Parameters that the text places in SIB1; those that depend on the BWP; those that it places in system information, without saying in which block. -/
def sib1Parameters : List String := ["Ns", "nAndPagingFrameOffset", "nrofPDCCH-MonitoringOccasionPerSSB-InPO", "defaultPagingCycle", "pagingAdapt-NS", "pagingAdaptNAndPagingFrameOffset", "pei-FrameOffset", "firstPDCCH-MonitoringOccasionOfPEI-O", "lpwus-LO-FrameOffsetList"]
def bwpParameters : List String := ["firstPDCCH-MonitoringOccasionOfPO", "pagingAdaptFirstPDCCH-MonitoringOccasionOfPO"]
def systemInformationParameters : List String := ["subgroupsNumPerPO", "subgroupsNumForUEID", "lp-SubgroupsNumPerPO", "lp-SubgroupsNumForUEID"]
def SignalledParameter.places (x : SignalledParameter) : List String :=
  if x.parameter ∈ sib1Parameters then [inSib1] else if x.parameter ∈ bwpParameters then [if x.otherBwp then inBwp else inSib1] else if x.parameter ∈ systemInformationParameters then [inSib1, inOtherSib] else []

/-- Ns, nAndPagingFrameOffset, nrofPDCCH-MonitoringOccasionPerSSB-InPO, the length of the default DRX cycle, pagingAdapt-NS, pagingAdaptNAndPagingFrameOffset, pei-FrameOffset, firstPDCCH-MonitoringOccasionOfPEI-O and lpwus-LO-FrameOffsetList are signalled in SIB1. firstPDCCH-MonitoringOccasionOfPO and pagingAdaptFirstPDCCH-MonitoringOccasionOfPO are in SIB1 for paging in the BWP configured by initialDownlinkBWP, and for another DL BWP in the configuration of this BWP. The numbers of subgroups for PEI and for LP-WUS are broadcast in system information. -/
abbrev parametersInTheirPlace : Rule SignalledParameter where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.3.0"⟩, ⟨"38.304", "7.3.2"⟩, ⟨"38.304", "7.5.0"⟩, ⟨"38.304", "7.6.0"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.places ≠ []
  demands x := x.place ∈ x.places
  respected := { parameter := "firstPDCCH-MonitoringOccasionOfPO", place := inBwp, otherBwp := true }
  broken := { parameter := "Ns", place := inBwp }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersInTheirPlace.watch : Watch parametersInTheirPlace where read := observe fun s => if s.deed? "is signalled the parameter" then [⟨s.act.name, s.act.value, s.before.is pagedInOtherBwp⟩] else []

/-- The search space by which the UE monitors PDCCH for paging or for PEI, and the one that is configured.
From: 38.304 7.1, 38.304 7.2.1 -/
structure SearchSpaceTaken where
  occasion : String
  configured : Nat
  used : Nat
deriving DecidableEq

/-- The UE monitors PDCCH for paging by the search space of pagingSearchSpace, and the PEI-O by the one of pei-SearchSpace: searchSpaceZero when its SearchSpaceId is 0, otherwise the search space with the configured SearchSpaceId. -/
abbrev monitorsByConfiguredSpace : Rule SearchSpaceTaken where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.occasion ∈ [pagingOccasion, peiOccasion]
  demands x := x.used = x.configured
  respected := { occasion := peiOccasion, configured := 0, used := 0 }
  broken := { occasion := peiOccasion, configured := 2, used := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitorsByConfiguredSpace.watch : Watch monitorsByConfiguredSpace where read := observe fun s => if s.deed? "monitors by the search space" then (match (unpack s.act.about : List Nat) with | [c, u] => [⟨s.act.name, c, u⟩] | _ => []) else []

/-- The number Ns that the cell gives with this SearchSpaceId for pagingSearchSpace.
From: 38.304 7.1 -/
structure NsGiven where
  searchSpace : Nat
  ns : Nat
deriving DecidableEq

/-- When SearchSpaceId 0 is configured for pagingSearchSpace, Ns is 1 or 2. -/
abbrev atMostTwoOccasions : Rule NsGiven where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.searchSpace = 0
  demands x := x.ns = 1 ∨ x.ns = 2
  respected := ⟨0, 2⟩
  broken := ⟨0, 4⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostTwoOccasions.watch : Watch atMostTwoOccasions where read := observe fun s => if s.judged? "monitors the paging occasion" then (let u : PoUse := unpack s.act.about; (s.before.pagingView u.setup).toList.map fun v => ⟨u.setup.searchSpace, v.frames.ns⟩) else []

/-! ## The cycle, the frame and the occasion -/

/-- The UE counted the occasions of a kind that it monitored during a DRX cycle. `relieved`: an early signal told it that it need not monitor this one, or it is an L2 U2N Remote UE connected with a Parent UE.
From: 38.304 7.1, 38.304 7.2.1, 38.304 7.5.0 -/
structure CycleMonitored where
  occasion : String
  count : Nat
  relieved : Bool := false
deriving DecidableEq

/-- The UE monitors one PO per DRX cycle; when it monitors PEI, one PEI occasion per DRX cycle; when it monitors LP-WUS, one LO per DRX cycle. It may do without the PO, or the PEI occasion, of which an early signal relieves it, and an L2 U2N Remote UE connected with a Parent UE without its PO. -/
abbrev oneOccasionPerCycle : Rule CycleMonitored where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.2.1"⟩, ⟨"38.304", "7.5.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.occasion ∈ [pagingOccasion, peiOccasion, wakeUpOccasion]
  demands x := x.count = 1 ∨ (x.relieved = true ∧ x.count = 0)
  respected := { occasion := pagingOccasion, count := 1 }
  broken := { occasion := peiOccasion, count := 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneOccasionPerCycle.watch : Watch oneOccasionPerCycle where read := observe fun s => if s.deed? "monitored during a DRX cycle" then
    let k := s.before.known
    [⟨s.act.name, unpack s.act.about, (s.act.name != wakeUpOccasion && k.contains noWakeUpForIt) || (s.act.name == pagingOccasion && (k.contains noPeiForIt || (k.contains l2RemoteUe && k.contains connectedToParent)))⟩]
  else []

/-- The UE monitors a PO, or does not. `view`: what decides when it is paged. `relieved`: an early signal told it that it need not.
From: 38.304 7.1 -/
structure PoMonitored where
  view : PagingView
  use : PoUse
  relieved : Bool := false
  done : Bool := true
deriving DecidableEq
def posMonitored (es : List Event) : List (Nat × PoMonitored) := observe (fun s => if !s.judged? "monitors the paging occasion" then [] else
  let u : PoUse := unpack s.act.about
  (s.before.pagingView u.setup).toList.map fun v => ⟨v, u, s.before.known.contains noPeiForIt || s.before.known.contains noWakeUpForIt, s.saying == .deed⟩) es

/-- T is 128, N 64, Ns 2 and UE_ID 69: the PFs are those with (SFN + 1) mod 128 = 10, and i_s is 1. S*X is 4. One occasion overlaps with UL symbols. -/
def setupExample : PagingSetup := { frames := { share := 2, offset := 1, ns := 2 }, defaultCycle := 128, ssbs := 2, perSsb := some 2, tmsi := some [0, 0, 0, 0, 0, 69] }
/-- The same UE with a TeDRX,CN of 2 hyperframes, within its PTW. -/
def setupLongExample : PagingSetup := { setupExample with edrxCn := some 2048, inCnWindow := true }
def poExample (s : PagingSetup) : PoUse := { setup := s, cycle := some 128, identity := some 69, sfn := some 9, index := some 1, occasions := [⟨4, 1⟩, ⟨6, 2⟩, ⟨7, 1⟩, ⟨8, 2⟩], overlapping := [5] }
def poOf (u : PoUse) (inactive : Bool := false) : PoMonitored := { view := { setup := u.setup, inactive }, use := u }

/-- The DRX cycle T. Without eDRX, it is the shortest of the UE specific value of RRC, if any, that of upper layers, if any, and the default one of system information; for an L2 U2N Remote UE, the shortest of the value of PC5-RRC signalling and the default one. In RRC_IDLE with eDRX, TeDRX,CN if this is no longer than 1024 radio frames; else, during the CN PTW, the shortest of the value of upper layers, if any, and the default one. In RRC_INACTIVE with eDRX by CN and RAN, or by CN alone, one value for each case of the length of TeDRX,CN and TeDRX,RAN and of the PTWs, as `PagingSetup.inactiveCycle` lists them. -/
abbrev cycleOfPaging : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩, ⟨"38.304", "7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.use.cycle.isSome ∧ x.view.cycle.isSome
  demands x := x.use.cycle = x.view.cycle
  respected := poOf (poExample setupExample)
  broken := poOf { poExample { setupExample with drxUpper := some 64 } with sfn := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cycleOfPaging.watch : Watch cycleOfPaging where read := posMonitored

/-- UE_ID is 5G-S-TMSI mod 4096 if the UE operates in eDRX, else 5G-S-TMSI mod 1024, the leftmost bit of the 5G-S-TMSI being the most significant. Without a 5G-S-TMSI, it is 0. For an L2 U2N Remote UE, it is that of the Remote UE. -/
abbrev identityForPaging : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.view.sound = true ∧ x.use.identity.isSome
  demands x := x.use.identity = some x.view.identity
  respected := poOf (poExample setupLongExample)
  broken := poOf { poExample { setupExample with tmsi := none } with sfn := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityForPaging.watch : Watch identityForPaging where read := posMonitored

/-- The SFN of the PF fulfils (SFN + PF_offset) mod T = (T div N)*(UE_ID mod N). A UE that supports paging adaptation takes N and PF_offset from pagingAdaptNAndPagingFrameOffset, and Ns from pagingAdapt-NS, if both are in SIB1, and only monitors the POs derived from them. -/
abbrev pagingFrame : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.view.sound = true ∧ x.use.sfn.isSome ∧ x.view.cycle.isSome
  demands x := ∃ sfn ∈ x.use.sfn, ∃ t ∈ x.view.cycle, x.view.isPagingFrame t sfn = true
  respected := poOf (poExample setupExample)
  broken := poOf { poExample setupExample with sfn := some 10 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingFrame.watch : Watch pagingFrame where read := posMonitored

/-- The index of the PO is i_s = floor (UE_ID/N) mod Ns. In RRC_INACTIVE it is the i_s of RRC_IDLE if the UE supports inactiveStatePO-Determination and ranPagingInIdlePO is "true", if TeDRX,CN is no longer than 1024 radio frames, and during the CN PTW if it is longer; outside the CN PTW it is that of RRC_INACTIVE. -/
abbrev pagingOccasionIndex : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.view.sound = true ∧ x.use.index.isSome ∧ x.view.index.isSome
  demands x := x.use.index = x.view.index
  respected := poOf (poExample setupExample)
  broken := poOf { poExample setupExample with index := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingOccasionIndex.watch : Watch pagingOccasionIndex where read := posMonitored

/-- When SearchSpaceId 0 is configured for pagingSearchSpace: for Ns = 1, the only PO starts from the first PDCCH monitoring occasion for paging in the PF; for Ns = 2, the PO is in the first half frame of the PF if i_s = 0, in the second one if i_s = 1. -/
abbrev occasionWithSpaceZero : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.use.setup.searchSpace = 0 ∧ ((x.view.frames.ns = 1 ∧ x.use.occasions ≠ []) ∨ (x.view.frames.ns = 2 ∧ x.use.half.isSome ∧ x.use.index.isSome))
  demands x := if x.view.frames.ns = 1 then x.use.occasions.head?.map (·.place) = some 0 else x.use.half = x.use.index
  respected := poOf { poExample { setupExample with searchSpace := 0 } with half := some 1, occasions := [] }
  broken := poOf { poExample { setupExample with searchSpace := 0 } with half := some 0, occasions := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionWithSpaceZero.watch : Watch occasionWithSpaceZero where read := posMonitored

/-- When another SearchSpaceId is configured for pagingSearchSpace, the UE monitors the (i_s + 1)th PO: S*X consecutive PDCCH monitoring occasions, the [x*S+K]th for the Kth transmitted SSB. Those that do not overlap with UL symbols are numbered from zero from the first one in the PF. The PO starts at the (i_s + 1)th value of firstPDCCH-MonitoringOccasionOfPO if it is present, else at i_s*S*X; with paging adaptation, this is pagingAdaptFirstPDCCH-MonitoringOccasionOfPO. X is nrofPDCCH-MonitoringOccasionPerSSB-InPO, or 1 if it is not configured. -/
abbrev monitoringOccasionsOfPo : Rule PoMonitored where
  sources := [⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.use.setup.searchSpace ≠ 0 ∧ x.use.occasions ≠ [] ∧ (x.use.index.bind x.view.firstOccasion).isSome
  demands x := some x.use.occasions = (x.use.index.bind x.view.firstOccasion).map fun n => consecutiveOccasions x.use.overlapping n x.use.setup
  respected := poOf (poExample setupExample)
  broken := poOf { poExample setupExample with overlapping := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringOccasionsOfPo.watch : Watch monitoringOccasionsOfPo where read := posMonitored

/-- A UE that operates in eDRX with a cycle no longer than 1024 radio frames monitors its POs with this cycle; with a longer one, it monitors them during its PTW and not outside. In RRC_INACTIVE this holds for CN paging and for RAN paging, each with its cycle and its PTW: the UE monitors its POs when one of them asks for it. An early signal may relieve it of a PO. -/
abbrev occasionsInWindow : Rule PoMonitored where
  sources := [⟨"38.304", "7.4"⟩, ⟨"38.304", "7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.view.inEdrx = true
  demands x := (x.done = true → x.view.due = true) ∧ (x.view.due = true → x.done = true ∨ x.relieved = true)
  respected := poOf (poExample setupLongExample)
  broken := poOf (poExample { setupLongExample with inCnWindow := false })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionsInWindow.watch : Watch occasionsInWindow where read := posMonitored

/-- One UE for each situation that puts a rule above at work, in the order of the rules. -/
def pagingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, rrcIdle), (.deed, usesDrx)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, l2RelayUe), (.fact, hasConnectedRemote), (.deed, monitorsRemotePos)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, multiBeam), (.deed, assumesRepeated pagingMessage)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, multiBeam), (.deed, choosesBeams pagingMessage)] ++
  story 14 "ue 5" [(.fact, isUe), (.deed, usesSamePagingMessage)] ++
  story 16 "ue 6" [(.fact, isUe), (.fact, inactive), (.cause, ranPaging), (.deed, resumesConnection)] ++
  story 20 "ue 7" [(.fact, isUe), (.fact, inactive), (.cause, cnPaging), (.deed, entersRrcIdle)] ++
  story 24 "ue 8" [(.fact, isUe), (.fact, l2RelayUe), (.fact, inactive), (.cause, cnPagingForRemote), (.omission, entersRrcIdle)] ++
  story 29 "ue 9" [(.fact, isUe), (.fact, pagingSearchSpaceZero), (.deed, occasionsAsForRmsi pagingOccasion)] ++
  story 32 "ue 10" [(.fact, isUe), (.fact, severalOccasionsPerSsb), (.cause, pagingPdcchDetected), (.deed, skipsRestOfPo)] ++
  story 36 "ue 11" [(.fact, isUe), (.deed, signals "Ns" inSib1)] ++
  story 38 "ue 12" [(.fact, isUe), (.deed, usesSearchSpace peiOccasion 0 0)] ++
  story 40 "ue 13" [(.fact, isUe), (.deed, monitorsInCycle pagingOccasion 1)] ++
  story 42 "ue 14" [(.fact, isUe), (.fact, rrcIdle), (.deed, monitorsPo (poExample setupExample))] ++
  story 45 "ue 15" [(.fact, isUe), (.fact, inactive), (.deed, monitorsPo (poExample { setupLongExample with drxRrc := some 256 }))] ++
  story 48 "ue 16" [(.fact, isUe), (.fact, rrcIdle), (.deed, monitorsPo { poExample { setupExample with searchSpace := 0 } with half := some 1, occasions := [] })]

def pagingSubject : Subject where
  title := "38.304: discontinuous reception for paging"
  members := [⟨mayUseDrx.watch⟩, ⟨relayMonitorsForRemote.watch⟩, ⟨repeatedInAllBeams.watch⟩, ⟨beamsAreItsChoice.watch⟩,
    ⟨onePagingMessage.watch⟩, ⟨resumesOnRanPaging.watch⟩, ⟨idleOnCnPaging.watch⟩, ⟨relayStaysInactive.watch⟩,
    ⟨occasionsAsElsewhere.watch⟩, ⟨needNotMonitorTheRest.watch⟩, ⟨parametersInTheirPlace.watch⟩, ⟨monitorsByConfiguredSpace.watch⟩,
    ⟨atMostTwoOccasions.watch⟩, ⟨oneOccasionPerCycle.watch⟩, ⟨cycleOfPaging.watch⟩, ⟨identityForPaging.watch⟩,
    ⟨pagingFrame.watch⟩, ⟨pagingOccasionIndex.watch⟩, ⟨occasionWithSpaceZero.watch⟩, ⟨monitoringOccasionsOfPo.watch⟩,
    ⟨occasionsInWindow.watch⟩]
  scenario := pagingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
