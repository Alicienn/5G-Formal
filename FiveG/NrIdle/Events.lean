import FiveG.Nas.Events
import FiveG.Gtpu.Events

/-! What can happen to a UE in idle and inactive mode, as TS 38.304 sees it, and how to write it down.
Every rule about 38.304 reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. It is written with the words of `FiveG/Nas/Events.lean`: `happens`, `does`, `omits`, `holds`, `ceases`, `settles`, and `story`. What is said is an `Act`. This file adds the acts of 38.304. The acts of NAS keep their meaning, and both can be mixed in one course about the same UE.

    holds 1 0 "UE" isUe,
    holds 2 0 "UE" (cellIs { id := 1, frequency := 10, networks := [{ network := [0, 0xf1, 0x10], tac := some [0, 0, 1] }], parameters := [("q-RxLevMin", -14000)] }),
    happens 3 0 "UE" (nasGives { selected := some [0, 0xf1, 0x10] }),
    happens 4 10 "UE" (measures { cell := 1, rsrp := -9000, rsrq := -1000 }),
    does 5 20 "UE" (campsOn 1 true),
    settles 6 3000000 "UE"

Each event concerns **one UE**, given by any name. Say `holds _ _ name isUe` first: a node without it is never judged. IAB-MT and NCR-MT are UEs too, with the facts `iabNode` and `ncrMt`.
Numbers increase. **The time is in microseconds, and counts**: one second after camping, the time interval Treselection, 300 seconds and the periods of relaxed measurements are measured between events.

* `happens`: a **cause**: something reaches the UE or starts in it. `does`: a **deed**, done because of what came before. `omits`: it had an occasion for this deed, did *not* do it, and somebody checked.
* `holds`: a **fact**, true from now on. `ceases`: false from now on.
* `settles`: the UE has had all the time that it needs. A cell to which it had to reselect, and a network that it had to report, are then missed.

## Units

* **Levels, thresholds, offsets and powers are whole numbers of hundredths of a dB**, or of a dBm for an absolute level or a power: −110 dBm is `-11000`. Give the actual value, not the one of the field: `q-RxLevMin` −70 is −140 dBm, so `-14000`.
* Parameters that are times are in whole **seconds**, except where the name says otherwise. Distances are in metres. Scaling factors are in hundredths: `oDot25` is 25.
* **A reselection priority is in tenths**: priority 5 with sub-priority `oDot4` is 54. `highestPriority` and `lowestPriority` are above and below all of them.
* The power of a beam, for a linear average, is a whole number in any linear unit that is the same for all beams of the cell.

## Networks and areas

A PLMN is its three octets, a TAC three, a TAI the PLMN then the TAC, as in the acts of NAS. **An SNPN is the three octets of its PLMN ID and then its NID**, so a network of more than three octets is an SNPN; its TAI is the SNPN then the TAC. A CAG-ID is a number.

## Parameters

What a cell broadcasts is a list of names with a value (`Parameters`), the names being these. A parameter that is not in the list is absent. A flag is 1.
* `Cell.parameters`: the MIB and SIB1 of this cell, and what its SIB2 says of the serving cell.
  - `cellBarred`, `cellBarredATG`, `cellBarred-eRedCap1Rx`, `cellBarred-eRedCap2Rx`, `cellBarredFixedVSAT`, `cellBarredMobileVSAT`, `cellBarredNTN`, `cellBarredRedCap1Rx`, `cellBarredRedCap2Rx`: 1 "barred", 0 "not barred". `cellBarred2RxXR`: 1. `cellBarredNES`: 0.
  - `cellReservedForOtherUse`, `cellReservedForFutureUse`, `halfDuplexRedCapAllowed`, `barringExemptEmergencyCall`: 1. `intraFreqReselection`, `intraFreqReselectionRedCap`, `intraFreqReselection-eRedCap`, `intraFreqReselection2RxXR`: 1 "allowed", 0 "not allowed".
  - `q-RxLevMin`, `q-RxLevMinSUL`, `q-QualMin`, `Qrxlevminoffset`, `Qqualminoffset`, `p-Max`, `p-MaxSUL`, `additionalPmax`, `additionalPmaxSUL` (of the NR-NS-PmaxList, for normal UL and for SUL).
  - `Qhyst`, `rangeToBestCell`, `threshServingLowQ`, `threshServingLowP`, `SIntraSearchP`, `SIntraSearchQ`, `SnonIntraSearchP`, `SnonIntraSearchQ`, `cellReselectionPriority`, `cellReselectionSubPriority` (in tenths: `oDot4` is 4), `TreselectionNR`, `TreselectionEUTRA`, `distanceThresh`, `TCRmax`, `NCR_M`, `NCR_H`, `TCRmaxHyst`, `cellEquivalentSize`.
  - `sf-Qhyst-High`, `sf-Qhyst-Medium`, `sf-NR-High`, `sf-NR-Medium`, `sf-EUTRA-High`, `sf-EUTRA-Medium`: the speed dependent scaling factors.
  - `SSearchDeltaP`, `TSearchDeltaP`, `SSearchThresholdP`, `SSearchThresholdQ`, and those with `-Stationary`, `-LPWUS`, `SSearchThresholdP2`, `SSearchThresholdQ2`.
* `Cell.frequencies`: what its SIB2, SIB4 and SIB5 say of a frequency: `q-RxLevMin` and the like for the cells of that frequency, `cellReselectionPriority`, `cellReselectionSubPriority`, `ThreshX,HighP`, `ThreshX,HighQ`, `ThreshX,LowP`, `ThreshX,LowQ`, `Qoffsetfrequency`, `TreselectionNR`.
* `Cell.neighbours`: what its SIB3, SIB4 and SIB5 say of one cell: `Qoffsets,n`, `Qrxlevminoffsetcell`, `QrxlevminoffsetcellSUL`, `Qqualminoffsetcell`; `excludeListed`, `allowListed`: 1 if the cell is in an exclude-list, in an allow-list. The frequency has `allowListed` 1 if an allow-list is configured for it.
  - `barredFor38331`: 1 if 38.331 asks to treat this cell as barred for a reason that 38.304 does not give, such as an essential system information that is missing.
* `Qoffsettemp`, in the parameters of a cell, is there while this offset is applied to it.

## What a UE remembers, and what changes it

* `switchedOn`: everything is forgotten, facts included. A new life begins.
* `ueHas u`, `nasGives l`, `cellIs c`: replace all that was said of the same thing: the numbers of the UE, the lists of NAS, the cell with this `id`. A cause is not forgotten by these, nor by a measurement. The levels already measured stay as they were computed: measure again after a change of parameters.
* `measures m`: the level of this cell, from now until the next one. Srxlev and Squal are computed at once, with the parameters of the serving cell, or with those of the cell itself when the UE is not camped or camps on it. If the parameter `q-RxLevMin` is missing and the act does not give them, the level is unknown.
* `campsOn c normally`: the UE is camped on this cell. If it was camped on another one, this is a cell reselection, and it is counted for the mobility state. This is also the cause `cellReselected`, or `cellChosen` if it camped on none, with `ratReselected` when the RAT changes. The second after camping starts again, and the reference levels are to be set again. It also puts the UE in "camped normally" or in "camped on any cell".
* `entersCellState s`: the state of 5.2.2. The UE camps on no cell in the states other than "camped normally", "camped on any cell" and the two reselection processes.
* `inRrc s`, `entersRrc s`: the RRC state.
* `receivesRelease r`: the dedicated priorities are replaced by those of the message; there are none if it has none.
* When an RRCRelease makes the UE enter another RRC state, say `rrcStateChanges` before `receivesRelease`: the priorities of this message stay.
* `t320Expires`, `rrcStateChanges`, `networkSelectionAsked`: the dedicated priorities are gone. `deletes dedicatedPriorities` too.
* `excludes e`, `handlesBarred b`: the cell, or its frequency, is no candidate for these seconds. `performs removesAllLimitations` ends all of this.
* `takesPriority f p`: from now on the UE uses this priority for this frequency, whatever is signalled. `considersFrequency highest` and `lowest` with `.of (theFrequency f)` do the same with the highest and the lowest. Say so whenever the UE uses a priority that is not the signalled one, as it may for sidelink or MBS and has to for slices, HSDN or T325. `nasGives`, `campsOn` another cell and `receivesRelease` forget all these.
* `setsReference r v`: SrxlevRef and the like. `takesMobility s`: the mobility state.
* `startsNetworkSearch`: the networks found and reported before no longer count. `searchesCarrier s`: the cells that it read are found. `reports r`: this network is reported.
* `finds n`: the cell on which the current search ends.
* A fact stays until `ceases` or `switchedOn`. A cause is known until the next one. No other act changes anything.

## What is not written

* **Facts are complete**: what is not said to hold is false. A UE has none of the capabilities below unless it is said. The UE does not operate in SNPN access mode, for instance, until `snpnMode` holds.
* **The cells on which the UE camps, and what it reports to NAS, are complete** once `settles` is said.
* **All other deeds are optional**: what is not written is unknown, and no rule is judged on it. To say that something was not done, use `omits`.
* A level, a priority or a cell that is not written is unknown, and no rule is judged on it.

## Extending it

An act is a verb and names, not a constructor of a closed list. Paging, system information and sidelink (clauses 6 to 9) add definitions of facts, causes and deeds at the end of this file, or in one of their own, and change none of those that exist. Numbers go in `about`, packed as the structures below are. For paging: `monitorsPaging` and `inRrc` are here already.
-/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part valueOf packsIn)
open FiveG.Nas (Act fact performs deletes letters word)

/-! ## Values as octets -/

instance : Packs Int := ⟨fun n => (if n < 0 then 1 else 0) :: octets 8 n.natAbs, fun | s :: r => if s == 1 then -(valueOf r : Int) else valueOf r | [] => 0⟩
instance : Packs String := ⟨letters, word⟩
instance {α β : Type} [Packs α] [Packs β] : Packs (α × β) := ⟨fun x => join [pack x.1, pack x.2], fun o => let l := partsOf o; (part l 0, part l 1)⟩

/-! ## What acts are about -/

/-- A radio access technology, as far as 38.304 distinguishes them.
From: 38.304 3.1
Also: Radio Access Technology, RAT -/
inductive Rat where
  | nr
  | eutra
  | other
deriving DecidableEq
def Rat.all : List Rat := [.nr, .eutra, .other]
instance : Packs Rat := packsIn Rat.all .other

/-- Parameters that a cell broadcasts, each with its name and its value. The names and the units are at the head of this file.
From: 38.304 5.2.4.7.0, 38.304 5.3.1 -/
abbrev Parameters := List (String × Int)
def Parameters.has (p : Parameters) (name : String) : Bool := (p.lookup name).isSome
/-- The value, or this one if it is absent. -/
def Parameters.get (p : Parameters) (name : String) (absent : Int := 0) : Int := (p.lookup name).getD absent

/-- A PLMN or an SNPN that a cell broadcasts, with its tracking area code and its CAG-IDs. `reserved`: cellReservedForOperatorUse is "reserved" for it. `hrnns`: the CAG-IDs with a human-readable network name; for an SNPN that has one, `[0]`. `manual`: the CAG-IDs with the indicator that manual CAG selection is allowed.
From: 38.304 5.1, 38.304 5.3.1
Also: PLMN identity, SNPN identity -/
structure CellNetwork where
  network : Octets
  tac : Option Octets := none
  cags : List Nat := []
  reserved : Bool := false
  hrnns : List Nat := []
  manual : List Nat := []
deriving DecidableEq
def isSnpn (network : Octets) : Bool := network.length > 3

/-- What a cell says of a frequency, or of one cell. `about`: the number of the frequency, or of the cell.
From: 38.304 5.2.4.7.0 -/
structure InfoOn where
  about : Nat
  parameters : Parameters
deriving DecidableEq

/-- A cell. `id`: a number of your choice. `frequency`: a number for its frequency. `shared`: with shared spectrum channel access; otherwise it operates in licensed spectrum. `fr2`: in FR2. The rest is what it broadcasts.
From: 38.304 4.5, 38.304 5.3.1 -/
structure Cell where
  id : Nat
  rat : Rat := .nr
  frequency : Nat
  networks : List CellNetwork := []
  shared : Bool := false
  fr2 : Bool := false
  parameters : Parameters := []
  frequencies : List InfoOn := []
  neighbours : List InfoOn := []
deriving DecidableEq

/-- What NAS gives to AS. `equivalents`: the equivalent PLMNs, or SNPNs. `home`: the HPLMN and the EHPLMNs. `forbiddenAreas`: the TAIs of the "Forbidden Tracking Areas for Roaming". `restricted`: the "PLMNs with associated access technology restrictions". `allowedCags`: the Allowed CAG list, each CAG-ID with its PLMN. `cagOnly`: the PLMNs with the CAG-only indication.
From: 38.304 4.2, 38.304 4.5
Also: Forbidden Tracking Areas, Allowed CAG list, equivalent PLMN list -/
structure NasLists where
  selected : Option Octets := none
  registered : Option Octets := none
  equivalents : List Octets := []
  home : List Octets := []
  forbiddenAreas : List Octets := []
  restricted : List (Octets × Rat) := []
  allowedCags : List (Octets × Nat) := []
  cagOnly : List Octets := []
deriving DecidableEq

/-- Numbers of the UE itself. `powerClass`: PPowerClass. `identities`: its Access Identities. `sul`: the cells for which it supports the SUL frequency. `distance`: in metres, between the UE and the reference location of the serving cell.
From: 38.304 5.2.3.2, 38.304 5.3.1 -/
structure UeNumbers where
  powerClass : Int := 2300
  identities : List Nat := [0]
  sul : List Nat := []
  distance : Option Nat := none
deriving DecidableEq

/-- A level measured for a cell, averaged as the UE uses it. `beams`: how many beams are above absThreshSS-BlocksConsolidation; 1 if this is not configured. `srxlev`, `squal`: for a cell of another RAT, or to give them as they are; otherwise they are computed.
From: 38.304 5.2.3.2, 38.304 5.2.4.6
Also: RSRP, RSRQ, Qrxlevmeas, Qqualmeas -/
structure Measurement where
  cell : Nat
  rsrp : Int
  rsrq : Int
  beams : Nat := 1
  srxlev : Option Int := none
  squal : Option Int := none
deriving DecidableEq

/-- An RRCRelease message, as far as idle mode is concerned: the frequencies with a dedicated priority in tenths.
From: 38.304 5.2.4.1
Also: RRCRelease -/
structure IdleRelease where
  priorities : List (Nat × Int) := []
deriving DecidableEq

/-- What the AS tells NAS of one network that it found, or of one CAG. `cell`: where. `rsrp`: the RSRP value, if it is given. `cags`, `hrnns`, `manual`: as in `CellNetwork`, what the report says. `onDemand`: for a manual selection of a CAG or an SNPN.
From: 38.304 5.1.1.2, 38.304 5.1.2.2 -/
structure NetworkReport where
  cell : Nat
  network : Octets
  highQuality : Bool := false
  rsrp : Option Int := none
  cags : List Nat := []
  hrnns : List Nat := []
  manual : List Nat := []
  onDemand : Bool := false
deriving DecidableEq

/-- The search on one carrier. `ranked`: its cells, the strongest first. `read`: those whose system information the UE read. `shared`: with shared spectrum channel access. `forCell`: for an initial cell selection; otherwise for available networks.
From: 38.304 5.1.1.2, 38.304 5.2.3.1 -/
structure CarrierSearch where
  ranked : List Nat
  read : List Nat
  shared : Bool := false
  forCell : Bool := false
deriving DecidableEq

/-- A search that ends. `channels`: the RF channels in the NR bands within the capabilities of the UE. `scanned`: those that it scanned. `forCell`: it was an initial cell selection; otherwise a search for networks. `found`: a suitable cell was found. `stopped`: NAS asked to stop. `stored`: stored information was used to optimise it.
From: 38.304 5.1.1.2, 38.304 5.1.2.2, 38.304 5.2.3.1 -/
structure SearchEnd where
  channels : List Nat
  scanned : List Nat
  forCell : Bool := false
  found : Bool := false
  stopped : Bool := false
  stored : Bool := false
deriving DecidableEq

/-- A beam: its measurement quantity as a level, and as a linear power.
From: 38.304 5.2.1 -/
structure Beam where
  level : Int
  power : Nat
deriving DecidableEq

/-- How the UE derives the measurement quantity of a cell from its beams for cell reselection. `average`: nrofSS-BlocksToAverage, `threshold`: absThreshSS-BlocksConsolidation, if they are configured. `result`: the quantity; only its `level` counts when it is the one of the highest beam, only its `power` when it is an average.
From: 38.304 5.2.1
Also: nrofSS-BlocksToAverage, absThreshSS-BlocksConsolidation -/
structure CellQuantity where
  beams : List Beam
  average : Option Nat := none
  threshold : Option Int := none
  result : Beam
deriving DecidableEq

/-- What the UE does when it does not consider a cell, and others, as candidates. `reason`: one of those of 5.2.4.4, below. `kept`: whom it is about: `thisCell`, `sameFrequency` or `sameFrequencyAndRat`. `seconds`: for how long they are excluded; 0 if they are not.
From: 38.304 5.2.4.4 -/
structure Exclusion where
  cell : Nat
  reason : String
  whom : String
  seconds : Nat
deriving DecidableEq

/-- What the UE does with a cell that is barred, or to be treated as barred. `reason`: one of those of 5.3.1, below. `sib1Missing`: it is unable to acquire SIB1. `seconds`: how long this cell is excluded as a candidate, `others`: how long the other cells on the same frequency are; 0 if they are not.
From: 38.304 5.3.1 -/
structure BarredHandling where
  cell : Nat
  reason : String
  sib1Missing : Bool := false
  seconds : Nat
  others : Nat
deriving DecidableEq

/-- Measurements that the UE performs, relaxed or not. `scope`: intra-frequency, or NR inter-frequency and inter-RAT. `method`: the clause of 38.133 that gives the relaxation method. `frequency`: which one.
From: 38.304 5.2.4.9.0 -/
structure RelaxedUse where
  scope : String
  method : String
  frequency : Nat := 0
deriving DecidableEq

/-- Levels of the serving cell on the LP-WUS receiver (LR), and the thresholds in force for the measurement type that the UE uses. A threshold that is not configured is `none`.
`mrP`, `mrQ`, `lrP`, `lrQ`: the relaxation thresholds, or the entry thresholds of the offloading, for Srxlev, Squal, Qrxlevmeas_lr and Qqualmeas_lr. `secondP`, `secondLr`: SLP_WUS_Threshold2P_MR and QLP_WUS_Threshold2P_LR. `exitP`, `exitQ`: the exit thresholds of the offloading.
From: 38.304 5.2.4.12.2, 38.304 5.2.4.12.4
Also: LR, LP-WUS thresholds -/
structure LowPowerLevels where
  srxlev : Int
  squal : Int
  lrLevel : Int
  lrQuality : Int
  mrP : Int := 0
  mrQ : Option Int := none
  lrP : Option Int := none
  lrQ : Option Int := none
  secondP : Int := 0
  secondLr : Option Int := none
  exitP : Int := 0
  exitQ : Option Int := none
deriving DecidableEq

/-- A Network Slice AS Group, as NAS gives it: `priority`: from 0, the highest, to 255, the lowest (24.501 9.11.3.87); `areas`: the TACs where it applies, `[]` for all.
From: 38.304 4.1, 38.304 5.2.4.11
Also: NSAG, Network Slice AS Group -/
structure SliceGroup where
  id : Nat
  priority : Nat
  areas : List Octets := []
deriving DecidableEq

/-- An NSAG that is signalled for a frequency. `tac`: its tracking area. `priority`: nsag-CellReselectionPriority; `subPriority`: nsag-CellReselectionSubPriority in tenths. `broadcast`: in SIB16; otherwise in dedicated signalling. `allowed`, `excluded`: sliceAllowedCellListNR, sliceExcludedCellListNR.
From: 38.304 5.2.4.11, 38.304 5.2.4.7.2
Also: sliceInfoList -/
structure SliceInfo where
  group : Nat
  tac : Octets
  priority : Option Int := none
  subPriority : Int := 0
  broadcast : Bool := true
  allowed : Option (List Nat) := none
  excluded : Option (List Nat) := none
deriving DecidableEq

/-- A frequency in slice-based cell reselection. `priority`: its cellReselectionPriority in tenths, with its sub-priority.
From: 38.304 5.2.4.11 -/
structure SliceFrequency where
  frequency : Nat
  slices : List SliceInfo := []
  priority : Int := 0
deriving DecidableEq

/-- Two frequencies of which the UE gives the first a higher reselection priority than the second, with the NSAGs of NAS that count. `dedicatedPairs`: the NSAG-frequency pairs of FreqPriorityListDedicatedSlicing, if it is configured.
From: 38.304 5.2.4.11 -/
structure SliceOrder where
  groups : List SliceGroup
  first : SliceFrequency
  second : SliceFrequency
  dedicatedPairs : Option (List (Nat × Nat)) := none
deriving DecidableEq

/-- What the UE takes a frequency, or a cell on it, to support: all slices of this NSAG, or not. `cell`: `none` for the frequency itself.
From: 38.304 5.2.4.11 -/
structure SliceSupport where
  groups : List SliceGroup
  group : Nat
  frequency : SliceFrequency
  cell : Option Nat := none
  dedicatedPairs : Option (List (Nat × Nat)) := none
  taken : Bool
deriving DecidableEq

/-- What the UE tells NAS of the tracking area of the cell: the networks that it read there, and those that it reports.
From: 38.304 5.4 -/
structure AreaReport where
  cell : Nat
  networks : List Octets
deriving DecidableEq

/-! ### As octets -/

instance : Packs CellNetwork where
  pack n := join [n.network, pack n.tac, pack n.cags, pack n.reserved, pack n.hrnns, pack n.manual]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs InfoOn where
  pack n := join [pack n.about, pack n.parameters]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs Cell where
  pack c := join [pack c.id, pack c.rat, pack c.frequency, pack c.networks, pack c.shared, pack c.fr2, pack c.parameters, pack c.frequencies, pack c.neighbours]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8⟩
instance : Packs NasLists where
  pack x := join [pack x.selected, pack x.registered, pack x.equivalents, pack x.home, pack x.forbiddenAreas, pack x.restricted, pack x.allowedCags, pack x.cagOnly]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
instance : Packs UeNumbers where
  pack u := join [pack u.powerClass, pack u.identities, pack u.sul, pack u.distance]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs Measurement where
  pack m := join [pack m.cell, pack m.rsrp, pack m.rsrq, pack m.beams, pack m.srxlev, pack m.squal]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs IdleRelease where
  pack r := pack r.priorities
  unpack o := ⟨unpack o⟩
instance : Packs NetworkReport where
  pack r := join [pack r.cell, r.network, pack r.highQuality, pack r.rsrp, pack r.cags, pack r.hrnns, pack r.manual, pack r.onDemand]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩
instance : Packs CarrierSearch where
  pack s := join [pack s.ranked, pack s.read, pack s.shared, pack s.forCell]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SearchEnd where
  pack s := join [pack s.channels, pack s.scanned, pack s.forCell, pack s.found, pack s.stopped, pack s.stored]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs Beam where
  pack b := join [pack b.level, pack b.power]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs CellQuantity where
  pack q := join [pack q.beams, pack q.average, pack q.threshold, pack q.result]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs Exclusion where
  pack e := join [pack e.cell, pack e.reason, pack e.whom, pack e.seconds]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs BarredHandling where
  pack b := join [pack b.cell, pack b.reason, pack b.sib1Missing, pack b.seconds, pack b.others]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
instance : Packs RelaxedUse where
  pack r := join [pack r.scope, pack r.method, pack r.frequency]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs LowPowerLevels where
  pack x := join [pack x.srxlev, pack x.squal, pack x.lrLevel, pack x.lrQuality, pack x.mrP, pack x.mrQ, pack x.lrP, pack x.lrQ, pack x.secondP, pack x.secondLr, pack x.exitP, pack x.exitQ]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11⟩
instance : Packs SliceGroup where
  pack g := join [pack g.id, pack g.priority, pack g.areas]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs SliceInfo where
  pack s := join [pack s.group, s.tac, pack s.priority, pack s.subPriority, pack s.broadcast, pack s.allowed, pack s.excluded]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩
instance : Packs SliceFrequency where
  pack f := join [pack f.frequency, pack f.slices, pack f.priority]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs SliceOrder where
  pack s := join [pack s.groups, pack s.first, pack s.second, pack s.dedicatedPairs]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SliceSupport where
  pack s := join [pack s.groups, pack s.group, pack s.frequency, pack s.cell, pack s.dedicatedPairs, pack s.taken]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs AreaReport where
  pack a := join [pack a.cell, pack a.networks]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-! ## Acts with numbers, lists or a cell -/

/-- A cause of idle mode, by its name; the name is in the words of the text. -/
def occurs (name : String) : Act := { verb := "meets", name := name }
/-- The kind of an act: the act without what it is about. -/
def kind (a : Act) : Act := { a with about := [] }

/-- Fact: the numbers of the UE. Fact: this cell is there, and broadcasts this. Cause: NAS gives these lists to AS. Cause: this level is measured. -/
def ueHas (u : UeNumbers) : Act := { verb := "has the numbers", about := pack u }
def cellIs (c : Cell) : Act := { verb := "is near the cell", about := pack c }
def nasGives (l : NasLists) : Act := { verb := "is given by NAS the lists", about := pack l }
def measures (m : Measurement) : Act := { verb := "measures", about := pack m }
/-- Cause: the UE receives RRCRelease. -/
def receivesRelease (r : IdleRelease) : Act := { verb := "receives RRCRelease", about := pack r }
/-- Cause: a new life of the UE begins: it is switched on. -/
def switchedOn := occurs "switch on"

/-- Deed: the UE camps on this cell, normally or on any cell. -/
def campsOn (cell : Nat) (normally : Bool) : Act := { verb := "camps on the cell", value := if normally then "normally" else "on any cell", about := pack cell }
/-- Deed: the UE takes this cell as suitable, or as acceptable. Omitted: it takes it as not suitable, as not acceptable. -/
def takesAs (standing : String) (cell : Nat) : Act := { verb := "takes the cell as", name := standing, about := pack cell }
def suitable := "suitable"
def acceptable := "acceptable"
/-- Deed: with regard to the cell status, the UE treats this cell as `barred`, or as a `candidate` during cell selection and reselection. -/
def treatsAs (treatment : String) (cell : Nat) : Act := { verb := "treats the cell as", value := treatment, about := pack cell }
def barred := "barred"
def candidate := "candidate"
/-- Deed: the UE takes the cell selection criterion S as fulfilled by this cell, with the parameters that the cell `source` broadcasts. Omitted: as not fulfilled. `final`: for the final check on the cell selection criterion; otherwise for the evaluation of a reselection, or to select a first cell. -/
def fulfilsS (cell source : Nat) (final : Bool := false) : Act := { verb := "takes criterion S as fulfilled", value := if final then "final check" else "evaluation", about := pack [cell, source] }
/-- Deed: the UE gives this cell this R value in the ranking. -/
def ranksCell (cell : Nat) (value : Int) : Act := { verb := "ranks the cell", about := pack (cell, value) }
/-- Deeds of a search for networks: it begins; the UE searches a carrier; a search, for networks or for a cell, ends; AS reports a network to NAS. -/
def startsNetworkSearch : Act := { verb := "starts a search for available networks" }
def searchesCarrier (s : CarrierSearch) : Act := { verb := "searches a carrier", about := pack s }
def endsSearch (s : SearchEnd) : Act := { verb := "ends a search", about := pack s }
def reports (r : NetworkReport) : Act := { verb := "reports to NAS the network", about := pack r }
/-- Deed: AS reports the tracking area information of a cell to NAS, with these networks. -/
def reportsArea (a : AreaReport) : Act := { verb := "reports to NAS the tracking area information", about := pack a }
/-- Deed: the UE uses this reselection priority, in tenths, for this frequency. -/
def takesPriority (frequency : Nat) (priority : Int) : Act := { verb := "uses the reselection priority", about := pack (frequency, priority) }
def highestPriority : Int := 1000
def lowestPriority : Int := -1000
/-- Deed: the UE considers the frequency in question to be of the highest, or of the lowest, priority. `.of (theFrequency f)` says which one. -/
def considersFrequency (rank : String) : Act := { verb := "considers the frequency to be of priority", value := rank }
def highest := "highest"
def lowest := "lowest"
def theFrequency (f : Nat) : Octets := pack f
/-- Deed: the UE derives the quantity of a cell from its beams, as `result` says. -/
def derivesQuantity (q : CellQuantity) : Act := { verb := "derives the cell quantity", about := pack q }
/-- Deeds of 5.2.4.4 and 5.3.1: for how long cells are excluded. -/
def excludes (e : Exclusion) : Act := { verb := "excludes from the candidates", about := pack e }
def handlesBarred (b : BarredHandling) : Act := { verb := "handles the barred cell", about := pack b }
/-- Deeds of 5.2.4.2: the UE performs measurements of this kind. Omitted: it does not. -/
def performsMeasurements (of : String) : Act := { verb := "performs measurements of", name := of }
def intraFrequency := "intra-frequency cells"
def higherFrequencies := "higher priority NR inter-frequency or inter-RAT frequencies"
def otherFrequencies := "NR inter-frequency cells of equal or lower priority, or inter-RAT frequency cells of lower priority"
/-- Deeds of 5.2.4.9: relaxed measurements; the reference level set to this value: `lowMobility` for SrxlevRef of 5.2.4.9.1, `stationary` for SrxlevRefStationary, `lpwusMr` for SrxlevRef and `lpwusLr` for Qrxlevmeas_lrRef of 5.2.4.12.5. -/
def relaxes (r : RelaxedUse) : Act := { verb := "performs relaxed measurements", about := pack r }
def setsReference (which : String) (value : Int) : Act := { verb := "sets the reference level", name := which, about := pack value }
def lowMobility := "low mobility"
def stationary := "stationary"
def lpwusMr := "low mobility for LP-WUS on MR"
def lpwusLr := "low mobility for LP-WUS on LR"
/-- Cause: the level measured on the LP-WUS receiver, for Qrxlevmeas_lr. -/
def measuresOnLr (level : Int) : Act := { verb := "measures on LR", about := pack level }
/-- Deed: the UE takes this relaxed measurement criterion as fulfilled now. Omitted: as not fulfilled. The names are the four above, and these two. -/
def takesCriterion (which : String) : Act := { verb := "takes the relaxed measurement criterion as fulfilled", name := which }
def notAtCellEdge := "not at cell edge"
def stationaryNotAtCellEdge := "stationary and not at cell edge"
/-- Deeds of 5.2.4.12: the UE relaxes, or offloads, or stops offloading, with these levels in view; it takes the relaxation as allowed. `lowMobilityLasts`: the low mobility criterion for LP-WUS is fulfilled for a period of TSearchDeltaP-LPWUS. -/
def onLowPower (what : String) (x : LowPowerLevels) : Act := { verb := "handles measurements with LP-WUS", name := what, about := pack x }
def relaxesOnMr := "relaxed serving cell and further relaxed neighbouring cell measurements on MR"
def offloadsToLr := "serving cell measurement offloading"
def stopsOffloadToLr := "stop of serving cell measurement offloading"
/-- Deeds of 5.2.4.3: the UE counts so many cell reselections during TCRmax; it takes this mobility state; it applies this Qhyst, this Treselection in seconds for cells of this RAT. -/
def countsReselections (n : Nat) : Act := { verb := "counts cell reselections", about := pack n }
def takesMobility (state : String) : Act := { verb := "takes the mobility state", value := state }
def normalMobility := "Normal-mobility"
def mediumMobility := "Medium-mobility"
def highMobility := "High-mobility"
def appliesHysteresis (value : Int) : Act := { verb := "applies Qhyst", about := pack value }
def appliesTimer (rat : Rat) (seconds : Nat) : Act := { verb := "applies Treselection", about := pack (rat, seconds) }
/-- Deeds of 5.2.4.11: the order of two frequencies; what a frequency or a cell supports. -/
def ordersFrequencies (s : SliceOrder) : Act := { verb := "gives a higher priority to the first frequency", about := pack s }
def takesSupport (s : SliceSupport) : Act := { verb := "takes as supporting the NSAG", about := pack s }
/-- Deed: something that lasts, and for how many seconds. -/
def lastsFor (what : String) (seconds : Nat) : Act := { verb := "lets last", name := what, about := pack seconds }
/-- What may last. -/
def withoutMobileIab := "exclusion of a non-mobile-IAB cell from the mobile IAB frequency prioritization"
def sharedFrequencyLowest := "lowest priority of a frequency with shared spectrum channel access"
def rederivedPriority := "re-derived reselection priority"
/-- Deed: a service of this kind is provided to the UE at this level. -/
def isServed (level service : String) : Act := { verb := "is provided with service", name := level, value := service }
def limitedServiceLevel := "limited service"
def normalServiceLevel := "normal service"
def operatorServiceLevel := "operator service"
def emergencyCallService := "emergency call"
def etwsService := "ETWS"
def cmasService := "CMAS"
def anyOtherService := "another service"
/-- Deed: the UE takes this cell as reserved. -/
def reserved := "reserved"
/-- Deed: the UE registers with NAS. -/
def registers : Act := performs FiveG.Nas.registrationProcedure
/-- Deed: this layer of the UE performs this task of table 4.2-1. Omitted: there was an occasion for the task, and it did not. -/
def performsTask (layer task : String) : Act := { verb := "performs the task of a layer", name := task, value := layer }
def nasLayer := "NAS"
def asLayer := "AS"
/-- Deed: the UE follows this document for this matter. -/
def follows (matter document : String) : Act := { verb := "follows for", name := matter, value := document }

/-! ## States -/

/-- Fact and deed: a state of figure 5.2.2-1. The deed ends the state before. -/
def inCellState (s : String) : Act := { verb := "is in the cell state", value := s }
def entersCellState (s : String) : Act := { verb := "enters the cell state", value := s }
def initialSelection := "Initial Cell Selection"
def storedSelection := "Stored information Cell Selection"
def campedNormallyState := "Camped normally"
def reselectionFromNormal := "Cell Reselection Evaluation Process, from Camped normally"
def leavingConnected := "Cell selection upon leaving connected mode"
def connectedMode := "Connected mode"
def anyCellSelection := "Any Cell Selection"
def campedOnAnyCellState := "Camped on any cell"
def reselectionFromAny := "Cell Reselection Evaluation Process, from Camped on any cell"
def leavingEmergency := "Cell Selection when leaving connected mode, after an emergency call"
def connectedForEmergency := "Connected mode (Emergency calls only)"
def campedNormally := inCellState campedNormallyState
def campedOnAnyCell := inCellState campedOnAnyCellState
def inAnyCellSelection := inCellState anyCellSelection
/-- Fact and deed: the RRC state. -/
def inRrc (s : String) : Act := { verb := "is in the RRC state", value := s }
def entersRrc (s : String) : Act := { verb := "enters the RRC state", value := s }
def rrcIdle := inRrc "RRC_IDLE"
def inactive := inRrc "RRC_INACTIVE"
def entersRrcIdle := entersRrc "RRC_IDLE"

/-- Cause: what makes the UE leave a state of figure 5.2.2-1, in the words beside the arrow. -/
def finds (what : String) : Act := { verb := "meets the condition", value := what }
def networkWithInformation := "new PLMN or SNPN selected, cell information stored for it"
def networkWithoutInformation := "new PLMN or SNPN selected, no cell information stored for it"
def suitableFound := "suitable cell found"
def noSuitableFound := "no suitable cell found"
def acceptableFound := "acceptable cell found"
def noAcceptableFound := "no acceptable cell found"
def reselectionTrigger := "trigger"
def leavesIdle := "leave idle/inactive mode"
def returnsToIdle := "return to idle/inactive mode"
def registrationRejected := "NAS indicates that registration on the selected network is rejected, except with cause #12, #14, #15 or #25"
def noUsim := "no USIM in the UE and no subscription for an SNPN"
def usimInserted := "USIM inserted or SNPN subscription added"


/-! ### Causes: networks, NAS and location -/

def networkSelectedAnew := occurs "selection of a new PLMN or SNPN"
def networkSelectionAsked := occurs "PLMN or SNPN selection on request by NAS"
def coverageLost := occurs "loss of coverage of the registered PLMN or SNPN"
def cagsRequested := occurs "request of NAS for available CAG-IDs, for a manual CAG selection"
def networksRequested := occurs "request of NAS for available PLMNs or SNPNs"
def stopRequested := occurs "request of NAS to stop the search for PLMNs or SNPNs"
def cagSelected := occurs "selection of a CAG by NAS, provided to AS"
def higherPrioritySearchDue := occurs "time to search for a higher priority PLMN as 23.122 says"
def cellChosen := occurs "choice of a cell by cell selection"
def cellReselected := occurs "reselection onto another cell"
def ratReselected := occurs "selection or reselection onto a cell of another RAT"
def relayCellChanges := occurs "change of the serving cell of the L2 U2N Relay UE"
def rnauPeriod := occurs "time for a periodic RNA update"
def nasInformationChanged := occurs "change in the received system information relevant for NAS, by cell selection or reselection"
def accessAttempt := occurs "access attempt initiated by NAS, or RNA update"
def relayedAccessAttempt := occurs "access attempt of an L2 U2N Remote UE that the UE serves"

/-! ### Causes: cells and RRC -/

def micoEnds := occurs "deactivation of MICO mode"
def suitableCellFound := occurs "finding of a suitable cell by the cell selection procedure"
def bestCellFound := occurs "highest ranked cell, or best cell according to absolute priority reselection criteria"
def bestCellChanges := occurs "change of the highest ranked cell"
def otherCellSelected := occurs "(re)selection of a cell other than the last serving cell on which side control configuration was received"
def noSuitableCellDetected := occurs "detection of no suitable cell"
def redirected := occurs "redirection under NR control to a frequency for which the 300 seconds are running"
def t320Expires := occurs "expiry of T320"
def rrcStateChanges := occurs "entry into a different RRC state"
def releaseWithoutPriorities := occurs "RRCRelease without the field cellReselectionPriorities"
def internalTrigger := occurs "UE internal trigger to meet the performance of 38.133"
def bcchModified := occurs "modification of the information on the BCCH used for the cell reselection evaluation"
def sliceInformationChanges := occurs "change of the network slices or NSAG information received from NAS"
def releaseFromNormal := occurs "RRCRelease that moves the UE to RRC_IDLE or RRC_INACTIVE"
def releaseFromAnyCell := occurs "return to RRC_IDLE after RRC_CONNECTED entered from Camped on any cell"
def barredCellMet := occurs "cell with status barred, or to be treated so"
def sib1ConfigurationAcquired := occurs "acquisition of the SIB1 request configuration of a cell barred for lack of it"

/-! ### Facts: what the UE is and can do -/

def ncrMt := fact "an NCR-MT"
def npnCapable := fact "NPN-capable"
def supportsSliceReselection := fact "supporting slice-based cell reselection"
def supportsOdSib1 := fact "supporting OD-SIB1"
def hsdnCapable := fact "HSDN capable"
def aerialUe := fact "an Aerial UE"
def vehicleUe := fact "on a vehicle with a mobile-IAB cell"
def redCapUe := fact "a RedCap UE"
def eRedCapUe := fact "an eRedCap UE"
def twoRxXrUe := fact "a 2Rx XR UE"
def oneRxBranch := fact "equipped with only 1 Rx branch"
def twoRxBranches := fact "equipped with 2 Rx branches"
def halfDuplexOnly := fact "an (e)RedCap UE only capable of operating in half-duplex for FDD"
def ntnAccess := fact "using NTN access"
def atgAccess := fact "using ATG access"
def fixedVsatUe := fact "a fixed VSAT UE"
def mobileVsatUe := fact "a mobile VSAT UE"
def supportsNesCellDtx := fact "indicating a value in nes-CellDTX-DRX"
def supportsBarringExemption := fact "supporting barring exemption for emergency call"
def supportsAdditionalPmax := fact "supporting the additionalPmax in the NR-NS-PmaxList"
def supportsVoice := fact "supporting voice services"
def supportsFixedCellLocation := fact "supporting location-based measurement initiation for NTN (quasi-)Earth-fixed cell"
def supportsMovingCellLocation := fact "supporting location-based measurement initiation for NTN Earth-moving cell"
def supportsTimeBasedMeasurement := fact "supporting time-based measurement initiation"
def supportsTnSkipping := fact "supporting skipping TN measurement"
def hasLocation := fact "in possession of its location information"
def supportsRelaxedMeasurement := fact "supporting relaxed measurement"
def supportsLpWus := fact "supporting LP-WUS in RRC_IDLE and RRC_INACTIVE states"
def supportsLpWusLowMobility := fact "supporting the low mobility criterion for LP-WUS"
def mbsBroadcastCapable := fact "MBS broadcast capable"
def mbsIsaCapable := fact "MBS ISA capable"
def onlyServicesWithoutRegistration := fact "only capable of services that need no registration"
def operatorUser := fact "used by the operator"
def l2RemoteUe := fact "an L2 U2N Remote UE"
def u2nRemoteUe := fact "a U2N Remote UE"
def u2nRelayUe := fact "a U2N Relay UE"
def l2RelayUe := fact "an L2 U2N Relay UE"
def u2uRemoteUe := fact "a U2U Remote UE"
def u2uRelayUe := fact "a U2U Relay UE"
def configuredForNrSidelink := fact "configured to perform NR sidelink communication"
def configuredForV2x := fact "configured to perform V2X sidelink communication"
def configuredForRanging := fact "configured to perform ranging/sidelink positioning"

/-! ### Facts: networks, registration and services -/

def hasEquivalents := fact "in possession of equivalent PLMNs or SNPNs to provide to AS"
def registrationNecessary := fact "in need of registering its presence in the tracking area of the chosen cell"
def automaticMode := fact "in automatic mode of PLMN or SNPN selection"
def manualMode := fact "in manual mode of PLMN or SNPN selection"
def inConfiguredRna := fact "in a cell belonging to the configured RNA"
def inSidelinkCoverage := fact "in-coverage for sidelink"
def expiredDuringMico := fact "left with the action of a timer that expired while MICO mode was activated"
def ongoingEmergencyCall := fact "having an ongoing emergency call"
def meetsLimitedSidelink := fact "fulfilling the conditions of 23.287 5.7 for sidelink in limited service state"
def onAcceptableCell := fact "on an acceptable cell"
def onSuitableCell := fact "on a suitable cell"
def onReservedCell := fact "on a reserved cell"
def inRegionallyForbiddenArea := fact "camped on a cell of a tracking area forbidden for regional provision of service"
def hasStoredInformation := fact "in possession of stored information of frequencies, for the cell selection or the search"
def storedFromSamePlmn := fact "in possession of parameter values stored from a different cell of the same higher priority PLMN"
def periodicSearch := fact "evaluating a cell as a result of a periodic search for a higher priority PLMN while camped normally in a VPLMN"

/-! ### Facts: priorities -/

def dedicatedGiven := fact "given a cellReselectionPriority or nsag-CellReselectionPriority in dedicated signalling"
def dedicatedOnlyForOthers := fact "given dedicated priorities only for other frequencies than the current one"
def slicesReceived := fact "given by NAS the network slices and NSAG information to be used for cell reselection"
def odPrioritiesInSystemInformation := fact "given od-sib1-CellReselectionPriority or od-sib1-CellReselectionSubPriority in system information"
def highMobilityState := fact "in High-mobility state"
def uavPrioritized := fact "about a frequency with uav-PrioritizedFrequency"
def uavAltitudeRange := fact "about a frequency with uav-PrioritizedFrequencyAltitudeRange"
def withinUavAltitude := fact "within the altitude range of the frequency"
def providesNrSidelink := fact "about a frequency providing NR sidelink communication configuration"
def providesV2x := fact "about a frequency providing V2X sidelink communication configuration"
def providesRanging := fact "about a frequency providing ranging/sidelink positioning configuration"
def mobilityParametersBroadcast := fact "in a serving cell broadcasting TCRmax, NCR_H, NCR_M, TCRmaxHyst and cellEquivalentSize"
def bestCellIsMobileIab := fact "about a frequency whose best cell is a mobile-IAB cell"
def mobileIabInSib1 := fact "about a cell with mobileIAB-Cell in SIB1"
def mobileIabListBroadcast := fact "in a cell broadcasting mobileIAB-CellList in SIB4"
def wantsMbs := fact "receiving or interested to receive an MBS broadcast service"
def mbsOnlyThere := fact "able to receive the MBS broadcast service only by camping on a frequency on which it is provided"
def mbsProvidedThere := fact "about a frequency on which the MBS broadcast service is provided"
def mbsNotReceivableThere := fact "about a frequency at which it cannot receive the MBS broadcast service"
def onNtnCellWithIsa := fact "camping on an NTN cell where the ISAs of MBS broadcast services are provided"
def withinIsa := fact "in the ISAs associated with the MBS broadcast service"
def duringMbsSession := fact "during the MBS broadcast session"
def sib20Scheduled := fact "finding SIB20 in the SIB1 scheduling information of the cell reselected for MBS"
def sib20OnMbsFrequency := fact "finding SIB20 in the SIB1 scheduling information of the cell on the MBS frequency which it monitors"
def fsaiInSib21AndUsd := fact "finding an MBS FSAI of the MBS frequency both in SIB21 of the serving cell and in the USD of the service"
def noSib21 := fact "in a serving cell without SIB21"
def sib21WithoutMapping := fact "in a serving cell whose SIB21 does not provide the frequency mapping for the service"
def frequencyInUsd := fact "finding the MBS frequency in the USD of the service"
def t325Runs := fact "one with T325 running"
def deprioritisedFrequency := fact "about the current frequency or a stored one, with deprioritisationReq of type frequency"
def deprioritisedNr := fact "about an NR frequency, with deprioritisationReq of type nr"
def inSystemInformation := fact "about a frequency that is given in system information"
def t320Configured := fact "given a validity time T320 for the dedicated priorities"
def hasPriorityForIt := fact "in possession of a priority for the frequency"
def currentFrequency := fact "about the current frequency"

/-! ### Facts: candidates -/

def excludeListed := fact "about an exclude-listed cell"
def allowListConfigured := fact "configured with an allow-list for the frequency"
def allowListed := fact "about an allow-listed cell"
def oamAllowedList := fact "configured by OAM with an allowed cell list"
def oamAllowed := fact "about a cell in the allowed cell list of OAM"
def oamForbidden := fact "about a cell in the forbidden cell list of OAM"
def odIntraListGiven := fact "given intraFreqOD-SIB1-ExcludedCellList in system information"
def odInterListGiven := fact "given interFreqOD-SIB1-ExcludedCellList in system information"
def cagsFound := fact "CAG-IDs found available"
def aboutIntraFrequency := fact "about an intra-frequency cell"
def aboutInterFrequency := fact "about an inter-frequency cell"
def odExcluded := fact "about a cell in intraFreqOD-SIB1-ExcludedCellList or interFreqOD-SIB1-ExcludedCellList, whichever is for its frequency"
def mibUnavailable := fact "unable to acquire the MIB of the cell"
def excludedAsBarred := fact "about a cell to be excluded from the candidate list as stated in clause 5.3.1"
def sharedSpectrum := fact "about a frequency with shared spectrum channel access"
def bestNotCandidate := fact "in the case where the highest ranked cell or best cell is unsuitable for one of the four reasons and no candidate"
def secondAlsoUnsuitable := fact "in the case where the second highest ranked cell of the frequency is unsuitable for one of the four reasons"
def cagResultFulfilsCriteria := fact "finding that the cell of the autonomous search fulfils the cell reselection criteria based on dedicated frequency priorities"

/-! ### Facts: measurements -/

def coverageListsBroadcast := fact "in a cell broadcasting coverageAreaInfoList and tn-AreaIdList"
def outsideTnCoverage := fact "not in the coverage of the TN frequency provided via tn-AreaIdList"
def onNtnCell := fact "camping on an NTN cell"
def tServicePresent := fact "in a serving cell with t-Service in SIB19"
def relaxedMeasurementPresent := fact "in a cell with relaxedMeasurement in SIB2"
def relaxedServingPresent := fact "in a cell with relaxedMeasurementForServingAndNeighboringCell in SIB2"
def offloadPresent := fact "in a cell with offloadMeasurementForServingCell in SIB2"
def altitudeListConfigured := fact "configured with ssb-ToMeasureAltitudeBasedList for the measurement frequency"
def withinListedAltitude := fact "within an altitude range of ssb-ToMeasureAltitudeBasedList"
def ssbListedForAltitude := fact "given an ssb-ToMeasure for this altitude range"
def fixedReferenceBroadcast := fact "in a cell broadcasting distanceThresh and referenceLocation in SIB19"
def movingReferenceBroadcast := fact "in a cell broadcasting distanceThresh and movingReferenceLocation in SIB19"
def measuredNormally := fact "done with normal measurements for at least TSearchDeltaP after it selected or reselected a new cell"
def measuredNormallyStationary := fact "done with normal measurements for at least TSearchDeltaP-Stationary after it selected or reselected a new cell"
def bothTypesConfigured := fact "supporting LR measurements on LP-SS and on SSB, with thresholds configured for both"
def relaxationEntryFulfilled := fact "fulfilling the entry condition for serving cell and further neighbouring cell measurement relaxation"
def lrAvailable := fact "in possession of measurements on LR"
def lowMobilityLasts := fact "fulfilling the low mobility criterion for LP-WUS for a period of TSearchDeltaP-LPWUS"
def lowMobilityLpWusConfigured := fact "configured with lowMobilityEvaluationLPWUS"
def lowMobilityConfigured := fact "configured with lowMobilityEvaluation"
def cellEdgeConfigured := fact "configured with cellEdgeEvaluation"
def combineConfigured := fact "configured with combineRelaxedMeasCondition"
def stationaryConfigured := fact "configured with stationaryMobilityEvaluation"
def stationaryEdgeConfigured := fact "configured with cellEdgeEvaluationWhileStationary"
def combine2Configured := fact "configured with combineRelaxedMeasCondition2"
def inIdleConfigWithCa := fact "about a frequency in VarMeasIdleConfig for which it supports dual connectivity or carrier aggregation with the serving frequency"
def fromLrToMr := fact "changing the measurement type from LR to MR"
def fromMrToLr := fact "changing the measurement type from MR to LR"
def sliceCellWithoutNsag := fact "performing slice-based reselection, with a highest ranked or best cell that fulfils the reselection criteria by the priority of an NSAG but does not support this NSAG"
def cellSupportsOtherNsag := fact "about such a cell that supports another NSAG"
def priorityRederived := fact "using a newly derived reselection priority"
def newSliceInformation := fact "given new network slices or NSAG information by NAS since the priority was re-derived"

/-! ### Facts: release and any cell -/

def redirectInRelease := fact "given redirectedCarrierInfo in the RRCRelease message"
def noCellOnRedirected := fact "unable to find a suitable cell, or an acceptable one after Camped on any cell, according to redirectedCarrierInfo"
def noCellAsReleased := fact "unable to find a cell by what the RRCRelease message, or its lack of redirectedCarrierInfo, asks"
def scanCompleteWithoutSuitable := fact "at the end of a complete scan of all RATs and bands without a suitable cell"
def imsEmergencySupported := fact "in a cell with ims-EmergencySupport in SIB1"
def imsEmergencyForSnpn := fact "in a cell with imsEmergencySupportForSNPN for some SNPN in SIB1"
def suitableAvailable := fact "finding a suitable cell"

/-! ### Deeds: networks and NAS -/

def providesEquivalents := performs "provision to AS of the list of equivalent PLMNs or SNPNs"
def setsAssociatedRats := performs "setting of the RATs associated with the selected PLMN or SNPN"
def takesSelectedAsRegistered := performs "change of the selected PLMN or SNPN into the registered one"
def rnaUpdate := performs "RNA update procedure"
def searchesHigherPriorityPlmn := performs "search for higher priority PLMNs as 23.122 says"
def triggersCagSearch := performs "request to AS to search for available CAGs"
def providesSlices := performs "provision to AS of the network slices and NSAG information to be considered during cell reselection"
def selectsNetwork := performs "selection of a PLMN or SNPN by NAS"
def selectsNetworkAutomatically := performs "automatic selection of a PLMN or SNPN"
def selectsNetworkManually := performs "manual selection of a PLMN or SNPN"
def indicatesNetworksToUser := performs "indication of the available PLMNs or SNPNs to the user"
def networkSearch := performs "search for available PLMNs, or SNPNs in SNPN access mode, with a report to NAS"
def snpnSearchOnOtherRat := performs "search for available SNPNs on cells that are not NR cells"
def autonomousReport := performs "autonomous report of available PLMNs, or SNPNs in SNPN access mode, to NAS"
def stopsNetworkSearch := performs "stop of the search for PLMNs or SNPNs"
def usesStoredInformation := performs "use of stored information to optimise the search for PLMNs, SNPNs or a cell"
def cellSelectionStart := performs "cell selection procedure to select a suitable cell of the selected PLMN or SNPN"
def searchesCellOfCag := performs "search for an acceptable or suitable cell belonging to the selected CAG to camp on"
def readsHrnn := performs "reception of the HRNN of an SNPN"
def readsCredentialsHolderIndicator := performs "reception of the indicator that an SNPN allows access using credentials from a Credentials Holder"
def readsUnconfiguredIndicator := performs "reception of the indicator that an SNPN allows registration attempts from UEs not explicitly configured to select it"
def readsOnboardingIndicator := performs "reception of the indicator that an SNPN allows onboarding"
def readsGroupIds := performs "reception of the supported Group IDs for Network selection"
def informsNasOfSystemInformation := performs "information of NAS about the change in the system information"
def appliesAccessControl := performs "consideration of the access restrictions as 38.331 says for the access attempt"
def restrictionInReselection := performs "use of Access Category or Identity related access restrictions in cell reselection"
def reselectionForRestriction := performs "cell reselection triggered by a change of the access restriction"
def accessControl := performs "Unified Access Control"
def preventsInitialAccess := performs "prevention of selected access categories or identities from sending initial access messages, for load control"
def areaFromParentUe := performs "report to NAS of the tracking area information received from the PC5-RRC connected L2 Parent UE"
def reportsTrackingArea := performs "report of tracking area information to NAS"

/-! ### Deeds: sidelink, relays and MICO -/

def nrSidelinkCommunication := performs "NR sidelink communication"
def v2xSidelinkCommunication := performs "V2X sidelink communication"
def nrSidelinkDiscovery := performs "NR sidelink discovery"
def relayDiscovery := performs "sidelink discovery transmissions for sidelink relay operations"
def nonRelayDiscovery := performs "NR sidelink discovery transmissions for sidelink non-relay operations"
def rangingPositioning := performs "ranging/sidelink positioning"
def proceduresViaRelay := performs "acquisition of system information, paging and other procedures via the L2 U2N Relay UE"
def skipsCellSelection := performs "choice not to perform any procedure of cell selection and reselection"
def deactivatesAs := performs "deactivation of the AS layer by upper layers"
def keepsAsConfiguration := performs "keeping of the AS configuration, with the priorities of dedicated signalling"
def keepsTimersRunning := performs "keeping of all running timers running"
def skipsIdleTasks := performs "choice not to perform idle mode tasks"
def expiryAction := performs "corresponding action of the timer that expired"
def allIdleTasks := performs "all idle mode tasks"
def ceaseForwarding := performs "indication to NCR-Fwd to cease forwarding"

/-! ### Deeds: priorities and candidates -/

def priorityFromSystemInformation := performs "use of reselection priorities provided in system information"
def givesPrioritiesInSystemInformation := performs "provision of reselection priorities in system information"
def givesPrioritiesInRelease := performs "provision of reselection priorities in the RRCRelease message"
def listsWithoutPriority := performs "listing in system information of a frequency without a priority"
def slicePriorities := performs "derivation of the reselection priorities according to clause 5.2.4.11"
def ordinaryPriorities := performs "use of cellReselectionPriority and cellReselectionSubPriority of the system information, for OD-SIB1"
def odPriorities := performs "use of od-sib1-CellReselectionPriority and od-sib1-CellReselectionSubPriority to determine the frequency prioritization"
def otherThanCurrentSystemInformation := performs "use of priorities other than those provided by system information from the current cell"
def keepsDedicated := performs "preservation of the priorities provided by dedicated signalling"
def keepsDeprioritisation := performs "preservation of the deprioritisationReq received in RRCRelease"
def hsdnHighest := performs "consideration of the HSDN cells to be the highest priority"
def hsdnLowest := performs "consideration of the HSDN cells to be the lowest priority"
def reportsAvailableCags := performs "report to NAS of the available CAG-IDs with their PLMNs"
def identifiesMobileIab := performs "identification of the cell as a mobile-IAB cell"
def narrowsToMobileIabList := performs "narrowing of the search for mobile-IAB cells to mobileIAB-CellList"
def evaluatesFrequency := performs "cell reselection evaluation for the frequency"
def inheritsPriorities := performs "inheritance of the priorities provided by dedicated signalling"
def inheritsT320 := performs "inheritance of the remaining validity time T320"
def considersCandidate := performs "consideration of the cell as a candidate for cell reselection"
def ordinaryIntraExcludedList := performs "use of intraFreqExcludedCellList"
def ordinaryInterExcludedList := performs "use of interFreqExcludedCellList"
def checksAccessRestriction := performs "check whether the access to the cell is restricted according to clause 5.3.1"
def removesBestCellLimitation := performs "removal of the limitation on the cells excluded from the candidate list"
def removesAllLimitations := performs "removal of any limitation on candidates"
def removesFrequencyLimitation := performs "removal of the limitations on the frequency of the redirection"
def autonomousCagSearch := performs "autonomous search for CAG cells on serving and non-serving frequencies"
def followsCagResult := performs "reselection as the result of the autonomous search says"
def rederivesFromCell := performs "new derivation of the priority of the frequency from the NSAGs supported by the cell"
def rederivesWithoutNsag := performs "new derivation of the priority of the frequency as if none of the NSAGs provided by NAS was supported"
def rederivedPriorityInUse := performs "use of the re-derived reselection priority"
def reselectionCheckedAgain := performs "check of the cell reselection criteria with the newly derived priorities"

/-! ### Deeds: measurements -/

def measuresBeforeTService := performs "intra-frequency, inter-frequency or inter-RAT measurements before the t-Service"
def relaxesAs5249 := performs "further relaxation of the needed measurements as clause 5.2.4.9 says"
def relaxesAs52412 := performs "relaxed serving cell and further relaxed neighbouring cell measurements on MR as clause 5.2.4.12.1 says"
def offloadsAs52412 := performs "serving cell measurement offloading from MR to LR as clause 5.2.4.12.3 says"
def prioritizesAltitudeSsbs := performs "priority to the SSBs listed for the altitude range"
def measuresAllSsbs := performs "measurements on all SS-blocks"
def usesOrdinarySsbList := performs "use of ssb-ToMeasure without suffix"
def beamParametersFromSib2 := performs "use of absThreshSS-BlocksConsolidation and nrofSS-BlocksToAverage of SIB2 of the serving cell"
def beamParametersFromSib4 := performs "use of absThreshSS-BlocksConsolidation and nrofSS-BlocksToAverage of SIB4 of the serving cell for the frequency"
def determinesMobility := performs "determination of the mobility state"
def usesLpSs := performs "choice of the LR measurements based on LP-SS"
def usesSsbOnLr := performs "choice of the LR measurements based on SSB"
def lowMobilityOnMr := performs "evaluation of the low mobility criterion for LP-WUS on MR"
def lowMobilityOnLr := performs "evaluation of the low mobility criterion for LP-WUS on LR"

/-! ### Deeds: camping, release and barred cells -/

def monitorsControlChannels := performs "monitoring of the control channels of the cell"
def receivesSystemInformation := performs "reception of system information from the PLMN or SNPN"
def receivesAreaInformation := performs "reception of registration area information from the PLMN or SNPN"
def receivesOtherInformation := performs "reception of other AS and NAS information"
def receivesPaging := performs "reception of paging and notification messages from the PLMN or SNPN"
def transfersToConnected := performs "initiation of the transfer to Connected mode"
def searchesBetterCell := performs "regular search for a better cell according to the cell reselection criteria"
def selectsFoundCell := performs "selection of the suitable cell found"
def storedSelectionStart := performs "cell selection by leveraging stored information"
def checksWithStoredValues := performs "check of the S criteria with parameter values stored from a different cell of the same PLMN"
def monitorsPaging := performs "monitoring of the paging channel of the cell as clause 7 says, according to SIB1"
def monitorsShortMessages := performs "monitoring of Short Messages transmitted with P-RNTI over DCI"
def monitorsSystemInformation := performs "monitoring of relevant System Information"
def measuresForReselection := performs "necessary measurements for the cell reselection evaluation procedure"
def evaluatesReselection := performs "cell reselection evaluation process"
def seeksSuitableOnRedirected := performs "attempt to camp on a suitable cell according to redirectedCarrierInfo"
def seeksSuitableOnNr := performs "attempt to select a suitable cell on an NR carrier"
def campsOnSuitableOfRat := performs "camping on any suitable cell of the indicated RAT"
def selectsWithStoredInformation := performs "cell selection using stored information to find a suitable cell"
def seeksAcceptableOnRedirected := performs "attempt to camp on an acceptable cell according to redirectedCarrierInfo"
def seeksAcceptableOnNr := performs "attempt to select an acceptable cell on an NR frequency"
def campsOnAcceptableOfRat := performs "camping on any acceptable cell of the indicated RAT"
def continuesAcceptableAnyPlmn := performs "search for an acceptable cell of any PLMN in state Any Cell Selection"
def continuesAcceptableAnySnpn := performs "search for an acceptable cell of any SNPN in state Any Cell Selection"
def seeksSuitableInAnyCell := performs "cell selection process to find a suitable cell"
def triesAllRats := performs "attempt on all RATs supported by the UE"
def highQualityFirst := performs "search first for a high-quality cell"
def regularlySeeksSuitable := performs "regular attempt to find a suitable cell on all frequencies of all RATs supported by the UE"
def selectsEmergencyCell := performs "cell selection or reselection to an acceptable cell that supports emergency calls, in any supported RAT, regardless of the priorities of system information"
def selectsEmergencySnpnCell := performs "cell selection or reselection to an acceptable cell of any available SNPN that supports emergency calls"
def selectsBarredCell := performs "selection or reselection of the barred cell, for emergency calls or not"
def selectsAnotherCell := performs "selection of another cell"
def selectsOtherRat := performs "selection of a cell of another RAT"
def acquiresSib1 := performs "acquisition of SIB1 of the barred cell"
def considersNoLongerBarred := performs "consideration of the cell as no longer barred"

/-- Items that the UE deletes, for `deletes` of the acts of NAS. -/
def dedicatedPriorities := "priorities provided by dedicated signalling"
def deprioritisationRequests := "stored deprioritisation requests"
/-- Matters for which 38.304 refers to another document, for `follows`. -/
def plmnSelectionEutra := "support for PLMN selection in E-UTRA"
def cellSelectionEutra := "cell selection criteria and procedures in E-UTRAN"
def reselectionMeasurements := "measurements for cell selection and reselection"
def nasLocationRegistration := "NAS part of the location registration process"
def otherRatFromInactive := "actions at cell reselection to another RAT in RRC_INACTIVE"
/-- Reasons why the highest ranked or best cell is not suitable, for `Exclusion` (5.2.4.4), and whom an exclusion is about. -/
def notEquivalentPlmn := "PLMN not indicated as equivalent to the registered PLMN"
def cagNotAllowed := "CAG cell of an equivalent PLMN without a CAG-ID of the allowed CAG list"
def notCagCell := "not a CAG cell while the CAG-only indication is set"
def notOwnSnpn := "SNPN neither equal nor equivalent to the registered or selected SNPN"
def forbiddenArea := "part of the list of forbidden tracking areas for roaming"
def restrictedRat := "access technology restricted for the PLMN"
def thisCell := "this cell"
def sameFrequency := "other cells on the same frequency"
def sameFrequencyAndRat := "other cells of the restricted access technology on the same frequency"
/-- Reasons why a cell is barred, for `BarredHandling` (5.3.1). -/
def mibNotAcquired := "unable to acquire the MIB"
def sib1NotAcquired := "unable to acquire the SIB1"
def barredInMib := "barred indicated in MIB"
def noSib1Request := "no available SIB1 request configuration, for OD-SIB1"
def prachAttemptsReached := "maximum number of PRACH attempts reached, for OD-SIB1"
def sib1WindowExpired := "SIB1 not acquired upon the expiry of the SIB1 monitoring window, for OD-SIB1"
def otherBarring := "barred for another reason"
/-- Relaxed measurements: their scope, for `RelaxedUse`: `intraFrequency`, or this one. -/
def interScope := "NR inter-frequency cells or inter-RAT frequency cells"

/-! What is said is read back as it was said. -/

example : (unpack (pack ({ id := 3, rat := .eutra, frequency := 9, networks := [{ network := [0, 1, 2], tac := some [1, 2, 3], cags := [7], reserved := true, hrnns := [7], manual := [7] }], shared := true, fr2 := true, parameters := [("q-RxLevMin", -14000)], frequencies := [⟨9, [("ThreshX,HighP", 200)]⟩], neighbours := [⟨4, []⟩] } : Cell)) : Cell)
    = { id := 3, rat := .eutra, frequency := 9, networks := [{ network := [0, 1, 2], tac := some [1, 2, 3], cags := [7], reserved := true, hrnns := [7], manual := [7] }], shared := true, fr2 := true, parameters := [("q-RxLevMin", -14000)], frequencies := [⟨9, [("ThreshX,HighP", 200)]⟩], neighbours := [⟨4, []⟩] } := by decide +kernel
example : (unpack (pack ({ selected := some [1, 2, 3], registered := some [1, 2, 4], equivalents := [[1, 2, 5]], home := [[1, 2, 6]], forbiddenAreas := [[1, 2, 3, 4, 5, 6]], restricted := [([1, 2, 3], .eutra)], allowedCags := [([1, 2, 3], 7)], cagOnly := [[1, 2, 3]] } : NasLists)) : NasLists)
    = { selected := some [1, 2, 3], registered := some [1, 2, 4], equivalents := [[1, 2, 5]], home := [[1, 2, 6]], forbiddenAreas := [[1, 2, 3, 4, 5, 6]], restricted := [([1, 2, 3], .eutra)], allowedCags := [([1, 2, 3], 7)], cagOnly := [[1, 2, 3]] } := by decide +kernel

end FiveG.NrIdle
