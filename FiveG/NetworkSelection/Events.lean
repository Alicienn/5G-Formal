import FiveG.NrIdle.Reading

/-! What can happen to a phone that selects a network, as TS 23.122 sees it, and how to write it down.
Every rule about 23.122 reads its situations from this vocabulary, and the later slices (SNPN selection, location registration, steering of roaming) add to it. The phone is the MS of the text; "The present document makes no distinction between MS and UE".

## Writing a course of events

A course of events is a `List Event`, written with the words of `FiveG/Nas/Events.lean`: `happens` (a cause), `does` and `omits` (a deed, done or not done), `holds` and `ceases` (a fact), `story`. The acts of `FiveG/Nas/Events.lean` and of `FiveG/NrIdle/Events.lean` keep their meaning, and all can be mixed in one course about the same phone. Say `holds _ _ name isUe` first: a node without it is never judged.

    holds 1 0 "MS" isUe,
    holds 2 0 "MS" automaticMode,
    holds 3 0 "MS" (simHolds { hplmn := [0, 0xf1, 0x10], user := some [⟨[0, 0xf1, 0x20], [.ngran]⟩] }),
    holds 4 0 "MS" (meHolds {}),
    holds 5 0 "MS" (networksFound [{ network := [0, 0xf1, 0x20], technology := .ngran }, { network := [0, 0xf1, 0x30], technology := .ngran, high := true }]),
    does 6 10 "MS" (begins automaticSelection),
    does 7 20 "MS" (attempts automaticSelection ⟨[0, 0xf1, 0x20], .ngran⟩),

## Networks, lists and qualities

* A PLMN is its three octets, as in the messages of NAS: `[0x00, 0xf1, 0x10]` is MCC 001, MNC 01. Two PLMNs are the same when their octets are; the matching of annex A belongs to a later slice, so write a PLMN found as it is in the lists that match it.
* `simHolds` gives the files of the SIM, `meHolds` the lists of the ME. A file that is absent is `none`; one that is there and empty is `some []`.
* What NAS and AS share is said with `nasGives` of 38.304: the registered PLMN, the equivalent PLMNs, the "CAG information list" (`allowedCags`: only the CAG-IDs that are authorized now; `cagOnly`).
* `networksFound` gives all the PLMN/access technology combinations that are available now. `quality` is in hundredths of a dB, or of a dBm, in the measure of its access technology. `high`: a high quality signal.
* **The choice.** `begins p` starts a procedure, one of the names below; `attempts p c`: the phone selects this combination and attempts registration on it, in this procedure. `considers c`: it takes the combination as a candidate; `omits (considers c)`: it does not. An attempt says that the combination was considered.
* In manual mode, `presents l` is the list shown to the user, in its order; `presentsCag c i` shows a combination of NG-RAN with a CAG-ID, or without any.
* **Access to RLOS**: `attempts rlosSelection c`, or `omits (begins rlosSelection)` if no such PLMN is selected; `presentsRlos l`.
* `determines plmn byList`: the UE determined PLMN with disaster condition, known until the next one or `switchedOn`.

## What a phone remembers, and what changes it

* `simHolds`, `meHolds`, `networksFound`, `servedBy`, and `nasGives`, replace what was said of the same thing.
* `(addsTo l).of plmn` puts this PLMN in this list of the ME, `(removesFrom l).of plmn` takes it out, `deletes l` empties the list. For the lists of places and of access technology restrictions, `.of (pack c)` gives a combination. Without `.of`, these acts change nothing of what is remembered.
* `begins p`: no combination has been attempted yet. Say it for each new run of a procedure, but not for the steps for disaster roaming, which go on from the others. `attempts p c`: this one has been.
* `previouslySelected c`: the combination selected before a user reselection.
* `switchedOn`: the facts, the networks found, the attempts and the serving combination are forgotten. The files of the SIM and the lists of the ME stay as they were last said.
* A fact stays until `ceases` or `switchedOn`. Of the causes, only the last one is known. An act that is not named here changes nothing else than what the files of NAS and 38.304 say of it.

## What is not written

* **Facts are complete**: what is not said to hold is false. A phone supports none of the options below unless it is said.
* **`networksFound` and `presents` are complete.**
* **Deeds are optional**: what is not written is unknown, and no rule is judged on it. To say that something was not done, use `omits`.
* **An act that carries numbers of its own**, such as `appliesSearchTimer`, is complete in itself.

## Extending it

An act is a verb and names, not a constructor of a closed list. A later slice adds definitions of facts, causes and deeds in a file of its own and changes none of those that exist. A list that is not here is a new name for `addsTo`; a procedure that chooses a network is a new name for `begins` and `attempts`. SNPNs are written as in 38.304: the three octets of the PLMN ID and then the NID.
-/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part packsIn)
open FiveG.Nas (Act fact performs deletes indication)
open FiveG.NrIdle (occurs)

/-! ## What acts are about -/

/-- An access technology associated with a PLMN. `eutran` and `satelliteEutran` are in WB-S1 mode, those with `Nb` in NB-S1 mode.
From: 23.122 1.2
Also: access technology of a PLMN selector
Differs: FiveG.NrIdle.Rat, which only tells NR and E-UTRA from the rest -/
inductive Technology where
  | gsm
  | gsmCompact
  | ecGsmIot
  | utran
  | eutran
  | eutranNb
  | satelliteEutran
  | satelliteEutranNb
  | ngran
  | satelliteNgran
  | cdma1x
  | cdmaHrpd
deriving DecidableEq
def Technology.all : List Technology := [.gsm, .gsmCompact, .ecGsmIot, .utran, .eutran, .eutranNb, .satelliteEutran, .satelliteEutranNb, .ngran, .satelliteNgran, .cdma1x, .cdmaHrpd]
instance : Packs Technology := packsIn Technology.all .gsm
def eutranOnly : List Technology := [.eutran, .eutranNb]
def satelliteEutranOnly : List Technology := [.satelliteEutran, .satelliteEutranNb]
def anyNgran : List Technology := [.ngran, .satelliteNgran]
def anySatellite : List Technology := .satelliteNgran :: satelliteEutranOnly
/-- The access technologies that only support GPRS services, as the example of the definition of an allowable combination says. -/
def packetOnly : List Technology := eutranOnly ++ satelliteEutranOnly ++ anyNgran

/-- A PLMN in one access technology.
From: 23.122 1.2
Also: PLMN/access technology combination -/
structure Combination where
  network : Octets
  technology : Technology
deriving DecidableEq

/-- An entry of a PLMN selector with access technology. `technologies`: `[]` if no particular one is indicated.
From: 23.122 4.4.3.0 -/
structure SelectorEntry where
  network : Octets
  technologies : List Technology := []
deriving DecidableEq

/-- The files of the SIM that count for the selection of a PLMN, the first entry having the highest priority. `none`: the file is not present. `hplmn`: derived from the IMSI. `user`, `operator`: "User Controlled" and "Operator Controlled PLMN Selector with Access Technology". `plmnSelector`: the old file "PLMN Selector". `lowerPriority`: "Operator controlled lower selection-priority PLMN selector with access technology". `thresholds`: "Operator controlled signal threshold per access technology". `showAllEhplmns`: the optional data field on what to present to the user: all the available EHPLMNs, or only the highest priority one.
`rlosPreferred`, `rlosCountries`: the RLOS preferred PLMN list and the RLOS allowed MCC list, configured in the USIM or in the ME; without a SIM, they are those of the ME and `hplmn` is `[]`.
From: 23.122 4.4.3.0, 23.122 4.4.3.1.2
Also: EHPLMN list, User Controlled PLMN Selector, Operator Controlled PLMN Selector -/
structure SimLists where
  hplmn : Octets
  ehplmns : Option (List Octets) := none
  user : Option (List SelectorEntry) := none
  operator : Option (List SelectorEntry) := none
  plmnSelector : List Octets := []
  lowerPriority : Option (List SelectorEntry) := none
  thresholds : List (Technology × Int) := []
  showAllEhplmns : Option Bool := none
  rlosPreferred : List Octets := []
  rlosCountries : List Nat := []
deriving DecidableEq

/-- An entry of the list of PLMNs, or of LSP PLMNs (`lsp`), not allowed to operate at the present UE location. `far`: the current location is known, one is stored for the entry, and the distance between them is larger than the UE implementation specific value.
From: 23.122 3.1 -/
structure PlacedEntry where
  combination : Combination
  lsp : Bool := false
  far : Bool := false
deriving DecidableEq

/-- What the ME holds. `supported`: the access technologies that it supports. `operator`: the "Operator Controlled PLMN Selector with Access Technology" stored in the ME; `fromSteering`: its last update was due to steering of roaming information containing the list of preferred PLMN/access technology combinations. `lowerPriority`: the lower selection-priority list provisioned in the ME; `descending`: its "Priority" leaf is "Descending priority", otherwise "No priority".
`listed`: the PLMNs of the lists that only hold PLMNs, each with the name of the list: also of the "forbidden PLMNs", wherever they are stored. `placed`: the lists of PLMNs not allowed at the present location. `restricted`: the restricted combinations of the "PLMNs with associated access technology restrictions". `aborted`: the "PLMNs where registration was aborted due to SOR".
`disasterLists`: the "lists of PLMN(s) to be used in disaster condition", each with the PLMN with which it is associated; `disasterByVplmn`: the indication of applicability of those provided by a VPLMN is true. `sharedCountries`: the MCCs that ITU-T E.212 assigns as shared.
From: 23.122 3.1, 23.122 4.4.3.0, 23.122 4.4.3.1.1 -/
structure MeLists where
  supported : List Technology := Technology.all
  operator : Option (List SelectorEntry) := none
  fromSteering : Bool := false
  lowerPriority : Option (List SelectorEntry) := none
  descending : Bool := true
  listed : List (String × Octets) := []
  placed : List PlacedEntry := []
  restricted : List Combination := []
  aborted : List Octets := []
  disasterLists : List (Octets × List Octets) := []
  disasterByVplmn : Bool := false
  sharedCountries : List Nat := [901]
deriving DecidableEq

/-- A combination that is available, and what its cells broadcast. `lacks`: the features, by the names below, of which it does not advertise support. For NG-RAN, `cags`: the CAG-IDs that its CAG cells broadcast for the PLMN; `manualCags`: those with the indication that the user may select them; `openCell`: one of its cells is not a CAG cell.
`disasterFor`: the "list of one or more PLMN(s) with disaster condition for which disaster roaming services is offered by the available PLMN"; `disasterRelated`: the disaster related indication. `rlos`: it offers access to RLOS.
From: 23.122 1.2, 23.122 4.4.3.1.1
Also: available PLMN/access technology combination -/
structure Offer where
  network : Octets
  technology : Technology
  quality : Int := -10000
  high : Bool := false
  lacks : List String := []
  cags : List Nat := []
  manualCags : List Nat := []
  openCell : Bool := true
  disasterFor : List Octets := []
  disasterRelated : Bool := false
  rlos : Bool := false
deriving DecidableEq
def Offer.combination (o : Offer) : Combination := ⟨o.network, o.technology⟩

/-- The timer T, in minutes. `stored`: the value in the SIM, `multiplier`: the integer M in the SIM; `none`: no value is stored. `noAttempts`: the value indicates that no periodic attempts shall be made. `iotOnly`: the phone only supports EC-GSM-IoT, Category M1, Category NB1, or a combination; `iotToo`: it supports one of them and others too; `usingIot`: it uses one of them when T starts. `sharedSatellite`: it is in the VPLMN through satellite access with a shared MCC. `disaster`: it is registered or attached for disaster roaming services. `minimum`: MinimumPeriodicSearchTimer, `nonLsp`: PeriodicSearchTimerNonLSP, if configured; `onLsp`: it is camped in a combination of the lower selection-priority list that is not in the operator controlled one, within the implementation specific window. `used`: the value of T.
From: 23.122 4.4.3.3.1.1, 23.122 4.4.3.3.1.2
Also: timer T, background scanning timer -/
structure SearchTimer where
  stored : Option Nat := none
  multiplier : Option Nat := none
  noAttempts : Bool := false
  iotOnly : Bool := false
  iotToo : Bool := false
  usingIot : Bool := false
  sharedSatellite : Bool := false
  disaster : Bool := false
  minimum : Option Nat := none
  nonLsp : Option Nat := none
  onLsp : Bool := false
  used : Nat
deriving DecidableEq

/-- A value given to one of the other timers of 23.122, or a duration that it limits, in seconds. `iot`: the phone supports EC-GSM-IoT, Category M1 or Category NB1. `limit`: the maximum that another value sets, where the text names one: the value applicable for T, or that of TSENSE.
From: 23.122 3.1, 23.122 4.4.3.5 -/
structure TimerValue where
  timer : String
  seconds : Nat
  iot : Bool := false
  limit : Nat := 0
deriving DecidableEq

/-- A periodic attempt that the phone makes. `kind`: the name of the procedure. `after`: the seconds since the event from which it counts: for the first attempt (`first`) the switch on, the selection of the VPLMN (`afterSelection`) or the end of the disaster roaming registration, for another one the attempt before. `timer`: the time configured for T, in seconds. `fast`: Fast First Higher Priority PLMN search is enabled. `postponed`: it was postponed for one of the reasons that the text gives.
From: 23.122 4.4.3.3.1.1, 23.122 4.4.3.3.1.2 -/
structure PeriodicAttempt where
  kind : String
  after : Nat
  timer : Nat
  first : Bool := false
  afterSelection : Bool := false
  fast : Bool := false
  postponed : Bool := false
deriving DecidableEq

/-- How many entries the phone is able to store in a list.
From: 23.122 3.1 -/
structure ListRoom where
  list : String
  entries : Nat
deriving DecidableEq

/-- What the phone takes a CAG-ID of an "Allowed CAG list" to be: authorized (`taken`) or not. `periods`: its time validity information, from and to, in seconds, or `none` without it.
From: 23.122 1.2 -/
structure CagValidity where
  periods : Option (List (Nat × Nat)) := none
  now : Nat := 0
  taken : Bool
deriving DecidableEq

/-- What a cell broadcasts, and whether the phone considers it to be part of a shared network. `with5gc`: an NR cell, or an E-UTRA cell connected to 5GCN.
From: 23.122 1.2 -/
structure SharedCell where
  with5gc : Bool := false
  plmns : Nat := 0
  snpns : Nat := 0
  taken : Bool
deriving DecidableEq

/-- What an SNPN candidate is for the phone: allowable (`taken`) or not. `use`: `ordinary`, `localized` for an SNPN selected for localized services in SNPN, or `onboarding`. `lists`: the lists of forbidden SNPNs that hold it, among those that are associated with the selected entry of the "list of subscriber data" or the selected PLMN subscription where the text asks for this.
From: 23.122 1.2 -/
structure SnpnStanding where
  use : String
  lists : List String := []
  taken : Bool
deriving DecidableEq

/-- Steering of roaming information, or what the SOR-AF provides to the UDM. `plmnList`: a list of preferred PLMN/access technology combinations; `cmci`: SOR-CMCI in plain text; `storeCmci`: the indicator to store it in the ME; `snpns`, `localized`: SOR-SNPN-SI and SOR-SNPN-SI-LS; `packet`: a secured packet, with the names of what it contains; `noPlmnChange`, `noSnpnChange`: the indication that no change of the stored list, of the stored SOR-SNPN-SI, is needed. `toUdm`: it goes from the SOR-AF to the UDM.
From: 23.122 1.2
Also: Steering of Roaming information, SOR information -/
structure SteeringContent where
  plmnList : Bool := false
  cmci : Bool := false
  storeCmci : Bool := false
  snpns : Bool := false
  localized : Bool := false
  packet : Option (List String) := none
  noPlmnChange : Bool := false
  noSnpnChange : Bool := false
  toUdm : Bool := false
deriving DecidableEq

/-- An SNPN selection information of steering of roaming. `snpns`, `gins`: how many preferred SNPNs and GINs it lists, if the list is there. `localized`: it is for localized services; `withoutTime`: how many of its entries have no time validity information.
From: 23.122 1.2
Also: SOR-SNPN-SI, SOR-SNPN-SI-LS -/
structure SteeringSnpns where
  snpns : Option Nat := none
  gins : Option Nat := none
  localized : Bool := false
  withoutTime : Nat := 0
deriving DecidableEq

/-! ### As octets -/

instance : Packs Combination where
  pack c := join [c.network, pack c.technology]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs SelectorEntry where
  pack c := join [c.network, pack c.technologies]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs SimLists where
  pack c := join [pack c.hplmn, pack c.ehplmns, pack c.user, pack c.operator, pack c.plmnSelector, pack c.lowerPriority, pack c.thresholds, pack c.showAllEhplmns, pack c.rlosPreferred, pack c.rlosCountries]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9⟩
instance : Packs PlacedEntry where
  pack c := join [pack c.combination, pack c.lsp, pack c.far]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs MeLists where
  pack c := join [pack c.supported, pack c.operator, pack c.fromSteering, pack c.lowerPriority, pack c.descending, pack c.listed, pack c.placed, pack c.restricted, pack c.aborted, pack c.disasterLists, pack c.disasterByVplmn, pack c.sharedCountries]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11⟩
instance : Packs Offer where
  pack c := join [pack c.network, pack c.technology, pack c.quality, pack c.high, pack c.lacks, pack c.cags, pack c.manualCags, pack c.openCell, pack c.disasterFor, pack c.disasterRelated, pack c.rlos]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10⟩
instance : Packs SearchTimer where
  pack c := join [pack c.stored, pack c.multiplier, pack c.noAttempts, pack c.iotOnly, pack c.iotToo, pack c.usingIot, pack c.sharedSatellite, pack c.disaster, pack c.minimum, pack c.nonLsp, pack c.onLsp, pack c.used]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11⟩
instance : Packs TimerValue where
  pack c := join [pack c.timer, pack c.seconds, pack c.iot, pack c.limit]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs PeriodicAttempt where
  pack c := join [pack c.kind, pack c.after, pack c.timer, pack c.first, pack c.afterSelection, pack c.fast, pack c.postponed]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩
instance : Packs ListRoom where
  pack c := join [pack c.list, pack c.entries]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs CagValidity where
  pack c := join [pack c.periods, pack c.now, pack c.taken]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs SharedCell where
  pack c := join [pack c.with5gc, pack c.plmns, pack c.snpns, pack c.taken]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SnpnStanding where
  pack c := join [pack c.use, pack c.lists, pack c.taken]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs SteeringContent where
  pack c := join [pack c.plmnList, pack c.cmci, pack c.storeCmci, pack c.snpns, pack c.localized, pack c.packet, pack c.noPlmnChange, pack c.noSnpnChange, pack c.toUdm]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8⟩
instance : Packs SteeringSnpns where
  pack c := join [pack c.snpns, pack c.gins, pack c.localized, pack c.withoutTime]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
/-! ## Acts with lists or numbers -/

/-- Fact: the files of the SIM. Fact: the lists of the ME. Fact: the combinations that are available. Fact: the PLMN and the access technology that serve the phone. Fact: the combination selected before the start of the user reselection. -/
def simHolds (s : SimLists) : Act := { verb := "has a SIM with the files", about := pack s }
def meHolds (m : MeLists) : Act := { verb := "has an ME with the lists", about := pack m }
def networksFound (l : List Offer) : Act := { verb := "finds available the combinations", about := pack l }
def servedBy (c : Combination) : Act := { verb := "is served by the combination", about := pack c }
def previouslySelected (c : Combination) : Act := { verb := "had selected before", about := pack c }

/-- Deeds: a procedure that chooses a PLMN begins; in it, the phone selects this combination and attempts registration. -/
def begins (procedure : String) : Act := { verb := "begins the selection procedure", name := procedure }
def attempts (procedure : String) (c : Combination) : Act := { verb := "selects and attempts registration", name := procedure, about := pack c }
/-- The Automatic Network Selection Mode Procedure (4.4.3.1.1), steps i to v-0. -/
def automaticSelection := "automatic network selection"
/-- Its steps v-a to vii: selection of a PLMN for disaster roaming services. They follow the others: say only `attempts` for them, not `begins`. -/
def disasterSelection := "selection of a PLMN for disaster roaming services"
/-- User reselection in automatic mode (4.4.3.2.1). -/
def userReselection := "user reselection"
/-- The periodic attempts of 4.4.3.3.1.1; those of a phone registered for disaster roaming services (4.4.3.3.1.2); those for signal level enhanced network selection (4.4.3.5). -/
def higherPrioritySearch := "periodic attempts for a higher priority PLMN"
def disasterPeriodicSearch := "periodic attempts while registered for disaster roaming services"
def signalLevelSearch := "periodic attempts for signal level enhanced network selection"
/-- The selection of a PLMN offering access to RLOS, in automatic mode. -/
def rlosSelection := "selection of a PLMN offering access to RLOS"

/-- Deed: the phone considers this combination as a candidate for the selection of a PLMN. -/
def considers (c : Combination) : Act := { verb := "considers as a candidate the combination", about := pack c }
/-- Deed, in manual mode: these combinations are presented to the user, in this order; these ones for access to RLOS. -/
def presents (l : List Combination) : Act := { verb := "presents to the user the combinations", about := pack l }
def presentsRlos (l : List Combination) : Act := { verb := "presents to the user for access to RLOS", about := pack l }
/-- Deed, in manual mode: this combination of NG-RAN or satellite NG-RAN is presented with this CAG-ID or, with `none`, without a list of CAG-IDs. -/
def presentsCag (c : Combination) (cag : Option Nat) : Act := { verb := "presents to the user with the CAG-ID", about := pack (c, cag) }
/-- Deed: the phone determines this one as the UE determined PLMN with disaster condition; `byList`: from the lists that are broadcast, otherwise from the disaster related indication. -/
def determines (plmn : Octets) (byList : Bool) : Act := { verb := "determines as PLMN with disaster condition", value := if byList then "by the list" else "by the indication", about := plmn }
/-- Deed: the phone takes this PLMN, or this combination, to be this; omitted: not to be this. -/
def takesPlmnAs (standing : String) (c : Combination) : Act := { verb := "takes the PLMN as", name := standing, about := pack c }
def homeStanding := "home PLMN"
def visitedStanding := "visited PLMN"
def allowableStanding := "allowable PLMN"
def allowableCombination := "allowable PLMN/access technology combination"
/-- Deed: the phone takes these two PLMNs as being of the same country; omitted: of different ones. Deed: it takes this MCC as a shared MCC. -/
def takesSameCountry (a b : Octets) : Act := { verb := "takes as PLMNs of the same country", about := pack [a, b] }
def takesAsShared (mcc : Nat) : Act := { verb := "takes as a shared MCC", about := pack mcc }
/-- Deed: the phone takes the carrier of a cell as being of this access technology; `ntn`: the cell broadcasts cellBarred-NTN in E-UTRAN, cellBarredNTN in NR. -/
def takesCarrierAs (ntn : Bool) (t : Technology) : Act := { verb := "takes the carrier as", value := if ntn then "with cellBarredNTN" else "without cellBarredNTN", about := pack t }
/-- Deeds that carry numbers of their own. -/
def appliesSearchTimer (t : SearchTimer) : Act := { verb := "applies the timer T", about := pack t }
def appliesTimerValue (t : TimerValue) : Act := { verb := "applies the timer value", about := pack t }
def makesPeriodicAttempt (a : PeriodicAttempt) : Act := { verb := "makes a periodic attempt", about := pack a }
def takesCagAs (c : CagValidity) : Act := { verb := "takes the CAG-ID of the allowed list as authorized", about := pack c }
def takesCellAsShared (c : SharedCell) : Act := { verb := "takes the cell as part of a shared network", about := pack c }
def takesSnpnAs (s : SnpnStanding) : Act := { verb := "takes the SNPN as allowable", about := pack s }
def givesSteering (s : SteeringContent) : Act := { verb := "provides steering of roaming information", about := pack s }
def givesSteeringSnpns (s : SteeringSnpns) : Act := { verb := "provides SNPN selection information", about := pack s }
/-- Deed: the phone is able to store this number of entries in this list. -/
def reservesRoom (list : String) (entries : Nat) : Act := { verb := "has room for entries in the list", about := pack (⟨list, entries⟩ : ListRoom) }

/-! ## Acts on a list, a state or a timer -/

/-- Deeds: a PLMN or an area, given with `.of` or the one in question, is added to this list; is removed from it. `deletes` of NAS empties the list. The phone maintains this list. -/
def addsTo (list : String) : Act := { verb := "adds to the list", name := list }
def removesFrom (list : String) : Act := { verb := "removes from the list", name := list }
def maintains (list : String) : Act := { verb := "maintains the list", name := list }
/-- Deed: the phone accesses the PLMN although it is in this list; ignores this list for the registration that follows a manual selection; indicates to the user a PLMN that is in this list. -/
def accessesDespite (list : String) : Act := { verb := "accesses the PLMN although it is in the list", name := list }
def ignoresList (list : String) : Act := { verb := "ignores for the registration the list", name := list }
def indicatesDespite (list : String) : Act := { verb := "indicates to the user the PLMN although it is in the list", name := list }
/-- Cause: a location registration, or the message named in the text, is answered with this cause; accepted answers are `lrAccepted`. -/
def isRejected (cause : String) : Act := { verb := "is rejected with the cause", name := cause }
/-- Deed: the PLMN selection process enters this state of 4.3.1; the update state for `gprs` or `nonGprs` services becomes this one of 4.3.3; the update status for them is set to this. -/
def entersSelectionState (state : String) : Act := { verb := "enters the PLMN selection state", value := state }
def entersUpdateState (services state : String) : Act := { verb := "enters the update state", name := services, value := state }
def setsStatus (services status : String) : Act := { verb := "sets the update status", name := services, value := status }
def gprs := "GPRS services"
def nonGprs := "non-GPRS services"

/-! ## Names of lists and files -/

def laRoaming := "forbidden location areas for roaming"
def laRegional := "forbidden location areas for regional provision of service"
def taRoaming := "forbidden tracking areas for roaming"
def taRegional := "forbidden tracking areas for regional provision of service"
def ta5Roaming := "5GS forbidden tracking areas for roaming"
def ta5Regional := "5GS forbidden tracking areas for regional provision of service"
def plmnsAtPlace := "PLMNs not allowed to operate at the present UE location"
def lspPlmnsAtPlace := "LSP PLMNs not allowed to operate at the present UE location"
def forbiddenPlmns := "forbidden PLMNs"
def forbiddenExtension := "extension of the forbidden PLMNs, in the memory of the ME"
def forbiddenForGprs := "forbidden PLMNs for GPRS service"
def forbiddenInS101 := "forbidden PLMNs for attach in S101 mode"
def noVoiceInEutran := "PLMNs where voice service was not possible in E-UTRAN"
def eutranNotAllowed := "PLMNs with E-UTRAN not allowed"
def satelliteNgranNotAllowed := "PLMNs with satellite NG-RAN not allowed"
def satelliteEutranNotAllowed := "PLMNs with satellite E-UTRAN not allowed"
def noVoiceInN1 := "PLMNs where voice service was not possible in N1 mode"
def noVoiceInSatelliteNgran := "PLMNs where voice service was not possible over satellite NG-RAN in N1 mode"
def n1NotAllowed := "PLMNs where N1 mode is not allowed for 3GPP access"
def nbIotNotAllowed := "PLMNs with NB-IoT not allowed"
def restrictedTechnologies := "PLMNs with associated access technology restrictions"
def emergencyFailures := "PLMN/access technology combinations with emergency call failure"
def abortedBySor := "PLMNs where registration was aborted due to SOR"
def unsupportedServices := "PLMNs which only offer services not supported by the MS"
def hplmnSelector := "HPLMN Selector with Access Technology"
def userSelector := "User Controlled PLMN Selector with Access Technology"
def operatorSelectorOfMe := "Operator Controlled PLMN Selector with Access Technology, of the ME"
def operatorSelectorOfSim := "Operator Controlled PLMN Selector with Access Technology, of the SIM"
def plmnSelectorFile := "PLMN Selector"
def ehplmnList := "Equivalent HPLMN list"
def lspListOfUsim := "lower selection-priority list, of the USIM"
def lspListOfMe := "lower selection-priority list, of the ME"
def senderPlmn := "PLMN that sent the information"
def equivalentsOfSender := "PLMNs equivalent to the sender"
def permanentSnpns := "permanently forbidden SNPNs"
def temporarySnpns := "temporarily forbidden SNPNs"
def permanentLocalized := "permanently forbidden SNPNs for access for localized services in SNPN"
def temporaryLocalized := "temporarily forbidden SNPNs for access for localized services in SNPN"
def permanentOnboarding := "permanently forbidden SNPNs for onboarding services in SNPN"
def temporaryOnboarding := "temporarily forbidden SNPNs for onboarding services in SNPN"

/-! ## Contents of a secured packet -/

def preferredList := "list of preferred PLMN/access technology combinations"
def sorCmci := "SOR-CMCI"
def sorSense := "SOR-SENSE"

/-! ## Durations that the text limits, beside those of the timers -/

def areaPeriod := "period of the deletion of the lists of forbidden areas"
def averagingWindow := "averaging window of the signal of the registered PLMN"
def emergencyListKept := "delay of the deletion of the list of emergency call failures"

/-! ## Names of timers -/

def placeTimer := "timer of a PLMN not allowed at the present location"
def timerTd := "TD"
def timerTe := "TE"
def timerTs := "TS"
def timerTl := "TL"
def timerTf := "TF"
def timerTw := "TW"
def timerTg := "TG"
def timerTh := "TH"
def t3247 := "T3247"
def timerT := "T"
def timerTsense := "TSENSE"

/-! ## Names of capabilities that can be disabled -/

def eutraName := "E-UTRA"
def satelliteNgranName := "satellite NG-RAN"
def satelliteEutranName := "satellite E-UTRAN"

/-! ## Answers to a location registration, and states of 4.3.3 -/

def imsiUnknown := "IMSI unknown in HLR"
def illegalMe := "illegal ME"
def illegalMs := "illegal MS"
def gprsNotAllowed := "GPRS services not allowed"
def gprsAndNonGprsNotAllowed := "GPRS services and non-GPRS services not allowed"
def gprsNotAllowedInPlmn := "GPRS services not allowed in this PLMN"
def epsNotAllowedInPlmn := "EPS services not allowed in this PLMN"
def plmnNotAllowed := "PLMN not allowed"
def laNotAllowed := "LA not allowed"
def taNotAllowedCause := "TA not allowed"
def roamingNotAllowedInLa := "roaming not allowed in this location area"
def roamingNotAllowedInTa := "roaming not allowed in this tracking area"
def noSuitableCellsInLa := "no suitable cells in location area"
def noSuitableCellsInTa := "no suitable cells in tracking area"
def notAuthorizedForCsg := "not authorized for this CSG"
def optionNotAuthorized := "requested service option not authorized in this PLMN"
def servingNetworkNotAuthorized := "serving network not authorized"
def cause15 := "#15"
def cause78 := "#78"
def idleNoImsi := "Idle, No IMSI"
def roamingNotAllowedState := "Roaming not allowed"
def updatedState := "Updated"
def notUpdatedState := "Not updated"
def servicesConcerned := "services concerned by the registration"
def statusUpdated := "UPDATED"
def statusNotUpdated := "NOT UPDATED"
def statusRoaming := "ROAMING NOT ALLOWED"

/-! ## Features that a PLMN advertises -/

def attachWithoutPdn := "EMM-REGISTERED without PDN connection"
def controlPlaneEps := "EPS services with control plane CIoT EPS optimization"
def eCallOverIms := "eCall over IMS"
def controlPlane5gs := "5GS services with control plane CIoT 5GS optimization"
def preferredCiot := "preferred CIoT network behaviour of the phone"
def redCapSupport := "RedCap UE"
def eRedCapSupport := "eRedCap UE"

/-! ## The phone and its SIM -/

def noSim := fact "without a SIM"
def noSubscriberEntry := fact "without a valid entry in the list of subscriber data"
def inNbS1 := fact "in NB-S1 mode"
def inN1 := fact "in N1 mode"
def inS1 := fact "in S1 mode"
def inAGb := fact "in A/Gb mode"
def inIu := fact "in Iu mode"
def inGsmCompact := fact "in GSM COMPACT"
def eCallOnly := fact "in eCall only mode"
def supportsECallAndNormal := fact "supporting eCall and normal call"
def ctsMode := fact "a CTS MS in CTS mode only, or in automatic mode with CTS preferred"
def ctsEnrolment := fact "enrolled on at least one CTS fixed part"
def emmSuspended := fact "in EMM-IDLE mode with suspend indication"
def operationModeC := fact "a GPRS MS in MS operation mode C"
def voiceCapable := fact "with voice capability"
def supportsPacketServices := fact "supporting packet services"
def packetOnlyPhone := fact "a packet only MS"
def supportsCompact := fact "supporting GSM COMPACT"
def supportsSolsa := fact "supporting SoLSA"
def supports3gpp2 := fact "a multi mode phone that also supports 3GPP2 access technology"
def s101Capable := fact "capable of S101 mode"
def ganMode := fact "in GAN mode"
def supportsRlos := fact "supporting access to RLOS"
def supportsLspList := fact "supporting the lower selection-priority list"
def supportsSatelliteFeatures := fact "supporting selected features normally applied in the satellite access"
def disasterRoamingEnabled := fact "one in which disaster roaming is enabled"
def epsDisasterRoamingEnabled := fact "one in which disaster roaming in EPS is enabled"
def voiceCentric := fact "with the usage setting voice centric"
def disablingEutra := fact "supporting the disabling of E-UTRA for cause #15, with this parameter present and enabled"
def disablingSatelliteNgran := fact "supporting the disabling of satellite NG-RAN for cause #15, with this parameter present and enabled"
def disablingSatelliteEutran := fact "supporting the disabling of satellite E-UTRAN for cause #15, with this parameter present and enabled"
def hasPreferredMode := fact "provided with the user preferred PLMN selection operating mode at switch on"
def supportsInvestigationScan := fact "supporting the investigation scan"
def investigationOnSim := fact "told by the SIM to perform the investigation scan"
def simInformationPresent := fact "given by the SIM additional information on the available PLMNs"
def selectorsWithTechnology := fact "using a SIM with access technology information storage"
def homeOptionBarred := fact "not permitted by the SIM to register to its home PLMN instead of returning to the registered one"
def lspInUsim := fact "in possession of a lower selection-priority list in the USIM"
def lspInMe := fact "in possession of a lower selection-priority list in the ME"
def updatedBySteering := fact "with an operator controlled selector in the ME last updated by steering of roaming with a list of PLMNs"
def informationAvailable := fact "in possession of this information about the PLMN"
def entryWithoutTechnology := fact "about an entry of a selector that indicates no access technology"
def entryUnsupported := fact "about an entry of a selector that only indicates access technologies not supported by the ME"
def entrySupported := fact "about an entry of a selector that indicates a supported access technology"
def otherCriteriaFulfilled := fact "about an entry of a selector for which the other criteria of the procedure are fulfilled"
def onlyAttachWithoutPdn := fact "only supporting EMM-REGISTERED without PDN connection"
def onlyControlPlaneEps := fact "only supporting control plane CIoT EPS optimization, with or without overhead reduction"
def onlyControlPlane5gs := fact "only supporting control plane CIoT 5GS optimization"
def supportsCiot5gs := fact "supporting CIoT 5GS optimizations"

/-! ## Where it is, and how it is served -/

def inLimitedService := fact "in limited service state"
def inNormalService := fact "in normal service state"
def campsOnSelected := fact "just camped on a cell of the selected PLMN"
def inSharedNetwork := fact "in a shared network"
def networkInSystemInformation := fact "about a PLMN or an SNPN given in the system information of the cell"
def cellOf5gc := fact "in an NR cell, or an E-UTRA cell connected to 5GCN"
def advertisesECall := fact "about a cell of a PLMN that advertises support for eCall over IMS"
def plmnInGeranOrUtran := fact "about a cell of a PLMN that is available in GERAN or UTRAN"
def seeksEcGsmIot := fact "attempting to find a cell that supports EC-GSM-IoT"
def foundEcGsmIot := fact "about a cell that supports EC-GSM-IoT"
def seeksEnhancedCoverage := fact "attempting to find a cell that supports enhanced coverage in WB-S1 or WB-N1 mode"
def foundEnhancedCoverage := fact "about a cell that satisfies the coverage specific quality signal limit of its CE mode"
def attachedNonGprsOnly := fact "attached to non-GPRS services only"
def attachedGprsOnly := fact "attached to GPRS services only"
def attachedBoth := fact "attached to GPRS and non-GPRS services"
def attachedToGprs := fact "attached to GPRS services"
def attachedEutran := fact "attached via the E-UTRAN"
def networkModeI := fact "in network operation mode I"
def networkModeII := fact "in network operation mode II"
def tryingRegistered := fact "trying to perform a location registration on the registered PLMN"
def registeredOnPlmn := fact "successfully registered on a PLMN"
def tryingListed := fact "trying to register on a PLMN of the ordered list"
def waitingForPlmns := fact "waiting until a new PLMN is available and allowable"
def searchingHome := fact "searching if the HPLMN or an EHPLMN is available"
def withoutUsableSim := fact "without a SIM, or with one that certain LR responses have made unusable"
def failedOnSelected := fact "one that has failed to register on the PLMN selected by the user"
def tryingUserSelected := fact "trying to register on the PLMN selected by the user"
def inNotUpdated := fact "in the not updated state"
def onWbEutraCell := fact "camped on an E-UTRA cell which is not an NB-IoT cell"
def onWbEutraOf5gc := fact "camped on an E-UTRA cell connected to 5GCN which is not an NB-IoT cell"
def onNrOf5gc := fact "camped on an NR cell connected to 5GCN"
def onLspPlmn := fact "registered on a PLMN of the lower selection-priority list"
def onUserSelected := fact "registered on, or registering on, the PLMN that the user selected"
def onVplmn := fact "in a VPLMN"
def attachedForDisasterRoaming := fact "attached for disaster roaming services"
def disasterCriteria := fact "under the criteria of 4.4.3.1.1 for disaster roaming"
def hasEpdgConnection := fact "with a PDN connection via an ePDG connected to EPC"
def onHighestPlmn := fact "on the highest prioritized PLMN of the current country"
def senseApplicable := fact "subject to signal level enhanced network selection"
def registeredBelowThreshold := fact "with an averaged signal of the registered PLMN below the threshold"
def senseTimerRuns := fact "with TSENSE running"
def noPeriodicAttempts := fact "told by the value stored for T to make no periodic attempts"
def recentlySteered := fact "just subject to steering of roaming"

/-! ## Emergency, RLOS and the reasons to wait -/

def emergencyBearer := fact "attaching or attached for emergency bearer services"
def rlosBearer := fact "attaching or attached for access to RLOS"
def emergencyRegistration := fact "registering or registered for emergency services"
def attachedForEmergency := fact "attached for emergency bearer services"
def emergencyPdnConnection := fact "with a PDN connection for emergency bearer services"
def emergencyPduSession := fact "with a PDU session for emergency services"
def emergencySessionOrCall := fact "with an emergency session, connection, context or CS call, established or being established"
def emergencyFallbackRuns := fact "in an ongoing emergency services fallback procedure"
def emergencyAttach := fact "performing a GPRS or EPS attach for emergency bearer services"
def emergencyInitialRegistration := fact "performing an initial registration for emergency services"
def rlosAttach := fact "performing an EPS attach for access to RLOS"
def needsEmergencyCall := fact "in need of making an emergency call"
def cellInEmergencyFailures := fact "about a cell of a combination in the list of emergency call failures"
def onlyFailedAvailable := fact "finding only cells of the combinations with emergency call failure"
def emergencyNotPossibleHere := fact "in a network that does not support emergency calls in limited service, or rejects them"
def rlosNotPossibleHere := fact "in a network that does not support access to RLOS in limited service, or rejects it"
def imsEmergencyFails := fact "unable to complete the emergency call via IMS in the current combination"
def inPowerSaving := fact "in power saving mode"
def receivingEmbms := fact "receiving an eMBMS transport service in idle mode"
def receivingMbs := fact "receiving a broadcast MBS service"
def receivingMulticast := fact "receiving a multicast MBS service"
def waitingForEdrx := fact "configured with eDRX, before the next eDRX occasion"
def inRelaxedMonitoring := fact "in relaxed monitoring"
def accessStratumOff := fact "with its access stratum deactivated due to discontinuous coverage"
def storeAndForwardWait := fact "in store and forward satellite operation with T3451 or T3452 running"

/-! ## About a list, an entry or a refusal -/

def cause15In234 := fact "one that received cause #15 in A/Gb, Iu or S1 mode"
def cause15InN1 := fact "one that received cause #15 in N1 mode"
def cellInRoamingList := fact "about a cell in the forbidden location or tracking areas for roaming"
def cellIn5gsRoamingList := fact "about a cell in the 5GS forbidden tracking areas for roaming"
def routingAreaOfForbiddenLa := fact "about a routing area of a forbidden location area"
def onSatelliteCell := fact "in a satellite NG-RAN or satellite E-UTRAN cell"
def onLspWithFeatures := fact "in a combination of the lower selection-priority list whose SelectedSATFeature leaf is set"
def placeStored := fact "about an entry stored with a geographical location"
def farFromPlace := fact "farther from the location of the entry than the implementation specific value"
def aboutHome := fact "about the HPLMN, without EHPLMNs, or an EHPLMN"
def counterAtMaximum := fact "with the PLMN-specific attempt counter of the PLMN at its maximum"
def counterBetween := fact "with the PLMN-specific attempt counter of the PLMN above zero and below its maximum"
def maintainsPsCounters := fact "maintaining PLMN-specific PS-attempt counters"
def psCounterBetween := fact "with the PLMN-specific PS-attempt counter of the PLMN above zero and below its maximum"
def maintainsN1Counters := fact "maintaining PLMN-specific N1 mode attempt counters for 3GPP access"
def n1CounterBetween := fact "with the PLMN-specific N1 mode attempt counter of the PLMN above zero and below its maximum"
def escapeCode := fact "about a cell with the escape PLMN code"
def timerAlreadyRuns := fact "with the timer of the list already running"
def eutranRestricted := fact "told that E-UTRAN is a restricted access technology for the PLMN"
def satelliteNgranRestricted := fact "told that satellite NG-RAN is a restricted access technology for the PLMN"
def hasRestrictions := fact "in possession of access technology utilization control information"
def restrictionsForEquivalents := fact "told that this information applies to the equivalent PLMNs"
def presentInList := fact "about a PLMN or an area that is in the list"
def bothInEquivalents := fact "about two PLMNs of the list of equivalent PLMNs"
def registeredAmongThem := fact "about a cell for which the registered PLMN is one of the suitable PLMNs"
def refusedForGood := fact "refused by an authentication failure, IMSI unknown in HLR, illegal ME or illegal MS"

/-! ## The registered PLMN at switch-on and recovery -/

def registeredAvailable := fact "finding the registered PLMN or an equivalent one available"
def registeredStrongEnough := fact "finding the registered or equivalent PLMN with a signal at or above the threshold"
def registeredForbidden := fact "one whose registered PLMN is a forbidden PLMN"
def registeredWasForDisaster := fact "one last registered for disaster roaming services"
def registeredOffersDisaster := fact "finding an NG-RAN cell of the registered PLMN that offers disaster roaming for its determined PLMN"
def allowablePlmnAvailable := fact "finding an allowable PLMN available"
def usesAlternative := fact "using one of the alternatives to the return to the registered PLMN"
def homeAvailable := fact "finding the HPLMN or an EHPLMN available"
def homeStrongEnough := fact "finding the HPLMN or EHPLMN with a signal at or above the threshold"
def registeredAbortedBySor := fact "one whose registered PLMN is in the PLMNs where registration was aborted due to SOR"
def registeredInLspList := fact "one whose last registered PLMN is in the lower selection-priority list"
def eCallAsked := fact "asked by the upper layers to start an eCall"
def attemptsHomeInManual := fact "using the option to select its home PLMN in manual mode"
def keepsLooking := fact "using the option to continue looking for the registered PLMN"
def switchedOffOnCsg := fact "one that was switched off on a CSG of another PLMN than the registered one"

/-! ## The selection that goes on -/

def selectingPlmn := fact "selecting a PLMN"
def presentingPlmns := fact "presenting the available PLMNs to the user"
def inHomeStep := fact "searching for the HPLMN or an EHPLMN in automatic mode"
def inSelectorSteps := fact "searching for the PLMNs of the selectors in automatic mode"
def inOtherSteps := fact "searching for the PLMNs that are in no selector, or that offer disaster roaming"
def inUserReselection := fact "performing a user reselection"
def investigationScan := fact "performing the investigation scan"
def registrationImpossible := fact "unable to achieve registration on any PLMN"
def nothingAvailable := fact "finding no PLMN available and allowable"
def allowedRlosFound := fact "finding a PLMN that offers RLOS and that the RLOS allowed MCC list lets it access"
def allowablePlmnTried := fact "one that tried available and allowable PLMNs"
def disasterRoamingRefused := fact "refused because disaster roaming for the determined PLMN is not allowed"
def allowableOffersDisaster := fact "about an allowable PLMN with a cell that offers disaster roaming for the determined PLMN"
def onNgranCandidate := fact "about a candidate in NG-RAN"
def onEutranCandidate := fact "about a candidate in E-UTRAN"
def noNormalChoice := fact "finding only forbidden PLMNs, or no allowable one to select in steps i to v"
def registeredInDisaster := fact "one whose registered PLMN is the determined PLMN with disaster condition"
def disasterRoamingOffered := fact "told that some of these PLMNs offer disaster roaming to the subscribers of the registered PLMN"
def plmnAvailable := fact "about a PLMN that is available"
def compactPlmnAvailable := fact "about a GSM COMPACT PLMN that is available"

/-! ## Manual selection, CAG and CSG -/

def cagIdPresented := fact "presenting a CAG-ID"
def presentedWithoutCag := fact "presenting a PLMN without a list of CAG-IDs"
def cagSelectedByUser := fact "one whose user selected a CAG-ID with the PLMN"
def selectedCagAuthorized := fact "authorized for the CAG-ID that the user selected"
def nonCagCellIndicated := fact "one whose NAS indicated to select a non-CAG cell"
def technologyChosenByUser := fact "one whose user chose the access technology for the PLMN"
def technologiesHaveOrder := fact "given a priority order of the access technologies of the PLMN"
def registeringOnUserPlmn := fact "registering on the PLMN that the user just selected"
def registeringOnUserCsg := fact "registering on a CSG of the registered PLMN that the user just selected, in neither CSG list"
def registeringOnOtherCsg := fact "registering on a CSG of another PLMN that the user just selected"
def newPlmnEquivalent := fact "about a new PLMN that is declared equivalent by the registered one"
def sameDisasterInNewPlmn := fact "about a new PLMN that offers disaster roaming for the same PLMN with disaster condition"
def equivalentAvailable := fact "finding a PLMN available that the registered one declares equivalent"
def previousPlmnAvailable := fact "finding available the PLMN selected before the manual procedure"
def csgAvailable := fact "about a CSG that is available"
def csgsRestricted := fact "told by the HPLMN to show for the PLMN only the CSGs of the operator CSG list"
def csgInOperatorList := fact "about a CSG of the operator CSG list"
def csgInAllowedList := fact "about a CSG of the allowed CSG list"
def csgProvided := fact "providing a CSG to the user"
def csgInOtherPlmn := fact "about a CSG in a PLMN different from the registered one"
def csgOnUtran := fact "about a CSG that is also available on UTRAN"
def onRegisteredPlmnCsg := fact "on the CSG of the registered PLMN that the user selected"
def onOtherPlmnCsg := fact "on the CSG of another PLMN that the user selected"
def duplicatesAlreadyStored := fact "one whose selection follows another manual CSG selection, or one for ProSe, V2X or A2X"
def eutraDisabledByRegistration := fact "one whose E-UTRA capability was disabled by the registration on the CSG"
def eutraDisabledByService := fact "one whose E-UTRA capability was disabled by a service request on the CSG"
def selectionLeftCsg := fact "performing the PLMN selection that the user initiated on the CSG of another PLMN"

/-! ## Causes -/

def servingCellLost := occurs "loss of coverage of the current cell"
def betterCellFound := occurs "finding of a more suitable cell"
def registrationExcluded := occurs "LR response, such as illegal MS, that leaves only limited service"
def returnedToRegistered := occurs "selection of the registered PLMN or an equivalent one, at switch-on, recovery or end of SNPN mode"
def lrAccepted := occurs "acceptance of a location registration"
def otherLrFailure := occurs "failure of a location registration not specified for the states L2 and L3"
def lrNeeded := occurs "need of a location registration request"
def lrStarted := occurs "start of a location registration"
def noRegisteredPlmn := occurs "switch-on or recovery without a registered PLMN"
def registeredUnavailable := occurs "switch-on or recovery with the registered PLMN unavailable"
def registrationFails := occurs "failure of the registration on the registered or equivalent PLMN"
def registeredTooWeak := occurs "switch-on or recovery with the registered and equivalent PLMNs below the threshold"
def newPlmnAvailable := occurs "availability of a new PLMN that is allowable"
def reselectionAsked := occurs "request of the user for reselection and registration onto an available PLMN"
def manualModeEnds := occurs "exit from manual mode"
def attemptsExhausted := occurs "maximum number of unsuccessful location registration requests"
def laForbidden := occurs "information that a location area is forbidden"
def taForbidden := occurs "information that a tracking area is forbidden"
def registeredToEntry := occurs "successful registration to the PLMN, or the combination, stored in the entry"
def entryLeftLspList := occurs "removal of the combination from the lower selection-priority list"
def entryLostFeatures := occurs "unset SelectedSATFeature leaf of the combination"
def psProcedureSucceeds := occurs "success of a GPRS or EPS attach, area update or registration"
def ganLocationNotAllowed := occurs "Location not allowed in GAN mode"
def eutraReenabled := occurs "re-enabled E-UTRA capability at a PLMN selection, after its disabling because voice was not available"
def eutraDisabledNotAllowed := occurs "disabled E-UTRA capability because of cause #15 with E-UTRAN not allowed"
def satelliteNgranDisabledNotAllowed := occurs "disabled satellite NG-RAN capability because of cause #15 with satellite NG-RAN not allowed"
def satelliteEutranDisabledNotAllowed := occurs "disabled satellite E-UTRAN capability because of cause #15 with satellite E-UTRAN not allowed"
def n1DisabledForVoice := occurs "disabled N1 mode because IMS voice was not available"
def satelliteNgranDisabledForVoice := occurs "disabled satellite NG-RAN because IMS voice was not available"
def n1DisabledAfterCause27 := occurs "disabled N1 mode for 3GPP access after cause #27"
def nbIotDisabled := occurs "disabled NB-IoT capability because of cause #15 with NB-IoT not allowed"
def forbiddenAreaPeriod := occurs "end of the period, between 12 and 24 hours, of the lists of forbidden areas"
def voiceBackInEutran := occurs "indication that IMS voice is available in an E-UTRA cell of the PLMN"
def voiceBackInN1 := occurs "indication that IMS voice is available in N1 mode in the PLMN"
def voiceBackInSatelliteNgran := occurs "indication that IMS voice is available over satellite NG-RAN in the PLMN"
def voiceDomainChanges := occurs "change of the voice domain configuration that makes the disabling of E-UTRA unnecessary"
def usageChangesForN1 := occurs "change of the usage setting that makes the disabling of N1 mode unnecessary"
def usageChangesForSatelliteNgran := occurs "change of the usage setting that makes the disabling of satellite NG-RAN unnecessary"
def utilizationReceived := occurs "reception of access technology utilization control information"
def mobilityProcedureEnds := occurs "end of an attach, area update or registration procedure"
def detached := occurs "detach"
def deregisteredNow := occurs "de-registration"
def equivalentsDownloaded := occurs "download of a list of equivalent PLMNs"
def sharedCellReselected := occurs "reselection to a shared cell suitable for several PLMNs"
def coverageRecovered := occurs "recovery from lack of coverage"
def snpnModeEnds := occurs "end of the operation in SNPN access operation mode"
def noneStrongEnough := occurs "absence of any candidate with a signal at or above the threshold"
def allAttemptsFail := occurs "end of the attempts without a registration"
def rlosPlmnSelected := occurs "selection of a PLMN for access to RLOS"
def selectedForDisaster := occurs "selection of the combination for disaster roaming services"
def manualProcedureRuns := occurs "start of the manual network selection procedure"
def cagNameReceived := occurs "reception from AS of a human-readable network name for a CAG-ID and a PLMN ID"
def plmnSelectedByUser := occurs "selection of a PLMN by the user"
def selectedCagNotFound := occurs "no indication by AS of a cell with the PLMN and the CAG-ID that the user selected"
def automaticModeAsked := occurs "selection of automatic mode by the user"
def emergencyCallAsked := occurs "initiation of an emergency call by the user"
def rlosAsked := occurs "request of the user for access to RLOS"
def userSelectsNothing := occurs "manual procedure without a selection by the user"
def rlosPlmnSelectedByUser := occurs "selection by the user of a PLMN presented for access to RLOS"
def csgListAsked := occurs "request of the user to select a CSG"
def csgSelectedByUser := occurs "selection of a CSG by the user"
def csgRegistrationFails := occurs "failure of the registration on the selected CSG"
def csgCoverageLost := occurs "loss of the coverage of the selected CSG"
def csCallEnds := occurs "end of a CS call"
def automaticCsgAsked := occurs "selection of automatic CSG selection mode by the user"
def plmnSelectionAsked := occurs "initiation of a PLMN selection by the user"
def plmnSelectionCompleted := occurs "successful completion of a PLMN selection"
def periodicTimerExpires := occurs "expiry of the timer of the periodic attempts"
def steeringAsksAttempt := occurs "steering of roaming that asks to act as if timer T had expired"
def noHigherPriorityFound := occurs "periodic attempt without the HPLMN, an EHPLMN or a higher priority PLMN"
def bestIsCurrentOrEquivalent := occurs "periodic attempt whose best PLMN is the current one, or an equivalent one not aborted due to SOR"
def activatesPowerSaving := occurs "activation of power saving mode"
def activatesMico := occurs "activation of MICO mode"
def activatesUnavailability := occurs "activation of the unavailability period"
def deactivatesAccessStratum := occurs "deactivation of the access stratum due to discontinuous coverage"
def signalBelowThreshold := occurs "detection of a signal of the registered PLMN below the threshold"
def selectionAndRegistrationDone := occurs "successful PLMN selection and registration"
def normalServiceLost := occurs "inability to obtain normal service from a PLMN"
def investigationEnds := occurs "end of the investigation scan"
def emergencyAttemptFails := occurs "determination that the IMS emergency call cannot be completed in the combination"
def emergencyCallOver := occurs "determination that the emergency call is no longer needed, or its end"
def steeringRefresh := occurs "USAT REFRESH command of type Steering of Roaming"

/-! ## What such an event brings -/

def refreshHasList := fact "given by the REFRESH command a list of PLMN/access technology combinations"
def refreshHasCmci := fact "given by the REFRESH command an SOR-CMCI"
def foundHigherWithoutVoice := fact "one that found a higher prioritized PLMN not offering GSM voice service"

/-! ## Camping, service and registration -/

def bestCellReselection := performs "reselection onto the most suitable cell of the selected PLMN or SNPN"
def campsOnAnyNetwork := performs "attempt to camp on a cell irrespective of its PLMN or SNPN identity"
def entersLimitedService := performs "entry into the limited service state"
def otherServiceAttempt := performs "attempt at another service than emergency calls and access to RLOS"
def emergencyCallAttempt := performs "attempt to make an emergency call"
def rlosAccessAttempt := performs "attempt to access RLOS"
def suitableCellSearch := performs "attempt to camp on a suitable cell"
def acceptableCellSearch := performs "attempt to camp on an acceptable cell"
def entersECallInactive := performs "entry into the eCall inactive state"
def otherThanECall := performs "attempt at another service than an eCall over IMS or a test or reconfiguration call"
def testCall := performs "call to a non-emergency MSISDN or URI for test or terminal reconfiguration services"
def ctsFixedPartSearch := performs "attempt to find a CTS fixed part on which it is enrolled"
def ctsFixedPartSelection := performs "initial CTS fixed part selection"
def idleTreatment := performs "treatment of idle mode with suspend indication as idle mode"
def locationRegistration := performs "location registration"
def takesItselfAsRegistered := performs "consideration of itself as successfully registered on the PLMN"
def locationUpdating := performs "location updating"
def routingAreaUpdate := performs "routing area update"
def trackingAreaUpdate := performs "tracking area update"
def mobilityRegistration := performs "registration procedure for mobility and periodic registration update"
def takesAcceptingOperator := performs "consideration as registered PLMN of the operator that accepted the registration"
def takesCellAsOfPlmn := performs "consideration of the cell as belonging to the PLMN"
def takesCellAsOfSnpn := performs "consideration of the cell as belonging to the SNPN"
def takesAsHighQuality := performs "consideration of the cell as received with high quality signal"
def automaticProcedure := performs "automatic network selection mode procedure"
def manualProcedure := performs "manual network selection mode procedure"
def userReselectionProcedure := performs "user reselection procedure"
def registrationAttempt := performs "registration attempt on a PLMN"
def usesSelectionInformation := performs "use of PLMN selection information for the cell selection"
def takesServingAsSelected := performs "consideration of the PLMN of the serving cell as the selected PLMN"
def goesTo3gpp2 := performs "fall back to 3GPP2 mode"
def selectsCellForEmergency := performs "selection of the cell as a suitable or acceptable one for the emergency call"

/-! ## Lists -/

def sameplmnSearch := performs "search for a suitable cell in the same PLMN"
def choosesSamePlmnCell := performs "choice of the cell as the suitable one in the same PLMN"
def storesPlace := performs "storage of the current geographical location with the entry"
def storesDistance := performs "storage of an implementation specific distance value with the entry"
def takesEscapeAsForbidden := performs "consideration of the cell as part of a forbidden PLMN"
def otherPlmnForGan := performs "attempt to select another PLMN in GAN mode"
def storesRestrictions := performs "storage of the restrictions with the identity of the current PLMN"
def storesInNonVolatile := performs "storage of the restrictions in the non-volatile memory of the ME"
def providesRestrictions := performs "provision of the access technology restrictions to lower layers"
def restrictsRoutingArea := performs "application of the restriction of a location area to one of its routing areas"
def usesHplmnSelectorCodes := performs "use of the PLMN codes of the HPLMN Selector with Access Technology"
def lspSupport := performs "support of the lower selection-priority list"
def assumesAllTechnologies := performs "assumption that all supported access technologies apply to the entry"
def usesEntry := performs "use of the entry of the selector"
def selectionWithRegistration := performs "PLMN selection with registration"
def mintSupport := performs "support of MINT"
def mintEpsSupport := performs "support of MINT-EPS"
def renewsEquivalents := performs "replacement or deletion of the list of equivalent PLMNs"
def storesEquivalentsWithRegistered := performs "storage of the downloaded equivalent PLMNs together with the registered PLMN"
def treatsAsEquivalent := performs "treatment of the two PLMNs as equivalent for selection, reselection and handover"
def choosesPlmnOfCell := performs "choice of one of the suitable PLMNs of the shared cell"
def choosesOtherPlmnOfCell := performs "choice of another PLMN of the shared cell than the registered one"

/-! ## Switch-on and automatic mode -/

def registeredSelection := performs "selection of the registered PLMN or an equivalent PLMN"
def allTechnologiesSearch := performs "search with all access technologies of which the phone is capable"
def thresholdUse := performs "use of the signal thresholds stored in the USIM"
def homeRegistrationInstead := performs "registration to the home PLMN instead of a return to the registered PLMN"
def automaticProcedureInstead := performs "automatic procedure instead of a return to the registered PLMN"
def automaticAsECallOnly := performs "automatic selection as for a phone in eCall only mode"
def cpbcchSearch := performs "search for CPBCCH carriers"
def indicatesSelected := performs "indication of the selected PLMN"
def usesPreferredMode := performs "use of the user preferred PLMN selection operating mode"
def usesPreviousMode := performs "use of the PLMN selection mode used before switching off"
def homeSelectionInManual := performs "selection of the home PLMN instead of the manual procedure"
def followsCagRequirement := performs "application of requirement m of 4.4.3.1.1 for CAG"
def leavesManualMode := performs "exit from the manual mode"
def continuedSearchForRegistered := performs "continued search for the registered PLMN"
def otherTechnologiesSearch := performs "search for a PLMN of a selector in access technologies not associated with it"
def ranksCompactLowest := performs "assumption that GSM COMPACT is the lowest priority access technology"
def optimisesWithHplmnSelector := performs "optimisation of the search with the HPLMN Selector"
def startsUserReselection := performs "initiation of reselection and registration onto an available PLMN"
def appliesEquivalents := performs "application of the list of equivalent PLMNs to the user reselection"
def stopsSense := performs "stop of signal level enhanced network selection"
def repeatsSelection := performs "repetition of the network selection procedure"
def indicatesNoService := performs "indication of no service to the user"
def waitsForPlmn := performs "wait until a new PLMN is available"
def firstPlmnSelection := performs "new selection of the first available and allowable PLMN"
def indicatesRlosPlmn := performs "indication of the PLMN selected for access to RLOS"

/-! ## Manual mode, CAG and CSG -/

def indicatesAvailable := performs "indication to the user of whether PLMNs are available, with all supported access technologies"
def indicatesCompact := performs "indication to the user of the GSM COMPACT PLMN"
def indicatesNoVoice := performs "indication to the user that voice services are not supported in GSM COMPACT"
def indicatesSimInformation := performs "indication to the user of the additional information of the SIM on the PLMN"
def providesPlmnInformation := performs "provision on the SIM of additional information on the available PLMNs"
def indicatesListOfPlmn := performs "indication to the user of the list in which the PLMN is present"
def indicatesDisasterRoaming := performs "indication to the user that the PLMN supports disaster roaming services"
def indicatesCagAuthorized := performs "indication to the user of whether the CAG-ID is authorized"
def indicatesCagOnly := performs "indication to the user that the PLMN is only accessible via CAG cells"
def sendsCagName := performs "transfer of the human-readable name with the CAG-ID and the PLMN ID to the upper layer"
def normalServiceOnVplmn := performs "attempt to obtain normal service on a VPLMN"
def providesSelectedPlmn := performs "provision to AS of the selected PLMN ID"
def providesSelectedCag := performs "provision to AS of the selected CAG-ID"
def indicatesNonCagCell := performs "indication to AS to select a non-CAG cell"
def registrationOnSelected := performs "registration on the PLMN, and in a cell of the CAG-ID, that the user selected"
def usesChosenTechnology := performs "use of the access technology chosen by the user"
def usesHighestTechnology := performs "use of the highest priority access technology available for the PLMN"
def ignoresCagOnly := performs "disregard of the indication that the PLMN is only accessible via CAG cells"
def takesCagAsAuthorized := performs "consideration of the selected CAG-ID as authorized for this registration"
def manualSelection := performs "manual network selection"
def indicatesCagNotFound := performs "indication to the user that the PLMN and the CAG-ID cannot be found"
def campsOnAuthorizedCagCell := performs "camping on a CAG cell of the selected PLMN with an authorized CAG-ID"
def campsOnNonCagCell := performs "camping on a non-CAG cell of the selected PLMN"
def campsOnAcceptableCell := performs "camping on an acceptable cell after the selected CAG-ID was not found"
def registrationOnOtherPlmn := performs "automatic registration on another PLMN than the one that the user selected"
def keepsPreviousPlmn := performs "selection of the PLMN selected before the manual procedure"
def campsOnAnyAcceptable := performs "attempt to camp on any acceptable cell"
def registrationForRlos := performs "registration for access to RLOS on the selected PLMN"
def configuresCsgDisplay := performs "configuration of which CSGs of a PLMN are provided to the user"
def providesCsg := performs "provision to the user of the CSG"
def givesPlmnOfCsg := performs "provision to the user of the PLMN associated with the CSG"
def givesCsgLists := performs "indication to the user of whether the CSG is in the allowed or in the operator CSG list"
def givesOperatorCsgList := performs "indication to the user that the CSG is in the operator CSG list"
def csgSelection := performs "choice of one of the CSGs indicated"
def manualCsgSelection := performs "manual CSG selection"
def registrationOnCsg := performs "registration attempt on a cell of the CSG that the user selected"
def selectsPlmnOfCsg := performs "selection of the PLMN of the CSG"
def automaticCsgMode := performs "return to automatic CSG selection mode"
def changesPlmnMode := performs "change of the PLMN selection mode by a manual CSG selection"
def storesDuplicates := performs "storage of a duplicate of the registered PLMN and of the PLMN selection mode"
def restoresPlmnMode := performs "return to the stored PLMN selection mode"
def restoresRegistered := performs "use of the stored registered PLMN for further action"
def deletesStoredMode := performs "deletion of the stored PLMN selection mode"
def deletesStoredRegistered := performs "deletion of the stored registered PLMN"
def proceduresOfSwitchOn := performs "procedures of 4.4.3.1"

/-! ## Periodic attempts, the investigation scan and steering -/

def periodicHigherPriority := performs "periodic attempt to obtain service on a higher priority PLMN"
def periodicDisaster := performs "periodic attempt to obtain service on an allowable PLMN while in disaster roaming"
def periodicSense := performs "periodic attempt for signal level enhanced network selection"
def remainsOnCurrent := performs "stay on the current VPLMN"
def senseActions := performs "actions for signal level enhanced network selection"
def actionsOfT := performs "action for the expiry of timer T"
def leavesSelectedPlmn := performs "departure from the current selected PLMN"
def supportsInvestigation := performs "support of the investigation scan"
def performsInvestigation := performs "investigation, by the requirements for steps i to iii except a and b, of whether there is service from a higher prioritized home PLMN or PLMN of the selector on the SIM that offers no GSM voice"
def reusesSelectionInformation := performs "use in the investigation scan of the information of the PLMN selection already performed"
def returnsToRegistered := performs "return to the registered PLMN after the investigation scan"
def indicatesHigherPlmn := performs "indication to the user of the higher prioritized PLMN without GSM voice"
def selectsHigherPlmn := performs "selection of this higher prioritized PLMN without a request of the user"
def replacesOperatorEntries := performs "replacement of the highest priority entries of the operator controlled selector in the ME"
def replacesCmci := performs "replacement of the SOR-CMCI in the ME"
def usesSteeringInformation := performs "consideration of the new information in attempts to access a higher priority PLMN"
def periodicSearchNow := performs "attempt to obtain service on a higher priority PLMN as if timer T had expired"
def repeatsSteering := performs "repeated steering of roaming of the same phone"

/-! ## Deeds with a name of their own -/

/-- Deeds: the phone removes an entry from this list as a result of its access; disregards this list; applies the restrictions to this PLMN; supports the disabling of this capability for cause #15; postpones this periodic attempt; takes the cell as suitable, as acceptable. -/
def removesAfterAccess (list : String) : Act := { verb := "removes as a result of its access an entry from the list", name := list }
def disregards (list : String) : Act := { verb := "disregards for disaster roaming the list", name := list }
def appliesRestrictions (plmn : String) : Act := { verb := "applies the access technology restrictions to", name := plmn }
def supportsDisabling (capability : String) : Act := { verb := "supports the disabling of", name := capability }
def postpones (attempt : Act) : Act := { verb := "postpones", name := attempt.name }
def takenSuitable : Act := FiveG.NrIdle.kind (FiveG.NrIdle.takesAs FiveG.NrIdle.suitable 0)
def takenAcceptable : Act := FiveG.NrIdle.kind (FiveG.NrIdle.takesAs FiveG.NrIdle.acceptable 0)

end FiveG.NetworkSelection
