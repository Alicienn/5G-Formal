import FiveG.NrIdle.Reading

/-! What can happen to a phone that selects a network, as TS 23.122 sees it, and how to write it down.
Every rule about 23.122 reads its situations from this vocabulary, and the later slices add to it. The phone is the MS of the text; "The present document makes no distinction between MS and UE".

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

* A PLMN is its three octets, as in the messages of NAS: `[0x00, 0xf1, 0x10]` is MCC 001, MNC 01. Two PLMNs are the same when their octets are; the matching of annex A has rules of its own, in `HomeMatching.lean`, so write a PLMN found as it is in the lists that match it.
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

## Limited service, registration, SNPNs

The sections "Added" at the end of this file serve clauses 3.2 to 3.11, 4.5 to 4.9, 5, 6 and annexes A and B.

* **None of these acts changes what is remembered**, except as every fact and cause does: a fact holds until `ceases` or `switchedOn`, and a cause until the next one. In particular `addsTo temporarySnpns` does not make `presentInList` true, `startsSnpnMode` does not make `snpnMode` true, and `selectsSubscription` selects nothing for the acts below: say the new fact with `holds` or `ceases`.
* A fact that begins with "about" speaks of the thing that the next deeds concern, one list, one entry or one SNPN. Say `ceases` before the course turns to another one.
* `limitedBy "a"` to `limitedBy "m"` name the items of 3.5; say `inLimitedService` too.
* **SNPN selection is written in one act.** `selectsSnpn c`, `presentsSnpns c` and `considersSelected c` carry an `SnpnView`: the subscription selected and the others, the SNPNs available, the lists, and what was tried before. They read nothing said earlier, and `networksFound` and `meHolds` do not concern them. Write the view as it is at the moment of the choice, with in `tried` the SNPNs already attempted in this procedure.
* `holdsLocalizedEntry`, `decidesValidity`, and the acts that carry a timer, a matching of PLMN codes or an entry of the "CAG information list", are complete in themselves too.
* `performs snpnSelection` and `performs plmnSelection` are the two selection processes; `automaticSnpnProcedure`, `manualSnpnProcedure` and their counterparts for onboarding services are the procedures within the former.

## CSG lists, sidelink and steering of roaming

The sections "Added" on CSG lists and on steering of roaming serve clauses 3.1A to 3.1D and annex C, and each begins with its own conventions; the last one holds what later readings asked for. In short: none of their acts changes what is remembered, except as every fact and cause does; what an AMF, a UDM or an SOR-AF does for a phone is written on the node of this phone; `inFlow "C.3"` says which flow of annex C goes on; and `setsSteeringTimer` and `givesCmciRules` are complete in themselves.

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

/-- What an SNPN candidate is for the phone: allowable (`taken`) or not. `use`: `ordinary`, `localized` for an SNPN selected for localized services in SNPN, or `onboarding`. `lists`: the lists of forbidden SNPNs that hold it, among those that are associated with the selected PLMN subscription or the selected entry of the "list of subscriber data" where the text asks for this.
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
def attachIsEps := fact "one whose attach for emergency bearer services is an EPS attach"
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

/-! ## Added: SNPN selection (3.2, 4.9) -/

def n1DisabledSnpns := "SNPNs for which the N1 mode capability was disabled"
def noVoiceSnpns := "SNPNs where voice service was not possible in N1 mode"
def timerTj := "TJ"
def timerTk := "TK"
def snpnForbiddenTimer := "timer of the temporarily forbidden SNPNs, not shorter than 60 minutes"
/-- The six lists of forbidden SNPNs. -/
def snpnForbiddenLists : List String := [temporarySnpns, permanentSnpns, temporaryLocalized, permanentLocalized, temporaryOnboarding, permanentOnboarding]
def n1DisabledInSnpnAfterCause27 := occurs "disabling of N1 mode in an SNPN after cause #27"
def n1DisabledInSnpnForVoice := occurs "disabling of N1 mode in an SNPN because IMS voice was not available"
def subscriberEntriesUpdated := occurs "update of the entry of the list of subscriber data concerned"
def snpnModeStarts := occurs "start of the operation in SNPN access operation mode"
def snpnChosenByUser := occurs "selection of an SNPN by the user"
def maintainsSnpnCounters := fact "maintaining SNPN-specific attempt counters for 3GPP access"
def snpnCounterBetween := fact "with an SNPN-specific attempt counter greater than zero and less than the maximum"
def subscribedSnpnAvailable := fact "finding coverage of the subscribed SNPN of the selected entry of the list of subscriber data"
def registeringOnUserSnpn := fact "registering on the SNPN that the user selected"
def registeringOnUserOnboardingSnpn := fact "registering for onboarding services on the SNPN that the user selected"

/-! ## Added: areas without service, access control (3.2, 3.3, 3.4) -/

def cause12 := "#12"
def solsaExclusiveCell := fact "about a cell reserved for SoLSA exclusive access"
def hasLsaSubscription := fact "with a Localised Service Area subscription to the cell"
/-- The area is in the "forbidden location areas" or the "forbidden tracking areas for regional provision of service". For the list of 5GS, say `inRegionallyForbiddenArea`. -/
def regionalArea := fact "camped on a cell of an area of the forbidden location or tracking areas for regional provision of service"
def requestIsEmergency := fact "making the request for an emergency call, emergency bearer services or emergency services"
def requestIsRlos := fact "making the request for access to RLOS"
def campsNormallyOnExclusive := performs "normal camping on a cell reserved for SoLSA exclusive access"
def borderMechanism := performs "provision of a mechanism that limits the effect of repeated changes between registration areas"
def cmConnectionRequest := performs "initiation of the establishment of a CM connection"
def gprsServicesRequest := performs "request for GPRS services"
def fiveGsServicesRequest := performs "request for 5GS services"
def pagingAnswer := performs "response to paging"
def supportsEab := fact "supporting EAB"
def configuredForEab := fact "configured for EAB"
def supportsAcdc := fact "supporting ACDC"
def configuredForAcdc := fact "configured for ACDC"
def supportsOverridingEab := fact "supporting overriding EAB"
def configuredToOverrideEab := fact "configured to allow overriding EAB"
def specialAccessClass := fact "accessing the network with a special access class, 11 to 15"
def initiatesEmergencyCall := fact "initiating an emergency call"
def answersPaging := fact "responding to paging"
def startsMmtelVoice := fact "starting an MO MMTEL voice call"
def startsMmtelVideo := fact "starting an MO MMTEL video call"
def startsSmsOverIp := fact "starting an MO SMSoIP"
def restrictedPhones := fact "restricting the access of some phones"
def followsEab := performs "use of the EAB mechanism"
def followsAcdc := performs "use of the ACDC mechanism"
def followsOverridingEab := performs "use of the overriding EAB mechanism"
def commonRestriction := performs "restriction of the access of some phones by common access control"
def domainRestriction := performs "restriction of the access of some phones by domain specific access control"
def eabRestriction := performs "restriction of the access of the phones configured for EAB, in addition to common and domain specific access control"
def allowsPagingAnswer := performs "permission for restricted phones to respond to paging messages"
def allowsRegistration := performs "permission for restricted phones to perform location registrations"
def registrationRestriction := performs "restriction of the access for location registration of phones that may access the network for other purposes"
/-- Deed: this behaviour is configured for the phone in this place, the USIM or the ME. -/
def configuredIn (what place : String) : Act := { verb := "is configured", name := what, value := place }
def inUsimPlace := "in the USIM"
def inMePlace := "in the ME"
def eabConfiguration := "EAB"
def acdcConfiguration := "ACDC"
def overrideConfiguration := "overriding EAB"
def nasBehaviour := "NAS behaviour"
def parameterInBoth := fact "in possession of a parameter of the NAS behaviour both in the USIM and in the ME"
/-- For `follows`: which of the USIM and the ME has precedence for a parameter of the NAS behaviour that is in both. -/
def parameterPrecedence := "precedence between the USIM and the ME"

/-! ## Added: limited service state (3.5) -/

def cause74 := "#74"
def cause75 := "#75"
def epsNotAllowed := "EPS services not allowed"
def fiveGsNotAllowed := "5GS services not allowed"
def illegalUe := "illegal UE"
/-- Fact: the phone is in limited service state because of this item of the list of 3.5, by its letter. Say `inLimitedService` too. -/
def limitedBy (item : String) : Act := fact ("in limited service state due to item " ++ item ++ " of 3.5")
def severalEntries := fact "with two or more entries in the list of subscriber data"
/-- A SIM that an answer of the network has made invalid does not count. -/
def validSim := fact "in possession of a valid SIM"
def onCagCell := fact "camped on a CAG cell of the PLMN"
def onNonCagCell := fact "camped on a non-CAG cell of the PLMN"
def cellAsUserSelected := fact "on a cell with the CAG-ID, or without any, that the user manually selected"
def noEntryForPlmn := fact "without an entry for the PLMN in the CAG information list"
def selectedForDisasterRoaming := fact "one that selected the PLMN for disaster roaming"
def selectedPreviousDisaster := fact "one that determined the end of the disaster condition and selected the PLMN previously with disaster condition"
def roamingWaitRuns := fact "with the timer that precludes registration for disaster roaming running"
def returnWaitRuns := fact "with the timer that precludes registration in the PLMN previously with disaster condition running"
def enabledForSnpn := fact "enabled for SNPN"
def supportsPlmnAccess := fact "supporting access to a PLMN"
def noEmergencyPlmn := fact "finding no available PLMN that supports emergency services"
def emergencyPlmnFound := fact "finding an available PLMN that supports emergency services"
def noEmergencySnpn := fact "finding no available SNPN that supports emergency services"
def emergencySnpnFound := fact "finding an available SNPN that supports emergency services"
def startedModeForEmergency := fact "one that started operating in SNPN access operation mode to make an emergency call"
def stoppedModeForEmergency := fact "one that stopped operating in SNPN access operation mode to make an emergency call"
def changedModeForOnboarding := fact "one that started to operate in SNPN access operation mode for onboarding services in SNPN"
def changedModeForConfiguration := fact "one that stopped operating in SNPN access operation mode to be configured in a PLMN"
def wantsSnpnConfiguration := fact "in need of the configuration of SNPN subscription parameters"
def noPlmnForNormalService := fact "finding no available PLMN for normal services"
def noOnboardingSnpn := fact "finding no suitable SNPN for onboarding services in SNPN"
def hasDefaultCredentials := fact "configured with default UE credentials for primary authentication"
def hasPlmnCredentials := fact "configured with PLMN credentials in the USIM"
def supportsLocalizedServices := fact "supporting access to an SNPN providing access for localized services in SNPN"
def noSnpnAvailable := fact "finding no SNPN available"
def inNoSimState := fact "in the No SIM state of 4.9.4, without a selected SNPN"
def investigationInSim := fact "told by the SIM to search as 4.4.3.4 says"
def manualReselectionDone := fact "one that has performed a manual network reselection"
def cagStillAuthorized := fact "finding CAG-IDs of the other PLMN still authorized by their time validity information"
def needsSidelink := fact "in need of ProSe communications, V2X communication over PC5 or A2X communication over PC5"
def emergencyCallReleased := occurs "release of an emergency call"
def onboardingComplete := occurs "completion of the onboarding services in SNPN"
def snpnConfigurationComplete := occurs "completion of the configuration of SNPN subscription parameters in a PLMN via the user plane"
def localizedValidityMet := occurs "change from not met to met of the validity information of an SNPN or a GIN of the lists for localized services"
def cagBecomesAuthorized := occurs "change to authorized of a CAG-ID of a PLMN other than the current one, by its time validity information"
def takesSimInvalid := performs "consideration of the SIM as invalid"
def takesEntryInvalid := performs "consideration of the entry of the list of subscriber data as invalid"
def takesSimInvalidForNonGprs := performs "consideration of the SIM as invalid for non-GPRS services"
def searchAsAtSwitchOn := performs "search for available and allowable PLMNs in the manner of 4.4.3.1"
def searchAsInvestigation := performs "search for available and allowable PLMNs in the manner of 4.4.3.4"
def snpnSearchAsAtSwitchOn := performs "search for available and allowable SNPNs in the manner of 4.9.3.1"
def staysUnknown := performs "stay on the cell without making its presence known to the network"
def startsSnpnMode := performs "start of the operation in SNPN access operation mode over 3GPP access"
def stopsSnpnMode := performs "end of the operation in SNPN access operation mode over 3GPP access"
def campsOnEmergencySnpn := performs "attempt to camp on a cell of an SNPN that supports emergency services"
def campsOnEmergencyPlmn := performs "attempt to camp on a cell of a PLMN that supports emergency services"
def onboardingSelection := performs "SNPN selection for onboarding services in SNPN"
def proseCommunication := performs "ProSe communications"
def v2xCommunication := performs "V2X communication over PC5"
def a2xCommunication := performs "A2X communication over PC5"
def makesLrRequest := performs "location registration request"

/-! ## Added: CTS, CAG, SNPN and ProSe (3.6 to 3.9A) -/

def ctsCoverageLost := occurs "loss of CTS coverage"
def ctsC1Positive := fact "finding the C1_CTS criterion greater than zero"
def ctsC2Negative := fact "finding the C2_CTS criterion below zero"
def selectingCtsPart := fact "selecting a CTS fixed part"
def ctsPeriodicAttempt := performs "periodic attempt to select again a CTS fixed part"
def listensToCtsbch := performs "listening to the CTSBCH frequencies of all the fixed parts on which it is enrolled"
def ctsAttachment := performs "attachment to a CTS fixed part"
def takesNoCtsCoverage := performs "consideration of itself as no more under CTS coverage"
def supportsEnhancedCag := fact "supporting enhanced CAG information"
def usimListHasRange := fact "given by the USIM an allowed CAG list with a range of CAG-IDs"
def aboutUnauthorizedCag := fact "about a CAG-ID that the allowed CAG list does not authorize now"
def inEps := fact "in EPS"
def cagListProvisioned := occurs "provision of a CAG information list by the network"
def cagListChanges := occurs "change of the contents of the CAG information list"
def cagValidityChanges := occurs "start or end of the match between the current time and the time validity information of an entry of an allowed CAG list"
def plmnSelectedAutomatically := occurs "selection of a PLMN by the automatic network selection mode procedure"
def cagSupport := performs "support of CAG"
def enhancedCagSupport := performs "support of enhanced CAG information"
def storesCagInNonVolatile := performs "storage of the CAG information list in the non-volatile memory of the ME"
def replacesCagRange := performs "replacement of a range of CAG-IDs by the individual CAG-IDs that match it"
def providesCagList := performs "provision to AS of the CAG information list"
def providesUnauthorizedCag := performs "provision to AS of the CAG-ID in the CAG information list"
def appliesCagOnly := performs "application of the indication that it is only allowed to access 5GS via CAG cells"
def givesCagToPhone := performs "provision to the phone of a CAG information list"
def preconfiguresCag := performs "pre-configuration of a CAG information list in the USIM"
def preconfiguresCagRange := performs "use of a range of CAG-IDs in the allowed CAG list for the HPLMN or an EHPLMN, in the USIM"
def automaticCagSelection := performs "automatic CAG selection as part of 4.4.3.1.1"
def manualCagSelection := performs "manual CAG selection as part of 4.4.3.1.2"
/-- An entry of a "CAG information list". `plmn`: it has a PLMN ID. `allowed`: how many CAG-IDs its "Allowed CAG list" holds, if the list is there. `periods`: for each CAG-ID with time validity information, how many time periods this has. `cagOnly`: the indication that the phone is only allowed to access 5GS via CAG cells. `enhanced`: the phone supports enhanced CAG information.
From: 23.122 3.8 -/
structure CagListEntry where
  plmn : Bool := true
  allowed : Option Nat := none
  periods : List Nat := []
  cagOnly : Bool := false
  enhanced : Bool := false
deriving DecidableEq
instance : Packs CagListEntry where
  pack c := join [pack c.plmn, pack c.allowed, pack c.periods, pack c.cagOnly, pack c.enhanced]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
/-- Deed: the network provisions the phone with this entry in the "CAG information list". -/
def givesCagEntry (e : CagListEntry) : Act := { verb := "provides the entry of the CAG information list", about := pack e }
def snpnEnabling := performs "support of SNPN, being enabled for it"
def snpnModeOperation := performs "operation in SNPN access operation mode over 3GPP access"
def onboardingSupport := performs "support of onboarding services in SNPN"
def credentialsHolderSupport := performs "support of access to an SNPN using credentials from a credentials holder"
def localizedSupport := performs "support of access to an SNPN providing access for localized services in SNPN"
def equivalentSnpnSupport := performs "support of equivalent SNPNs"
def ownIdentityForSnpn := fact "configured with a subscriber identifier and credentials for the SNPN"
def snpnIsEquivalent := fact "about an SNPN that is equivalent to the registered or selected one"
def snpnTakesCredentials := fact "about an SNPN that supports access using credentials from a credentials holder"
def onboardingAllowedThere := fact "about an SNPN that indicates that onboarding is allowed"
def matchesOnboardingInformation := fact "about an SNPN that matches the onboarding SNPN selection information"
def hasOnboardingInformation := fact "pre-configured with onboarding SNPN selection information"
def chosenByLocalizedBullet := fact "about an SNPN selected according to bullet a0) of 4.9.3.1.1 or 4.9.3.2.1"
def snpnSelectedByUser := fact "about an SNPN that the user manually selected"
def snpnValidityMet := fact "finding the validity information of the SNPN met"
def ginValidityMet := fact "finding the validity information of a GIN broadcast by the SNPN met"
def needsOnboarding := fact "in need of access to an SNPN for onboarding services in SNPN"
def snpnChoice := performs "selection of the SNPN"
def onboardingChoice := performs "selection of the SNPN for onboarding services in SNPN"
def takesAsLocalizedSelection := performs "consideration of the SNPN as an SNPN selected for localized services in SNPN"
def needsSnpnForProse := fact "enabled for SNPN, supporting ProSe communications and in need of SNPN selection for them"
def followsProseSelection := fact "one whose SNPN selection follows another SNPN selection due to ProSe communications"
def advertisedByNrCell := fact "about an SNPN advertised by the NR cell in the radio resources provisioned for ProSe communications"
def providesProseResources := fact "about an SNPN that provides radio resources for 5G ProSe communications over NR PC5"
def authorizedForProse := fact "about an SNPN authorized for 5G ProSe communications over PC5"
def layer2RemoteUe := fact "acting as a 5G ProSe layer-2 remote UE"
def snpnOfRelay := fact "about an SNPN advertised by its 5G ProSe layer-2 UE-to-network relay UE"
def snpnAllowable := fact "about an allowable SNPN"
def noVoiceInN1There := fact "about an SNPN in the list of those where voice service was not possible in N1 mode"
def n1DisabledThere := fact "about an SNPN in the list of those for which the N1 mode capability was disabled after cause #27"
def failedThere := fact "about an SNPN on which it has failed to register"
def proseSnpnFound := fact "finding an SNPN that meets the conditions for ProSe communications"
def onProseSnpn := fact "on the SNPN selected for ProSe communications"
def refusedForProse := fact "refused by the SNPN with temporarily or permanently not authorized for this SNPN, or 5GS services not allowed"
def failedForOtherCause := fact "refused by the SNPN with another cause than these three"
def failureUpdatesList := fact "handling a failure that requires updating a list of forbidden SNPNs"
def commonProseResources := fact "about an SNPN that provides common radio resources needed for ProSe communications"
def proseSnpnCoverageLost := fact "no longer in the coverage of the SNPN selected for ProSe communications"
def noSuitableProseCell := fact "unable to find a suitable cell on the SNPN selected for ProSe communications"
def proseInLimitedService := fact "performing ProSe communications in limited service state"
def switchedOffOnProse := fact "one that was switched off while on the SNPN selected for ProSe communications"
def selectionLeftProse := fact "performing the SNPN selection that the user initiated on the SNPN selected for ProSe communications"
def snpnSelectionAsked := occurs "initiation of an SNPN selection by the user"
def snpnRegistered := occurs "successful registration to the selected SNPN"
def proseEnds := occurs "end of the need for ProSe communications"
def proseSelectionStarts := occurs "start of the SNPN selection due to ProSe communications"
def storesSnpnDuplicates := performs "storage of a duplicate of the registered SNPN and of the SNPN selection mode"
def entersAutomaticSnpnMode := performs "entry into the automatic mode of SNPN selection"
def proseSnpnChoice := performs "choice of the SNPN for ProSe communications"
def registersOnProseSnpn := performs "attempt to register on the SNPN chosen for ProSe communications"
def restoresSnpnMode := performs "return to the stored SNPN selection mode"
def restoresSnpn := performs "use of the stored registered SNPN for further action"
def updatesForbiddenSnpns := performs "update of the appropriate list of forbidden SNPNs"
def remembersFailedSnpn := performs "memory of the SNPN as one on which it has failed to register"
def deletesStoredSnpnMode := performs "deletion of the stored SNPN selection mode"
def deletesStoredSnpn := performs "deletion of the stored registered SNPN"
def snpnProceduresOfSwitchOn := performs "procedures of 4.9.3.1"
/-- Ways, for `goesOnWith`, in which the phone goes on when it cannot use the SNPN selected for ProSe communications as intended: ProSe communications on it, or on another refusing SNPN of the cell, in limited service state; the return to the stored mode and registered SNPN; a new choice; ProSe procedures to use provisioned radio resources. `noWay` of 38.304: none of them. -/
def limitedProse := "ProSe communications in limited service state"
def returnToStored := "return to the stored SNPN selection mode and registered SNPN"
def newProseChoice := "new choice of an SNPN for ProSe communications"
def provisionedProse := "ProSe communications procedures to use provisioned radio resources"
def proseChoiceFails := occurs "absence of any SNPN that meets the conditions for ProSe communications"
def refusedElsewhereForProse := fact "finding an SNPN of the cell for ProSe communications on which its registration has previously failed with one of these three causes"

/-! ## Added: disaster roaming and signal level enhanced network selection (3.10, 3.11) -/

def disasterEnabledItem := "indication of whether disaster roaming is enabled in the UE"
def disasterApplicability := "indication of applicability of the lists of PLMN(s) to be used in disaster condition provided by a VPLMN"
def disasterPlmnsOfHome := "list of PLMN(s) to be used in disaster condition, provided by the HPLMN"
def disasterPlmnsOfVplmn := "list of PLMN(s) to be used in disaster condition, provided by a VPLMN"
def epsDisasterEnabledItem := "indication of whether disaster roaming in EPS is enabled in the UE"
/-- What the network provides to a phone for disaster roaming, in 5GS and in EPS. The wait ranges are `roamingWaitRange` and `waitRange` of 24.501. -/
def disasterItems : List String := [disasterEnabledItem, disasterApplicability, disasterPlmnsOfHome, disasterPlmnsOfVplmn, FiveG.Nas.roamingWaitRange, FiveG.Nas.waitRange]
def epsDisasterItems : List String := [epsDisasterEnabledItem, disasterPlmnsOfHome, disasterPlmnsOfVplmn, FiveG.Nas.roamingWaitRange, FiveG.Nas.waitRange]
/-- Deeds: the network provides this to the phone; it is pre-configured in the USIM. Deeds: the phone stores this, received from the network, in the non-volatile memory of the ME (`storesProviderWith` says whether a list keeps the identity of the PLMN that sent it); stores it from the USIM into this memory, with the SUPI of the USIM. -/
def givesToPhone (item : String) : Act := { verb := "provides to the phone", name := item }
def isInUsim (item : String) : Act := { verb := "is pre-configured in the USIM with", name := item }
def storesInMe (item : String) : Act := { verb := "stores in the non-volatile memory of the ME", name := item }
def storesFromUsim (item : String) : Act := { verb := "stores from the USIM into the non-volatile memory of the ME", name := item }
/-- Deed: the phone stores, together with this list received from the network, the identity of the PLMN that sent it. -/
def storesProviderWith (item : String) : Act := { verb := "stores with it the identity of the PLMN that provided", name := item }
/-- Cause: a USAT REFRESH command indicates that this has been updated in the USIM. -/
def usimUpdated (item : String) : Act := { verb := "receives a USAT REFRESH command for the updated", name := item }
def duringSuccessfulRegistration := fact "about a phone in a successful registration procedure"
def duringConfigurationUpdate := fact "about a phone in a generic UE configuration update procedure"
def duringParametersUpdate := fact "about a phone in a UE parameters update procedure"
def duringNetworkDeregistration := fact "about a phone in a network initiated de-registration procedure"
def duringFailedRegistration := fact "about a phone in an unsuccessful registration procedure"
def duringFailedService := fact "about a phone in an unsuccessful service request procedure"
def duringEpsMobility := fact "about a phone in an attach or tracking area updating procedure"
def phoneSupportsMint := fact "about a phone that supports MINT"
def phoneSupportsMintEps := fact "about a phone that supports MINT-EPS"
def itemInUsim := fact "in possession of this information in the USIM"
def itemNotInMe := fact "without this information in the non-volatile memory of the ME"
def supiDiffers := fact "using a USIM whose SUPI does not match the one stored together with this information"
def inEpsDisaster := fact "using or about to use disaster roaming in EPS"
def cagCellOfDisasterPlmn := fact "about a CAG cell for a PLMN that provides disaster roaming services, with a CAG-ID that its allowed CAG list authorizes"
def csgCellOfDisasterPlmn := fact "about a CSG cell of a PLMN that provides disaster roaming services, with a CSG identity of its Allowed CSG list or Operator CSG List"
def nationalRoaming := fact "in 5G-only national roaming access to a VPLMN"
def inDisasterArea := fact "in the area where a disaster condition applies"
def usimInsertion := occurs "insertion of a USIM"
def disasterItemReceived := occurs "reception from the network of this information about disaster roaming"
def disasterPlmnSelected := occurs "selection of a PLMN for disaster roaming"
def returnPlmnSelected := occurs "selection of the PLMN previously with disaster condition, once the end of this condition is determined"
def roamingRangeStored := fact "in possession of a disaster roaming wait range in the ME"
def returnRangeStored := fact "in possession of a disaster return wait range in the ME, provided by the PLMN providing disaster roaming services or by the selected PLMN"
def identityForRoaming := fact "configured with access identity 1, 2, 12, 13 or 14, valid in the selected PLMN"
def identityForReturn := fact "configured with access identity 1, 2, 11, 12, 13, 14 or 15, valid in the selected PLMN"
def allowedClass11To15 := fact "allowed to access the network with access class 11 to 15"
def stillOnSelected := fact "still camped on the selected PLMN"
def roamingWaitTimer := "timer drawn from the disaster roaming wait range"
def returnWaitTimer := "timer drawn from the disaster return wait range"
def emergencyPdnReleased := occurs "release of the PDN connection for emergency bearer services"
def disasterRoaming := performs "disaster roaming"
def epsDisasterRoaming := performs "disaster roaming in EPS"
def mintUse := performs "use of MINT"
def accessOnCagForDisaster := performs "attempt to access the PLMN on the CAG cell for disaster roaming services"
def accessOnCsgForDisaster := performs "access to the CSG cell for disaster roaming services"
def epsServiceInDisaster := performs "connectivity service in EPS from the VPLMN of its 5G-only national roaming"
def waitedRegistration := performs "initiation of the registration or attach that the wait timer held back"
def stopsWaitTimer := performs "stop of the wait timer"
def determinesDisasterEnd := performs "determination that the disaster condition has ended"
def registeredElsewhereNon3gpp := occurs "successful registration over non-3GPP access on a PLMN"
def epdgConnected := occurs "successful establishment of a PDN connection via an ePDG connected to EPC"
def registeredOnAllowable := occurs "successful registration with an allowable PLMN"
def cellWithoutDisaster := occurs "camping on a cell of the selected PLMN that broadcasts neither the disaster related indication nor a list with the determined PLMN with disaster condition"
def mobilityOrServiceRequest := fact "performing a mobility registration update, a tracking area update or a service request, or being de-registered or detached by the network"
def normalRegistrationResult := occurs "end of a registration procedure for mobility registration update that leaves it registered for normal services"
def onAllowablePlmn := fact "on an allowable PLMN"
def scanFindsPlmnIn5gs := occurs "periodic scan that finds available a PLMN providing service in 5GS"
def changeToN1 := occurs "successful intersystem change to N1 mode"
/-- The wait time that the phone draws, in seconds, from a range with a minimum and a maximum wait time.
From: 23.122 3.10.2, 23.122 3.10.3 -/
structure WaitDraw where
  minimum : Nat
  maximum : Nat
  drawn : Nat
deriving DecidableEq
instance : Packs WaitDraw where
  pack w := join [pack w.minimum, pack w.maximum, pack w.drawn]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
/-- Deed: the phone sets its disaster wait timer to this time. -/
def drawsWait (w : WaitDraw) : Act := { verb := "sets the disaster wait timer to the random number", about := pack w }
def waitExpires := occurs "expiry of the wait timer"
def returnWithoutWait := occurs "selection of the PLMN previously with disaster condition without a start of the timer"
def waitExpiredInEmergency := fact "one whose wait timer expired during an emergency PDU session or PDN connection"
def emergencyConnectionThere := fact "with a PDU session for emergency services or a PDN connection for emergency bearer services"
def supportsIotTechnology := fact "supporting NB-IoT, GERAN EC-GSM-IoT, Category M1 or Category M2 of E-UTRA"
def supportsThresholds := fact "supporting the Operator controlled signal threshold per access technology"
def senseInMe := fact "configured in the ME, as 24.368 says, for using signal level enhanced network selection"
def senseInUsim := fact "configured in the USIM, as 31.102 says, for using signal level enhanced network selection"
def thresholdsInUsim := fact "in possession of the Operator controlled signal threshold per access technology in the USIM"
def refreshedThresholds := fact "one whose USIM thresholds were updated, as a USAT REFRESH command indicated"
def aboutListedTechnology := fact "about an allowable PLMN in an access technology for which a threshold is configured"
def senseUse := performs "use of signal level enhanced network selection"
def usesNewThresholds := performs "use of the updated thresholds for the PLMN selection"
def appliesThreshold := performs "application of the threshold of the access technology to the PLMN"
def senseSupportOfOperator := performs "support of signal level enhanced network selection"
def configuresThresholds := performs "configuration in the USIM of the Operator controlled signal threshold per access technology"
def steersThresholds := performs "update by steering of roaming information, or provision over the control plane steering of roaming, of the Operator controlled signal threshold per access technology"
/-- An SNPN as a phone finds it. `snpn`: its SNPN identity, PLMN ID and NID. `holder`: it broadcasts the indication that access using credentials from a credentials holder is supported. `gins`: the GINs that it broadcasts. `open_`: it broadcasts the indication that it allows registration attempts from phones that are not explicitly configured to select it.
From: 23.122 4.9.3.1.1, 23.122 4.9.3.1.2, 23.122 4.9.3.2.1 -/
structure SnpnOffer where
  snpn : Octets
  holder : Bool := false
  gins : List Nat := []
  open_ : Bool := false
deriving DecidableEq
/-- An entry of the "list of subscriber data" as far as the selection uses it, or the PLMN subscription with its SNPN selection parameters, which has no subscribed SNPN. `user` and `byHolder`: the user controlled and the credentials holder controlled prioritized list of preferred SNPNs; `gins`: that of GINs; `localized` and `localizedGins`: those for access for localized services in SNPN, each entry with whether its validity information is met.
From: 23.122 4.9.3.0 -/
structure SnpnSubscription where
  subscribed : Option Octets := none
  user : List Octets := []
  byHolder : List Octets := []
  gins : List Nat := []
  localized : List (Octets × Bool) := []
  localizedGins : List (Nat × Bool) := []
deriving DecidableEq
/-- What counts when an SNPN is chosen or presented. `selected`: the entry or PLMN subscription selected; `others`: the others of the phone. `credentials`, `localizedUse`: it supports access using credentials from a credentials holder, and access to an SNPN providing access for localized services; `enabled`: the latter is enabled. `offers`: the SNPNs available. `listed`: the SNPNs in the lists of forbidden SNPNs, and in those where N1 mode is disabled or without voice, that are associated with the selection. `registered`, `equivalents`: the SNPN with which it was last registered, and its equivalents; `byLocalized`: the former was selected as result of an entry for localized services, with whether the validity information of this entry is still met. `previous`: the SNPN selected before the user reselection. `tried`: those already tried in this procedure.
From: none, it is what the events said before the choice -/
structure SnpnView where
  selected : SnpnSubscription := {}
  others : List SnpnSubscription := []
  credentials : Bool := false
  localizedUse : Bool := false
  enabled : Bool := false
  offers : List SnpnOffer := []
  listed : List (String × Octets) := []
  registered : Option Octets := none
  equivalents : List Octets := []
  byLocalized : Option Bool := none
  previous : Option Octets := none
  tried : List Octets := []
deriving DecidableEq
/-- The phone selects an SNPN in automatic mode, for the procedure of 4.9.3.1.1 or, if `reselection`, for the user reselection of 4.9.3.2.1.
From: 23.122 4.9.3.1.1, 23.122 4.9.3.2.1 -/
structure SnpnChoice where
  view : SnpnView
  reselection : Bool := false
  chosen : Octets
deriving DecidableEq
/-- The SNPNs that the phone indicates to the user, in this order.
From: 23.122 4.9.3.1.2 -/
structure SnpnPresentation where
  view : SnpnView
  shown : List Octets
deriving DecidableEq
/-- The entry of the "list of subscriber data", or the PLMN subscription, that is considered as selected for the registration on the SNPN that the user selected.
From: 23.122 4.9.3.1.2 -/
structure SnpnCredentials where
  view : SnpnView
  chosen : Octets
  used : SnpnSubscription
deriving DecidableEq
/-- An entry of a list of preferred SNPNs or GINs for access for localized services in SNPN. `named`: it has its SNPN identity or GIN. `periods`: the number of time periods of its time validity information, if this is there. `places`: the number of location information in its location validity information, if this is there. `assistance`: it has location assistance information.
From: 23.122 4.9.3.0 -/
structure LocalizedEntry where
  named : Bool := true
  periods : Option Nat := none
  places : Option Nat := none
  assistance : Bool := false
deriving DecidableEq
/-- The phone decides whether validity information is met. `periods`: the time periods, from and to; `places`: the locations, if the location validity information is there; `here`: those that match the current location of the phone.
From: 23.122 4.9.3.0 -/
structure ValidityReading where
  periods : List (Nat × Nat)
  now : Nat
  places : Option (List Nat) := none
  here : List Nat := []
  met : Bool
deriving DecidableEq
instance : Packs SnpnOffer where
  pack c := join [pack c.snpn, pack c.holder, pack c.gins, pack c.open_]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs SnpnSubscription where
  pack c := join [pack c.subscribed, pack c.user, pack c.byHolder, pack c.gins, pack c.localized, pack c.localizedGins]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
instance : Packs SnpnView where
  pack c := join [pack c.selected, pack c.others, pack c.credentials, pack c.localizedUse, pack c.enabled, pack c.offers, pack c.listed, pack c.registered, pack c.equivalents, pack c.byLocalized, pack c.previous, pack c.tried]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11⟩
instance : Packs SnpnChoice where
  pack c := join [pack c.view, pack c.reselection, pack c.chosen]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs SnpnPresentation where
  pack c := join [pack c.view, pack c.shown]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
instance : Packs SnpnCredentials where
  pack c := join [pack c.view, pack c.chosen, pack c.used]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩
instance : Packs LocalizedEntry where
  pack c := join [pack c.named, pack c.periods, pack c.places, pack c.assistance]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
instance : Packs ValidityReading where
  pack c := join [pack c.periods, pack c.now, pack c.places, pack c.here, pack c.met]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
/-- Deeds that carry all that they need: the phone selects an SNPN in automatic mode, indicates SNPNs to the user, considers a subscription as selected, holds an entry for localized services, decides whether validity information is met. -/
def selectsSnpn (c : SnpnChoice) : Act := { verb := "selects the SNPN", about := pack c }
def presentsSnpns (c : SnpnPresentation) : Act := { verb := "indicates to the user the SNPNs", about := pack c }
def considersSelected (c : SnpnCredentials) : Act := { verb := "considers as selected for the SNPN the subscription", about := pack c }
def holdsLocalizedEntry (c : LocalizedEntry) : Act := { verb := "holds the entry for localized services in SNPN", about := pack c }
def decidesValidity (c : ValidityReading) : Act := { verb := "decides whether the validity information is met", about := pack c }
/-- Deeds: an entry of the "list of subscriber data" in the ME, or the ME for the PLMN subscription of the USIM, holds this. -/
def entryHolds (item : String) : Act := { verb := "holds in the entry of the list of subscriber data", name := item }
def forSubscriptionHolds (item : String) : Act := { verb := "holds in the ME for the PLMN subscription", name := item }
def subscriberIdentifier := "subscriber identifier: a SUPI of the format network specific identifier or IMSI"
def snpnCredentials := "credentials"
def mskIndication := "indication to use MSK for the derivation of KAUSF"
def routingIndicator := "routing indicator"
def protectionScheme := "protection scheme identifier"
def homeKeyAndIdentifier := "home network public key and its identifier"
def subscribedIdentity := "SNPN identity of the subscribed SNPN"
def accessControlConfiguration := "unified access control configuration, with the access identities"
def urspRules := "sets of pre-configured URSP rules, each for one SNPN or the HPLMN"
def defaultNssai := "default configured NSSAI"
def selectionParameters := "SNPN selection parameters: the user controlled and the credentials holder controlled prioritized lists of preferred SNPNs, and the prioritized list of GINs"
def localizedParameters := "SNPN selection parameters for access for localized services in SNPN: the lists of preferred SNPNs and of preferred GINs"
def steeringExpected := "indication to expect to receive the steering of roaming information due to initial registration in a non-subscribed SNPN"
def warningsSubscribed := "indication of whether to ignore all warning messages in the subscribed SNPN or an equivalent one"
def warningsOthers := "indication of whether to ignore all warning messages in a non-subscribed SNPN or an equivalent one"
/-- Deed: the phone applies this configured access identity of the entry in the SNPN. -/
def appliesAccessIdentity (identity : Nat) : Act := { verb := "applies the access identity", value := toString identity }
/-- Deeds on the lists of forbidden areas and SNPNs that belong to an SNPN, to an entry of the "list of subscriber data" or to the PLMN subscription. `maintainsOnePer` such a unit; use of those associated with the selected SNPN and entry or subscription; deletion of the list associated with the SNPN selected before, of the oldest list, of all of them, and of the one associated with this SNPN, entry or subscription. -/
def maintainsOnePer (unit list : String) : Act := { verb := "maintains one list per unit", name := list, value := unit }
def perSnpn := "SNPN"
def perEntry := "entry of the list of subscriber data"
def perPlmnSubscription := "PLMN subscription"
def usesListOfSelected (list : String) : Act := { verb := "uses the one associated with the selection, of the lists", name := list }
def deletesListOfPrevious (list : String) : Act := { verb := "deletes, at the selection of a new SNPN, the one of the previous selection, of the lists", name := list }
def deletesOldest (list : String) : Act := { verb := "deletes the oldest of the lists", name := list }
def deletesAllOf (list : String) : Act := { verb := "deletes all the lists", name := list }
def deletesListOf (list : String) : Act := { verb := "deletes the one concerned, of the lists", name := list }
def akaForSubscribed := fact "about an entry whose subscribed SNPN uses EAP-AKA prime or 5G AKA"
def schemeNotNull := fact "about an entry with a protection scheme identifier that is not set to null-scheme"
def hasPlmnSubscription := fact "in possession of a USIM with a PLMN subscription"
def inSubscribedSnpn := fact "in the subscribed SNPN"
def subscribedMcc999 := fact "one whose subscribed SNPN has the MCC 999"
def sameCountryAsSubscribed := fact "in a non-subscribed SNPN of the same country as the subscribed SNPN"
def equivalentToSubscribed := fact "in an SNPN equivalent to the subscribed SNPN"
def supportsOnboarding := fact "supporting onboarding services in SNPN"
def holdsDefaultCredentials := performs "pre-configuration with default UE credentials for primary authentication"
def holdsOnboardingInformation := performs "pre-configuration with onboarding SNPN selection information"
def newSnpnSelected := occurs "selection of a new SNPN"
def tooManyLists := fact "with more lists to be kept than it supports"
def snpnOfEntryUpdated := fact "about a list of the SNPN that the updated entry identifies as subscribed SNPN"
def listOfUpdatedEntry := fact "about a list associated with the updated entry"
def listOfPlmnSubscription := fact "about a list associated with the PLMN subscription"
def attemptInManual := fact "one whose user manually selected the SNPN after it was listed"
def entryIdentifiesSnpn := fact "about an SNPN that the updated entry identifies as subscribed SNPN"
def entryIsSelected := fact "about the selected entry of the list of subscriber data"
def plmnSubscriptionSelected := fact "with the PLMN subscription selected"
def snpnCounterBelowMaximum := fact "with an SNPN-specific attempt counter for the SNPN less than the maximum"
def leftTemporaryList := occurs "removal of an SNPN from a list of temporarily forbidden SNPNs"
def localizedValidityOfListed := fact "about a listed SNPN for localized services whose validity information changes from not met to met"
def snpnSearchOutsideNgran := performs "search for an SNPN in another access technology than NG-RAN"
def indicatesSnpnsOfCell := performs "indication to NAS of the SNPN identities for which the shared cell is suitable"
def selectsSubscription := performs "selection of an entry of the list of subscriber data or of the PLMN subscription for the automatic SNPN selection"
def entryInList := fact "with at least one entry in the list of subscriber data"
def parametersOfPlmnSubscription := fact "provisioned with the SNPN selection parameters associated with the PLMN subscription"
def selectingSnpnAutomatically := fact "selecting an SNPN in automatic mode"
def noRegisteredSnpn := occurs "absence of a registered SNPN"
def automaticOnboardingMode := fact "in automatic SNPN selection mode for onboarding services in SNPN"
def manualOnboardingMode := fact "in manual SNPN selection mode for onboarding services in SNPN"
def automaticOnboardingProcedure := performs "Automatic SNPN selection mode procedure for onboarding services in SNPN"
def manualOnboardingProcedure := performs "Manual SNPN selection mode procedure for onboarding services in SNPN"
def previousOnboardingMode := performs "use of the SNPN selection mode for onboarding services in SNPN that was used before switching off"
def snpnSelected := fact "one that has selected an SNPN and is not registered on it"
def forUserReselection := fact "one that performs the user reselection"
def isPreviousSnpn := fact "on the previously selected SNPN"
def registersWithSubscription := performs "attempt of registration on the selected SNPN, with the subscriber identifier and credentials of the selected entry of the list of subscriber data or, if the PLMN subscription is selected, of the USIM"
def noLocalizedSnpn := fact "unable to select an SNPN for access for localized services in SNPN"
def localizedEntryStillMet := fact "with an entry of the lists for localized services of the selected subscription whose validity information is still met"
def localizedReattempt := performs "new attempt to perform the SNPN selection for access for localized services in SNPN"
def reattemptedBefore := fact "one that has made such a new attempt before"
def noSnpnOfList := fact "finding no SNPN that is available, allowable and has its SNPN identity in an entry of the list of subscriber data"
def newSnpnOfList := occurs "availability of a new SNPN that is allowable and has its SNPN identity in an entry of the list of subscriber data"
def waitsForSnpns := fact "waiting for such an SNPN"
def waitsForSnpn := performs "wait for a new available and allowable SNPN of the list of subscriber data"
def repeatsSnpnProcedure := performs "repetition of the automatic SNPN selection mode procedure"
def snpnsOfListFailed := fact "one that found such SNPNs, on which an LR failure made registration unsuccessful"
def selectsFailedSnpnAgain := performs "selection again of one of the SNPNs on which registration failed"
def leftSnpnList := occurs "removal of an SNPN from a list of temporarily or permanently forbidden SNPNs"
def leftLocalizedList := occurs "removal of an SNPN from a list of temporarily or permanently forbidden SNPNs for access for localized services in SNPN"
def listLeftInEmergency := fact "one that had an SNPN removed from such a list while it had an emergency PDU session"
def indicatesSnpnListed := performs "indication to the user of whether an available SNPN is in a list of temporarily or permanently forbidden SNPNs"
def indicatesLocalizedListed := performs "indication to the user of whether an available SNPN is in a list of temporarily or permanently forbidden SNPNs for localized services"
def indicatesLocalizedPreferred := performs "indication to the user of whether an available SNPN is in a list of preferred SNPNs, or broadcasts a GIN of a list of preferred GINs, for localized services, and whether the validity information is met"
def forwardsSnpnName := performs "provision to the upper layers of the human-readable network name along with the SNPN identity"
def snpnNameBroadcast := fact "about an SNPN whose system information includes its human-readable network name"
def snpnShown := fact "about an SNPN that it indicates to the user or the upper layers"
def snpnSelectionByUser := performs "selection of an SNPN by the user"
def manualSnpnProcedureRuns := fact "performing the Manual SNPN selection mode procedure"
def manualOnboardingRuns := fact "performing the Manual SNPN selection mode procedure for onboarding services in SNPN"
def localizedReattemptLater := performs "trigger of this new attempt, and of the subsequent ones if still required"
def onboardingSnpnSelected := fact "one that has selected an SNPN for onboarding services in SNPN"
def registersForOnboarding := performs "attempt of initial registration for onboarding services on the selected SNPN, with the default UE credentials for primary authentication"
def indicatesOnboardingSnpn := performs "indication to the upper layers of the SNPN selected for onboarding services"
def otherOnboardingSnpn := fact "finding another SNPN that indicates that onboarding is allowed and matches the onboarding SNPN selection information, if pre-configured"
def onboardingRegistrationFails := occurs "failure of the registration for onboarding services in SNPN"
def triesOtherOnboardingSnpn := performs "selection of such an SNPN, and attempt of initial registration for onboarding services on it"
def noOnboardingRegistration := fact "without such an SNPN available, or refused by all of them"
def indicatesNoOnboarding := performs "indication of no onboarding services to the upper layers"
def waitsForOnboardingSnpn := performs "wait for a new SNPN that indicates that onboarding is allowed and matches the information, to repeat the procedure"
def ordinarySnpnSelection := performs "SNPN selection not for onboarding services, by the procedure of its SNPN selection mode"
def indicatesOnboardingSnpns := performs "indication to the upper layers of one or more SNPNs that are available and indicate that onboarding is allowed"
def hidesForbiddenOnboarding := performs "exclusion from these SNPNs of those in the lists of forbidden SNPNs for onboarding services"
def indicatesOnboardingMatch := performs "indication to the upper layers of whether the SNPN matches the onboarding SNPN selection information"
def localizedSwitched := occurs "change of the access for localized services in SNPN between disabled and enabled"
def validityOfSelectedEnds := occurs "end of the validity information of the selected SNPN, which is no longer met"
def localizedChangeInEmergency := fact "one for which such a change occurred while it had an emergency PDU session or was registered for emergency services"
def selectedNoLongerValid := fact "on an SNPN selected for localized services in SNPN whose validity information is no longer met"
def localizedNewSelection := performs "SNPN selection by 4.9.3.1.1 because of a change in the access for localized services in SNPN"
def releasesOtherSessions := performs "local release of all PDU sessions except the emergency PDU session"
def emptySubscriberList := fact "with an empty list of subscriber data"
def allEntriesRefused := fact "one for which, for each entry of the list of subscriber data whose SNPN, or an equivalent one, is available, authentication failed or illegal ME or illegal UE was received there"
def allHolderSnpnsRefused := fact "one for which, in each available SNPN that supports access using credentials from a credentials holder and that a step of 4.9.3.1.1 c) or, with the access enabled and the validity information met, a0) allows it to select, authentication failed or illegal ME or illegal UE was received"
def withoutUsim := fact "without a USIM"
def takesNoSimState := performs "state of having no selected SNPN, the No SIM state of 4.9.4"

/-! ## Added: location registration process, pageability, tables (4.5 to 4.8, 5, 6) -/

/-- Deed: the phone makes an LR request that indicates this, or performs the attach or the detach that this names. -/
def requestsLr (kind : String) : Act := { verb := "makes an LR request indicating", name := kind }
def normalUpdating := "normal updating"
def periodicLocationUpdating := "periodic location updating"
def periodicRoutingAreaUpdate := "periodic routing area update"
def periodicTrackingAreaUpdate := "periodic tracking area update"
def periodicRegistrationUpdating := "periodic registration updating"
def imsiAttach := "IMSI attach"
def gprsAttach := "GPRS attach"
def disasterRegistrationUpdating := "disaster roaming registration updating"
def disasterAttach := "disaster roaming attach"
def attachWithImsiAsIdentity := "attach using IMSI as mobile identity"
/-- The periodic timers of location registration, by the names of 4.5.3. -/
def periodicLuTimer := "periodic location updating timer"
def periodicRauTimer := "periodic routing area update timer"
def periodicTauTimer := "periodic tracking area update timer"
def periodicRegTimer := "periodic registration update timer"
/-- Fact: the update status of these services, "non-GPRS services", "GPRS services", "EPS services" or "5GS services", is this one: `statusUpdated`, `statusNotUpdated`, `statusRoaming`. -/
def hasStatus (services status : String) : Act := { fact "in the update status" with name := services, value := status }
def epsServices := "EPS services"
def fiveGsServices := "5GS services"
/-- Fact: the phone is in this state of table 2. The states of "Roaming not allowed" are named by their reason. -/
def inTaskState (state : String) : Act := { fact "in the location registration task state" with value := state }
def lrNullState := "Null"
def idlePlmnNotAllowed := "Idle, PLMN not allowed"
def idleAreaNotAllowed := "LA not allowed or TA not allowed"
def idleRoamingNotAllowed := "Roaming not allowed in this LA or TA"
def idleNoSuitableCells := "No suitable cells in location area or tracking area"
def idleCsgNotAuthorized := "Not authorized for this CSG"
/-- Deed: in idle mode, the phone makes a new LR request because of this event. -/
def requestsLrOn (event : String) : Act := { verb := "makes a new LR request because of", name := event }
def cellChange := "change of cell"
def areaChange := "change of registration area"
def plmnChange := "change of PLMN"
def periodicExpiry := "expiry of the periodic registration timer"
def callRequested := "normal call request"
/-- Deeds: the phone takes its registration status, and its registered PLMN, to be this. -/
def takesStatusAs (status : String) : Act := { verb := "takes its registration status as", value := status }
def takesRegisteredAs (what : String) : Act := { verb := "takes as registered PLMN", value := what }
def indeterminate := "indeterminate"
def storedAreaPlmn := "the one indicated in the stored registration area identity"
def noRegistered := "no registered PLMN"
/-- A periodic timer is loaded. `occasion`: `atStart` when it is not running at switch on or when the system information starts to ask for periodic registration, `atExpiry`, `atReturn` to idle mode or Standby state, `atChange` of the time-out value. Times in seconds; `left`: the old time to expiry.
From: 23.122 4.5.3 -/
structure PeriodicLoad where
  timer : String := periodicLuTimer
  occasion : String
  timeout : Nat
  left : Nat := 0
  loaded : Nat
deriving DecidableEq
instance : Packs PeriodicLoad where
  pack p := join [pack p.timer, pack p.occasion, pack p.timeout, pack p.left, pack p.loaded]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
def atStart := "start of the timer"
def atExpiry := "expiry"
def atReturn := "return to idle mode or Standby state"
def atChange := "change of the time-out value"
/-- Deed: the phone loads this periodic timer in this way and lets it run. -/
def loadsPeriodic (p : PeriodicLoad) : Act := { verb := "loads the periodic timer", about := pack p }
def statusIsUpdated := fact "in the update status UPDATED for the services concerned"
def noLrNeeded := fact "in need of no location registration"
def idleNow := fact "in idle mode"
def idleAgain := occurs "return to idle mode from connected mode"
def returnsToStandby := occurs "transition from Ready to Standby state"
def cellChanged := occurs "change of cell"
def newAreaEntered := occurs "entry into a new registration area"
def sameAreaEntered := occurs "entry into a registration area with the same identity as the stored one"
def newPlmnEntered := occurs "entry into a new PLMN or SNPN"
def atLeastOneNotUpdated := fact "in an update status NOT UPDATED for at least one of its services"
def atLeastOneRoamingNotAllowed := fact "in the update status ROAMING NOT ALLOWED for the services concerned"
def inForbiddenAreaOrPlmn := fact "on a cell whose LAI, TAI or PLMN identity is in a list of forbidden location or tracking areas, for roaming or for regional provision of service, in the forbidden PLMNs for GPRS service or in the forbidden PLMNs"
def onTerrestrialCell := fact "on a non-satellite NG-RAN or E-UTRAN cell"
def barredByLocationList := fact "on a cell that fulfils the conditions linked to the list of PLMNs not allowed to operate at the present UE location"
def barredByLspList := fact "on a cell that fulfils the conditions linked to the list of LSP PLMNs not allowed to operate at the present UE location"
def manualReselectionPerformed := occurs "manual network reselection"
def acceptableOfSelected := fact "finding an acceptable cell of the selected PLMN or SNPN"
def updatedOnSelected := fact "in the update status UPDATED on the selected PLMN or SNPN"
def emergencyBearerRequested := occurs "request of emergency bearer services over packet services by the upper layers"
def unknownInRegister := occurs "response that shows that the phone is unknown in the VLR or SGSN"
def attachedForPs := fact "attached for PS services other than RLOS"
def attachedForRlos := fact "attached for access to RLOS"
def taiInList := fact "on a cell whose TAI is in its stored TAI list"
def attachWithImsiConfigured := fact "configured to perform the attach procedure with IMSI at PLMN change"
def newIsRegistered := fact "in a new PLMN that is the registered PLMN"
def newIsEquivalent := fact "in a new PLMN that is an equivalent PLMN"
def readyState := fact "in Ready state"
def afterCombinedUpdate := fact "one that has performed a successful combined routing area update and has not started using the location updating procedure"
def attachDetachApplies := fact "told by the system information that IMSI attach/detach shall be used"
def activatedInSameArea := fact "activated in the same registration area in which it was deactivated"
def activatedElsewhere := fact "activated in another registration area than the one in which it was deactivated"
def activated := occurs "activation of the phone"
def deactivated := occurs "power down of the phone, or removal of the SIM"
def isGprsPhone := fact "a GPRS MS"
def plmnForbiddenForGprs := fact "on a selected PLMN that is in the list of forbidden PLMNs for GPRS service"
def mscNotReachable := occurs "acceptance of the combined routing area update or GPRS attach with the indication MSC not reachable"
def combinedUnanswered := occurs "absence of an answer to the combined routing area update or GPRS attach"
def combinedRequest := fact "one that requested a combined routing area update or GPRS attach"
def needsDisasterRegistration := fact "in need of a registration to the PLMN offering disaster roaming services for the first time"
def needsDisasterAttach := fact "in need of an attach to the PLMN offering disaster roaming services for the first time"
def simultaneousOperation := fact "capable of simultaneous operation of GPRS and non-GPRS services"
def inConnectedMode := fact "in connected mode"
def newRoutingAreaEntered := occurs "entry into a new routing area"
def areaPartOfForbiddenLa := fact "in a routing area that is part of a location area of a list of forbidden location areas, for roaming or for regional provision of service"
def areaUpdate := performs "routing area update or tracking area update"
def detachesLocally := performs "local detach"
def imsiDetach := performs "sending of the IMSI detach message"
def gprsAttachDetach := performs "GPRS attach and detach procedures independent of the IMSI attach/detach indicator"
def acknowledgesDetach := performs "acknowledgement of the IMSI detach message"
def updatesSeparately := fact "performing also the corresponding location updating procedure"
def fallsBackToGprsOnly := performs "fall back to a GPRS only phone"
def looksForAnotherArea := performs "attempt to find another LA or TA of the same PLMN or SNPN, or of an equivalent one"
def registersInAnotherArea := performs "attempt of registration in another LA or TA"
def otherAreaFound := fact "able to find another LA or TA"
def noOtherArea := fact "unable to find another LA or TA"
def automaticSnpnProcedure := performs "Automatic SNPN selection mode procedure"
def manualSnpnProcedure := performs "Manual SNPN selection mode procedure"
def selectsStateAfterConnection := performs "selection of the appropriate state"
def unansweredArea := fact "refused with No Suitable Cells In Location Area or No Suitable Cells In Tracking Area"
def supportsNonGprsOperation := fact "supporting non-GPRS operation"
def supportsGprsOperation := fact "supporting GPRS operation"
def supportsEpsOperation := fact "supporting EPS operation"
def supports5gsOperation := fact "supporting 5GS operation"
def periodicIndicated := occurs "indication in the system information that periodic location registration shall be applied"
def timeoutChanged := occurs "change in the time-out value of a periodic timer"
def timeoutConcerned := fact "about the periodic timer whose time-out value has changed"
def inUpdatedState := fact "in updated state"
def connectedFromSuitable := fact "in connected mode, having been camped on a suitable cell"
def attachedToCtsPart := fact "attached to a CTS fixed part"
def serviceIndicationSet := performs "setting of the service indication"
def ctsIndicationSet := performs "setting of the CTS service indication"
def withinTenSecondsAfter := fact "at most 10 seconds after the conditions of the service indication ceased to be met"
def withinFirstSecond := fact "at most 1 second after the conditions of the service indication are met"
def simInserted := fact "one with a SIM inserted"
def campedOnCell := fact "camped on a cell"
def searchesNetworks := fact "performing the task to search for available PLMNs or available SNPNs"
def searchIsPeriodic := fact "performing its regular search for a higher priority PLMN"
def listeningPossible := fact "able to listen for paging during its search"
def pagingIsForIt := fact "paged with a message that could address it"
def listensToPaging := performs "listening to the paging messages that could address it"
def pagedWithImsi := fact "paged with IMSI"
def normalCall := performs "normal call"
def mmRestartNeeded := occurs "need for a restart of the MM"
def behavesAsNewSim := performs "behaviour as if the SIM is removed and a new SIM is inserted afterwards"
def supports3gppAnd3gpp2 := fact "supporting access technologies defined both by 3GPP and by 3GPP2"
def selected3gpp2 := fact "on a 3GPP2 network selected by the common PLMN selection procedure"
def registeredVia3gpp2 := fact "registered to a VPLMN via 3GPP2 access"
def considersAllTechnologies := performs "consideration of all supported access technologies in all supported bands"
def followsThisDocument := performs "following of the requirements of 23.122 for the PLMN selection procedures across 3GPP and 3GPP2 access technologies"
def followsTowards3gpp := performs "following of the requirements of 23.122 in the signalling procedures towards the 3GPP network"
def follows3gpp2 := performs "following of the 3GPP2 specifications for system selection constraints and signalling procedures"
def follows3gpp2Scan := performs "following of the 3GPP2 specifications for the scan of higher priority PLMNs"
def followsPeriodicSelection := performs "following of 4.4.3.3 on 3GPP2 access"
def towards3gpp := fact "in signalling procedures towards a 3GPP network"
def inForbiddenArea := fact "in an area of a list of forbidden location or tracking areas, for roaming or for regional provision of service"
def onUnlistedCsgCell := fact "on a CSG cell that is in neither the Allowed nor the Operator CSG list"
def eventHappens := fact "one to which the event of the LR request has just happened"
def cellSelectionAgain := performs "cell selection after a refused location registration"
def triesOtherCellOfPlmn := performs "attempt of registration on another cell of the same PLMN or of an equivalent PLMN"
def anotherCellAvailable := fact "finding another cell of the same PLMN or of an equivalent PLMN available"
def refusedForArea := fact "refused with LA not allowed or TA not allowed"
def refusedForCsg := fact "refused with not authorized for this CSG"
def accessControlPermits := fact "permitted by access control to make the call"
def rplmnExcluded := fact "refused with a cause that excludes the registered PLMN"
def rplmnNotExcluded := fact "refused with a cause that does not exclude the registered PLMN"
def newCellSelected := occurs "selection of a new cell"
def areaHasChanged := fact "one whose registration area has changed"
def csgOfRplmnChosen := fact "one whose user selected a CSG associated with the registered PLMN"
def csgOfOtherChosen := fact "one whose user selected a CSG associated with another PLMN than the registered one"
def plmnChosen := occurs "selection of a PLMN"
def cellCamped := occurs "camping on a cell"
def cellOfPlmnSelection := performs "selection of a cell of the selected PLMN"
def selectsWithinCsg := performs "restriction of this selection to the selected CSG"
def otherCellInRplmn := performs "another cell selection within the registered PLMN"
def entersLrProcess := performs "entry into the location registration process"
def cellOfCsgSelection := performs "selection of a cell of the selected CSG"
def plmnProcessAfterManual := performs "entry into the PLMN selection process at the parts applicable after manual selection of a PLMN"
def givesCsgsToSelection := performs "provision of the available CSGs, with PLMN information, to the CSG selection"
def givesPlmnsToSelection := performs "provision of the information on available PLMNs to the PLMN selection process"
def selectsPlmnAgain := performs "PLMN selection after a refused registration"
def plmnFromManualCsg := fact "one whose PLMN selection was triggered by a manual CSG selection"
def supportsCsgs := fact "supporting CSGs"
def plmnsDetected := occurs "detection of available PLMNs by the cell selection process"

/-! ## Added: matching of the home PLMN (A) -/

/-- The digits of a PLMN as a phone compares them: the MCC, and the three places of the MNC, the last `none` for the filler "F" of a two-digit MNC.
From: 23.122 A -/
structure MatchDigits where
  mcc : Nat
  first : Nat
  second : Nat
  third : Option Nat := none
deriving DecidableEq
instance : Packs MatchDigits where
  pack p := join [pack p.mcc, pack p.first, pack p.second, pack p.third]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩
/-- A matching that the phone has made: `imsi` and the EHPLMN list, if there is one, are those of the SIM.
From: 23.122 A -/
structure HomeMatching where
  na : Bool := false
  imsi : MatchDigits
  equivalents : Option (List MatchDigits) := none
  broadcast : MatchDigits
  found : Bool
deriving DecidableEq
instance : Packs HomeMatching where
  pack p := join [pack p.na, pack p.imsi, pack p.equivalents, pack p.broadcast, pack p.found]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
/-- Deed: the phone decides whether the broadcast PLMN is its home PLMN. -/
def decidesHome (m : HomeMatching) : Act := { verb := "decides on the match of the home PLMN", about := pack m }
/-- The MNCs that networks broadcast and SIMs store. `sims`: the numbers of MNC digits in the SIMs that the network issues; `transition`: North America in the transition period.
From: 23.122 A -/
structure MncUse where
  mcc : Nat
  digits : Nat
  filler : Bool
  sims : List Nat := []
  othersInCountry : List Nat := []
  transition : Bool := false
deriving DecidableEq
instance : Packs MncUse where
  pack p := join [pack p.mcc, pack p.digits, pack p.filler, pack p.sims, pack p.othersInCountry, pack p.transition]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩
/-- Deed: the network broadcasts an MNC in this way. -/
def broadcastsMnc (m : MncUse) : Act := { verb := "broadcasts an MNC", about := pack m }
def usesTwoDigitCode := fact "in current use of a 2-digit MNC in PCS1900 for North America"
def newOperatorSameDigits := fact "a new operator of PCS1900 for North America with a 3-digit MNC whose first two digits are those of an existing operator"
def usesCodeWithZero := performs "use of the new MNC made of the 2 digits in use and a 3rd digit 0"
def usesThirdDigitZero := performs "use of an MNC with 0 as 3rd digit"

/-! ## Added: CSG lists, and PLMN selection for ProSe, V2X and A2X communication (3.1A to 3.1D)

"Sidelink" stands here for ProSe communications, V2X communication over PC5 and A2X communication over PC5. A phone performs PLMN selection for one of them at a time; `sidelinkIsProse` says that it is for ProSe communications, whose conditions are finer. -/

def automaticCsgSelection := fact "in automatic CSG selection mode, with a PLMN selected"
def cellWithoutCsg := fact "about a cell that is not a CSG cell"
def csgListsInUsim := fact "able to find the Allowed CSG list and the Operator CSG list in the USIM"
/-- It holds from the message until the exclusion ends, which `endsCsgExclusion` says. -/
def csgExcluded := fact "about a CSG of the Operator CSG list, with its PLMN, that an integrity protected message refused with cause #25, and that is still kept out"
def permittedCsgsChange := occurs "change of the contents of the permitted CSG list"
def csgExclusionOver := occurs "end of the time chosen for keeping out a CSG refused with cause #25"
def operatorCsgsUpdated := occurs "update of the Operator CSG list"
def csgExclusionTimer := "time for which a CSG of the Operator CSG list refused with cause #25 is kept out"
def provisionsCsgLists := performs "provision of the phone with an Allowed CSG list, an Operator CSG list and the associated PLMN identities"
def csgListsFromUsim := performs "retrieval of the CSG lists from the USIM"
def csgListsBy24285 := performs "retrieval of the CSG lists as 24.285 describes"
def campsInAutomaticCsg := performs "camping on this cell of the selected PLMN"
def startsInAutomaticCsg := performs "stay in automatic CSG selection mode upon switch on"
def givesPermittedCsgs := performs "provision of the permitted CSG list to the AS"
def givesUpdatedCsgs := performs "provision of an updated permitted CSG list to the AS"
def putsInPermittedCsgs := performs "inclusion of the CSG and its PLMN in the permitted CSG list provided to the AS"
def endsCsgExclusion := performs "end of the exclusion of a CSG refused with cause #25"

def needsSidelinkPlmn := fact "supporting ProSe, V2X or A2X communication and in need of PLMN selection for it"
def sidelinkIsProse := fact "in need of this PLMN selection for ProSe communications"
def followsSidelinkSelection := fact "one whose PLMN selection follows another one due to the same kind of communication, or a manual CSG selection in another PLMN"
def plmnAllowable := fact "about an allowable PLMN"
def advertisedByEutraCell := fact "about a PLMN advertised by the E-UTRA cell in the radio resources provisioned for the communication"
def advertisedByNgranCell := fact "about a PLMN advertised by the NR or NG-RAN cell in the radio resources provisioned for the communication"
def providesProseOverEutra := fact "about a PLMN that provides radio resources for ProSe communications over E-UTRA PC5"
def providesProseOverNr := fact "about a PLMN that provides radio resources for 5G ProSe communications over NR PC5"
def providesV2xOrA2x := fact "about a PLMN that provides radio resources for the V2X or A2X communication over PC5"
def authorizedForEpsProse := fact "about a PLMN in the list of those authorized for ProSe communications of 24.334"
def authorizedFor5gProse := fact "about a PLMN in the list of those authorized for 5G ProSe communications over PC5 of 24.554"
def authorizedForV2xOrA2x := fact "about a PLMN in the list of those authorized for the V2X or A2X communication over PC5"
def plmnOfRelay := fact "about a PLMN advertised by its 5G ProSe layer-2 UE-to-network relay UE"
/-- The PLMN in question is in this list. -/
def plmnIn (list : String) : Act := fact ("about a PLMN in the list " ++ list)
def failedOnPlmn := fact "about a PLMN on which it has failed to register"
def sidelinkPlmnFound := fact "finding a PLMN that meets the conditions for the ProSe, V2X or A2X communication"
def onSidelinkPlmn := fact "on the PLMN selected for ProSe, V2X or A2X communication"
def refusedOnSidelinkPlmn := fact "refused by this PLMN with PLMN not allowed, EPS services not allowed or 5GS services not allowed"
def failedOtherwise := fact "refused by this PLMN with another cause than these three"
def failureUpdatesPlmnList := fact "handling a failure that requires updating a list of forbidden PLMNs"
def commonSidelinkResources := fact "about a PLMN that provides the common radio resources needed for the communication"
def refusedElsewhereForSidelink := fact "finding a PLMN of the cell in the provisioned radio resources on which its registration has previously failed with one of these three causes"
def sidelinkCoverageLost := fact "no longer in the coverage of the PLMN selected for the communication"
def noSuitableSidelinkCell := fact "unable to find a suitable cell on the PLMN selected for the communication"
def sidelinkWhileLimited := fact "performing in limited service state the ProSe, V2X or A2X communication for which it selected a PLMN"
def sidelinkGoesOn := fact "performing the ProSe, V2X or A2X communication for which it selected its PLMN"
def switchedOffOnSidelink := fact "one that was switched off while on the PLMN selected for ProSe, V2X or A2X communication"
def selectionLeftSidelink := fact "performing the PLMN selection that the user initiated on the PLMN selected for ProSe, V2X or A2X communication"
def sidelinkSelectionStarts := occurs "start of the PLMN selection due to ProSe, V2X or A2X communication"
def sidelinkChoiceFails := occurs "absence of any PLMN that meets the conditions for the ProSe, V2X or A2X communication"
def sidelinkEnds := occurs "end of the need for the ProSe, V2X or A2X communication"
def entersAutomaticPlmnMode := performs "entry into the automatic mode of PLMN selection"
def sidelinkPlmnChoice := performs "choice of the PLMN for ProSe, V2X or A2X communication"
def registersOnSidelinkPlmn := performs "attempt to register on the PLMN chosen for ProSe, V2X or A2X communication"
def updatesForbiddenPlmns := performs "update of the appropriate list of forbidden PLMNs"
def remembersFailedPlmn := performs "memory of the PLMN as one on which it has failed to register"
/-- Ways, for `goesOnWith`, of a phone that cannot use the PLMN selected for the communication as intended. `noWay` of 38.304: none of them. -/
def limitedSidelink := "ProSe, V2X or A2X communication in limited service state"
def returnToStoredPlmn := "return to the stored PLMN selection mode and registered PLMN"
def newSidelinkChoice := "new choice of a PLMN for ProSe, V2X or A2X communication"
def provisionedSidelink := "ProSe, V2X or A2X procedures to use provisioned radio resources"

/-! ## Added: steering of roaming over the control plane (C)

The flows of C.2 to C.8 take place between a phone, an AMF, a UDM and an SOR-AF. **What the network does for one phone is written on the node of this phone**, as if the phone were the subject: `does _ _ "MS" (storesSupport sorCmci)` says that the UDM stores the indicator for it. The actors of a rule say who acts.

* `inFlow "C.3"` says which flow goes on, by its clause. Say `ceases` when it is over.
* The outcome of the security check is a cause: `steeringVerified`, `steeringCheckFails`, or `steeringMissing` if information that the phone expects is not there. `steeringSucceeded` is the fact that remains of the first one. After a secured packet, the USIM answers with `steeringRefresh`, together with the fact `refreshFromPacket`.
* What the phone then does is said with `goesOnWith` and one of the four ways below, and later with the attempt itself: `periodicSearchNow` for a PLMN, `searchesHigherSnpn` for an SNPN.
* An SOR-CMCI is available as `cmciReceived`, over NAS, or `cmciStored`, in the ME or the USIM. The timers Tsor-cm are written in one act, `setsSteeringTimer`, which is complete in itself; the fact `steeringTimersRun` says that some run. -/

def inFlow (clause : String) : Act := fact ("steered in the flow of " ++ clause)
/-- One of these flows goes on. -/
def flowIn (known : List Act) (clauses : List String) : Bool := clauses.any fun c => known.contains (inFlow c)
def registrationFlows : List String := ["C.2", "C.5"]
def laterFlows : List String := ["C.3", "C.4.3", "C.6", "C.7", "C.8"]

/-! ### The phone, its network and its registration -/

def supportsN1Mode := fact "supporting N1 mode"
def onHplmn := fact "in its HPLMN"
def onEhplmn := fact "in an EHPLMN"
def onNonSubscribedSnpn := fact "in a non-subscribed SNPN"
/-- What the REGISTRATION REQUEST of the registration that goes on indicates. -/
def asInitial := fact "registering with initial registration"
def asEmergency := fact "registering with emergency registration"
def asMobility := fact "registering with mobility registration updating"
def sorSnpnSi := "SOR-SNPN-SI"
def sorSnpnSiLs := "SOR-SNPN-SI-LS"
def storeCmciIndicator := "Store SOR-CMCI in ME indicator"
def securedPacket := "secured packet"
def noPlmnListChange := "indication that no change of the stored Operator Controlled PLMN Selector is needed"
def noSnpnSiChange := "indication that no change of the stored SOR-SNPN-SI is needed"
def noListInPacket := "indication that the secured packet does not include the list of preferred PLMN/access technology combinations"
/-- The ME supports this; the UDM has stored this for the phone; the phone has told it, in its 5GMM capability or, for the second one, in the header of the SOR transparent container. -/
def meSupports (item : String) : Act := fact ("one whose ME supports " ++ item)
def supportStored (item : String) : Act := fact ("one for which the UDM stores the ME support of " ++ item)
def supportInCapability (item : String) : Act := fact ("one that indicates in this registration the ME support of " ++ item)
def supportInContainer (item : String) : Act := fact ("one whose SOR transparent container sets to supported the ME support of " ++ item)
def supportChanged := fact "one whose ME support of SOR-SNPN-SI changes in this registration"
/-- The case that the text excepts several times: the phone supports equivalent SNPNs, its ME does not support SOR-SNPN-SI, and it is in an SNPN equivalent to the subscribed one. -/
def equivalentWithoutSupport (known : List Act) : Bool := known.contains FiveG.Nas.supportsEquivalentSnpns && !known.contains (meSupports sorSnpnSi) && known.contains equivalentToSubscribed

/-! ### What the home network has and wants -/

def homeWantsSteering := fact "of an HPLMN or subscribed SNPN that supports and wants to use steering of roaming over the control plane in 5GS"
def homeExpectsSteering := fact "configured by its HPLMN or subscribed SNPN to expect steering of roaming information due to initial registration in a visited network"
def markedForSteering := fact "marked in its subscription in the UDM as expecting steering of roaming information due to initial registration in a visited network"
def holderWithAaaServer := fact "of a credentials holder with AAA server"
def sorAfPolicy := fact "of a home network whose policy for the SOR-AF invocation is present in the UDM"
def udmSupportsSorAf := fact "of a UDM that supports obtaining steering information from the SOR-AF"
def udmSupports (item : String) : Act := fact ("of a UDM that supports " ++ item)
def udmIsToSteer := fact "one to which the UDM is to provide steering of roaming information in this registration"
/-- This was obtained by the UDM, from the UDR or from the SOR-AF, or is available there. -/
def udmObtained (item : String) : Act := fact ("one for which the UDM has obtained " ++ item)
def availableInUdr (item : String) : Act := fact ("one for which the UDR has " ++ item)
def steeringFromSorAf := fact "one for which the SOR-AF gives the UDM new steering information"
def steeringFromUdr := fact "one for which new steering information becomes available in the UDM from the UDR"
def homeSteersPlmnsInSnpn := fact "of an HPLMN that supports sending the list of preferred PLMNs or a secured packet to a phone in an SNPN"
def sorAfAnswerHas (item : String) : Act := fact ("one for which the SOR-AF gives the UDM " ++ item)
def startedBySorAf := fact "in a flow invoked by an update request of the SOR-AF"
def sorAfLate := fact "one for which the SOR-AF has not answered the UDM within the time defined by the operator"
def steeringNotForwarded := fact "one for which the UDM cannot successfully forward the steering information to the AMF"
def usimSupportsCmci := fact "of a USIM that supports SOR-CMCI, as the SOR-AF has determined"
def packetHasCmciOnly := fact "one for which the SOR-AF provides the SOR-CMCI in a secured packet"
def acknowledgementWanted := fact "of a home network that decided that the phone is to acknowledge the successful security check"
def acknowledgementAsked := fact "asked by the UDM for an acknowledgement in the steering information"
def acknowledgementVerified := fact "one whose acknowledgement the UDM has received and verified"
def containerReceived := fact "one whose SOR transparent container the AMF has received"
def amfHasSubscription := fact "one for which the AMF already has subscription data"
def steeringUpdateAtInitial := fact "one whose context at the AMF asks to retrieve SoR information at initial registration"
def steeringUpdateAtEmergency := fact "one whose context at the AMF asks to retrieve SoR information at emergency registration"
def steeringAtAmf := fact "one for which the AMF has received steering information from the UDM"
def steeringFromHome := fact "one for which the visited network has received steering information from the home network"
def acknowledgementFromPhone := fact "one from which the visited network has received an acknowledgement for the home network"
def emergencyAuthenticated := fact "authenticated by the AMF in an initial registration for emergency services"
def homePolicyAllows := fact "of a home network whose policy provides for steering in this case"

/-! ### What the phone receives, and what it does -/

/-- This is in the steering information received. For the lists of SNPNs, the part of SOR-SNPN-SI or SOR-SNPN-SI-LS that bears this name. -/
def steeringHas (item : String) : Act := fact ("given by the steering information " ++ item)
def steeringVerified := occurs "successful security check of steering of roaming information"
def steeringCheckFails := occurs "unsuccessful security check of steering of roaming information"
def steeringMissing := occurs "absence of expected steering of roaming information in REGISTRATION ACCEPT of an initial registration"
def steeringInDownlink := occurs "steering of roaming information received in DL NAS TRANSPORT"
def steeringSucceeded := fact "one whose last security check of steering information was successful"
def steeringAltered := fact "given steering information that the visited network altered"
def steeringRemoved := fact "deprived by the visited network of steering information during initial registration"
def refreshFromPacket := fact "given a USAT REFRESH command that results from a secured packet received over NAS"
def dataDownloadActive := fact "one whose USIM has data download via SMS Point-to-point allocated and activated"
def uiccConfirmed := fact "told by the UICC that it has received the secured packet successfully"
def acceptHasContainer := fact "given an SOR transparent container in REGISTRATION ACCEPT"
def buildsContainer := fact "building the SOR transparent container that acknowledges"
def cmciReceived := fact "given an SOR-CMCI over N1 NAS signalling in steering information whose security check was successful"
def cmciStored := fact "configured with an SOR-CMCI stored in the ME or in the USIM"
def cmciInMe := fact "configured with an SOR-CMCI stored in the non-volatile memory of the ME"
def cmciInUsim := fact "configured with an SOR-CMCI stored in the USIM"
def cmciIsEmpty := fact "given an SOR-CMCI without any rule"
def cmciToBeStored := fact "told to store in the ME the SOR-CMCI that it received in plain text"
def cmciNotToBeStored := fact "told not to store in the ME the SOR-CMCI that it received"
def ongoingSessions := fact "with ongoing PDU sessions or services"
def higherPossible := fact "finding that there is a higher priority network than the selected one, or without a list and unable to tell"
def higherListed := fact "finding, from its list of available networks, that there is a higher priority one than the selected one"
def decidesSelection := fact "deciding to perform SNPN selection on this steering information"
def inAbortedList := fact "in a network of the list of those where registration was aborted due to SOR"
def inUserList := fact "in a network of the user controlled list of preferred networks"
def abortedSnpns := "SNPNs where registration was aborted due to SOR"
def switchedToAutomatic := occurs "switch from manual to automatic network selection mode"
def switchedToManual := occurs "switch from automatic to manual network selection mode"
def remembersFailure := fact "one that remembers that it is still registered where, in manual mode, its steering information failed the check or was missing"
def waitsForSteering := fact "waiting for idle mode or RRC inactive before it attempts to obtain service on a higher priority network"
def releasedForSteering := fact "one that has locally released its N1 NAS signalling connection because of steering"
def releaseDue := fact "bound to release locally its N1 NAS signalling connection because of steering, and not done with it"
def releaseWayTaken := fact "using the way of the local release for steering"
def steeredAttemptsPending := fact "one whose attempts to obtain service on a higher priority network due to steering are not completed"
def hadEmergencySession := fact "one whose emergency PDU session was released after the steering information came"
def onNgranCell := fact "camped on an NG-RAN cell"
def needsN1Disabled := fact "in need of disabling the N1 mode capability"
def emergencyServicePending := fact "with an emergency service pending"
def backOnLastRegistered := fact "one that after its attempts could select no higher priority network, and selected the last registered one"
def appliesCmciNow := fact "applying SOR-CMCI rules for this steering"
def connectionEnded := fact "one whose N1 NAS signalling connection is released"
def connectionLasts := fact "one whose N1 NAS signalling connection was not released within the time that it chose"
def newUsim := occurs "insertion of a new USIM"
def switchesOff := occurs "switch off"
def usimRemoved := occurs "removal of the USIM, or of the UICC that contains it"
def subscribedIdentityUpdated := occurs "update of the subscriber identifier or of the identity of the subscribed SNPN of the selected entry"
def selectedEntryUpdated := occurs "update of the selected entry of the list of subscriber data"
def lastSteeringHadList := fact "one whose last received steering information had the list of preferred PLMN/access technology combinations"
def identifiedBySi := fact "about an SNPN that the received SOR-SNPN-SI lists, or stored along with a GIN that it lists"
def identifiedBySiLs := fact "about an SNPN that the received SOR-SNPN-SI-LS lists, or stored along with a GIN that it lists"
def areaOfSiLs := fact "about a tracking area of the location validity information that the received SOR-SNPN-SI-LS gives for an SNPN or a GIN, in a list associated with this SNPN or GIN and with the selected entry or PLMN subscription"
def holderSnpns := "credentials holder controlled prioritized list of preferred SNPNs"
def holderGins := "credentials holder controlled prioritized list of GINs"
def holderLocalizedSnpns := "credentials holder controlled prioritized list of preferred SNPNs for access for localized services in SNPN"
def holderLocalizedGins := "credentials holder controlled prioritized list of preferred GINs for access for localized services in SNPN"

/-- Ways, for `goesOnWith`: C.4 decides, with the rules of the SOR-CMCI; the phone releases the connection locally, after any emergency PDU session, and then attempts; it keeps the connection; it waits for idle mode or RRC inactive, and then attempts. -/
def cmciWay := "actions of C.4"
def releaseWay := "local release of the N1 NAS signalling connection, then attempt on a higher priority network"
def stayWay := "no local release of the N1 NAS signalling connection"
def waitWay := "wait for idle mode or RRC inactive, then attempt on a higher priority network"

/-! ### Deeds of the networks -/

def steersThisWay := performs "provision of steering of roaming information with the mechanism of annex C"
def steersInRegistration := performs "provision of steering of roaming information during this registration"
def givesSnpnSi := performs "provision of the SOR-SNPN-SI after registration"
def configuresExpectation := performs "configuration of the phone to expect steering of roaming information at initial registration in a visited network"
def marksExpectation := performs "marking of this expectation in the subscription information in the UDM"
def updatesBySteering (item : String) : Act := { verb := "updates in the phone by steering of roaming", name := item }
def relaysSteering := performs "transparent relay to the phone of the steering information of the home network"
def relaysAcknowledgement := performs "transparent relay to the home network of the acknowledgement of the phone"
def homeCmciSupport := performs "support of SOR-CMCI by the home network"
def configuresCmci := performs "configuration of an SOR-CMCI in the phone"
def sendsCmci := performs "provision of an SOR-CMCI over N1 NAS signalling"
def emptiesUsimCmci := performs "update of the SOR-CMCI in the USIM so that it has no rule"
def hidesUsimCmci := performs "making the SOR-CMCI file of the USIM unavailable"
def udmFromUdr := performs "obtaining by the UDM of steering information from the UDR"
def udmFromSorAf := performs "obtaining by the UDM of steering information from the SOR-AF"
def holdsSorAfPolicy := performs "presence in the UDM of the policy for the SOR-AF invocation"
def discardsSteering := performs "discarding of the steering information obtained"
def informsUdm (matter : String) : Act := { verb := "informs the UDM of", name := matter }
def snpnSiSupport := "ME support of SOR-SNPN-SI"
def equivalentCase := "phone with equivalent SNPNs and without ME support of SOR-SNPN-SI, in an equivalent SNPN"
def storesSupport (item : String) : Act := { verb := "stores in the UDM the ME support of", name := item }
def deletesSupport (item : String) : Act := { verb := "deletes from the UDM the ME support of", name := item }
def givesRegistrationType := performs "provision of the registration type to the UDM"
def asksSubscriptionData := performs "request of the AMF to the UDM for subscription data or steering information"
def acceptsWithoutSteering := performs "sending of REGISTRATION ACCEPT without steering information"
def udmObtains (item : String) : Act := { verb := "obtains in the UDM", name := item }
def asksToStoreCmci := performs "indication to the phone to store the SOR-CMCI in the ME"
def sorAfRequestHas (item : String) : Act := { verb := "gives in the request to the SOR-AF", name := item }
def networkIdentity := "identity of the PLMN or SNPN where the phone registers"
def supiOfPhone := "SUPI of the phone"
def accessType := "access type"
def sorAfGives (item : String) : Act := { verb := "gives as SOR-AF to the UDM", name := item }
def neitherOfThem := "answer without a list or a secured packet"
def cmciInPacket := "SOR-CMCI in a secured packet"
def sorAfUpdatesUdm := performs "request of the SOR-AF to the UDM to update the phone"
def notifiesAmf := performs "notification of the AMF with the steering information, for transparent delivery to the phone"
def formsFromObtained := performs "forming of the steering information from what the UDM has obtained"
def formsFromNoChange := performs "forming of the steering information from the indication that no change is needed"
def tellsNotToStore := performs "inclusion of the indicator not to store the SOR-CMCI in the ME"
def includesForPhone (item : String) : Act := { verb := "includes in the steering information", name := item }
def answersWithSteering := performs "answer of the UDM to the AMF with the steering information"
def asksAcknowledgement := performs "request to the phone, in the steering information, for an acknowledgement"
def subscribesToChanges := performs "subscription of the AMF at the UDM to changes of the subscription data, steering information included"
def sendsInAccept := performs "sending of the steering information to the phone in REGISTRATION ACCEPT"
def sendsInDownlink := performs "sending of the steering information to the phone in DL NAS TRANSPORT"
def passesContainer := performs "provision of the SOR transparent container to the UDM"
def verifiesAcknowledgement := performs "verification that the acknowledgement is provided by the phone"
def informsSorAf := performs "information of the SOR-AF about the successful delivery"
def deliveryNoticeHas (item : String) : Act := { verb := "gives in the delivery information to the SOR-AF", name := item }
def successfulDelivery := "successful delivery"
def appliesSteeringFlow := performs "steering procedure of this clause"

/-! ### Deeds of the phone -/

def controlPlaneSteering := performs "support of steering of roaming over the control plane in 5GS"
def cmciSupport := performs "support of SOR-CMCI"
def detectsAlteration := performs "detection that the visited network altered the steering information"
def detectsRemoval := performs "detection that the visited network removed the steering information"
def tellsSupport (item : String) : Act := { verb := "indicates to the home network the ME support of", name := item }
def setsSupport (item : String) : Act := { verb := "sets to supported in the SOR transparent container the ME support of", name := item }
def usesCmciOf (place : String) : Act := { verb := "uses the SOR-CMCI", name := place }
def ofTheMessage := "received over N1 NAS signalling"
def ofTheMe := "stored in the ME"
def ofTheUsim := "stored in the USIM"
def considersWithCmci := performs "consideration of the steering information together with the available SOR-CMCI"
def storesWithSupi (item : String) : Act := { verb := "stores in the ME together with the SUPI", name := item }
def checksSteering := performs "security check of the steering information"
def uploadsPacket := performs "upload of the secured packet to the USIM"
def replacesHolderList (list : String) : Act := { verb := "replaces with the received one the", name := list }
def takesCurrentAsLowest := performs "treatment of the current PLMN or SNPN as the one of lowest priority"
def completesPlainly := performs "sending of REGISTRATION COMPLETE without an SOR transparent container"
def completesWithAcknowledgement := performs "sending of REGISTRATION COMPLETE with an SOR transparent container that acknowledges"
def acknowledgesInUplink := performs "sending of UL NAS TRANSPORT with an SOR transparent container that acknowledges"
def searchesHigherSnpn := performs "attempt to obtain service on a higher priority SNPN as 4.9.3 says"
def releasesForSteering := performs "local release, because of steering, of the N1 NAS signalling connection"
def suspendsSessionMessages := performs "suspension of the transmission of 5GSM messages"
def newConnection := performs "establishment of a new N1 NAS signalling connection"
def decidesOnSelection := performs "SNPN selection after steering information"

/-! ### SOR-CMCI rules and the timers Tsor-cm (C.4) -/

def steeringTimersRun := fact "one with Tsor-cm timers running"
def securityTimerRuns := fact "one with the Tsor-cm timer of the criterion of an unsuccessful security check running"
def deregisteredForSteering := fact "one that has performed the de-registration procedure because of steering"
def securityCriterionStored := fact "one whose stored SOR-CMCI has the criterion of an unsuccessful security check"
def securityValueZero := fact "one whose stored SOR-CMCI gives the value zero for an unsuccessful security check"
def upperLayersAskEmergency := fact "asked by the upper layers for an emergency PDU session or an emergency services fallback"
def exemptEnded := fact "one whose emergency PDU session or high priority service was released"
def cmciUnsupportedRule := fact "about an SOR-CMCI rule with a criterion that it does not support"
def serviceIsEmergency := fact "about an emergency service or its PDU session"
def idleByItself := occurs "entry into idle mode that is not due to a lower layer failure"
def connectionUnrecovered := occurs "failure to recover the N1 NAS signalling connection"
def rrcInactiveEntered := occurs "entry into 5GMM-CONNECTED mode with RRC inactive indication"
def otherTechnologySelected := occurs "selection of a cell of another access technology than NG-RAN and satellite NG-RAN"
def noTimerStarted := occurs "finding that no Tsor-cm timer is started for any PDU session or service"
def lastTimerEnds := occurs "expiry of the last running Tsor-cm timer, or its stop because its PDU session was released or its service stopped"
def itemOfTimerEnds := occurs "release of the PDU session, or stop of the service, associated with a Tsor-cm timer"
def startsSecurityTimer := performs "start of the Tsor-cm timer of the criterion of an unsuccessful security check"
def startsOtherTimer := performs "start of a Tsor-cm timer of another criterion"
def stopsOtherTimers := performs "stop of all other running Tsor-cm timers"
def stopsSecurityTimer := performs "stop of the Tsor-cm timer of the criterion of an unsuccessful security check"
def stopsItsTimer := performs "stop of the Tsor-cm timer associated with this PDU session or service"
def stopsSteeringTimers := performs "stop of all running Tsor-cm timers"
def followsCmciRules := performs "application of the SOR-CMCI rules as C.4.2 says"
def usesCmciRule := performs "use of the SOR-CMCI rule"
def forcesRelease := performs "release of the PDU session or service in order to enter idle mode for steering"
def deregistersForSteering := performs "de-registration procedure that releases all PDU sessions and services because of steering"
def staysOutOfIdle := performs "stay out of idle mode in spite of the steering information"
def supportsVoiceRule := performs "support of one SOR-CMCI rule for the service type criterion MMTEL voice call"
def supportsMatchAllRule := performs "support of one SOR-CMCI rule for the match all type criterion"

/-- The criteria of SOR-CMCI rules. `dnn`, `sst`, `sstSd`: attributes of a PDU session. `imsSignalling`, `voice`, `video`, `sms`: services, the last one SMS over NAS or SMSoIP. `securityCheck`: the security check was not successful. `matchAll`.
From: 23.122 C.4.1 -/
inductive CmciKind where
  | dnn | sst | sstSd | imsSignalling | voice | video | sms | securityCheck | matchAll
deriving DecidableEq
def CmciKind.all : List CmciKind := [.dnn, .sst, .sstSd, .imsSignalling, .voice, .video, .sms, .securityCheck, .matchAll]
instance : Packs CmciKind := packsIn CmciKind.all .matchAll
/-- An SOR-CMCI rule. `dnn`: the DNN network identifier. `seconds`: the value of the timer, `none` for infinity.
From: 23.122 C.4.1 -/
structure CmciRule where
  kind : CmciKind
  dnn : Option String := none
  sst : Option Nat := none
  sd : Option Nat := none
  seconds : Option Nat
deriving DecidableEq
instance : Packs CmciRule where
  pack r := join [pack r.kind, pack r.dnn, pack r.sst, pack r.sd, pack r.seconds]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩
/-- Deed of the HPLMN or subscribed SNPN: it gives the phone an SOR-CMCI with these rules. -/
def givesCmciRules (rules : List CmciRule) : Act := { verb := "gives an SOR-CMCI", about := pack rules }
/-- When a timer Tsor-cm is decided: at a steering whose security check is successful; for a PDU session or service established while such timers run; at a new SOR-CMCI while they run.
From: 23.122 C.4.2 -/
inductive TimerMoment where
  | steering | newItem | newCmci
deriving DecidableEq
def TimerMoment.all : List TimerMoment := [.steering, .newItem, .newCmci]
instance : Packs TimerMoment := packsIn TimerMoment.all .steering
/-- What a phone does with the timer Tsor-cm of one PDU session or service. `rules`: the SOR-CMCI that applies, `rules` with supported criteria only. `dnn`, `sst`, `sd`: of the PDU session, from PDU SESSION ESTABLISHMENT ACCEPT, the DNN as network identifier. `service`: the ongoing service, one of the four service criteria. `before`: the current value of its timer, if it runs. `highest`: the highest current value of all running timers. `after`: the value that its timer has now, if it runs. In a value, `none` is infinity.
From: 23.122 C.4.2 -/
structure SteeringTimer where
  moment : TimerMoment := .steering
  rules : List CmciRule
  dnn : Option String := none
  sst : Option Nat := none
  sd : Option Nat := none
  service : Option CmciKind := none
  before : Option (Option Nat) := none
  highest : Option Nat := none
  after : Option (Option Nat) := none
deriving DecidableEq
instance : Packs SteeringTimer where
  pack t := join [pack t.moment, pack t.rules, pack t.dnn, pack t.sst, pack t.sd, pack t.service, pack t.before, pack t.highest, pack t.after]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8⟩
/-- Deed: the phone decides on the timer Tsor-cm of a PDU session or service that is exempt from nothing, in automatic network selection mode. Write it for each of them. -/
def setsSteeringTimer (t : SteeringTimer) : Act := { verb := "decides on a Tsor-cm timer", about := pack t }

/-! ## Added: what the readings of 2026-12-30 asked for (4.4.3.1.0, 4.5.1, 4.9.3.1.1, A, C.2, C.5)

None of these acts changes what is remembered, except as every fact and cause does. -/

/-- 4.5.1: the phone needs a location registration; say it after `switchedOn`, which forgets the facts. It is the fact that matches `noLrNeeded`. -/
def needsLr := fact "in need of a location registration"
/-- 4.4.3.1.0: the phone has stopped applying signal level enhanced network selection by requirement v of 4.4.3.1.1; `senseApplicable` may still hold. -/
def senseStopped := fact "one that has stopped applying signal level enhanced network selection by requirement v"
/-- 4.4.3.1.0: the phone selects the registered or an equivalent PLMN on an access technology whose received signal is under the threshold of the USIM for it. -/
def weakTechnologySelection := performs "selection of the registered or an equivalent PLMN over an access technology received below its signal threshold"
/-- Annex A: the network belongs to PCS1900 for North America, broadcasts a two-digit MNC, and the transition period goes on. Deed of this network: the SIMs that it issues hold 0 as third MNC digit. -/
def naShortMncBroadcast := fact "of a network of PCS1900 for North America that broadcasts a 2-digit MNC during the transition period"
def storesZeroSuffix := performs "storage of 0 as third MNC digit in the SIMs that the network issues"
/-- 4.9.3.1.1: one run of SNPN selection that the removal of an SNPN from a list of forbidden SNPNs brings about. `performs snpnSelection` stays the process as a whole. -/
def selectsAfterListChange := performs "SNPN selection brought about by the removal of an SNPN from a list of forbidden SNPNs"
/-- C.2 and C.5, step 3b: the UDM keeps, for this phone, one parameter of its request to the SOR-AF, `networkIdentity` or `accessType`. Written on the node of the phone, as the other deeds of the networks. -/
def keepsInUdm (item : String) : Act := { verb := "keeps in the UDM, from the request to the SOR-AF,", name := item }

/-! ## Added: what the readings of 2026-12-30 asked for, second part (1.2)

None of these acts changes what is remembered. -/

/-- 1.2: in a shared network, the phone takes as registered SNPN the one of the SNPN identity of the core network operator that accepted the registration. The counterpart of `takesAcceptingOperator` for SNPN access operation mode. -/
def takesAcceptingSnpnOperator := performs "consideration as registered SNPN of the operator that accepted the registration"

end FiveG.NetworkSelection
