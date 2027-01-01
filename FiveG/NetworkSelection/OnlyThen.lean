import FiveG.NetworkSelection.ForbiddenLists
import FiveG.NetworkSelection.RegionalService
import FiveG.NetworkSelection.LimitedService

/-! What the lists of forbidden networks and areas, the limited service state and the overview exclude (23.122 1.2, 2, 3.1, 3.2, 3.5). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

def removalElsewhere := fact "in a case in which another clause removes the network from this list"
def toldRegional := occurs "information from the network that an area is forbidden for regional provision of service"
def snpnSearchOffNgran := performs "search for an SNPN with an access technology other than NG-RAN"
def presenceNeeded := fact "camped on a cell of the chosen PLMN or SNPN where it has to make itself known"
def registersPresence := performs "registration of its presence in the registration area of the chosen cell"

/-- SNPNs have no other access technology than NG-RAN: the phone searches for an SNPN with no other one. -/
abbrev snpnsOnlyOverNgran : Rule (IdleDeed [snpnSearchOffNgran]) where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = false
  respected := { deed := snpnSearchOffNgran, done := false }
  broken := { deed := snpnSearchOffNgran }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnsOnlyOverNgran.watch : Watch snpnsOnlyOverNgran where read := occasions [snpnSearchOffNgran]

/-- A phone that has camped on a cell of the chosen PLMN or SNPN registers its presence in the registration area of this cell if that is necessary, unless it is in eCall inactive state. -/
abbrev registersWhereNeeded : Rule (IdleDeed [registersPresence]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is presenceNeeded ∧ ¬ x.is eCallInactive
  demands x := x.done = true
  respected := { deed := registersPresence, known := [presenceNeeded] }
  broken := { deed := registersPresence, done := false, known := [presenceNeeded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersWhereNeeded.watch : Watch registersWhereNeeded where read := occasions [registersPresence]

/-- No PLMN enters the "forbidden PLMNs for GPRS service" unless it has answered that GPRS services, or EPS services, are not allowed in this PLMN. -/
abbrev gprsForbiddenOnlyThen : Rule (IdleDeed [addsTo forbiddenPlmns, addsTo forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = addsTo forbiddenForGprs ∧ ¬ x.is (isRejected gprsNotAllowedInPlmn) ∧ ¬ x.is (isRejected epsNotAllowedInPlmn)
  demands x := x.done = false
  respected := { deed := addsTo forbiddenForGprs, done := false }
  broken := { deed := addsTo forbiddenForGprs }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsForbiddenOnlyThen.watch : Watch gprsForbiddenOnlyThen where read := occasions [addsTo forbiddenPlmns, addsTo forbiddenForGprs]

/-- A PLMN stays in the "forbidden PLMNs", and in their extension, outside the cases in which 3.1 or another clause removes it. -/
abbrev forbiddenPlmnStays : Rule (IdleDeed [removesFrom forbiddenPlmns, removesFrom forbiddenExtension]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ ((x.deed = removesFrom forbiddenPlmns ∧ ((x.is lrAccepted ∧ x.is onUserSelected ∧ ¬ x.is registeredForDisasterRoaming) ∨ (x.is (expires t3245) ∧ x.is usesT3245) ∨ (x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ ¬ x.is maintainsCounters))) ∨ (x.deed = removesFrom forbiddenExtension ∧ x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ x.is maintainsCounters ∧ x.is counterBetween)) ∧ ¬ x.is removalElsewhere
  demands x := x.done = false
  respected := { deed := removesFrom forbiddenPlmns, done := false, known := [lrAccepted] }
  broken := { deed := removesFrom forbiddenPlmns, known := [lrAccepted] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenPlmnStays.watch : Watch forbiddenPlmnStays where read := occasions [removesFrom forbiddenPlmns, removesFrom forbiddenExtension]

/-- A PLMN stays in the "forbidden PLMNs for GPRS service" outside the cases in which 3.1 or another clause removes it. -/
abbrev gprsForbiddenStays : Rule (IdleDeed [removesFrom forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ ((x.is psProcedureSucceeds ∧ x.is onUserSelected) ∨ (x.is (expires t3245) ∧ x.is usesT3245) ∨ (x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ x.is maintainsPsCounters ∧ x.is psCounterBetween)) ∧ ¬ x.is removalElsewhere
  demands x := x.done = false
  respected := { deed := removesFrom forbiddenForGprs, done := false, known := [psProcedureSucceeds] }
  broken := { deed := removesFrom forbiddenForGprs, known := [psProcedureSucceeds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsForbiddenStays.watch : Watch gprsForbiddenStays where read := occasions [removesFrom forbiddenForGprs]

/-- No area enters a list of areas forbidden for roaming unless the phone was informed that it is forbidden, be it by cause #15. -/
abbrev areaOnlyWhenForbidden : Rule (IdleDeed [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ x.is (isRejected cause15) ∧ ((x.deed = addsTo laRoaming ∧ ¬ x.is laForbidden) ∨ (x.deed ≠ addsTo laRoaming ∧ ¬ x.is taForbidden))
  demands x := x.done = false
  respected := { deed := addsTo laRoaming, done := false, known := [inAGb] }
  broken := { deed := addsTo laRoaming, known := [inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaOnlyWhenForbidden.watch : Watch areaOnlyWhenForbidden where read := occasions [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]

/-- An entry of the two lists of networks not allowed at the present UE location stays there outside the cases in which 3.1 has it deleted or lets the phone delete it. -/
abbrev placeEntryStays : Rule (IdleDeed [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ (x.is (expires placeTimer) ∨ x.is registeredToEntry) ∧ ¬ ((x.is hasLocation ∧ x.is placeStored ∧ x.is farFromPlace) ∨ (x.deed = removesFrom lspPlmnsAtPlace ∧ (x.is entryLeftLspList ∨ x.is entryLostFeatures)))
  demands x := x.done = false
  respected := { deed := removesFrom plmnsAtPlace, done := false, known := [hasLocation] }
  broken := { deed := removesFrom plmnsAtPlace, known := [hasLocation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeEntryStays.watch : Watch placeEntryStays where read := occasions [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]

/-- No area enters a list of areas forbidden for regional provision of service without an answer with cause #12, or the same information from the network in another form. -/
abbrev regionalOnlyAfterCause12 : Rule (IdleDeed [addsTo laRegional, addsTo taRegional, addsTo ta5Regional]) where
  sources := [⟨"23.122", "3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ x.is (isRejected cause12) ∧ ¬ x.is toldRegional
  demands x := x.done = false
  respected := { deed := addsTo laRegional, done := false, known := [inAGb] }
  broken := { deed := addsTo laRegional, known := [inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regionalOnlyAfterCause12.watch : Watch regionalOnlyAfterCause12 where read := occasions [addsTo laRegional, addsTo taRegional, addsTo ta5Regional]

/-- In limited service state, the phone initiates no ProSe, V2X or A2X communication when neither item a, nor c, nor f is the reason of this state. -/
abbrev noSidelinkOtherwise : Rule (IdleDeed [proseCommunication, v2xCommunication, a2xCommunication]) where
  sources := [⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inLimitedService ∧ ¬ (limitedByAny x.known ["a", "c", "f"] = true)
  demands x := x.done = false
  respected := { deed := proseCommunication, done := false, known := [inLimitedService, needsSidelink] }
  broken := { deed := proseCommunication, known := [inLimitedService, needsSidelink] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSidelinkOtherwise.watch : Watch noSidelinkOtherwise where read := occasions [proseCommunication, v2xCommunication, a2xCommunication]

def onlyThenScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.omission, snpnSearchOffNgran)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, presenceNeeded), (.deed, registersPresence)] ++
  story 6 "ue 3" [(.fact, isUe), (.omission, addsTo forbiddenForGprs)] ++
  story 8 "ue 4" [(.fact, isUe), (.fact, lrAccepted), (.omission, removesFrom forbiddenPlmns)] ++
  story 11 "ue 5" [(.fact, isUe), (.fact, psProcedureSucceeds), (.omission, removesFrom forbiddenForGprs)] ++
  story 14 "ue 6" [(.fact, isUe), (.fact, inAGb), (.omission, addsTo laRoaming)] ++
  story 17 "ue 7" [(.fact, isUe), (.fact, hasLocation), (.omission, removesFrom plmnsAtPlace)] ++
  story 20 "ue 8" [(.fact, isUe), (.fact, inAGb), (.omission, addsTo laRegional)] ++
  story 23 "ue 9" [(.fact, isUe), (.fact, inLimitedService), (.fact, needsSidelink), (.omission, proseCommunication)]

def onlyThenSubject : Subject where
  title := "23.122: what the lists and the limited service state exclude"
  members := [⟨snpnsOnlyOverNgran.watch⟩, ⟨registersWhereNeeded.watch⟩, ⟨gprsForbiddenOnlyThen.watch⟩, ⟨forbiddenPlmnStays.watch⟩, ⟨gprsForbiddenStays.watch⟩, ⟨areaOnlyWhenForbidden.watch⟩, ⟨placeEntryStays.watch⟩, ⟨regionalOnlyAfterCause12.watch⟩, ⟨noSidelinkOtherwise.watch⟩]
  scenario := onlyThenScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
