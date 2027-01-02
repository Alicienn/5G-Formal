import FiveG.NrRrc.MeasWords

/-! What the UE does with a measConfig (38.331 5.5.2.1 to 5.5.2.8): the lists of objects, of report configurations and of measIds, the quantity configuration, and what each change does to a measurement that is under way. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-- The UE applies a message that has measConfig. -/
def measHeeds {l : List Act} (x : RrcDeed l) : Bool := (reconfHeeds x || resumeHeeds x) && x.message.has "measConfig"

/-! ## The steps -/

/-- The fields of measConfig, in the order in which the UE treats them, each with its clause. -/
def measSteps : List (String × String) :=
  [("measObjectToRemoveList", "5.5.2.4"), ("measObjectToAddModList", "5.5.2.5"), ("reportConfigToRemoveList", "5.5.2.6"), ("reportConfigToAddModList", "5.5.2.7"), ("quantityConfig", "5.5.2.8"), ("measIdToRemoveList", "5.5.2.2"),
   ("measIdToAddModList", "5.5.2.3"), ("measGapConfig", "5.5.2.9"), ("measGapSharingConfig", "5.5.2.11"), ("effectiveMeasWindowConfig", "5.5.2.12")]
def measStepCases : List (Act × SiCase) := measSteps.map fun (f, c) => (actsAs c, siField f)
/-- For each of these fields of the measConfig received, and only with it, the UE performs the procedure of its clause: measObjectToRemoveList 5.5.2.4, measObjectToAddModList 5.5.2.5, reportConfigToRemoveList 5.5.2.6, reportConfigToAddModList 5.5.2.7, quantityConfig 5.5.2.8, measIdToRemoveList 5.5.2.2, measIdToAddModList 5.5.2.3, measGapConfig 5.5.2.9, measGapSharingConfig 5.5.2.11, effectiveMeasWindowConfig 5.5.2.12. -/
abbrev measTakesSteps : Rule (RrcDeed (measStepCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ siInCases x measStepCases
  demands x := x.done = siDue x measStepCases
  respected := reconfAt [("measConfig", present), ("quantityConfig", present)] (actsAs "5.5.2.8")
  broken := reconfAt [("measConfig", present), ("measIdToAddModList", "3")] (actsAs "5.5.2.2")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measTakesSteps.watch : Watch measTakesSteps where read := rrcDeeds (measStepCases.map (·.1))

/-- The place of a clause among the steps. -/
def measPlace (clause : String) : Nat := (measSteps.map (·.2)).idxOf clause
/-- The UE takes these steps in the order of the clause: objects, report configurations, quantities, measIds, gaps, gap sharing, window, and in each list the removals first. When it takes one, it has taken none of the later ones yet. -/
abbrev measStepsInOrder : Rule (RrcDeed (measStepCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ x.done = true
  demands x := (measSteps.all fun (_, c) => !x.didEarlier (actsAs c) || measPlace c ≤ measPlace x.deed.name) = true
  respected := reconfAt [("measConfig", present), ("measIdToRemoveList", "3"), ("measIdToAddModList", "3")] (actsAs "5.5.2.3") (earlier := [actsAs "5.5.2.2"])
  broken := reconfAt [("measConfig", present), ("measIdToRemoveList", "3"), ("measIdToAddModList", "3")] (actsAs "5.5.2.2") (earlier := [actsAs "5.5.2.3"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measStepsInOrder.watch : Watch measStepsInOrder where read := rrcDeeds (measStepCases.map (·.1))

/-- The parameters of VarMeasConfig that a message sets: the field that gives the value, with the condition that it is the one chosen. Those of the quantity configuration go by RAT; of s-MeasureConfig, the message has the choice and, in a field of its name, the RSRP threshold that the value stands for. -/
def measSettings : List (String × String × String) :=
  [("quantityConfigNR-List", "quantityConfig", present), ("quantityConfigEUTRA", "quantityConfig", present), ("quantityConfigUTRA-FDD", "quantityConfig", present), ("quantityConfigCLI", "quantityConfig", present),
   ("ssb-RSRP", "s-MeasureConfig", "ssb-RSRP"), ("csi-RSRP", "s-MeasureConfig", "csi-RSRP"), ("speedStatePars", "measConfig", present)]
def measSetting := "setting of a parameter of VarMeasConfig"
def measSetsParam (group field value : String) : Act := rcfAct measSetting (measOf group field) [("value", value)]
/-- In the VarMeasConfig of the cell group of the message, the UE sets these parameters to the value received, when the message has them, and sets no other, in no other variable and to no other value: in quantityConfig the parameters of each RAT for which the received quantityConfig has some; ssb-RSRP of s-MeasureConfig when the received s-MeasureConfig is set to ssb-RSRP, otherwise csi-RSRP of s-MeasureConfig, to the RSRP threshold that it stands for; speedStatePars. -/
abbrev measSetsParams : Rule (RrcDeed [rcfKind measSetting]) where
  sources := [⟨"38.331", "5.5.2.1"⟩, ⟨"38.331", "5.5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := x.done = (measSettings.any fun (f, outer, choice) => (rcfEntry x).name == measOf (rcfGroup x) f && x.message.says outer choice && x.message.has f && (rcfEntry x).get "value" == x.message.get f)
  respected := reconfAt [("measConfig", present), ("s-MeasureConfig", "csi-RSRP"), ("csi-RSRP", "-100 dBm")] (measSetsParam "MCG" "csi-RSRP" "-100 dBm")
  broken := reconfAt [("measConfig", present), ("s-MeasureConfig", "csi-RSRP"), ("csi-RSRP", "-100 dBm")] (measSetsParam "MCG" "ssb-RSRP" "-100 dBm")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSetsParams.watch : Watch measSetsParams where read := rrcDeeds [rcfKind measSetting]

/-! ## The entries of the lists -/

/-- The UE had this object, or this report configuration, before the message; had this measId. With a full configuration it has none any more. -/
def measHad {l : List Act} (x : RrcDeed l) (kind id : String) : Bool := !reconfFull x && measHas x kind id
def measHadId {l : List Act} (x : RrcDeed l) (id : String) : Bool := !reconfFull x && (measLink x id).isSome
/-- The message lists this item. -/
def measInList {l : List Act} (x : RrcDeed l) (list item : String) : Bool := measListed (x.message.all list) (rcfGroup x) item
/-- The message removes this object, or report configuration, that the UE had. -/
def measLoses {l : List Act} (x : RrcDeed l) (kind list id : String) : Bool := measHad x kind id && measInList x list id
/-- The measId goes: the message lists it for removal, or removes its object or its report configuration. -/
def measLosesId {l : List Act} (x : RrcDeed l) (id : String) : Bool :=
  measHadId x id && (measInList x "measIdToRemoveList" id || (measLink x id).any fun a => measLoses x measObjectKind "measObjectToRemoveList" (word a.about) || measLoses x measReportKind "reportConfigToRemoveList" a.value)
def measRemake (what : String) : Act := carriesOut ("replacement of the contents of an entry of " ++ what ++ " in VarMeasConfig")
def measAdd (what : String) : Act := carriesOut ("addition of an entry to " ++ what ++ " in VarMeasConfig")
def measStays (kind removals : String) : SiCase := fun x => measHad x kind (reconfItem x) && !measLoses x kind removals (reconfItem x)
def measListCases : List (Act × SiCase) :=
  let listed (f : String) : SiCase := fun x => measInList x f (reconfItem x)
  [(reconfDropsObject, fun x => measLoses x measObjectKind "measObjectToRemoveList" (reconfItem x)),
   (measRemake "measObjectList", fun x => listed "measObjectToAddModList" x && measStays measObjectKind "measObjectToRemoveList" x), (measAdd "measObjectList", fun x => listed "measObjectToAddModList" x && !measStays measObjectKind "measObjectToRemoveList" x),
   (reconfDropsReport, fun x => measLoses x measReportKind "reportConfigToRemoveList" (reconfItem x)),
   (measRemake "reportConfigList", fun x => listed "reportConfigToAddModList" x && measStays measReportKind "reportConfigToRemoveList" x), (measAdd "reportConfigList", fun x => listed "reportConfigToAddModList" x && !measStays measReportKind "reportConfigToRemoveList" x),
   (reconfDropsMeasId, fun x => measLosesId x (reconfItem x)),
   (measRemake "measIdList", fun x => listed "measIdToAddModList" x && measHadId x (reconfItem x) && !measLosesId x (reconfItem x)), (measAdd "measIdList", fun x => listed "measIdToAddModList" x && !(measHadId x (reconfItem x) && !measLosesId x (reconfItem x)))]
/-- In the VarMeasConfig of the cell group that the message configures, and not in that of the other, the UE removes the object of each measObjectId of measObjectToRemoveList, the report configuration of each reportConfigId of reportConfigToRemoveList, and the measId of each entry of measIdToRemoveList, if it has them; with an object or a report configuration go all the measIds that link it.
    For each entry of measObjectToAddModList, reportConfigToAddModList and measIdToAddModList it gives the entry that it has the value received, or adds a new one if it has none. The fields of an object that are lists of their own are left to the rule on them. Each of these only in its case. -/
abbrev measKeepsLists : Rule (RrcDeed (measListCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.1"⟩, ⟨"38.331", "5.5.2.2"⟩, ⟨"38.331", "5.5.2.3"⟩, ⟨"38.331", "5.5.2.4"⟩, ⟨"38.331", "5.5.2.5"⟩, ⟨"38.331", "5.5.2.6"⟩, ⟨"38.331", "5.5.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measListCases []
  demands x := x.done = siDue x measListCases
  respected := reconfAt [("measConfig", present), ("measObjectToRemoveList", "2")] (reconfOn reconfDropsMeasId "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measObject "MCG 2" []]
  broken := reconfAt [("measConfig", present), ("reportConfigToAddModList", "1")] (reconfOn (measAdd "reportConfigList") "MCG 1") [measReport "MCG 1" []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measKeepsLists.watch : Watch measKeepsLists where read := rrcDeeds (measListCases.map (·.1))

/-- The lists inside an object, each with the field that removes from it and the one that adds to it or changes it. An entry is known by its physCellId, its pci-RangeIndex or the identity of its resource pool. -/
def measInnerLists : List (String × String) :=
  [("cellsToRemoveList", "cellsToAddModList"), ("excludedCellsToRemoveList", "excludedCellsToAddModList"), ("allowedCellsToRemoveList", "allowedCellsToAddModList"), ("tx-PoolMeasToRemoveList", "tx-PoolMeasToAddModList"),
   ("ssb-PositionQCL-CellsToRemoveList", "ssb-PositionQCL-CellsToAddModList"), ("cca-CellsToRemoveList", "cca-CellsToAddModList")]
/-- The objects, without their cell group, that the message changes and that the UE keeps. -/
def measChanged {l : List Act} (x : RrcDeed l) : List String :=
  (x.message.all "measObjectToAddModList").filter fun n => measHad x measObjectKind (measOf (rcfGroup x) n) && !measLoses x measObjectKind "measObjectToRemoveList" (measOf (rcfGroup x) n)
/-- The deed is on the entry "17 of MCG 2": the entry 17 of a list of the object 2. `test` is asked with the object, by its number, and the entry. -/
def measInner (test : RrcDeed [] → String → String → Bool) (list : String) : SiCase := fun x =>
  (measChanged x).any fun n => ((x.message.all (resumeEntryOf list ("measObject " ++ n))).any fun e => resumeEntryOf e (measOf (rcfGroup x) n) == reconfItem x && test x n e)
def measInnerHad (x : RrcDeed []) (add n e : String) : Bool := (measHeld x measObjectKind (measOf (rcfGroup x) n)).says add e
def measWhole (list : String) : Act := carriesOut ("replacement of the whole " ++ list ++ " of an object by the one received")
def measInnerCases : List (Act × SiCase) := measInnerLists.flatMap fun (remove, add) =>
  let kept (x : RrcDeed []) (n e : String) : Bool := measInnerHad x add n e && !x.message.says (resumeEntryOf remove ("measObject " ++ n)) e
  [(discarding ("entry of " ++ add ++ " of an object"), measInner (fun x n e => measInnerHad x add n e) remove), (measRemake (add ++ " of an object"), measInner kept add), (measAdd (add ++ " of an object"), measInner (fun x n e => !kept x n e) add), (measWhole add, fun _ => false)]
/-- When the message changes an object that the UE has, each of these lists of the object is changed entry by entry and is never replaced as a whole by the one received: cellsToAddModList, excludedCellsToAddModList, allowedCellsToAddModList, tx-PoolMeasToAddModList, ssb-PositionQCL-CellsToAddModList and cca-CellsToAddModList.
    The UE removes the entry of each identity that the remove list of the same name has, if it is there; for each entry of the list received it replaces the one with the same identity, or adds a new one if there is none. It changes no other entry. -/
abbrev measKeepsInnerLists : Rule (RrcDeed (measInnerCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ (measChanged x ≠ []) ∧ rcfJudged x measInnerCases []
  demands x := x.done = siDue x measInnerCases
  respected := reconfAt [("measConfig", present), ("measObjectToAddModList", "2"), ("cellsToAddModList of measObject 2", "17")] (reconfOn (measRemake "cellsToAddModList of an object") "17 of MCG 2") [measObject "MCG 2" [("cellsToAddModList", "17")]]
  broken := reconfAt [("measConfig", present), ("measObjectToAddModList", "2"), ("cellsToAddModList of measObject 2", "18")] (reconfOn (measWhole "cellsToAddModList") "MCG 2") [measObject "MCG 2" [("cellsToAddModList", "17")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measKeepsInnerLists.watch : Watch measKeepsInnerLists where read := rrcDeeds (measInnerCases.map (·.1))

/-! ## A measurement that is under way starts anew -/

/-- The change of an object leaves this measId alone: the UE supports uplink PDCP delay measurements upon the update of an object, and the report configuration has ul-DelayValueConfig or ul-ExcessDelayConfig. -/
def measDelaySupport := supporting "Uplink PDCP delay measurements upon MO update"
def measSpared {l : List Act} (x : RrcDeed l) (id : String) : Bool := x.is measDelaySupport && ((measReportOf x id).has "ul-DelayValueConfig" || (measReportOf x id).has "ul-ExcessDelayConfig")
/-- The message touches this measId, so that its measurement starts anew. -/
def measTouched {l : List Act} (x : RrcDeed l) (id : String) : Bool :=
  measInList x "measIdToAddModList" id || measLosesId x id ||
  (measHadId x id && ((x.message.has "quantityConfig" && measGroup id == rcfGroup x) || (measLink x id).any fun a =>
    (measHad x measReportKind a.value && measInList x "reportConfigToAddModList" a.value) || (measHad x measObjectKind (word a.about) && measInList x "measObjectToAddModList" (word a.about) && !measSpared x id)))
def measResetsInfo := carriesOut "reset of the information associated with the measId, such as timeToTrigger"
def measResetCases : List (Act × SiCase) :=
  (measDropsEntry, fun x => measTouched x (reconfItem x) && measHas x measEntryKind (reconfItem x)) :: (measResetsInfo, fun x => measTouched x (reconfItem x)) ::
  [measPeriodic, t321, t322].map fun t => (stops t, fun x => measTouched x (reconfItem x) && measRuns x t (reconfItem x))
/-- For each measId that the measConfig touches, and for no other, the UE removes its entry from VarMeasReportList if there is one, stops the one of its periodical reporting timer, T321 and T322 that runs, and resets the information associated with it, such as timeToTrigger. The measConfig touches a measId:
    of measIdToRemoveList, if the UE has it; of measIdToAddModList; of an object or a report configuration that it removes; of a report configuration that it changes; of an object that it changes, unless the UE supports the uplink PDCP delay measurements upon such a change and the report configuration has ul-DelayValueConfig or ul-ExcessDelayConfig; and every measId of the cell group when it has quantityConfig. -/
abbrev measStartsAnew : Rule (RrcDeed (measResetCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.2"⟩, ⟨"38.331", "5.5.2.3"⟩, ⟨"38.331", "5.5.2.4"⟩, ⟨"38.331", "5.5.2.5"⟩, ⟨"38.331", "5.5.2.6"⟩, ⟨"38.331", "5.5.2.7"⟩, ⟨"38.331", "5.5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ rcfJudged x measResetCases []
  demands x := x.done = siDue x measResetCases
  respected := reconfAt [("measConfig", present), ("reportConfigToAddModList", "1")] (reconfOn (stops measPeriodic) "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [], reconfOn (timerRuns measPeriodic) "MCG 3"]
  broken := reconfAt [("measConfig", present), ("measObjectToAddModList", "2")] (reconfOn measDropsEntry "MCG 3") [measDelaySupport, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measObject "MCG 2" [], measReport "MCG 1" [("ul-DelayValueConfig", setupValue)], measEntry "MCG 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measStartsAnew.watch : Watch measStartsAnew where read := rrcDeeds (measResetCases.map (·.1))

/-- Kind for `reconfHas`: a CSI logged measurement configuration with csi-LoggedMeasurementEventTriggerConfig, of a serving cell whose servingCellMO goes with the quantityConfig received. -/
def measCsiLog := "CSI logged measurement configuration with an event, of a serving cell whose servingCellMO goes with the quantityConfig"
def measResetsCsi := carriesOut "reset of the information associated with the CSI logged measurement configuration, such as timeToTrigger"
/-- On a quantityConfig, the UE also resets the information associated with each CSI logged measurement configuration that has csi-LoggedMeasurementEventTriggerConfig, for each serving cell with a servingCellMO associated with this quantityConfig; for no other, and not by a measConfig without quantityConfig. -/
abbrev measResetsCsiLogs : Rule (RrcDeed [measResetsCsi]) where
  sources := [⟨"38.331", "5.5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ (reconfFull x = false ∨ x.message.has "quantityConfig" = true)
  demands x := x.done = (x.message.has "quantityConfig" && reconfOwns x measCsiLog)
  respected := reconfAt [("measConfig", present), ("quantityConfig", present)] (reconfOn measResetsCsi "1") [reconfHas measCsiLog "1"]
  broken := reconfAt [("measConfig", present), ("quantityConfig", present)] (reconfOn measResetsCsi "1")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measResetsCsiLogs.watch : Watch measResetsCsiLogs where read := rrcDeeds [measResetsCsi]

/-! ## What the addition of a measId starts -/

/-- A field of the object or the report configuration of this measId of measIdToAddModList, once the lists of the message are applied: from the message if it brings the entry, otherwise from the variable. -/
def measNow {l : List Act} (x : RrcDeed l) (kind list measId f : String) : Option String :=
  (x.message.get (resumeEntryOf (kind ++ "Id") ("measId " ++ measId))).bind fun n =>
    if (x.message.all list).contains n then x.message.get (resumeEntryOf f (kind ++ " " ++ n)) else (measHeld x kind (measOf (rcfGroup x) n)).get f
def measObjectNow {l : List Act} (x : RrcDeed l) (measId f : String) : Option String := measNow x measObjectKind "measObjectToAddModList" measId f
def measReportNow {l : List Act} (x : RrcDeed l) (measId f : String) : Option String := measNow x measReportKind "reportConfigToAddModList" measId f
/-- The timer that the addition of this measId starts, with its value. -/
def measTimer {l : List Act} (x : RrcDeed l) (measId : String) : Option (String × String) :=
  let r := measReportNow x measId
  let fr := measObjectNow x measId "FR"
  let nr := measObjectNow x measId "measObject" == some "measObjectNR"
  let auto := (r "useAutonomousGaps").isSome
  let oneRx := x.is FiveG.NrIdle.oneRxBranch
  if r "reportType" == some "reportCGI" then
    if measObjectNow x measId "measObject" == some "measObjectEUTRA" then some (t321, if auto then "200 ms" else "1 s")
    else if nr && fr == some "FR1" then some (t321, if auto && oneRx && siEitherRedCap x then "3 s" else "2 s")
    else if nr && fr == some "FR2" then some (t321, if !auto then "16 s" else if oneRx && x.is FiveG.NrIdle.redCapUe then "6 s" else "5 s") else none
  else if r "reportType" == some "reportSFTD" && nr && (r "drx-SFTD-NeighMeas").isSome then
    if fr == some "FR1" then some (t322, "3 s") else if fr == some "FR2" then some (t322, "24 s") else none
  else none
def measTimerDeeds : List Act := ["200 ms", "1 s", "2 s", "3 s", "5 s", "6 s", "16 s"].map (reconfStarts t321) ++ ["3 s", "24 s"].map (reconfStarts t322)
/-- For each measId of measIdToAddModList, the UE starts:
    when its report configuration has the reportType reportCGI, T321: for an object of E-UTRA with 200 ms if useAutonomousGaps is there and 1 s if not; for an NR object in FR1 with 2 s, or with 3 s if useAutonomousGaps is there and the UE is a RedCap or eRedCap UE with one Rx branch; for one in FR2 with 16 s without useAutonomousGaps, and with it 5 s, or 6 s for a RedCap UE with one Rx branch;
    when the reportType is reportSFTD in a report configuration for NR with drx-SFTD-NeighMeas, T322: with 3 s for an object in FR1, with 24 s for one in FR2.
    It starts neither for another measId, nor with another value. -/
abbrev measStartsTimers : Rule (RrcDeed measTimerDeeds) where
  sources := [⟨"38.331", "5.5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := x.done = ((x.message.all "measIdToAddModList").any fun n => measOf (rcfGroup x) n == reconfItem x && measTimer x n == some (x.deed.name, x.deed.value))
  respected := reconfAt [("measConfig", present), ("measIdToAddModList", "3"), ("measObjectId of measId 3", "2"), ("reportConfigId of measId 3", "1")] (reconfOn (reconfStarts t321 "16 s") "MCG 3") [measObject "MCG 2" [("measObject", "measObjectNR"), ("FR", "FR2")], measReport "MCG 1" [("reportType", "reportCGI")]]
  broken := reconfAt [("measConfig", present), ("measIdToAddModList", "3"), ("measObjectId of measId 3", "2"), ("reportConfigId of measId 3", "1")] (reconfOn (reconfStarts t321 "6 s") "MCG 3") [FiveG.NrIdle.eRedCapUe, FiveG.NrIdle.oneRxBranch, measObject "MCG 2" [("measObject", "measObjectNR"), ("FR", "FR2")], measReport "MCG 1" [("reportType", "reportCGI"), ("useAutonomousGaps", setupValue)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measStartsTimers.watch : Watch measStartsTimers where read := rrcDeeds measTimerDeeds

def measScellReport := "reportOnScellActivation"
def measScellOn := asksLower "enable the measurement reporting for fast unknown SCell activation"
def measScellOff := asksLower "disable the measurement reporting for fast unknown SCell activation"
def measScellCases : List (Act × SiCase) :=
  [(measScellOn, fun x => (x.message.all "measIdToAddModList").any fun n => measOf (rcfGroup x) n == reconfItem x && measReportNow x n "reportType" == some measScellReport),
   (measScellOff, fun x => measHadId x (reconfItem x) && measInList x "measIdToRemoveList" (reconfItem x) && (measReportOf x (reconfItem x)).says "reportType" measScellReport)]
/-- When a measId of measIdToAddModList has a report configuration with the reportType reportOnScellActivation, the UE tells lower layers to enable the measurement reporting for the fast activation of an unknown SCell; when one of measIdToRemoveList that it has is removed and had such a report configuration, it tells them to disable it. It does so for no other measId of these lists. -/
abbrev measScellActivation : Rule (RrcDeed (measScellCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.2"⟩, ⟨"38.331", "5.5.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x ∧ (siDue x measScellCases = true ∨ (reconfFull x = false ∧ measLosesId x (reconfItem x) = measInList x "measIdToRemoveList" (reconfItem x)))
  demands x := x.done = siDue x measScellCases
  respected := reconfAt [("measConfig", present), ("measIdToRemoveList", "3")] (reconfOn measScellOff "MCG 3") [reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportType", measScellReport)]]
  broken := reconfAt [("measConfig", present), ("measIdToAddModList", "3"), ("reportConfigId of measId 3", "1")] (reconfOn measScellOn "MCG 3") [measReport "MCG 1" [("reportType", "periodical")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measScellActivation.watch : Watch measScellActivation where read := rrcDeeds (measScellCases.map (·.1))

/-! ## The subjects -/

/-- What the UE of the scenarios holds. -/
def measConfigHeld : List Act :=
  [asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 1" "MCG 5", measObject "MCG 2" [], measObject "MCG 5" [("cellsToAddModList", "17"), ("cellsToAddModList", "18")], measReport "MCG 1" [("reportType", measScellReport)], measEntry "MCG 3", measEntry "MCG 4",
   reconfOn (timerRuns measPeriodic) "MCG 3", reconfHas measCsiLog "1"]
/-- A UE gets a measConfig that removes an object with its measId, changes an object and its cells, and adds a measurement. -/
def measListsScenario : List Event :=
  let first := receivesRrc (reconfMsg [("measConfig", present), ("measObjectToRemoveList", "2"), ("measObjectToAddModList", "5"), ("cellsToRemoveList of measObject 5", "17"), ("cellsToAddModList of measObject 5", "18"), ("cellsToAddModList of measObject 5", "19"),
      ("measIdToAddModList", "6"), ("measObjectId of measId 6", "5"), ("reportConfigId of measId 6", "1")])
  siCourse [reconfTurn first measConfigHeld [measStepCases] ++ reconfPlayed first measConfigHeld measListCases ["MCG 2", "MCG 3", "MCG 5", "MCG 6"] ++ reconfPlayed first measConfigHeld (measInnerCases.take 4) ["17 of MCG 5", "18 of MCG 5", "19 of MCG 5"]]
def measListsSubject : Subject where
  title := "The lists of a measurement configuration"
  members := [⟨measTakesSteps.watch⟩, ⟨measStepsInOrder.watch⟩, ⟨measKeepsLists.watch⟩, ⟨measKeepsInnerLists.watch⟩]
  scenario := measListsScenario
  together := Or.inr (by decide +kernel)

/-- A UE gets new quantities for its measurements, and a second measurement of the same kind; another gets, on SRB3, a measurement for its SCG that reads the identity of an E-UTRA cell. -/
def measRestartScenario : List Event :=
  let first := receivesRrc (reconfMsg [("measConfig", present), ("quantityConfig", present), ("quantityConfigEUTRA", "a"), ("measIdToAddModList", "6"), ("measObjectId of measId 6", "5"), ("reportConfigId of measId 6", "1")])
  siCourse
  [reconfTurn first measConfigHeld [] ++ [measResetCases, measScellCases].flatMap (reconfPlayed first measConfigHeld · ["MCG 3", "MCG 4", "MCG 6", "SCG 3"]) ++ [(.deed, measSetsParam "MCG" "quantityConfigEUTRA" "a"), (.deed, reconfOn measResetsCsi "1")],
   siPlain (receivesRrc (reconfMsg [("measConfig", present), ("measIdToAddModList", "3"), ("measObjectId of measId 3", "2"), ("reportConfigId of measId 3", "1"), ("speedStatePars", "a")]) reconfSrb3)
     [asSecurityOn, measObject "SCG 2" [("measObject", "measObjectEUTRA")], measReport "SCG 1" [("reportType", "reportCGI")]] [actsAs "5.5.2.3", reconfOn (reconfStarts t321 "1 s") "SCG 3", measSetsParam "SCG" "speedStatePars" "a"] [reconfOn (reconfStarts t321 "200 ms") "SCG 3", measSetsParam "MCG" "speedStatePars" "a"]]
def measRestartSubject : Subject where
  title := "What a measurement configuration does to measurements under way"
  members := [⟨measSetsParams.watch⟩, ⟨measStartsAnew.watch⟩, ⟨measResetsCsiLogs.watch⟩, ⟨measStartsTimers.watch⟩, ⟨measScellActivation.watch⟩]
  scenario := measRestartScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
