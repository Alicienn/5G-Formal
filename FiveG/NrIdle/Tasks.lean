import FiveG.NrIdle.Reading

/-! Which tasks of RRC_IDLE and RRC_INACTIVE belong to the NAS of the UE and which to its AS (38.304 table 4.2-1). -/
namespace FiveG.NrIdle
open FiveG.Nas (snpnMode isUe story)

/-- An occasion for a task of table 4.2-1. `layer`: who had it, "NAS" or "AS". `snpnMode`: the UE operates in SNPN access mode.
From: 38.304 4.2 -/
structure LayerTask where
  layer : String
  task : String
  snpnMode : Bool := false
  done : Bool := true
deriving DecidableEq

def nasTasksOutsideSnpnMode : List String :=
  ["maintain a list of PLMNs in priority order", "select a PLMN in automatic or manual mode, and request AS to select a cell belonging to it", "evaluate reports of available PLMNs and associated CAG-IDs from AS for PLMN selection",
   "maintain a list of equivalent PLMN identities", "maintain applicable disaster roaming information for available PLMNs, with potential disaster PLMNs",
   "request AS to search for available CAGs, to support manual CAG selection", "evaluate reports of available CAGs from AS for CAG selection",
   "provide the list of equivalent PLMN identities to AS", "maintain the Allowed CAG list and the optional CAG-only indication with their PLMN IDs, and provide them to AS", "select a CAG and request AS to select a cell belonging to it, to support manual CAG selection"]
def nasTasksInSnpnMode : List String :=
  ["maintain a list of SNPNs", "select an SNPN in automatic or manual mode, and request AS to select a cell belonging to it", "evaluate reports of available SNPNs from AS for SNPN selection", "maintain a list of equivalent SNPN identities",
   "provide the list of equivalent SNPN identities to AS"]
def nasTasksInBothModes : List String :=
  ["control cell selection", "maintain a list of Forbidden Tracking Areas and provide it to AS", "maintain a list of PLMNs not allowed to operate at the present UE location and provide it to AS",
   "maintain a list of PLMNs with associated access technology restrictions and provide it to AS", "maintain the network slices and NSAG information and provide them to AS",
   "register the UE as active after power on", "register the presence of the UE in a registration area", "deregister the UE when shutting down", "control and restrict location registration for a UE in eCall Only Mode"]
def asTasksOutsideSnpnMode : List String :=
  ["search for available PLMNs", "report available PLMNs and associated CAG-IDs with associated RATs to NAS, on request or autonomously", "report applicable disaster roaming information for available PLMNs autonomously, with potential disaster PLMNs",
   "search for cells broadcasting a CAG-ID, to support manual CAG selection", "read the HRNN, if broadcast, for each CAG-ID of a cell found, to support manual CAG selection",
   "report the CAG-IDs found with manual CAG selection allowed indicator, HRNN and PLMN to NAS, to support manual CAG selection", "on selection of a CAG by NAS, select any acceptable or suitable cell belonging to it, and indicate to NAS that access is possible"]
def asTasksInSnpnMode : List String :=
  ["search for available SNPNs, considering only NR cells", "report available SNPNs to NAS autonomously", "report autonomously to NAS the information on SNPN access with subscription of a different Credentials Holder, whether onboarding is enabled, and the supported GINs",
   "on request from NAS, report available SNPNs with their HRNNs, if available, to support manual SNPN selection"]
def asTasksInBothModes : List String :=
  ["search for the PLMN in the associated RATs that are set for it, and in other RATs", "perform measurements to support PLMN or SNPN selection", "synchronise to a broadcast channel to identify found PLMNs or SNPNs", "perform measurements needed to support cell selection",
   "detect and synchronise to a broadcast channel, and receive and handle broadcast information", "forward NAS system information to NAS", "search for a suitable cell, and respond to NAS whether it is found", "camp on a cell found that satisfies the cell selection criteria",
   "perform measurements needed to support cell reselection", "change cell if a more suitable cell is found", "derive cell reselection priorities for slice-based cell reselection", "report registration area information to NAS",
   "register the presence of the UE in a RAN-based notification area, periodically or when entering a new one"]
def tasksOf (layer : String) (snpnMode : Bool) : List String :=
  if layer = nasLayer then (if snpnMode then nasTasksInSnpnMode else nasTasksOutsideSnpnMode) ++ nasTasksInBothModes
  else if layer = asLayer then (if snpnMode then asTasksInSnpnMode else asTasksOutsideSnpnMode) ++ asTasksInBothModes
  else []

def layerTasks (es : List Event) : List (Nat × LayerTask) := observe (fun s => if s.judged? "performs the task of a layer" then [⟨s.act.value, s.act.name, s.before.is snpnMode, s.saying == .deed⟩] else []) es

/-- NAS and AS each perform their tasks of table 4.2-1: those for the access mode of the UE, and those for both. -/
abbrev layersDoTheirTasks : Rule LayerTask where
  sources := [⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["NAS", "AS"]
  applies x := x.task ∈ tasksOf x.layer x.snpnMode
  demands x := x.done = true
  respected := { layer := nasLayer, task := "maintain a list of SNPNs", snpnMode := true }
  broken := { layer := asLayer, task := "search for available PLMNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def layersDoTheirTasks.watch : Watch layersDoTheirTasks where read := layerTasks

/-- A task that table 4.2-1 gives only to the other layer is not performed by this one. RNA update, for instance, is not applicable to NAS. -/
abbrev tasksStayInTheirLayer : Rule LayerTask where
  sources := [⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["NAS", "AS"]
  applies x := x.done = true ∧ (x.task ∈ tasksOf nasLayer false ++ tasksOf nasLayer true ++ tasksOf asLayer false ++ tasksOf asLayer true)
  demands x := x.task ∈ tasksOf x.layer false ++ tasksOf x.layer true
  respected := { layer := asLayer, task := "register the presence of the UE in a RAN-based notification area, periodically or when entering a new one" }
  broken := { layer := nasLayer, task := "register the presence of the UE in a RAN-based notification area, periodically or when entering a new one" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tasksStayInTheirLayer.watch : Watch tasksStayInTheirLayer where read := layerTasks

/-- The table sets the tasks of one access mode apart from those of the other: a layer does not perform a task that it has only in the other mode. Outside SNPN access mode it neither searches for SNPNs nor reports them, for instance; in it, it handles no CAG and no list of PLMNs in priority order. -/
abbrev tasksStayInTheirMode : Rule LayerTask where
  sources := [⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["NAS", "AS"]
  applies x := x.done = true ∧ x.task ∈ tasksOf x.layer false ++ tasksOf x.layer true
  demands x := x.task ∈ tasksOf x.layer x.snpnMode
  respected := { layer := nasLayer, task := "maintain a list of SNPNs", snpnMode := true }
  broken := { layer := asLayer, task := "search for cells broadcasting a CAG-ID, to support manual CAG selection", snpnMode := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tasksStayInTheirMode.watch : Watch tasksStayInTheirMode where read := layerTasks

/-- One UE performs all the tasks of each layer, first outside SNPN access mode, then in it. -/
def tasksScenario : List Event :=
  let all (snpn : Bool) := (tasksOf nasLayer snpn).map (fun t => (FiveG.Nas.Saying.deed, performsTask nasLayer t)) ++ (tasksOf asLayer snpn).map fun t => (.deed, performsTask asLayer t)
  story 1 "ue" ([(.fact, isUe)] ++ all false ++ [(.fact, snpnMode)] ++ all true)

def tasksSubject : Subject where
  title := "38.304: tasks of NAS and AS in idle and inactive mode"
  members := [⟨layersDoTheirTasks.watch⟩, ⟨tasksStayInTheirLayer.watch⟩, ⟨tasksStayInTheirMode.watch⟩]
  scenario := tasksScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
