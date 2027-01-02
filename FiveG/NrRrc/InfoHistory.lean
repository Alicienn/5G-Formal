import FiveG.NrRrc.InfoLogging

/-! The mobility history information (38.331 5.7.9).

**A change** of cell or of state is one cause, `infoMoves name`, with a name of `infoMoveNames`. What happens to the PSCell at the same time is said by the fact `infoPsBefore`: the UE had a PSCell until this change, which then goes on, is changed, or is released. An entry is about what ends with the change: the stay in a cell, or the time without one. "The PCell" in the values is the one where the UE was until then. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc)

def infoMoves (what : String) : Act := meetsInRrc "change for the mobility history" what
def infoPsAdded := "addition of a PSCell"
def infoPsOnly := [infoPsAdded, "change of the PSCell with the same PCell", "release of the PSCell with the same PCell"]
def infoPcellChange := "change of the PCell in RRC_CONNECTED"
def infoCampsSame := "from RRC_CONNECTED to camped normally, in the cell that was the PCell"
def infoLeavesConnected := ["from RRC_CONNECTED to camped normally, in another cell", "from a suitable cell in RRC_CONNECTED to any cell selection", "from a suitable cell in RRC_CONNECTED to camped on any cell"]
def infoIdleMoves := ["change of the suitable cell where the UE was in RRC_IDLE or RRC_INACTIVE", "from camped normally to any cell selection"]
def infoCampsAgain := "from any cell selection or camped on any cell to camped normally"
def infoMoveNames : List String := infoPsOnly ++ [infoPcellChange, infoCampsSame] ++ infoLeavesConnected ++ infoIdleMoves ++ [infoCampsAgain]
/-- The stay in a PCell or a serving cell ends. -/
def infoCellEnds : SiCase := fun x => ([infoPcellChange] ++ infoLeavesConnected ++ infoIdleMoves).contains x.cause.value

/-! ## Facts and deeds -/

def infoHistorySupport := supporting "storage of mobility history information"
def infoPsSupport := supporting "PSCell mobility history information"
def infoScgTimeSupport := supporting "storing and reporting of SCG activation information in mobility history information"
/-- Facts: the UE had a PSCell until the change; a PSCell was released since the UE entered the PCell in RRC_CONNECTED; the time with the SCG activated is available; this list has no room for another entry. -/
def infoPsBefore := fact "with a PSCell until the change"
def infoPsReleasedBefore := fact "having had a PSCell release since it entered the PCell in RRC_CONNECTED"
def infoScgTimeKnown := fact "with the accumulated time in the PSCell with the SCG activated available"
def infoFull (list : String) : Act := { verb := "has no room for another entry in", name := list }
def infoHistoryVar := "VarMobilityHistoryReport"
def infoPsList := "visitedPSCellInfoList"
def infoPsReport := "visitedPSCellInfoListReport"
def infoCellList := "visitedCellInfoList"
def infoAdds (list : String) : Act := { verb := "includes an entry in", name := list, value := infoHistoryVar }
def infoDropsOldest (list : String) : Act := { verb := "removes the oldest entry of", name := list, value := infoHistoryVar }
def infoEntry (list field value : String) : Act := setsValue (field ++ " of the new entry of " ++ list) value
def infoMovesPsList := carriesOut "inclusion of visitedPSCellInfoList, as visitedPSCellInfoListReport, in the entry of visitedCellInfoList for the latest PCell"
def infoDropsPsList := releasing "visitedPSCellInfoList of VarMobilityHistoryReport"

/-! ## The cases -/

def infoPsDue : SiCase := fun x => x.is infoHistorySupport && x.is infoPsSupport && (infoPsOnly ++ [infoPcellChange, infoCampsSame] ++ infoLeavesConnected).contains x.cause.value
/-- The entry is about the stay in a PSCell; otherwise it is about the time without one. -/
def infoPsNamed : SiCase := fun x => infoPsDue x && x.cause.value != infoPsAdded && x.is infoPsBefore
def infoPsWithout : SiCase := fun x => infoPsDue x && !(x.cause.value != infoPsAdded && x.is infoPsBefore)
def infoPsListThere : SiCase := fun x => infoPsDue x || x.is (hasInfoIn infoHistoryVar infoPsList)
def infoPsListMoves : SiCase := fun x => x.is infoHistorySupport && x.is infoPsSupport && infoCellEnds x && infoPsListThere x
def infoPsCases : List (Act × SiCase) :=
  [(infoAdds infoPsList, infoPsDue), (infoDropsOldest "visitedPSCellInfoListReport of the oldest PCell entry that has one", fun x => infoPsDue x && x.is (infoFull infoPsList) && x.is (hasInfoIn infoHistoryVar infoPsReport)),
   (infoDropsOldest infoPsList, fun x => infoPsDue x && x.is (infoFull infoPsList) && x.isNot (hasInfoIn infoHistoryVar infoPsReport))] ++ failNames ("visitedCellId of the new entry of " ++ infoPsList) "PSCell until the change" infoPsNamed ++
  [(infoEntry infoPsList "timeSpent" "time in the PSCell while connected to the PCell", infoPsNamed), (infoEntry infoPsList "scgActiveDuration" "accumulated time in the PSCell with the SCG activated while connected to the PCell", fun x => infoPsNamed x && x.is infoScgTimeSupport && x.is infoScgTimeKnown),
   (infoEntry infoPsList "timeSpent" "time without PSCell since the last PSCell release in the PCell", fun x => infoPsWithout x && x.is infoPsReleasedBefore), (infoEntry infoPsList "timeSpent" "time without PSCell since entering the PCell in RRC_CONNECTED", fun x => infoPsWithout x && x.isNot infoPsReleasedBefore),
   (infoMovesPsList, infoPsListMoves), (infoDropsPsList, infoPsListMoves)]
/-- A UE that supports the storage of mobility history information and the PSCell mobility history information adds an entry to visitedPSCellInfoList of VarMobilityHistoryReport when a PSCell is added, changed or released with the same PCell, when the PCell changes in RRC_CONNECTED, and when it leaves RRC_CONNECTED for camped normally, any cell selection or camped on any cell. It adds none in another change, and another UE none at all.
    If there is no room, it first removes the oldest entry: of the visitedPSCellInfoListReport of the oldest PCell entry that has one, if there is one, otherwise of visitedPSCellInfoList.
    If it had a PSCell until the change, which the change keeps, replaces or releases, the entry is about it: visitedCellId has its global cell identity if available, otherwise its physical cell identity and carrier frequency; timeSpent is the time in it while connected to the PCell; scgActiveDuration the accumulated time in it with the SCG activated, if the UE supports this and the time is available.
    If not, and when a PSCell is added, the entry only has timeSpent: the time without PSCell since the last PSCell release in the PCell, or, without such a release, since the UE entered the PCell in RRC_CONNECTED.
    When the stay in a PCell or a serving cell ends, by a change of suitable cell or the entry in any cell selection or camped on any cell, and visitedPSCellInfoList exists, the UE puts it as visitedPSCellInfoListReport in the entry of the latest PCell, and removes it. -/
abbrev infoPsHistory : Rule (RrcDeed (infoPsCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.9.1"⟩, ⟨"38.331", "5.7.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoMoves x.cause.value) = true ∧ infoMoveNames.contains x.cause.value = true ∧ siInCases x infoPsCases
  demands x := x.done = siDue x infoPsCases
  respected := siOn (infoMoves infoPcellChange) infoMovesPsList [infoHistorySupport, infoPsSupport]
  broken := siOn (infoMoves infoCampsSame) (infoEntry infoPsList "timeSpent" "time without PSCell since entering the PCell in RRC_CONNECTED") [infoHistorySupport, infoPsSupport, infoPsReleasedBefore]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoPsHistory.watch : Watch infoPsHistory where read := rrcDeeds (infoPsCases.map (·.1))

def infoCellDue : SiCase := fun x => x.is infoHistorySupport && (infoCellEnds x || x.cause.value == infoCampsAgain)
def infoCellNamed : SiCase := fun x => x.is infoHistorySupport && infoCellEnds x
def infoCellCases : List (Act × SiCase) :=
  [(infoAdds infoCellList, infoCellDue), (infoDropsOldest infoCellList, fun x => infoCellDue x && x.is (infoFull infoCellList))] ++ failNames ("visitedCellId of the new entry of " ++ infoCellList) "PCell or serving cell until the change" infoCellNamed ++
  [(infoEntry infoCellList "timeSpent" "time in the PCell or serving cell", infoCellNamed), (infoEntry infoCellList "timeSpent" "time in any cell selection or camped on any cell", fun x => x.is infoHistorySupport && x.cause.value == infoCampsAgain)]
/-- A UE that supports the storage of mobility history information adds an entry to visitedCellInfoList, after the removal of the oldest one if there is no room, in these cases and no other. When the stay in a suitable cell ends, in NR or E-UTRA, because the UE goes to another one, in RRC_CONNECTED or not, or enters any cell selection, or camped on any cell from RRC_CONNECTED: visitedCellId has the global cell identity of this cell if available, otherwise its physical cell identity and carrier frequency, and timeSpent the time in it. When it camps normally after any cell selection or camped on any cell: timeSpent, and no visitedCellId, has the time in these states. -/
abbrev infoCellHistory : Rule (RrcDeed (infoCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.9.1"⟩, ⟨"38.331", "5.7.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoMoves x.cause.value) = true ∧ infoMoveNames.contains x.cause.value = true ∧ siInCases x infoCellCases
  demands x := x.done = siDue x infoCellCases
  respected := siOn (infoMoves infoCampsAgain) (infoAdds infoCellList) [infoHistorySupport]
  broken := siOn (infoMoves infoCampsSame) (infoAdds infoCellList) [infoHistorySupport]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoCellHistory.watch : Watch infoCellHistory where read := rrcDeeds (infoCellCases.map (·.1))

/-- visitedPSCellInfoList goes in the entry of the PCell only once the entries of this change are there, and is removed only after that. -/
abbrev infoHistoryOrder : Rule (RrcDeed [infoMovesPsList, infoDropsPsList]) where
  sources := [⟨"38.331", "5.7.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoMoves x.cause.value) = true ∧ x.done = true
  demands x := if x.isDeed infoMovesPsList then x.didEarlier (infoAdds infoCellList) = true ∧ (infoPsDue (x.retag []) = true → x.didEarlier (infoAdds infoPsList) = true) else x.didEarlier infoMovesPsList = true
  respected := siAfterDeeds (siOn (infoMoves infoPcellChange) infoDropsPsList [infoHistorySupport, infoPsSupport]) [infoMovesPsList]
  broken := siAfterDeeds (siOn (infoMoves infoPcellChange) infoMovesPsList [infoHistorySupport, infoPsSupport]) [infoAdds infoCellList]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoHistoryOrder.watch : Watch infoHistoryOrder where read := rrcDeeds [infoMovesPsList, infoDropsPsList]

/-- When it deregisters from the network, a UE that supports the storage of mobility history information releases VarMobilityHistoryReport, if stored. -/
abbrev infoDropsHistory : Rule (RrcDeed [releasing infoHistoryVar]) where
  sources := [⟨"38.331", "5.7.9.1"⟩, ⟨"38.331", "5.7.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = logDeregistered ∧ x.is infoHistorySupport = true
  demands x := x.done = x.is (hasInfoIn infoHistoryVar)
  respected := siOn logDeregistered (releasing infoHistoryVar) [infoHistorySupport, hasInfoIn infoHistoryVar]
  broken := siOn logDeregistered (releasing infoHistoryVar) [infoHistorySupport, hasInfoIn infoHistoryVar] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoDropsHistory.watch : Watch infoDropsHistory where read := rrcDeeds [releasing infoHistoryVar]

/-- A UE gets a PSCell, changes its PCell, then deregisters; another comes back from any cell selection. -/
def infoHistoryScenario : List Event := siCourse
  [siPlay (infoMoves infoPsAdded) [inRrc connectedState, infoHistorySupport, infoPsSupport] (infoPsCases ++ infoCellCases) ++
   siPlain (infoMoves infoPcellChange) [infoPsBefore, failGlobalKnown "PSCell until the change"] [infoAdds infoPsList, setsValue ("visitedCellId of the new entry of " ++ infoPsList) (failGlobal "PSCell until the change"), infoEntry infoPsList "timeSpent" "time in the PSCell while connected to the PCell", infoAdds infoCellList, infoEntry infoCellList "timeSpent" "time in the PCell or serving cell", infoMovesPsList, infoDropsPsList] ++
   knowing [hasInfoIn infoHistoryVar] ++ uponCause logDeregistered [releasing infoHistoryVar],
   siPlay (infoMoves infoCampsAgain) [infoHistorySupport] infoCellCases]
def infoHistorySubject : Subject where
  title := "Mobility history information"
  members := [⟨infoPsHistory.watch⟩, ⟨infoCellHistory.watch⟩, ⟨infoHistoryOrder.watch⟩, ⟨infoDropsHistory.watch⟩]
  scenario := infoHistoryScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
