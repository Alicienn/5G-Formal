import FiveG.Mac.Harq

/-! The courses of events of the subjects in `UplinkSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- The start of a course on the PCell, its TAG aligned. -/
def alignedStart (extra : List (Saying × Act)) : List (Saying × Act) :=
  [(.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0")] ++ extra ++ [(.cause, { verb := "receives a Timing Advance Command" }), (.deed, starts timeAlignmentTimer "TAG0")]

/-- The HARQ steps of a new transmission from the Multiplexing and assembly entity on a process. -/
def newFromMux (p : String) : List (Saying × Act) :=
  [(.deed, obtains mux p), (.deed, toProcess pduAndGrant p), (.deed, instructsProcess newTx p mux), (.deed, stores (harqBuffer p) mux), (.deed, storesGrant p), (.deed, instructs generateTx p)]
def retxSteps (p : String) : List (Saying × Act) :=
  [(.deed, toProcess grantAndRv p), (.deed, instructsProcess retx p), (.deed, storesGrant p), (.deed, instructs generateTx p)]

/-- Dynamic grants: a new transmission for the C-RNTI, its retransmission and feedback, a retransmission for the CS-RNTI, a grant in a MAC RAR for Msg3, a configured grant Type 2 activation, and a grant for the C-RNTI after a configured grant that completes a RACH-less handover. -/
def dynamicCourse : List Event := story 1 "UE MAC" (alignedStart [(.fact, lastNdi "PCell HARQ 0" 0), (.fact, survivalIn "PCell HARQ 0" "DRB1"), (.fact, previousUl "PCell HARQ 2" configuredGrant),
    (.fact, afterFirstPusch "PCell"), (.fact, firstPuschProcess "PCell HARQ 2"), (.fact, rachLessHoOngoing), (.fact, known "REPETITION_NUMBER from lower layers" 1)] ++ [
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]), (.deed, considers ndi toggled "PCell HARQ 0"), (.deed, delivers ulInfo "PCell" "PCell HARQ 0"), (.deed, sets repetitionNumber 1)] ++ newFromMux "PCell HARQ 0" ++ [
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 0), (.deed, considers ndi notToggled "PCell HARQ 0"), (.deed, delivers ulInfo "PCell" "PCell HARQ 0")] ++ retxSteps "PCell HARQ 0" ++ [
  (.cause, harqFeedback "PCell HARQ 0" false),
  (.cause, ulGrantOn csRnti "PCell" "PCell HARQ 0" 1), (.deed, considers ndi notToggled "PCell HARQ 0"), (.deed, delivers ulInfo "PCell" "PCell HARQ 0"),
  (.deed, { verb := "triggers", name := duplicationActivation, about := "DRB1" })] ++ retxSteps "PCell HARQ 0" ++ [
  (.cause, { verb := "receives a Random Access Response" }), (.deed, stores msg3Buffer mux),
  (.cause, ulGrantOn macRarGrant "PCell" "PCell HARQ 0" (-1)), (.deed, delivers ulInfo "PCell" "PCell HARQ 0"), (.deed, obtains msg3Buffer "PCell HARQ 0"), (.deed, toProcess pduAndGrant "PCell HARQ 0"),
  (.deed, instructsProcess newTx "PCell HARQ 0" msg3Buffer), (.deed, stores (harqBuffer "PCell HARQ 0") msg3Buffer), (.deed, storesGrant "PCell HARQ 0"), (.deed, instructs generateTx "PCell HARQ 0"),
  (.cause, ulGrantOn csRnti "PCell" "PCell HARQ 1" 0 [cgActivation]), (.deed, { verb := "triggers", name := cgConfirmation }), (.deed, keepsConfigured uplinkGrant "PCell"), (.deed, initialisesConfigured configuredGrant "PCell"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 2" 0 [newData]), (.deed, considers ndi toggled "PCell HARQ 2"), (.deed, considers rachLessHoName successfully), (.deed, indicates upper (completedNote rachLessHoName)),
  (.deed, delivers ulInfo "PCell" "PCell HARQ 2")] ++ newFromMux "PCell HARQ 2")

/-- A configured grant without cg-RetransmissionTimer: its occasion, transmission, acknowledgement, a second transmission and the expiry of configuredGrantTimer. -/
def configuredCourse : List Event := story 1 "UE MAC" (alignedStart [(.fact, known "numberOfSlotsPerFrame" 20 "PCell"), (.fact, known "numberOfSymbolsPerSlot" 14 "PCell"),
    (.fact, configured "periodicity" [140] "CG0"), (.fact, configured "nrofHARQ-Processes" [4] "CG0"), (.fact, configured configuredGrantTimer [] "CG0")] ++ [
  (.cause, configuredUl "PCell" "CG0" 1 10 0 0 0), (.deed, sets harqProcessId 3 "PCell"), (.deed, considers ndi toggled "PCell HARQ 3"), (.deed, delivers ulInfo "PCell" "PCell HARQ 3")] ++ newFromMux "PCell HARQ 3" ++ [
  (.cause, performed "PCell HARQ 3" configuredGrant "CG0" [newTx]), (.deed, starts configuredGrantTimer "PCell HARQ 3"),
  (.cause, harqFeedback "PCell HARQ 3" true), (.deed, stops configuredGrantTimer "PCell HARQ 3"),
  (.cause, performed "PCell HARQ 3" configuredGrant "CG0" [newTx]), (.deed, starts configuredGrantTimer "PCell HARQ 3"),
  (.cause, expires configuredGrantTimer "PCell HARQ 3")])

/-- A configured grant with cg-RetransmissionTimer: the UE picks a process waiting for a retransmission, the transmission meets LBT failure and the process becomes pending until its buffer is flushed. -/
def retransmissionCourse : List Event := story 1 "UE MAC" (alignedStart [(.fact, configured cgRetxTimer [] "CG1"), (.fact, availableProcess "PCell HARQ 1" false (some 3)),
    (.fact, availableProcess "PCell HARQ 2" false (some 3)), (.fact, storedFrom "PCell HARQ 1" "CG0"), (.fact, configured "TBS" [100] "CG0"), (.fact, configured "TBS" [100] "CG1")] ++ [
  (.cause, configuredUl "PCell" "CG1" 1 10 0 0 0), (.deed, sets harqProcessId 1 "PCell"), (.deed, considers ndi toggled "PCell HARQ 1"), (.deed, considers cgUciNdi toggled "PCell HARQ 1"),
  (.deed, delivers ulInfo "PCell" "PCell HARQ 1")] ++ newFromMux "PCell HARQ 1" ++ [
  (.cause, performed "PCell HARQ 1" configuredGrant "CG1" [newTx, lbtFailed]), (.deed, considers harqProcessWord pending "PCell HARQ 1"), (.fact, pendingFact harqProcessWord "PCell HARQ 1"),
  (.cause, harqFeedback "PCell HARQ 1" false), (.deed, flushes (harqBuffer "PCell HARQ 1")), (.deed, considers harqProcessWord notPending "PCell HARQ 1"), (.noFact, pendingFact harqProcessWord "PCell HARQ 1")])

/-- With lch-basedPrioritization: a configured grant with autonomousTx is cancelled by CI-RNTI, then a grant for the C-RNTI wins over another configured grant. -/
def prioritizationCourse : List Event := story 1 "UE MAC" (alignedStart [(.fact, configured "lch-basedPrioritization"), (.fact, autonomousOf "PCell HARQ 2"),
    (.fact, overlapGrant configuredGrant "PCell HARQ 3" (some 5) false true false), (.fact, lastNdi "PCell HARQ 0" 0)] ++ [
  (.deed, starts configuredGrantTimer "PCell HARQ 2"),
  (.cause, grantCancelled "PCell HARQ 2" "by CI-RNTI"), (.deed, considers uplinkGrant deprioritized "PCell HARQ 2"), (.deed, stops configuredGrantTimer "PCell HARQ 2"),
  (.cause, decides cRnti "PCell HARQ 0" (some 3)), (.deed, considers uplinkGrant prioritized "PCell HARQ 0"), (.deed, considers uplinkGrant deprioritized "PCell HARQ 3"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]), (.deed, considers ndi toggled "PCell HARQ 0"), (.deed, delivers ulInfo "PCell" "PCell HARQ 0")] ++ newFromMux "PCell HARQ 0")

end FiveG.Mac
