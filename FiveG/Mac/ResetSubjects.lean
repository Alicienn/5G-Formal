import FiveG.Mac.Gaps

/-! Subjects of the rules of `Activation.lean`, `Reset.lean` and `Gaps.lean`, each with a course of events where all its members are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- An SCell is configured deactivated, activated by a MAC CE while the PCell is interrupted, used, scheduled, and deactivated when its timer expires. -/
def sCellCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, activeCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, configured sCellDeactivationTimer [] "SCell1"),
  (.fact, bwpRole firstActiveDlBwpId "SCell1" "BWP 1"), (.fact, bwpRole firstActiveUlBwpId "SCell1" "BWP 1"),
  (.cause, sCellAdded "SCell1"),
  (.fact, sCellInterruption),
  (.cause, sCellOrder false "SCell1" true), (.deed, activates sCell "SCell1"), (.deed, switchesBwp "SCell1" downlink "BWP 1"), (.deed, switchesBwp "SCell1" uplinkDir "BWP 1"),
  (.deed, starts sCellDeactivationTimer "SCell1"), (.deed, triggersReport phrWord), (.deed, sendsHarqFeedback),
  (.fact, activeCell "SCell1"), (.fact, activeBwp "SCell1" downlink "BWP 1"), (.fact, activeBwp "SCell1" uplinkDir "BWP 1"), (.noFact, sCellInterruption),
  (.cause, dlAssignment cRnti "SCell1" "SCell1 HARQ 0" 1), (.deed, starts sCellDeactivationTimer "SCell1"), (.deed, transmits srs "SCell1"),
  (.cause, expires sCellDeactivationTimer "SCell1"), (.deed, deactivates sCell "SCell1"), (.deed, stops bwpInactivityTimer "SCell1"), (.deed, deactivates activeBwpsWord "SCell1"),
  (.deed, flushes allHarq "SCell1"), (.noFact, activeCell "SCell1")]

def sCellSubject : Subject where
  title := "Activation and deactivation of an SCell"
  members := [⟨sCellActivated.watch⟩, ⟨sCellStartsDeactivated.watch⟩, ⟨sCellDeactivation.watch⟩, ⟨sCellTimerRestart.watch⟩, ⟨nothingOnDeactivated.watch⟩, ⟨feedbackDespiteInterruption.watch⟩, ⟨networkMayActivate.watch⟩]
  scenario := sCellCourse
  together := Or.inr (by decide +kernel)

/-- A DRB with PDCP duplication: activated by the Duplication MAC CE, deactivated for one secondary RLC entity, then activated for all RLC entities by a grant for the CS-RNTI. -/
def duplicationCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, configured pdcpDuplication [] "DRB1"),
  (.cause, duplicationOrder false "DRB1" true), (.deed, indicates upper duplicationActivation "DRB1"),
  (.cause, duplicationOrder true "DRB1" false [2]), (.deed, indicates upper duplicationOffRlc "DRB1" [2]),
  (.cause, fromUpper "survival time state"), (.deed, triggersReport duplicationActivation "DRB1"), (.deed, indicates upper duplicationOnAll "DRB1")]

def duplicationSubject : Subject where
  title := "Activation and deactivation of PDCP duplication"
  members := [⟨duplicationByCe.watch⟩, ⟨duplicationForAll.watch⟩, ⟨networkMayDuplicate.watch⟩]
  scenario := duplicationCourse
  together := Or.inr (by decide +kernel)

/-- Upper layers add and remove an SCell, and a timer starts with its configured value. -/
def reconfigurationCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, configured "sr-ProhibitTimer" [8] "SR0"),
  (.cause, sCellAdded "SCell1"), (.deed, initialises harqEntity "SCell1"),
  (.cause, sCellRemoved "SCell1"), (.deed, removes harqEntity "SCell1"),
  (.cause, fromUpper "transmission of an SR"), (.deed, takesValue "sr-ProhibitTimer" 8 "SR0" "sr-ProhibitTimer"), (.deed, starts "sr-ProhibitTimer" "SR0")]

def reconfigurationSubject : Subject where
  title := "Reconfiguration of the MAC entity"
  members := [⟨harqEntityOfScell.watch⟩, ⟨reconfiguredValues.watch⟩]
  scenario := reconfigurationCourse
  together := Or.inr (by decide +kernel)

/-- A reset for another reason with timers and counters running, then a reset upon RRCResume with a multicast DRX timer running. -/
def resetCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, bjOf "LCH1" 40),
  (.cause, fromUpper "transmission of an SR"), (.deed, starts "sr-ProhibitTimer" "SR0"), (.deed, starts timeAlignmentTimer "TAG0"), (.deed, sets bfiCounter 1 "PCell"), (.deed, sets lbtCounterVar 1 "PCell"),
  (.cause, macReset resetOther), (.deed, sets "Bj" 0 "LCH1"), (.deed, stops "sr-ProhibitTimer" "SR0"), (.deed, stops timeAlignmentTimer "TAG0"), (.deed, considersExpired timeAlignmentTimer "TAG0"), (.deed, performs "5.2"),
  (.deed, flushes msg3Buffer), (.deed, flushes msgABuffer), (.deed, sets lbtCounterVar 0 "PCell"), (.deed, sets bfiCounter 0 "PCell"),
  (.cause, fromUpper "multicast session"), (.deed, starts drxOnDurationPtm "G-CS-RNTI 1"),
  (.cause, macReset resetUponResume), (.deed, stops drxOnDurationPtm "G-CS-RNTI 1"), (.deed, flushes softBuffers multicastHarq), (.deed, considers nextTransmission veryFirst multicastHarq)]

def resetSubject : Subject where
  title := "Reset of the MAC entity"
  members := [⟨resetUponResumeOnly.watch⟩, ⟨resetBj.watch⟩, ⟨resetTimers.watch⟩, ⟨resetCommon.watch⟩, ⟨resetBfi.watch⟩]
  scenario := resetCourse
  together := Or.inr (by decide +kernel)

/-- A MAC PDU for the C-RNTI with a reserved LCID and, after it, an LCID of a suspended RB. -/
def erroneousCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, lcidConfigured 4), (.fact, lcidConfigured 5), (.fact, lcidUnknown 63), (.fact, lcidSuspended 5),
  (.cause, demuxPdu cRnti [4, 63, 5]), (.deed, discardsSubPdu 63), (.deed, discardsSubPdu 5), (.deed, indicates upper macSdu "" [4])]

def erroneousSubject : Subject where
  title := "Unknown, unforeseen and erroneous data"
  members := [⟨unknownLcidDiscard.watch⟩, ⟨unconfiguredLcidDiscard.watch⟩]
  scenario := erroneousCourse
  together := Or.inr (by decide +kernel)

/-- A measurement gap on the PCell while a Random Access Response is awaited, and Msg3 sent in it. -/
def gapCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inGap "PCell"),
  (.cause, fromUpper "start of a Random Access procedure"), (.deed, starts raResponseWindow),
  (.cause, drxPdcchOccasion raRnti "PCell"), (.deed, monitors (drxPdcchFor raRnti) "PCell"),
  (.cause, fromUpper "grant for Msg3"), (.deed, transmits msg3 "PCell")]

def gapSubject : Subject where
  title := "Measurement gaps"
  members := [⟨gapSilence.watch⟩, ⟨gapListening.watch⟩]
  scenario := gapCourse
  together := Or.inr (by decide +kernel)

/-- A MAC SDU of a DCCH received restarts dataInactivityTimer, which then expires. -/
def inactivityCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, configured dataInactivityTimer [10]), (.fact, channelType "4" dcch),
  (.cause, demuxPdu cRnti [4]), (.deed, indicates upper macSdu "" [4]), (.deed, starts dataInactivityTimer),
  (.cause, expires dataInactivityTimer), (.deed, indicates upper dataInactivityExpiryWord)]

def inactivitySubject : Subject where
  title := "Data inactivity monitoring"
  members := [⟨dataInactivityRestart.watch⟩, ⟨dataInactivityExpiry.watch⟩]
  scenario := inactivityCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
