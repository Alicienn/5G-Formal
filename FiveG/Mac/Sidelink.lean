import FiveG.Mac.Gaps

/-! What the reset of a MAC entity (38.321 5.12) asks for the sidelink, the reset for one PC5-RRC connection, and erroneous data on the SL-SCH (5.13).

## How a course says it

* Sidelink resource allocation mode 1 configured by RRC is the fact `slModeOne`. SBj of a sidelink logical channel is the fact `sbjOf channel value`.
* The sidelink specific reset is the cause `pc5Reset connection`. A logical channel of the connection is the fact `channelOfPc5 channel connection`; a timer of it runs with the connection as its key, or with a key that starts with it. A triggered procedure that is not only for this connection has the fact `alsoElsewhere procedure connection`.
* A MAC PDU received on the SL-SCH is the cause `slPdu cast lcids`, the cast type one of `unicastSl`, `groupcastSl` and `broadcastSl`. An LCID that is reserved on the SL-SCH is the fact `slReserved n`; one that is configured there, `slConfigured n`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## The sidelink in the reset of the MAC entity -/

def slModeOne := fact "configured by RRC with sidelink resource allocation mode 1"
def sbjOf (lc : String) (n : Int) : Act := known "SBj" n lc
def slHarqIds := "all HARQ process IDs of sidelink resource allocation mode 1"
def slLbtFailure := "Sidelink consistent LBT failure"
def slBsrWord := "Sidelink Buffer Status Reporting"
def slGrantConfirmation := "configured sidelink grant confirmation"
def slPrsRequest := "SL-PRS resource request"
def configuredSlGrants := "configured sidelink grants"

/-- With sidelink resource allocation mode 1, every reset but the one upon RRCResume or RRCSetup sets SBj of each logical channel to zero, also when it is due to SCG deactivation, and sets to 0 the NDI of every HARQ process ID for which the PDCCH is monitored in this mode. -/
abbrev resetSidelinkModeOne : Rule (Answer "resetSidelinkModeOne") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true
  demands x := x.fulfils (sets ndi 0 slHarqIds) = true ∧ ((x.m.facts.filter fun f => f.verb == "knows" && f.name == "SBj").all fun f => x.fulfils (sets "SBj" 0 f.about)) = true
  respected := answer _ (macReset resetForScg) [sets "SBj" 0 "SL LCH4", sets ndi 0 slHarqIds] { facts := [slModeOne, sbjOf "SL LCH4" 40] }
  broken := answer _ (macReset resetForScg) [sets ndi 0 slHarqIds] { facts := [slModeOne, sbjOf "SL LCH4" 40] } [sets "SBj" 0 "SL LCH4"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetSidelinkModeOne.watch : Watch resetSidelinkModeOne where read := readGeneral "resetSidelinkModeOne"

/-- Every reset but the one upon RRCResume or RRCSetup cancels what is triggered for the sidelink, that is the consistent LBT failure, the Buffer Status Reporting, the confirmation of a configured sidelink grant and the request for SL-PRS resources, and clears the configured sidelink grants. -/
abbrev resetSidelinkTriggers : Rule (Answer "resetSidelinkTriggers") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets ([slLbtFailure, slBsrWord, slGrantConfirmation, slPrsRequest].map (cancelsReport ·) ++ [clears configuredSlGrants]) = true
  respected := answer _ (macReset resetOther) [cancelsReport slBsrWord, clears configuredSlGrants]
  broken := answer _ (macReset resetOther) [cancelsReport slBsrWord] {} [clears configuredSlGrants]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetSidelinkTriggers.watch : Watch resetSidelinkTriggers where read := readGeneral "resetSidelinkTriggers"

/-! ## The reset for one PC5-RRC connection -/

def pc5Reset (c : String) : Act := fromUpper "Sidelink specific reset of the MAC entity" c
def channelOfPc5 (lc c : String) : Act := fact "a logical channel of the PC5-RRC connection" c lc
def alsoElsewhere (procedure c : String) : Act := fact "triggered also for something else than the PC5-RRC connection" procedure c
/-- The Sidelink processes that hold TBs of this connection. -/
def slProcessesOf (c : String) : String := "the Sidelink processes of " ++ c
def unoccupied := "unoccupied"
def slCsiReporting := "Sidelink CSI Reporting"
def slDrxIndication := "Sidelink DRX Command Indication"
def iucRequest := "Sidelink IUC-Request transmission"
def iucReporting := "Sidelink IUC-Information Reporting"
def consecutiveDtx := "numConsecutiveDTX"

/-- What may be triggered for other connections too, and is then not cancelled. -/
def onlyIfAlone : List String := [srWord, slBsrWord, slPrsRequest]
/-- All that the reset for the connection `c` asks. -/
def pc5ResetList (m : Memory) (c : String) : List Act :=
  [flushes softBuffers (slProcessesOf c), considers (slProcessesOf c) unoccupied, sets consecutiveDtx 0 c]
  ++ ((onlyIfAlone.filter fun p => !m.facts.contains (alsoElsewhere p c)) ++ [slCsiReporting, slDrxIndication, iucRequest, iucReporting]).map (cancelsReport · c)
  ++ (m.timers.filter fun tk => tk.2 == c || tk.2.startsWith (c ++ " ")).map (fun tk => stops tk.1 tk.2)
  ++ (m.facts.filter fun f => f.name == (channelOfPc5 "" "").name && f.value == c).map (sets "SBj" 0 ·.about)

/-- When upper layers ask for the sidelink specific reset for a PC5-RRC connection: the soft buffers of the Sidelink processes with TBs of this connection are flushed and these processes are unoccupied; the SR, the sidelink BSR and the SL-PRS resource request that are triggered for this connection alone are cancelled,
and so are its CSI reporting, DRX Command Indication, IUC-Request and IUC-Information procedures; its running timers stop; its numConsecutiveDTX is reset, and SBj of each of its logical channels is zero.
What is triggered for other connections too stays. -/
abbrev sidelinkSpecificReset : Rule (Answer "sidelinkSpecificReset") where
  sources := [⟨"38.321", "5.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.about ≠ ""
  demands x := x.meets (pc5ResetList x.m x.act.about) = true ∧ (onlyIfAlone.all fun p => !x.m.facts.contains (alsoElsewhere p x.act.about) || !x.does (cancelsReport p x.act.about)) = true
  respected := answer _ (pc5Reset "PC5 1") [flushes softBuffers (slProcessesOf "PC5 1"), cancelsReport slCsiReporting "PC5 1", stops "sl-CSI timer" "PC5 1"] { facts := [alsoElsewhere srWord "PC5 1"], timers := [("sl-CSI timer", "PC5 1"), ("sl-CSI timer", "PC5 2")] }
  broken := answer _ (pc5Reset "PC5 1") [flushes softBuffers (slProcessesOf "PC5 1"), cancelsReport srWord "PC5 1"] { facts := [alsoElsewhere srWord "PC5 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkSpecificReset.watch : Watch sidelinkSpecificReset where read := look (answering _ fun s => s.saying == .cause && s.act == pc5Reset s.act.about)

/-! ## Erroneous data on the SL-SCH -/

def unicastSl := "unicast on the SL-SCH"
def groupcastSl := "groupcast on the SL-SCH"
def broadcastSl := "broadcast on the SL-SCH"
def slPdu (cast : String) (lcids : List Int) : Act := { verb := "receives a MAC PDU on the SL-SCH", name := cast, numbers := lcids }
def slReserved (n : Int) : Act := fact "an LCID value reserved on the SL-SCH" "" (toString n)
def slConfigured (n : Int) : Act := configured "LCID on the SL-SCH" [] (toString n)
def slUnconfigured (m : Memory) (n : Int) : Bool := !m.is (slReserved n) && !m.has "LCID on the SL-SCH" (toString n)

/-- In a MAC PDU received on the SL-SCH, the subPDU with an LCID value that is not configured is discarded, and for broadcast or groupcast so is the one with a reserved LCID value: its MAC SDU does not reach upper layers. -/
abbrev sidelinkSubPduDiscard : Rule (Answer "sidelinkSubPduDiscard") where
  sources := [⟨"38.321", "5.13"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.act.numbers.any fun n => slUnconfigured x.m n || (x.act.name != unicastSl && x.m.is (slReserved n))) = true
  demands x := ∀ n ∈ x.act.numbers, (slUnconfigured x.m n || (x.act.name != unicastSl && x.m.is (slReserved n))) = true → x.fulfils (discardsSubPdu n) = true ∧ x.does (indicates upper macSdu "" [n]) = false
  respected := answer _ (slPdu groupcastSl [4, 40, 5]) [indicates upper macSdu "" [4], discardsSubPdu 40, indicates upper macSdu "" [5]] { facts := [slConfigured 4, slConfigured 5, slReserved 40] }
  broken := answer _ (slPdu unicastSl [4, 9]) [indicates upper macSdu "" [4], indicates upper macSdu "" [9]] { facts := [slConfigured 4] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkSubPduDiscard.watch : Watch sidelinkSubPduDiscard where read := look (answering _ (causeIs "receives a MAC PDU on the SL-SCH"))

/-- In a MAC PDU received on the SL-SCH for unicast, the subPDU with a reserved LCID value is discarded with all the subPDUs after it, whatever their LCID. -/
abbrev sidelinkRestDiscard : Rule (Answer "sidelinkRestDiscard") where
  sources := [⟨"38.321", "5.13"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = unicastSl ∧ (x.act.numbers.any fun n => x.m.is (slReserved n)) = true
  demands x := ∀ n ∈ x.act.numbers.dropWhile fun n => !x.m.is (slReserved n), x.fulfils (discardsSubPdu n) = true ∧ x.does (indicates upper macSdu "" [n]) = false
  respected := answer _ (slPdu unicastSl [4, 40, 5]) [indicates upper macSdu "" [4], discardsSubPdu 40, discardsSubPdu 5] { facts := [slConfigured 4, slConfigured 5, slReserved 40] }
  broken := answer _ (slPdu unicastSl [4, 40, 5]) [indicates upper macSdu "" [4], discardsSubPdu 40, indicates upper macSdu "" [5]] { facts := [slConfigured 4, slConfigured 5, slReserved 40] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkRestDiscard.watch : Watch sidelinkRestDiscard where read := look (answering _ (causeIs "receives a MAC PDU on the SL-SCH"))

/-! ## A course -/

/-- A UE with two PC5-RRC connections receives on the SL-SCH a groupcast PDU and a unicast PDU with a reserved LCID; one connection is reset, then the whole entity. -/
def sidelinkCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, slModeOne), (.fact, sbjOf "SL LCH4" 40), (.fact, channelOfPc5 "SL LCH4" "PC5 1"), (.fact, slConfigured 4), (.fact, slConfigured 5), (.fact, slReserved 40), (.fact, alsoElsewhere srWord "PC5 1"),
  (.cause, slPdu groupcastSl [4, 40, 5, 9]), (.deed, indicates upper macSdu "" [4]), (.deed, discardsSubPdu 40), (.deed, indicates upper macSdu "" [5]), (.deed, discardsSubPdu 9),
  (.cause, slPdu unicastSl [4, 40, 5]), (.deed, indicates upper macSdu "" [4]), (.deed, discardsSubPdu 40), (.deed, discardsSubPdu 5), (.deed, starts "sl-CSI timer" "PC5 1"),
  (.cause, pc5Reset "PC5 1"), (.deed, flushes softBuffers (slProcessesOf "PC5 1")), (.deed, considers (slProcessesOf "PC5 1") unoccupied), (.deed, cancelsReport slBsrWord "PC5 1"), (.deed, stops "sl-CSI timer" "PC5 1"),
  (.deed, sets consecutiveDtx 0 "PC5 1"), (.deed, sets "SBj" 0 "SL LCH4"),
  (.cause, macReset resetOther), (.deed, sets "SBj" 0 "SL LCH4"), (.deed, sets ndi 0 slHarqIds), (.deed, cancelsReport slBsrWord), (.deed, clears configuredSlGrants)]

def sidelinkSubject : Subject where
  title := "The sidelink in the reset of a MAC entity, and erroneous data on the SL-SCH"
  members := [⟨resetSidelinkModeOne.watch⟩, ⟨resetSidelinkTriggers.watch⟩, ⟨sidelinkSpecificReset.watch⟩, ⟨sidelinkSubPduDiscard.watch⟩, ⟨sidelinkRestDiscard.watch⟩]
  scenario := sidelinkCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
