import FiveG.Mac.Exhibit

/-! Shorter procedures of the end of 38.321 clause 5: the SL-BCH (5.23), the PRS processing window (5.24), the request of a positioning measurement gap (5.25), positioning SRS in RRC_INACTIVE (5.26), activation and deactivation of the SCG (5.29), the FR2 UL gap (5.30), and the first PUSCH of a RACH-less handover (5.33).

## How a course says it

* A positioning measurement gap request triggered and not cancelled is `pendingFact posMgRequest gap value`, `value` one of `toActivate` and `toDeactivate`; the same value and gap are in the demand of upper layers, in the deed that triggers and in the MAC CE.
* The RSRP of the downlink pathloss reference now is the fact `rsrpNow v`; the one stored for a time alignment validation is the variable `storedRsrp`, about `forPosSrs` or `forCgSdt`.
* The PSCell of a deactivated SCG is told by the fact `groupDeactivated`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## SL-BCH (5.23) -/

def slBch := "SL-BCH"
def sendSlBch : Act := fromUpper "send SL-BCH"
def receiveSlBch : Act := fromUpper "receive SL-BCH"
def sbcch := "SBCCH"
def decodeSlBch := "receive and attempt to decode the SL-BCH"
/-- A TB on the SL-BCH was received, successfully decoded or not. -/
def slBchTb (ok : Bool) : Act := { verb := "receives a TB on the SL-BCH", numbers := [if ok then 1 else 0] }

/-- When it is instructed to send SL-BCH, the entity obtains the MAC PDU from SBCCH, delivers it to the physical layer and instructs it to generate a transmission. -/
abbrev slBchSent : Rule (Answer "slBchSent") where
  sources := [⟨"38.321", "5.23.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (obtains sbcch slBch) = true ∧ x.meets [indicates lower "MAC PDU" slBch, instructs generateTx slBch] = true
  respected := answer _ (sendSlBch) [obtains sbcch slBch, indicates lower "MAC PDU" slBch, instructs generateTx slBch]
  broken := answer _ (sendSlBch) [obtains sbcch slBch, instructs generateTx slBch]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBchSent.watch : Watch slBchSent where read := look (answeringAll "slBchSent" (fun s => s.saying == .cause && s.act == sendSlBch))

/-- When it needs to receive SL-BCH, the entity receives the SL-BCH and attempts to decode it. -/
abbrev slBchDecoded : Rule (Answer "slBchDecoded") where
  sources := [⟨"38.321", "5.23.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (performs decodeSlBch) = true
  respected := answer _ (receiveSlBch) [performs decodeSlBch]
  broken := answer _ (receiveSlBch) [] {} [performs decodeSlBch]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBchDecoded.watch : Watch slBchDecoded where read := look (answeringAll "slBchDecoded" (fun s => s.saying == .cause && s.act == receiveSlBch))

/-- The MAC PDU of a TB on the SL-BCH is delivered to upper layers if the TB was successfully decoded, and not otherwise. -/
abbrev slBchDelivered : Rule (Answer "slBchDelivered") where
  sources := [⟨"38.321", "5.23.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly (indicates upper decodedPdu slBch) (x.act.num == some 1) = true
  respected := answer _ (slBchTb true) [indicates upper decodedPdu slBch]
  broken := answer _ (slBchTb false) [indicates upper decodedPdu slBch]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBchDelivered.watch : Watch slBchDelivered where read := look (answeringAll "slBchDelivered" (causeIs "receives a TB on the SL-BCH"))

/-! ## PRS processing window (5.24) -/

/-- On this cell, symbols come that an activated PRS processing window affects, in which PRS has priority over the DL channels and signals. -/
def prsSymbols (c : String) : Act := reaches "symbols of an activated PRS processing window with PRS prioritized" c
/-- It receives this on the cell in these symbols: DL-SCH, PDCCH. -/
def receivesOn (what c : String) : Act := { verb := "receives", name := what, about := c }
def dlSch := "DL-SCH"
def raListens (m : Memory) : Bool := m.runs raResponseWindow || m.runs contentionResolutionTimer || m.runs msgBResponseWindow
def watchesPdcch {k : String} (x : Answer k) (c : String) : Bool := x.did.any fun a => a.about == c && ((a.verb == "monitors" && a.name.startsWith "PDCCH") || a == receivesOn forPdcch c)

/-- In the symbols that an activated PRS processing window affects while PRS has the priority, the entity monitors the PDCCH as the Random Access procedure says if ra-ResponseWindow, ra-ContentionResolutionTimer or msgB-ResponseWindow runs; if none of them runs, it receives neither DL-SCH nor PDCCH. -/
abbrev prsWindowListening : Rule (Answer "prsWindowListening") where
  sources := [⟨"38.321", "5.24"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (if raListens x.m then watchesPdcch x x.act.about else !watchesPdcch x x.act.about && !x.does (receivesOn dlSch x.act.about)) = true
  respected := answer _ (prsSymbols "PCell") [monitors forPdcch "PCell"] { timers := [(raResponseWindow, "")] }
  broken := answer _ (prsSymbols "PCell") [receivesOn dlSch "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsWindowListening.watch : Watch prsWindowListening where read := look (answeringAll "prsWindowListening" (fun s => s.saying == .cause && s.act == prsSymbols s.act.about))

/-! ## Request of a positioning measurement gap (5.25) -/

def toActivate := "activation"
def toDeactivate := "deactivation"
def asksGapRequest (gap what : String) : Act := { fromUpper posMgRequest gap with value := what }
def dropsGapRequest : Act := fromUpper ("cancel the " ++ posMgRequest)
def gapRequestAllowed := fact "configured with the request of positioning measurement gaps by UL MAC CE"
def triggersGapRequest (gap what : String) : Act := { triggersReport posMgRequest gap with value := what }
def pendingGapRequests (m : Memory) : List (String × String) := (m.facts.filter fun f => f.verb == "is" && f.name == "pending " ++ posMgRequest).map fun f => (f.about, f.value)
def isGapRequest (s : Step) : Bool := s.isDeed "triggers" posMgRequest
def gapConfigured (m : Memory) (gap : String) : Bool := m.has positioningGap gap && m.is gapRequestAllowed

/-- A UE configured with a pre-configured positioning measurement gap and with the request of its activation or deactivation by UL MAC CE may request the network to activate or deactivate the gap with that MAC CE. -/
abbrev gapRequestMay : Rule (Answer "gapRequestMay") where
  sources := [⟨"38.321", "5.25"⟩]
  strength := .may
  actors := ["UE"]
  applies x := gapConfigured x.m x.act.about = true
  demands x := x.act.value ∈ [toActivate, toDeactivate]
  respected := { m := { facts := [configured positioningGap [] "Gap 2", gapRequestAllowed] }, act := triggersGapRequest "Gap 2" toActivate, cause := asksGapRequest "Gap 2" toActivate }
  broken := { m := { facts := [configured positioningGap [] "Gap 2", gapRequestAllowed] }, act := triggersGapRequest "Gap 2" "", cause := asksGapRequest "Gap 2" toActivate }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapRequestMay.watch : Watch gapRequestMay where read := look (answeringAll "gapRequestMay" (isGapRequest))

/-- A UE requests the activation or deactivation of a positioning measurement gap only when it is configured with this pre-configured gap and with the request by UL MAC CE, and only as upper layers ask: for that gap, and for what they want of it. -/
abbrev gapRequestOnlyAsked : Rule (Answer "gapRequestOnlyAsked") where
  sources := [⟨"38.321", "5.25"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := True
  demands x := gapConfigured x.m x.act.about = true ∧ x.cause = asksGapRequest x.act.about x.act.value
  respected := { m := { facts := [configured positioningGap [] "Gap 2", gapRequestAllowed] }, act := triggersGapRequest "Gap 2" toActivate, cause := asksGapRequest "Gap 2" toActivate }
  broken := { m := { facts := [configured positioningGap [] "Gap 2"] }, act := triggersGapRequest "Gap 2" toActivate, cause := asksGapRequest "Gap 2" toActivate }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapRequestOnlyAsked.watch : Watch gapRequestOnlyAsked where read := look (answeringAll "gapRequestOnlyAsked" (isGapRequest))

/-- When upper layers trigger the sending of a positioning measurement gap request, the request triggered before, if any, is cancelled, and another is triggered as they ask. -/
abbrev gapRequestReplaced : Rule (Answer "gapRequestReplaced") where
  sources := [⟨"38.321", "5.25"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := ((pendingGapRequests x.m).all fun p => !x.skips (cancelsReport posMgRequest p.1)) = true ∧ x.fulfils (triggersGapRequest x.act.about x.act.value) = true
  respected := answer _ (asksGapRequest "Gap 2" toActivate) [cancelsReport posMgRequest "Gap 1", triggersGapRequest "Gap 2" toActivate] { facts := [configured positioningGap [] "Gap 2", gapRequestAllowed, pendingFact posMgRequest "Gap 1" toActivate] }
  broken := answer _ (asksGapRequest "Gap 2" toActivate) [triggersGapRequest "Gap 2" toActivate] { facts := [pendingFact posMgRequest "Gap 1" toActivate] } [cancelsReport posMgRequest "Gap 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapRequestReplaced.watch : Watch gapRequestReplaced where read := look (answeringAll "gapRequestReplaced" (fun s => causeIs "is told by upper layers" s && s.act.name == posMgRequest))

/-- The requests that the event makes useless: all of them when upper layers say so; the one for a gap that has just been activated, or deactivated, as it asked. -/
def uselessRequests (m : Memory) (a : Act) : List String :=
  if a == dropsGapRequest then (pendingGapRequests m).map (·.1)
  else ((pendingGapRequests m).filter fun p => p.1 == a.about && ((a == activates positioningGap a.about && p.2 == toActivate) || (a == deactivates positioningGap a.about && p.2 == toDeactivate))).map (·.1)

/-- A triggered positioning measurement gap request is cancelled when upper layers indicate that it should be, and when its gap is already activated, or deactivated, as it asks. -/
abbrev gapRequestCancelled : Rule (Answer "gapRequestCancelled") where
  sources := [⟨"38.321", "5.25"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := uselessRequests x.m x.act ≠ []
  demands x := ((uselessRequests x.m x.act).all fun g => x.fulfils (cancelsReport posMgRequest g)) = true
  respected := answer _ (dropsGapRequest) [cancelsReport posMgRequest "Gap 1"] { facts := [pendingFact posMgRequest "Gap 1" toActivate] }
  broken := answer _ (dropsGapRequest) [] { facts := [pendingFact posMgRequest "Gap 1" toActivate] } [cancelsReport posMgRequest "Gap 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapRequestCancelled.watch : Watch gapRequestCancelled where read := look (answeringAll "gapRequestCancelled" (fun s => s.saying == .cause || s.isDeed "activates" positioningGap || s.isDeed "deactivates" positioningGap))

def gapRequestValue (what : String) : Int := if what == toActivate then 1 else 0
def srForGapRequest : Act := triggersSr "positioning measurement gap request" "" ""

/-- While a positioning measurement gap request is triggered and not cancelled: if UL-SCH resources for a new transmission can take its MAC CE with its subheader as a result of logical channel prioritization, the MAC CE is generated as upper layers ask (this gap, activation or deactivation), and the request is cancelled; otherwise an SR for it is triggered, and no MAC CE is generated. -/
abbrev gapRequestSent : Rule (Answer "gapRequestSent") where
  sources := [⟨"38.321", "5.25"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pendingGapRequests x.m ≠ []
  demands x := ((pendingGapRequests x.m).all fun p => if roomFor x posMgRequest then x.does (includesFor posMgRequest p.1 [gapRequestValue p.2]) && !x.skips (cancelsReport posMgRequest p.1) && !x.does srForGapRequest
    else !(x.did.any fun a => a.verb == "includes in the MAC PDU" && a.name == posMgRequest) && !x.skips srForGapRequest) = true
  respected := answer _ (newTxOn "PCell") [includesFor posMgRequest "Gap 1" [1], cancelsReport posMgRequest "Gap 1"] { facts := [pendingFact posMgRequest "Gap 1" toActivate, fits posMgRequest] }
  broken := answer _ (newTxOn "PCell") [includesFor posMgRequest "Gap 1" [0], cancelsReport posMgRequest "Gap 1"] { facts := [pendingFact posMgRequest "Gap 1" toActivate, fits posMgRequest] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapRequestSent.watch : Watch gapRequestSent where read := look (answeringAll "gapRequestSent" (isUlOpportunity))

/-! ## Positioning SRS in RRC_INACTIVE (5.26) -/

def storedRsrp := "stored RSRP of the downlink pathloss reference"
def forPosSrs := "positioning SRS in RRC_INACTIVE"
def forCgSdt := "CG-SDT"
def rsrpNow (v : Int) : Act := known "RSRP of the downlink pathloss reference" v
def rsrpOf (m : Memory) : Option Int := m.knows "RSRP of the downlink pathloss reference"
def posSrsConfig := "SRS transmission in RRC_INACTIVE"
/-- Upper layers give the configuration for positioning SRS in RRC_INACTIVE, or for CG-SDT. -/
def configuresRsrpUse (for_ : String) : Act := fromUpper "configuration" for_
/-- Upper layers indicate that the stored RSRP is to be updated, for the SRS positioning validity area. -/
def updateRsrp : Act := fromUpper "update of the stored RSRP"
/-- A Timing Advance Command or an Absolute Timing Advance Command was received for the Random Access procedure. -/
def raGaveTa := fact "given a Timing Advance Command by the Random Access procedure"
/-- The step has the RSRP stored for positioning SRS stored or updated. -/
def storesPosRsrp (m : Memory) (a : Act) : Bool :=
  a == configuresRsrpUse forPosSrs || (m.has posSrsConfig && ((a.verb == "receives the MAC CE" && a.name == taCommand)
    || (a.verb == "considers" && a.name == raProcedure && a.value == successfully && m.is raGaveTa) || (a == updateRsrp && m.is srsValidityArea)))

/-- When the UE receives the configuration for SRS transmission in RRC_INACTIVE, the entity stores the current RSRP of the downlink pathloss reference. Once configured, it updates the stored value with the current one when a Timing Advance Command MAC CE is received, when a Random Access procedure is successfully completed for which a Timing Advance Command or an Absolute one was received, and, with an SRS positioning validity area, when upper layers indicate that it is to be updated. -/
abbrev posRsrpStored : Rule (Answer "posRsrpStored") where
  sources := [⟨"38.321", "5.26.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := storesPosRsrp x.m x.act = true ∧ (rsrpOf x.m).isSome = true
  demands x := (rsrpOf x.m).all (x.gives storedRsrp · forPosSrs) = true
  respected := answer _ (receivesCe taCommand [20]) [sets storedRsrp (-9000) forPosSrs] { facts := [configured posSrsConfig, rsrpNow (-9000)] }
  broken := answer _ (receivesCe taCommand [20]) [] { facts := [configured posSrsConfig, rsrpNow (-9000)] } [sets storedRsrp (-9000) forPosSrs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def posRsrpStored.watch : Watch posRsrpStored where read := look (answeringAll "posRsrpStored" (fun s => s.saying == .cause || s.isDeed "considers" raProcedure))

/-- The RSRP stored for SRS transmission in RRC_INACTIVE changes at no other event: a deed that gives it a value follows the reception of the configuration, a Timing Advance Command MAC CE, the success of a Random Access procedure that brought a Timing Advance Command, or an indication of upper layers with a validity area. -/
abbrev posRsrpKept : Rule (Answer "posRsrpKept") where
  sources := [⟨"38.321", "5.26.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (storesPosRsrp x.m x.cause || (x.m.is raGaveTa && x.m.has posSrsConfig)) = true
  respected := { m := { facts := [configured posSrsConfig] }, act := sets storedRsrp (-9000) forPosSrs, cause := receivesCe taCommand [20] }
  broken := { m := { facts := [configured posSrsConfig] }, act := sets storedRsrp (-9000) forPosSrs, cause := updateRsrp }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def posRsrpKept.watch : Watch posRsrpKept where read := look (answeringAll "posRsrpKept" (fun s => s.isDeed "sets" storedRsrp && s.act.about == forPosSrs))

def taOfPosSrs := "TA for SRS transmission in RRC_INACTIVE"
/-- The stored RSRP and the current one differ by no more than the threshold, when it is configured. -/
def withinThreshold (stored now threshold : Option Int) : Bool := threshold.all fun t => match stored, now with | some s, some n => (s - n).natAbs ≤ t.natAbs | _, _ => false
def posTaValid (m : Memory) : Bool :=
  let area := m.is srsValidityArea
  withinThreshold (m.number storedRsrp forPosSrs) (rsrpOf m) (m.param (if area then "inactivePosSRS-ValidityAreaRSRP" else "inactivePosSRS-RSRP-ChangeThreshold"))
    && m.timers.any fun t => t.1 == (if area then posSrsAreaTimer else posSrsTimer)

/-- The entity considers the TA for SRS transmission in RRC_INACTIVE valid exactly when the RSRP of the downlink pathloss reference of the camped cell has neither increased nor decreased, since the stored value, by more than inactivePosSRS-RSRP-ChangeThreshold if configured, and inactivePosSRS-TimeAlignmentTimer runs; with an SRS positioning validity area, by more than inactivePosSRS-ValidityAreaRSRP if configured, and inactivePosSRS-ValidityAreaTAT runs. -/
abbrev posTaValidity : Rule (Answer "posTaValidity") where
  sources := [⟨"38.321", "5.26.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.act.value == validWord) = posTaValid x.m
  respected := { m := { facts := [rsrpNow (-9200), configured "inactivePosSRS-RSRP-ChangeThreshold" [300]], values := [sets storedRsrp (-9000) forPosSrs], timers := [(posSrsTimer, "")] }, act := considers taOfPosSrs validWord, cause := { verb := "begins" } }
  broken := { m := { facts := [rsrpNow (-9400), configured "inactivePosSRS-RSRP-ChangeThreshold" [300]], values := [sets storedRsrp (-9000) forPosSrs], timers := [(posSrsTimer, "")] }, act := considers taOfPosSrs validWord, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def posTaValidity.watch : Watch posTaValidity where read := look (answeringAll "posTaValidity" (fun s => s.isDeed "considers" taOfPosSrs))

/-- An occasion of a periodic or semi-persistent positioning SRS resource set configured for RRC_INACTIVE. A semi-persistent one is activated by its MAC CE. -/
def posSrsOccasion (set : String) : Act := reaches "occasion of positioning SRS" set
def semiPersistent (set : String) : Act := fact "a semi-persistent positioning SRS resource set" "" set
def activatedSet (set : String) : Act := fact "activated by a MAC CE for SP positioning SRS" "" set
/-- The conditions of TS 38.213 7.3.1 and of TS 38.214 6.2.1.4 for positioning SRS are satisfied. -/
def posSrsConditions := fact "within the conditions of the physical layer for positioning SRS"
def transmitPosSrs := "transmit positioning SRS"

/-- In RRC_INACTIVE, lower layers are instructed to transmit the periodic positioning SRS, or the semi-persistent one that a MAC CE activated, when the TA of the configured positioning SRS is valid (5.26.2) and the conditions of TS 38.213 7.3.1 and TS 38.214 6.2.1.4 are satisfied. Otherwise they are not. -/
abbrev posSrsInstructed : Rule (Answer "posSrsInstructed") where
  sources := [⟨"38.321", "5.26.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is rrcInactive = true ∧ x.m.has posSrsConfig = true
  demands x := x.exactly (instructs transmitPosSrs x.act.about) (posTaValid x.m && x.m.is posSrsConditions && (!x.m.is (semiPersistent x.act.about) || x.m.is (activatedSet x.act.about))) = true
  respected := answer _ (posSrsOccasion "Set 3") [instructs transmitPosSrs "Set 3"] { facts := [rrcInactive, configured posSrsConfig, posSrsConditions], timers := [(posSrsTimer, "")] }
  broken := answer _ (posSrsOccasion "Set 3") [instructs transmitPosSrs "Set 3"] { facts := [rrcInactive, configured posSrsConfig, posSrsConditions] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def posSrsInstructed.watch : Watch posSrsInstructed where read := look (answeringAll "posSrsInstructed" (fun s => s.saying == .cause && s.act == posSrsOccasion s.act.about))

/-! ## The SCG (5.29) -/

def scgWord := "SCG"
def scgTold (on : Bool) : Act := fromUpper (if on then "SCG activated" else "SCG deactivated")
def isScgTold (on : Bool) (s : Step) : Bool := s.saying == .cause && s.act == scgTold on
def raNeededForScg := "Random Access procedure needed for SCG activation"
/-- Beam failure detection of the PSCell has reached its maximum. -/
def psCellBeamLost (m : Memory) (c : String) : Bool := (keysOf m c).any fun key => match m.number bfiCounter key, m.param instanceMax key with | some n, some k => k ≤ n | _, _ => false
def ptagTimed (m : Memory) (c : String) : Bool := (m.tagsOf c).any fun t => m.isPtag t && m.runs timeAlignmentTimer t

/-- When upper layers indicate that the SCG is activated, the entity indicates to them that a Random Access procedure is needed for it if BFI_COUNTER of the PSCell has reached beamFailureInstanceMaxCount or the timeAlignmentTimer of the PTAG does not run; otherwise it does not. -/
abbrev scgActivationNeedsRa : Rule (Answer "scgActivationNeedsRa") where
  sources := [⟨"38.321", "5.29"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly (indicates upper raNeededForScg) (psCellBeamLost x.m (spCellName x.m) || !ptagTimed x.m (spCellName x.m)) = true
  respected := answer _ (scgTold true) [indicates upper raNeededForScg, activates scgWord] { facts := [cell spCell "PSCell", inTag "PSCell" "PTAG", ptag "PTAG"] }
  broken := answer _ (scgTold true) [indicates upper raNeededForScg] { facts := [cell spCell "PSCell", inTag "PSCell" "PTAG", ptag "PTAG"], timers := [(timeAlignmentTimer, "PTAG")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivationNeedsRa.watch : Watch scgActivationNeedsRa where read := look (answeringAll "scgActivationNeedsRa" (isScgTold true))

/-- The parts of the normal operation of the SCG on the PSCell. -/
def normalScg : List String := ["SRS transmission", "CSI reporting", "PDCCH monitoring", "PUCCH transmission", "RACH transmission"]
def appliesScg (what c : String) : Act := { verb := "applies normal SCG operation", name := what, about := c }

/-- When upper layers indicate that the SCG is activated, the entity activates it, initialises again the suspended configured uplink grants Type 1 of the PSCell, if any, from the stored configuration, sets Bj of each logical channel to zero, and applies normal operation on the PSCell: SRS, CSI reporting, PDCCH monitoring, PUCCH and RACH. -/
abbrev scgActivated : Rule (Answer "scgActivated") where
  sources := [⟨"38.321", "5.29"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (activates scgWord) = true ∧ (!x.m.is (suspendedType1 (spCellName x.m)) || x.fulfils (initialisesConfigured cgType1Grants (spCellName x.m))) = true
    ∧ ((x.m.facts.filter fun f => f.verb == "knows" && f.name == "Bj").all fun f => x.gives "Bj" 0 f.about) = true ∧ x.meets (normalScg.map (appliesScg · (spCellName x.m))) = true
  respected := answer _ (scgTold true) [indicates upper raNeededForScg, activates scgWord, sets "Bj" 0 "LCH1", appliesScg "CSI reporting" "PSCell"] { facts := [cell spCell "PSCell", bjOf "LCH1" 30] }
  broken := answer _ (scgTold true) [activates scgWord] { facts := [cell spCell "PSCell"] } [appliesScg "PDCCH monitoring" "PSCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivated.watch : Watch scgActivated where read := look (answeringAll "scgActivated" (isScgTold true))

/-- When upper layers indicate that the SCG is deactivated, the entity deactivates all its SCells (5.9) and the SCG, clears the configured downlink assignments and the configured uplink grants Type 2 of the PSCell, suspends its configured uplink grants Type 1, resets MAC (5.12), and flushes all its HARQ buffers. -/
abbrev scgDeactivatedSteps : Rule (Answer "scgDeactivatedSteps") where
  sources := [⟨"38.321", "5.29"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets ((cellNames x.m sCell).map sCellDeactivated ++ [deactivates scgWord, clears configuredAssignment (spCellName x.m), clears cgType2Grants (spCellName x.m), suspends cgType1Grants (spCellName x.m), performs "5.12", flushes allHarq (spCellName x.m)]) = true
  respected := answer _ (scgTold false) [deactivates scgWord, clears configuredAssignment "PSCell", clears cgType2Grants "PSCell", suspends cgType1Grants "PSCell", performs "5.12", flushes allHarq "PSCell"] { facts := [cell spCell "PSCell"] }
  broken := answer _ (scgTold false) [deactivates scgWord, clears configuredAssignment "PSCell", clears cgType2Grants "PSCell", clears cgType1Grants "PSCell"] { facts := [cell spCell "PSCell"] } [suspends cgType1Grants "PSCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgDeactivatedSteps.watch : Watch scgDeactivatedSteps where read := look (answeringAll "scgDeactivatedSteps" (isScgTold false))

/-- What is not done on the PSCell of a deactivated SCG: a transmission of SRS, UL-SCH, PUCCH, RACH, a CSI report, the monitoring of the PDCCH. -/
def isScgUse (a : Act) : Bool := a.verb == "transmits" || a.verb == "reports" || (a.verb == "monitors" && a.name.startsWith "PDCCH")

/-- While the SCG is deactivated, the entity does not transmit SRS, UL-SCH, PUCCH or RACH on the PSCell, does not report CSI for it, and does not monitor the PDCCH on it. -/
abbrev scgSilent : Rule (Answer "scgSilent") where
  sources := [⟨"38.321", "5.29"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := psCellOff x.m x.act.about = true
  demands x := x.did = []
  respected := { m := { facts := [cell spCell "PSCell", groupDeactivated] }, act := transmits srs "PSCell", cause := { verb := "begins" }, omitted := [transmits srs "PSCell"] }
  broken := { m := { facts := [cell spCell "PSCell", groupDeactivated] }, act := transmits srs "PSCell", cause := { verb := "begins" }, did := [transmits srs "PSCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgSilent.watch : Watch scgSilent where read := look (saidOrNot "scgSilent" isScgUse)

/-! ## The FR2 UL gap (5.30) -/

/-- The cell is in an FR2 UL gap that ul-GapFR2-Config configures. -/
def inUlGap (c : String) : Act := fact "inside an FR2 UL gap" "" c
/-- The cell is one of FR2 with a single carrier or intra-band carrier aggregation; or of FR2 inter-band carrier aggregation. -/
def fr2OneBand (c : String) : Act := fact "on FR2 with a single carrier or intra-band carrier aggregation" "" c
def fr2InterBand (c : String) : Act := fact "on FR2 with inter-band carrier aggregation" "" c
def txSupportUlGap := fact "supports tx-Support-UL-GapFR2"
def cgUlSch := "UL-SCH of a configured uplink grant"
def pucchSr := "SR on PUCCH"
def lrr := "link recovery request on PUCCH"
/-- CSI reports during the activation of an SCell, with the time in ms from the slot of the command to the gap that collides, and the CQI index, or 0 for an L1-RSRP at the lowest level. -/
def activationCqi := "CQI report during SCell activation"
def activationRsrp := "L1-RSRP report during SCell activation"
def activationReport (what c : String) (ms level : Int) : Act := { transmits what c with numbers := [ms, level] }
def ulGapAllows (a : Act) : Bool :=
  [preambleTx, msg3, msgAPayload, cgUlSch, drxModeBReport, pucchSr, reportIndication, lrr].contains a.name
  || ([activationCqi, activationRsrp].contains a.name && (a.at 0).any (10 ≤ ·) && (a.at 1).any (· != 0))

/-- During an FR2 UL gap, on a Serving Cell of FR2 with a single carrier or intra-band aggregation, or of FR2 inter-band aggregation when the UE does not support tx-Support-UL-GapFR2, the entity transmits nothing but: a PRACH preamble; UL-SCH for Msg3, the MSGA payload or a configured grant; a mode-B UE-initiated CSI report; on PUCCH an SR, a UE Initiated Report Indication or a link recovery request;
and, during the activation of an SCell, a CQI report with a non-zero index or an L1-RSRP report that is not the lowest, when at least 10 ms separate the slot of the activation command (of the SCell or of the CSI report) from the gap that collides with the report. -/
abbrev ulGapTransmissions : Rule (Answer "ulGapTransmissions") where
  sources := [⟨"38.321", "5.30"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (inUlGap x.act.about) = true ∧ (x.m.is (fr2OneBand x.act.about) || (x.m.is (fr2InterBand x.act.about) && !x.m.is txSupportUlGap)) = true
  demands x := ulGapAllows x.act = true ∨ x.did = []
  respected := { m := { facts := [inUlGap "SCell2", fr2OneBand "SCell2"] }, act := activationReport activationCqi "SCell2" 12 5, cause := { verb := "begins" }, did := [activationReport activationCqi "SCell2" 12 5] }
  broken := { m := { facts := [inUlGap "SCell2", fr2OneBand "SCell2"] }, act := activationReport activationCqi "SCell2" 8 5, cause := { verb := "begins" }, did := [activationReport activationCqi "SCell2" 8 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulGapTransmissions.watch : Watch ulGapTransmissions where read := look (saidOrNot "ulGapTransmissions" (·.verb == "transmits"))

/-! ## The first PUSCH of a RACH-less handover (5.33) -/

def cgRrcConfiguration := "cg-RRC-Configuration"
def tciStateId := "tci-StateID"
def ssbIndexParam := "ssb-Index"
def isRachLessHo (s : Step) : Bool := causeIs "is configured with rach-LessHO" s
/-- The first PUSCH transmission of the handover: on which grant, and for a configured one in which available CG occasion. -/
def firstHoPusch (grant : String) (occasion : Int) : Act := { verb := "performs the first PUSCH transmission of the RACH-less handover", name := grant, numbers := [occasion] }
def isFirstHoPusch (s : Step) : Bool := s.isDeed "performs the first PUSCH transmission of the RACH-less handover"
def byDynamicGrant := "dynamic uplink grant"

/-- The first PUSCH transmission of a RACH-less handover may use a dynamic uplink grant, or a configured uplink grant Type 1 that RRC allocated in advance, if configured. -/
abbrev firstHoPuschMay : Rule (Answer "firstHoPuschMay") where
  sources := [⟨"38.321", "5.33"⟩]
  strength := .may
  actors := ["UE", "MAC entity"]
  applies x := True
  demands x := x.act.name = byDynamicGrant ∨ (x.act.name = cgTypeOne ∧ x.m.has cgRrcConfiguration = true)
  respected := { m := { facts := [configured cgRrcConfiguration] }, act := firstHoPusch cgTypeOne 1, cause := grantComes "CG0" }
  broken := { m := {}, act := firstHoPusch cgTypeOne 1, cause := grantComes "CG0" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstHoPuschMay.watch : Watch firstHoPuschMay where read := look (answeringAll "firstHoPuschMay" (isFirstHoPusch))

/-- The first PUSCH transmission of a RACH-less handover uses a configured uplink grant only when cg-RRC-Configuration is configured; then the first PUSCH transmission goes in the first available CG occasion for RACH-less handover. -/
abbrev firstHoPuschGrant : Rule (Answer "firstHoPuschGrant") where
  sources := [⟨"38.321", "5.33"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ≠ byDynamicGrant
  demands x := x.act.name = cgTypeOne ∧ x.m.has cgRrcConfiguration = true ∧ x.act.num = some 1
  respected := { m := { facts := [configured cgRrcConfiguration] }, act := firstHoPusch cgTypeOne 1, cause := grantComes "CG0" }
  broken := { m := { facts := [configured cgRrcConfiguration] }, act := firstHoPusch cgTypeOne 3, cause := grantComes "CG0" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstHoPuschGrant.watch : Watch firstHoPuschGrant where read := look (answeringAll "firstHoPuschGrant" (isFirstHoPusch))

/-- With rach-LessHO configured, the PDCCH is monitored. With cg-RRC-Configuration, a configured uplink grant is selected for the first PUSCH transmission (5.8.2), and neither a TCI state nor an SSB index is indicated to lower layers for this. Without it, the TCI state of tci-StateID is indicated to lower layers if it is configured in rach-LessHO, or else the SSB index of ssb-Index if that one is. -/
abbrev rachLessHoSteps : Rule (Answer "rachLessHoSteps") where
  sources := [⟨"38.321", "5.33"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := watchesPdcch x (spCellName x.m) = true ∧ (if x.m.has cgRrcConfiguration then x.fulfils (selects forFirstHo) && !(x.did.any fun a => a.verb == "indicates" && (a.name == ltmTci || a.name == ssbIndexWord))
    else match x.m.param tciStateId, x.m.param ssbIndexParam with
    | some t, _ => x.does (indicates lower ltmTci "" [t]) && !x.does (indicates lower ssbIndexWord)
    | none, some b => x.does (indicates lower ssbIndexWord "" [b])
    | none, none => true) = true
  respected := answer _ (rachLessHo 30) [indicates lower ltmTci "" [4], monitors forPdcch "PCell"] { facts := [cell spCell "PCell", configured tciStateId [4]] }
  broken := answer _ (rachLessHo 30) [indicates lower ssbIndexWord "" [2], monitors forPdcch "PCell"] { facts := [cell spCell "PCell", configured tciStateId [4], configured ssbIndexParam [2]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rachLessHoSteps.watch : Watch rachLessHoSteps where read := look (answeringAll "rachLessHoSteps" (isRachLessHo))

def laterListeningSubject : Subject where
  title := "SL-BCH, PRS processing window and positioning measurement gap requests"
  members := [⟨slBchSent.watch⟩, ⟨slBchDecoded.watch⟩, ⟨slBchDelivered.watch⟩, ⟨prsWindowListening.watch⟩, ⟨gapRequestMay.watch⟩, ⟨gapRequestOnlyAsked.watch⟩, ⟨gapRequestReplaced.watch⟩, ⟨gapRequestCancelled.watch⟩, ⟨gapRequestSent.watch⟩]
  scenario := exhibit 1 slBchSent.respected ++ exhibit 2 slBchDecoded.respected ++ exhibit 3 slBchDelivered.respected ++ exhibit 4 prsWindowListening.respected ++ exhibit 5 gapRequestMay.respected .deed ++ exhibit 6 gapRequestOnlyAsked.respected .deed ++ exhibit 7 gapRequestReplaced.respected ++ exhibit 8 gapRequestCancelled.respected ++ exhibit 9 gapRequestSent.respected
  together := Or.inr (by decide +kernel)

def posSrsSubject : Subject where
  title := "The RSRP stored for positioning SRS in RRC_INACTIVE"
  members := [⟨posRsrpStored.watch⟩, ⟨posRsrpKept.watch⟩, ⟨posSrsInstructed.watch⟩]
  scenario := exhibit 1 posRsrpStored.respected ++ exhibit 2 posRsrpKept.respected .deed ++ exhibit 3 posSrsInstructed.respected
  together := Or.inr (by decide +kernel)

def posSrsTaSubject : Subject where
  title := "The TA of positioning SRS in RRC_INACTIVE"
  members := [⟨posTaValidity.watch⟩]
  scenario := exhibit 1 posTaValidity.respected .deed
  together := Or.inr (by decide +kernel)

def scgSubject : Subject where
  title := "Activation and deactivation of the SCG, the FR2 UL gap and the first PUSCH of a RACH-less handover"
  members := [⟨scgActivationNeedsRa.watch⟩, ⟨scgActivated.watch⟩, ⟨scgDeactivatedSteps.watch⟩, ⟨scgSilent.watch⟩, ⟨ulGapTransmissions.watch⟩, ⟨firstHoPuschMay.watch⟩, ⟨firstHoPuschGrant.watch⟩, ⟨rachLessHoSteps.watch⟩]
  scenario := exhibit 1 scgActivationNeedsRa.respected ++ exhibit 2 scgActivated.respected ++ exhibit 3 scgDeactivatedSteps.respected ++ exhibit 4 scgSilent.respected .omission ++ exhibit 5 ulGapTransmissions.respected .deed ++ exhibit 6 firstHoPuschMay.respected .deed ++ exhibit 7 firstHoPuschGrant.respected .deed ++ exhibit 8 rachLessHoSteps.respected
  together := Or.inr (by decide +kernel)

end FiveG.Mac
