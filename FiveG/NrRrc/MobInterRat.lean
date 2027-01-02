import FiveG.NrRrc.FailReport
import FiveG.NrRrc.ReconfSubmission

/-! Mobility between NR and other radio access technologies (38.331 5.4): the handover to NR, and the mobility from NR with its success and its failure. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc)

/-! ## The handover to NR -/

/-- Cause, for the network: another RAT hands the UE over to NR. Facts, for the network: the SRBs are established there; the other RAT is E-UTRA; integrity is activated there; ciphering is. -/
def mobToNr := meetsInRrc "handover of the UE to NR from another RAT"
def mobSrbsThere := networkSees "SRBs established in the other RAT"
def mobEutraThere := networkSees "E-UTRA as the other RAT"
def mobIntegrityThere := networkSees "integrity activated in the other RAT"
def mobCipheringThere := networkSees "ciphering activated in the other RAT"
/-- The handover to NR goes through an RRCReconfiguration that the RAN of the other RAT sends. It applies when SRBs are established there and, from E-UTRA, only after integrity is activated. The message re-establishes SRBs and one or more DRBs, and gives a ciphering algorithm, which may be the NULL one, if ciphering was not activated there. -/
abbrev mobHandsToNr : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.4.2.1"⟩, ⟨"38.331", "5.4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.cause = mobToNr ∧ x.done = true
  demands x := x.is mobSrbsThere = true ∧ (x.is mobEutraThere = true → x.is mobIntegrityThere = true) ∧ x.sent.has generalSrbAdd = true ∧ x.sent.has generalDrbAdd = true ∧ (x.is mobCipheringThere = true ∨ x.sent.has "cipheringAlgorithm" = true)
  respected := siOn mobToNr (submitsRrc (reconfMsg [(generalSrbAdd, "1"), (generalSrbAdd, "2"), (generalDrbAdd, "1"), ("cipheringAlgorithm", "nea0")])) [mobSrbsThere]
  broken := siOn mobToNr (submitsRrc (reconfMsg [(generalSrbAdd, "1"), (generalDrbAdd, "1")])) [mobSrbsThere, mobEutraThere]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobHandsToNr.watch : Watch mobHandsToNr where read := rrcDeeds [submission rrcReconfiguration]

/-- A handover to NR whose RRCReconfiguration has all that the general rules on bearers speak of. -/
def mobRichHandover : RrcDeed [submission rrcReconfiguration] :=
  { generalRichSituation with cause := mobToNr, known := generalRichSituation.known ++ [mobSrbsThere, mobCipheringThere] }
def generalSrb2AfterSecurity_with_mobHandsToNr : Agree generalSrb2AfterSecurity mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_mobHandsToNr : Agree generalSrb4And6AfterSecurity mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalSrb2WithBearer_with_mobHandsToNr : Agree generalSrb2WithBearer mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalSrb3InDc_with_mobHandsToNr : Agree generalSrb3InDc mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalSrb5BySn_with_mobHandsToNr : Agree generalSrb5BySn mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalKeepsABearer_with_mobHandsToNr : Agree generalKeepsABearer mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalAlgorithmsWithSync_with_mobHandsToNr : Agree generalAlgorithmsWithSync mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalNoDrbIntegrityWithNia0_with_mobHandsToNr : Agree generalNoDrbIntegrityWithNia0 mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalMayGiveSkCounter_with_mobHandsToNr : Agree generalMayGiveSkCounter mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩
def generalMaySetUpBeforeConfirmation_with_mobHandsToNr : Agree generalMaySetUpBeforeConfirmation mobHandsToNr := ⟨mobRichHandover, by decide +kernel⟩

/-- A UE that receives the RRCReconfiguration of a handover to NR applies the default L1 parameter values, except those that SIB1 provides, and the default MAC Cell Group configuration of 9.2.2, and performs the reconfiguration of 5.3.5. -/
abbrev mobEntersNr : Rule (RrcDeed [defaultL1, defaultMacCellGroup, actsAs "5.3.5"]) where
  sources := [⟨"38.331", "5.4.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReconfiguration = true ∧ x.is reconfFromOtherRat
  demands x := x.done = true
  respected := reconfAt [("fullConfig", "true")] defaultMacCellGroup [reconfFromOtherRat] (way := reconfOtherRat)
  broken := reconfAt [("fullConfig", "true")] defaultMacCellGroup [reconfFromOtherRat] false (way := reconfOtherRat)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobEntersNr.watch : Watch mobEntersNr where read := rrcDeeds [defaultL1, defaultMacCellGroup, actsAs "5.3.5"]

/-! ## The command -/

/-- Facts, for the network: SRB2 and at least one DRB or multicast MRB are set up for the UE, and not suspended; a DAPS bearer is configured. -/
def mobBearersUp := networkSees "SRB2 and a DRB or multicast MRB set up and not suspended"
def mobSeesDaps := networkSees "a DAPS bearer configured"
/-- The network sends MobilityFromNRCommand only to a UE in RRC_CONNECTED whose AS security is activated, with SRB2 and at least one DRB or multicast MRB set up and not suspended, and not while a DAPS bearer is configured. The message has in it the radio resources of the target cell. -/
abbrev mobCommandReady : Rule (RrcDeed [submission mobilityFromNRCommand]) where
  sources := [⟨"38.331", "5.4.3.1"⟩, ⟨"38.331", "5.4.3.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := x.inState connectedState = true ∧ x.is asSecurityOn = true ∧ x.is mobBearersUp = true ∧ x.isNot mobSeesDaps = true ∧ x.sent.has "targetRAT-MessageContainer" = true
  respected := siOn (receivesRrc { name := measurementReport }) (submitsRrc { name := mobilityFromNRCommand, fields := [("targetRAT-Type", "eutra"), ("targetRAT-MessageContainer", present)] }) [inRrc connectedState, asSecurityOn, mobBearersUp]
  broken := siOn (receivesRrc { name := measurementReport }) (submitsRrc { name := mobilityFromNRCommand, fields := [("targetRAT-Type", "eutra"), ("targetRAT-MessageContainer", present)] }) [inRrc connectedState, asSecurityOn, mobBearersUp, mobSeesDaps]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobCommandReady.watch : Watch mobCommandReady where read := rrcDeeds [submission mobilityFromNRCommand]

/-- The network may send the command in response to a MeasurementReport or to an MCGFailureInformation. -/
abbrev mobCommandAnswers : Rule (RrcDeed [submission mobilityFromNRCommand]) where
  sources := [⟨"38.331", "5.4.3.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.gotOne [measurementReport, mcgFailureInformation] = true ∧ x.inState connectedState ∧ x.is asSecurityOn ∧ x.is mobBearersUp ∧ x.isNot mobSeesDaps
  demands x := x.done = true
  respected := siOn (receivesRrc { name := mcgFailureInformation }) (submitsRrc { name := mobilityFromNRCommand, fields := [("targetRAT-MessageContainer", present)] }) [inRrc connectedState, asSecurityOn, mobBearersUp]
  broken := siOn (receivesRrc { name := mcgFailureInformation }) (submitsRrc { name := mobilityFromNRCommand, fields := [("targetRAT-MessageContainer", present)] }) [inRrc connectedState, asSecurityOn, mobBearersUp] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobCommandAnswers.watch : Watch mobCommandAnswers where read := rrcDeeds [submission mobilityFromNRCommand]

def mobCommandReady_with_mobCommandAnswers : Agree mobCommandReady mobCommandAnswers := ⟨mobCommandAnswers.respected, by decide +kernel⟩

def mobTarget := "targetRAT-Type"
def mobNasParam := "nas-SecurityParamFromNR"
def mobTowards (rat : String) : Act := considering "inter-RAT mobility initiated" ("towards " ++ rat)
def mobNamesRat : SiCase := fun x => measSays x.message mobTarget ["eutra", "utra-fdd"]
def mobTargetAccess := carriesOut "access to the target cell of the inter-RAT message, as the specifications of the target RAT say"
def mobCommandCases : List (Act × SiCase) :=
  [(stops t310, fun x => x.runs t310), (stops t312, fun x => x.runs t312), (stops t316, fun x => x.runs t316), (releaseSetsElapsedT316, fun x => x.runs t316 && x.is releaseFastRecoveryReport), (releaseSetsPsCellId, fun x => x.runs t316 && x.is releaseFastRecoveryReport),
   (releaseClearsRlfReport, fun x => x.runs t316 && x.isNot releaseFastRecoveryReport && x.is setupRlfHere), (stops t390, fun x => x.runs t390), (alleviationActions, fun x => x.runs t390),
   (mobTowards "E-UTRA", fun x => x.message.says mobTarget "eutra"), (mobTowards "UTRA-FDD", fun x => x.message.says mobTarget "utra-fdd"), (forwardsUpper mobNasParam, fun x => mobNamesRat x && x.message.has mobNasParam), (mobTargetAccess, siAlways)]
/-- On MobilityFromNRCommand, the UE does each of these in its case, and not otherwise. It stops T310 and T312 if they run. If T316 runs, it stops it, and, with support of the RLF-Report for fast MCG recovery, sets in VarRLF-Report elapsedTimeT316 to the time elapsed on T316 and pSCellId to the global cell identity of the PSCell, or else to its physical cell identity and carrier frequency; without this support, it clears what VarRLF-Report holds. If T390 runs, it stops it for all access categories and performs 5.3.14.4.
    It considers the mobility as initiated towards E-UTRA or UTRA-FDD, as targetRAT-Type says, and forwards nas-SecurityParamFromNR, if included, to upper layers. It then accesses the target cell as the specifications of the target RAT say. -/
abbrev mobObeys : Rule (RrcDeed (mobCommandCases.map (·.1))) where
  sources := [⟨"38.331", "5.4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got mobilityFromNRCommand = true ∧ siInCases x mobCommandCases
  demands x := x.done = siDue x mobCommandCases
  respected := gets { name := mobilityFromNRCommand, fields := [(mobTarget, "eutra"), (mobNasParam, "p")] } (forwardsUpper mobNasParam) [asSecurityOn]
  broken := gets { name := mobilityFromNRCommand, fields := [(mobTarget, "eutra")] } (mobTowards "UTRA-FDD") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobObeys.watch : Watch mobObeys where read := rrcDeeds (mobCommandCases.map (·.1))

/-! ## The success -/

/-- Cause: the UE has completed the handover to the other RAT. Fact: T316 ran when MobilityFromNRCommand came. -/
def mobSucceeds := meetsInRrc "successful completion of the handover from NR"
def mobT316Then := fact "having had T316 running when MobilityFromNRCommand came"
/-- The command had this value of targetRAT-Type; it is the last message received before. -/
def mobTo (rat : String) : SiCase := fun x => x.pending.name == mobilityFromNRCommand && x.pending.says mobTarget rat
def mobAppLayer : SiCase := siAny [appLayerWithIdle, appLayerWithoutIdle]
def mobTimers : List String := idleTimers ++ [t321, t322, t420]
def mobRnaStored := hasInfoIn "ran-NotificationAreaInfo"
def mobSuccessCases : List (Act × SiCase) :=
  [(actsAs "5.7.10.6", fun x => x.isNot mobT316Then && x.is reconfHoConfig && mobTo "eutra" x), (macReset, siAlways)] ++ mobTimers.map (fun t => (stops t, fun x => x.runs t && ![t325, t330, t400].contains t)) ++
  [(releasing "ran-NotificationAreaInfo", fun x => x.is mobRnaStored), (releasing "AS security context with KRRCenc, KRRCint, KUPint and KUPenc", fun x => x.is asSecurityOn), (releasing "all radio resources, with the RLC entities and the MAC configuration", siAlways),
   (releasing "PDCP and SDAP entities of all established RBs", siAlways), (appLayerForward, mobAppLayer), (appLayerReleaseWithVariables, mobAppLayer), (appLayerDiscardReports, mobAppLayer), (appLayerNotReporting, mobAppLayer), (discardsCsiLogs, fun x => x.is reconfCsiLogs),
   (idleToUpper causeOther, fun x => (mobTo "eutra" x && x.pending.has mobNasParam) || mobTo "utra-fdd" x)]
/-- Having completed the handover to the other RAT, the UE does each of these for the NR side in its case, and not otherwise. It determines the successful handover report of 5.7.10.6 if T316 did not run when the command came, successHO-Config was configured in the source PCell and the target is E-UTRA. It resets MAC; stops every running timer but T325, T330 and T400; releases ran-NotificationAreaInfo and the AS security context with its four keys, if stored, all radio resources with the RLC entities and the MAC configuration, and the PDCP and SDAP entities of all established RBs.
    With an application layer measurement configured, it tells upper layers that all these configurations are released, releases them with their fields in the two variables, discards the reports not yet fully submitted and no longer considers itself configured to send any. It discards what VarCSI-LogMeasReport holds.
    It indicates the release of the connection to upper layers with the cause 'other' if the target is UTRA-FDD, or E-UTRA with nas-SecurityParamFromNR in the command. The PDCP and SDAP entities that the target RAT goes on using with delta signalling are left open. -/
abbrev mobEnds : Rule (RrcDeed (mobSuccessCases.map (·.1))) where
  sources := [⟨"38.331", "5.4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mobSucceeds ∧ (x.is (fact "with PDCP and SDAP reused by the target RAT with delta signalling") && x.deed.name == "PDCP and SDAP entities of all established RBs") = false ∧ siInCases x mobSuccessCases
  demands x := x.done = siDue x mobSuccessCases
  respected := siOn mobSucceeds (stops t320) [asSecurityOn, timerRuns t320]
  broken := siOn mobSucceeds (stops t330) [asSecurityOn, timerRuns t330]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobEnds.watch : Watch mobEnds where read := rrcDeeds (mobSuccessCases.map (·.1))

/-! ## The failure -/

/-- The cause of these rules is `meetsInRrc reestMobilityFailure`: the mobility from NR fails. Facts: it fails because the UE cannot comply with a part of the command, or because of a protocol error in the information of the other RAT; without this fact, because the UE does not succeed in connecting to the other RAT. The mobility is for emergency services fallback. -/
def mobFails := meetsInRrc reestMobilityFailure
def mobRefused := fact "unable to comply with MobilityFromNRCommand, or seeing a protocol error in its inter-RAT information"
def mobEmergency := fact "in a mobility from NR for emergency services fallback"
/-- Cause: the attempt to select an E-UTRA cell ends, with a suitable cell, with an acceptable cell that supports emergency calls, or with neither. -/
def mobSelected (what : String) : Act := meetsInRrc "end of the selection of an E-UTRA cell after a mobility from NR failure" what
def mobSuitable := "suitable cell"
def mobAcceptable := "acceptable cell supporting emergency calls, no suitable one being available"
def mobNoCell := "no such cell"
def mobEmergencyCall := fact "with an ongoing emergency call"
def mobFallback : SiCase := fun x => x.isNot mobRefused && (x.is reestVoiceFallback || x.is mobEmergency)
def mobFound : SiCase := fun x => x.cause == mobSelected mobSuitable || (x.cause == mobSelected mobAcceptable && x.is mobEmergencyCall)
def mobFailureCases : List (Act × SiCase) :=
  let back : SiCase := fun x => if x.cause == mobFails then !mobFallback x else !mobFound x
  [(failMobInformation, fun x => x.cause == mobFails && mobTo "eutra" x && x.is failInterRatReport), (carriesOut "attempt to select an E-UTRA cell", fun x => x.cause == mobFails && mobFallback x),
   (goesToIdle causeFailure, fun x => x.cause != mobFails && mobFound x), (applying "again the configuration used in the source PCell", back), (actsAs "5.3.7", back)]
/-- When the mobility from NR fails, the UE does each of these in its case, and not otherwise. It stores the handover failure information as in 5.3.10.5 if targetRAT-Type was eutra and it supports the report for inter-RAT MRO.
    If it could not connect to the other RAT, and the command had voiceFallbackIndication or the mobility is for emergency services fallback, it attempts to select an E-UTRA cell. With a suitable one, or, if none is available, with an acceptable one that supports emergency calls while an emergency call is ongoing, it goes to RRC_IDLE with the release cause 'RRC connection failure'.
    In every other case, without such a cell, and also when it could not comply with a part of the command or found a protocol error in the inter-RAT information, it goes back to the configuration of the source PCell and initiates the re-establishment of 5.3.7. -/
abbrev mobFailure : Rule (RrcDeed (mobFailureCases.map (·.1))) where
  sources := [⟨"38.331", "5.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = mobFails ∨ x.after (mobSelected x.cause.value) = true) ∧ siInCases x mobFailureCases
  demands x := x.done = siDue x mobFailureCases
  respected := siOn (mobSelected mobAcceptable) (goesToIdle causeFailure) [asSecurityOn, mobEmergencyCall]
  broken := siOn (mobSelected mobAcceptable) (goesToIdle causeFailure) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobFailure.watch : Watch mobFailure where read := rrcDeeds (mobFailureCases.map (·.1))

/-! ## The subjects -/

def mobNetworkScenario : List Event :=
  FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [mobSrbsThere, mobEutraThere, mobIntegrityThere] ++ uponCause mobToNr [submitsRrc (reconfMsg [(generalSrbAdd, "1"), (generalDrbAdd, "1"), ("cipheringAlgorithm", "nea2")])] ++
    knowing [inRrc connectedState, asSecurityOn, mobBearersUp] ++ uponCause (receivesRrc { name := measurementReport }) [submitsRrc { name := mobilityFromNRCommand, fields := [(mobTarget, "eutra"), ("targetRAT-MessageContainer", present)] }])
/-- The network takes a UE from E-UTRA, then sends it back. -/
def mobNetworkSubject : Subject where
  title := "Inter-RAT mobility: the network"
  members := [⟨mobHandsToNr.watch⟩, ⟨mobCommandReady.watch⟩, ⟨mobCommandAnswers.watch⟩]
  scenario := mobNetworkScenario
  together := Or.inr (by decide +kernel)

/-- A UE comes from E-UTRA; another leaves for it with success; a third fails in a voice fallback, and finds no cell. -/
def mobUeScenario : List Event := siCourse
  [siPlain (receivesRrc (reconfMsg [("fullConfig", "true")]) reconfOtherRat) [reconfFromOtherRat] [defaultL1, defaultMacCellGroup, actsAs "5.3.5"],
   siPlay (receivesRrc { name := mobilityFromNRCommand, fields := [(mobTarget, "eutra"), (mobNasParam, "p")] }) [inRrc connectedState, asSecurityOn, timerRuns t310] mobCommandCases ++ uponCause mobSucceeds [macReset, releasing "all radio resources, with the RLC entities and the MAC configuration", idleToUpper causeOther] [stops t310, stops t330],
   siPlay (receivesRrc { name := mobilityFromNRCommand, fields := [(mobTarget, "eutra"), ("voiceFallbackIndication", "true")] }) [inRrc connectedState, asSecurityOn, reestVoiceFallback, failInterRatReport] mobCommandCases ++ uponCause mobFails [failMobInformation, carriesOut "attempt to select an E-UTRA cell"] [actsAs "5.3.7"] ++ siTurn (mobSelected mobNoCell) [] mobFailureCases]
def mobUeSubject : Subject where
  title := "Inter-RAT mobility: the UE"
  members := [⟨mobEntersNr.watch⟩, ⟨mobObeys.watch⟩, ⟨mobEnds.watch⟩, ⟨mobFailure.watch⟩]
  scenario := mobUeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
