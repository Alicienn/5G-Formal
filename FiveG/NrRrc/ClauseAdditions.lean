import FiveG.NrRrc.GeneralEdges
import FiveG.NrRrc.TurnEdges
import FiveG.NrRrc.ReleaseSuspend
import FiveG.NrRrc.ResumeReception
import FiveG.NrRrc.SiSubjects
import FiveG.NrRrc.Sib1

/-! Rules on single sentences of 38.331 that the other files do not state: what a UE does in each RRC state (4.2.1), the use of the signalling radio bearers (4.2.2), how a clause is carried out (5.1.2, 5.1.3), the keys (5.3.1), what a procedure leaves undone (5.3.7, 5.3.8.3, 5.3.11, 5.3.13.8), requests of system information (5.2.2.3), and the descriptions of SIB1 and SDAP-Config.

The deeds and facts are written as `Events.lean` says; the tables are those of `SiWords.lean`: a deed, with when it is due. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc inSib1 atgAccess redCapUe eRedCapUe twoRxXrUe oneRxBranch twoRxBranches fixedVsatUe mobileVsatUe)
open FiveG.Gtpu (Packs pack unpack join partsOf part)

/-! ## The RRC states (4.2.1) -/

def generalInState (states : List String) (needs : List Act := []) : SiCase := fun x => states.any (fun s => x.inState s) && needs.all x.is
def generalBroadcastByUpper := givenByUpper "configuration for MBS broadcast reception"
def generalPosSrs := configuredWith "SRS for positioning in RRC_INACTIVE"
/-- What a UE does in a state, with the states and with what it needs: to keep its context; to measure neighbouring cells and select among cells, and the same for L2 U2N Relay UEs, for a UE that can use one; to acquire system information; to follow the MCCH of broadcast, and the one of multicast in RRC_INACTIVE, when it is configured for them; to send the SRS for positioning that it is configured with;
in RRC_CONNECTED, to give channel quality and feedback, to measure and report, to do immediate MDT, and to log for the data collection of the network. -/
def generalStateCases : List (Act × SiCase) :=
  [(carriesOut "storage of the UE Inactive AS context", generalInState [inactiveState]), (carriesOut "storage of the AS context", generalInState [connectedState]),
   (carriesOut "neighbouring cell measurements", generalInState [idleState, inactiveState]), (carriesOut "cell selection and re-selection", generalInState [idleState, inactiveState]),
   (carriesOut "measurements of L2 U2N Relay UEs", generalInState [idleState, inactiveState] [remoteCapable]), (carriesOut "relay selection and re-selection", generalInState [idleState, inactiveState] [remoteCapable]),
   (carriesOut "acquisition of system information", generalInState [idleState, inactiveState, connectedState]),
   (carriesOut "acquisition of MCCH change notification, MBS broadcast control information and data", generalInState [idleState, inactiveState, connectedState] [generalBroadcastByUpper]),
   (carriesOut "acquisition of multicast MCCH change notification, MBS multicast control information and data", generalInState [inactiveState] [siMulticastInactive]),
   (carriesOut "transmission of SRS for positioning", generalInState [inactiveState] [generalPosSrs]),
   (carriesOut "channel quality and feedback information", generalInState [connectedState]),
   (carriesOut "measurements of neighbouring cells or L2 U2N relays, with measurement reporting", generalInState [connectedState] [configuredWith "measurements"]),
   (carriesOut "immediate MDT measurements with the available location", generalInState [connectedState] [configuredWith "immediate MDT"]),
   (carriesOut "logging of measurements for network-side data collection", generalInState [connectedState] [configuredWith "logging for network-side data collection"])]

/-- In each RRC state, the UE does what `generalStateCases` lists for it. What it monitors, what it logs and its RNA updates have their own rules. -/
abbrev generalDoesInState : Rule (RrcDeed (generalStateCases.map (·.1))) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x generalStateCases = true
  demands x := x.done = true
  respected := upon (meetsInRrc "a look at the UE") (carriesOut "storage of the UE Inactive AS context") [inRrc inactiveState]
  broken := upon (meetsInRrc "a look at the UE") (carriesOut "acquisition of system information") [inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalDoesInState.watch : Watch generalDoesInState where read := rrcDeeds (generalStateCases.map (·.1))

def generalPagingKinds : List Act := [generalCnPaging, generalRanPaging, generalTmgiPaging]

/-- In RRC_INACTIVE, while an SDT procedure is ongoing, the UE does not monitor a paging channel for TMGI; nor for its 5G-S-TMSI and its fullI-RNTI, except while T319a does not run with CG-SDT selected and cg-SDT-PeriodicityExt configured. -/
abbrev generalLeavesPagingInSdt : Rule (RrcDeed generalPagingKinds) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is sdtOngoing ∧ (x.deed = generalTmgiPaging ∨ x.runs t319a = true ∨ x.isNot generalExtendedCgSdt = true)
  demands x := x.done = false
  respected := upon (meetsInRrc "a paging occasion") generalTmgiPaging [inRrc inactiveState, sdtOngoing] (done := false)
  broken := upon (meetsInRrc "a paging occasion") generalCnPaging [inRrc inactiveState, sdtOngoing, timerRuns t319a]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalLeavesPagingInSdt.watch : Watch generalLeavesPagingInSdt where read := rrcDeeds generalPagingKinds

/-! ## Signalling radio bearers (4.2.2) -/

/-- What an RRC message carries, for the choice of its bearer. -/
def generalNasOnly := "NAS message, in an RRC message that only transfers it"
def generalAppLayerReport := "application layer measurement report information"
def generalNetworkLogs := "logged measurement information for network-side data collection"
/-- Deed: the node sends an RRC message with this content on this signalling radio bearer. -/
def generalCarriesOn (srb content : String) : Act := { verb := "sends on a signalling radio bearer", about := pack (srb, content) }
def generalCarried {l : List Act} (x : RrcDeed l) : String × String := unpack x.deed.about

/-- A NAS message that no other RRC information accompanies goes on SRB1 until SRB2 is established, and on SRB2 from then on. SRB4 and SRB5 only carry messages with application layer measurement reports, SRB6 only those with what was logged for the data collection of the network. -/
abbrev generalContentsOfSrbs : Rule (RrcDeed [{ verb := (generalCarriesOn "" "").verb }]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true
  demands x := ((generalCarried x).2 = generalNasOnly → (generalCarried x).1 = if x.is srb2Up then "SRB2" else "SRB1") ∧ ((generalCarried x).1 ∈ ["SRB4", "SRB5"] → (generalCarried x).2 = generalAppLayerReport) ∧ ((generalCarried x).1 = "SRB6" → (generalCarried x).2 = generalNetworkLogs)
  respected := upon (meetsInRrc "a NAS message to send") (generalCarriesOn "SRB2" generalNasOnly) [srb2Up]
  broken := upon (meetsInRrc "a NAS message to send") (generalCarriesOn "SRB1" generalNasOnly) [srb2Up]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalContentsOfSrbs.watch : Watch generalContentsOfSrbs where read := rrcDeeds [{ verb := (generalCarriesOn "" "").verb }]

/-- Deed of the network: it gives these logicalChannelPriority values to the signalling radio bearers; a greater value is a lower priority. -/
def generalGivesPriorities (values : List (String × Nat)) : Act := { verb := "gives the signalling radio bearers the priorities", about := pack values }
def generalPriorities {l : List Act} (x : RrcDeed l) : List (String × Nat) := unpack x.deed.about
/-- The first bearer comes after the second. -/
def generalLowerThan : List (String × String) := [("SRB2", "SRB1"), ("SRB4", "SRB1"), ("SRB5", "SRB1"), ("SRB5", "SRB3"), ("SRB6", "SRB1")]

/-- SRB2, SRB4, SRB5 and SRB6 have a lower priority than SRB1, and SRB5 also than SRB3. -/
abbrev generalSrbPriorities : Rule (RrcDeed [{ verb := (generalGivesPriorities []).verb }]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := ∀ p ∈ generalLowerThan, ∀ a ∈ generalPriorities x, ∀ b ∈ generalPriorities x, a.1 = p.1 → b.1 = p.2 → b.2 < a.2
  respected := upon (meetsInRrc "a configuration") (generalGivesPriorities [("SRB1", 1), ("SRB2", 3), ("SRB3", 1), ("SRB5", 4)])
  broken := upon (meetsInRrc "a configuration") (generalGivesPriorities [("SRB1", 1), ("SRB2", 1)])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrbPriorities.watch : Watch generalSrbPriorities where read := rrcDeeds [{ verb := (generalGivesPriorities []).verb }]

def generalMultiHop := fact "in multi hop L2 U2N relay operation"
def generalUuChannels := carriesOut "transmission of a message of its SRB0, SRB1 or SRB2 on CCCH or DCCH of Uu"
def generalRelayChannels := carriesOut "transmission of a message of its SRB0, SRB1 or SRB2 on the PC5 Relay RLC channel"
/-- The UE is behind a relay: an L2 U2N Remote UE without MP or in multi hop, or an L2 Intermediate U2N Relay UE, which exists in multi hop only. -/
def generalBehindRelay {l : List Act} (x : RrcDeed l) : Bool := (x.is remoteUe && (x.isNot mpConfigured || x.is generalMultiHop)) || x.is intermediateRelay

/-- An L2 U2N Remote UE without MP or in multi hop, and an L2 Intermediate U2N Relay UE, send what belongs to their SRB0, SRB1 and SRB2 on the PC5 Relay RLC channels, from where it goes on in Uu Relay RLC channels; not on CCCH or DCCH of Uu. -/
abbrev generalSrbsThroughRelay : Rule (RrcDeed [generalUuChannels, generalRelayChannels]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := generalBehindRelay x = true
  demands x := x.done = (x.deed == generalRelayChannels)
  respected := upon (meetsInRrc "a message to send") generalRelayChannels [remoteUe]
  broken := upon (meetsInRrc "a message to send") generalUuChannels [remoteUe]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrbsThroughRelay.watch : Watch generalSrbsThroughRelay where read := rrcDeeds [generalUuChannels, generalRelayChannels]

/-! ## How a clause is carried out (5.1.2, 5.1.3) -/

def generalTreatsAlike := carriesOut "for the combined list, the behaviour defined for the original field"
/-- Facts, said before the cause: the message brings an extension field with further entries of a list; its clause says how to treat them otherwise. -/
def generalListExtended := fact "receiving an extension field with further entries of a list"
def generalListOtherwise := fact "told explicitly by the clause to treat the extended list otherwise"

/-- The UE does with the combined list, made of the original entries and of those of the extension field, what is defined for the original field, unless the clause says otherwise. -/
abbrev generalTreatsListAlike : Rule (RrcDeed [generalTreatsAlike]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (receivesRrc {}).verb ∧ x.is generalListExtended ∧ x.isNot generalListOtherwise
  demands x := x.done = true
  respected := gets { name := rrcReconfiguration } generalTreatsAlike [generalListExtended]
  broken := gets { name := rrcReconfiguration } generalTreatsAlike [generalListExtended] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalTreatsListAlike.watch : Watch generalTreatsListAlike where read := rrcDeeds [generalTreatsAlike]

def generalExecution := meetsInRrc "execution of a subclause of clause 5"
/-- What binds the UE while it executes a subclause: 5.1.2 always; the subclauses for the messages, their processing times, the fields, the IEs, the timers and the UE variables that the subclause names, where it names some (`generalNames`). -/
def generalNames (what : String) : Act := { verb := "executes a subclause that names", name := what }
def generalFollows (what : String) : Act := carriesOut ("requirements of the subclauses for " ++ what)
def generalNamed : List String := ["messages", "fields", "IEs", "timers", "UE variables"]
def generalFollowed : List (Act × SiCase) := (carriesOut "general requirements of 5.1.2", siAlways) :: (generalFollows "the processing time of messages", siAll [generalNames "messages"]) :: generalNamed.map fun n => (generalFollows n, siAll [generalNames n])

/-- While it executes a subclause of clause 5, the UE follows 5.1.2 and every subclause that applies to what the subclause names: messages, with their processing times, fields, IEs, timers and UE variables. -/
abbrev generalFollowsApplicable : Rule (RrcDeed (generalFollowed.map (·.1))) where
  sources := [⟨"38.331", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after generalExecution ∧ siDue x generalFollowed = true
  demands x := x.done = true
  respected := upon generalExecution (generalFollows "timers") [generalNames "timers"]
  broken := upon generalExecution (carriesOut "general requirements of 5.1.2") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalFollowsApplicable.watch : Watch generalFollowsApplicable where read := rrcDeeds (generalFollowed.map (·.1))

/-! ## Resumption and keys (5.3.1.1, 5.3.1.2) -/

def generalRestored : List (Act × SiCase) :=
  [(generalReactivates "the radio bearers", siAlways), (reestablishing "the SRBs", siAlways), (reestablishing "the DRBs", siAll [configuredWith "DRBs"]), (reestablishing "the multicast MRBs", siAll [configuredWith "multicast MRBs"])]

/-- The resumption of the RRC connection activates AS security again and re-establishes the SRBs, and the DRBs and multicast MRBs that are configured. -/
abbrev generalResumeRestores : Rule (RrcDeed (generalRestored.map (·.1))) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after generalResumption ∧ siDue x generalRestored = true
  demands x := x.done = true
  respected := upon generalResumption (reestablishing "the SRBs")
  broken := upon generalResumption (reestablishing "the DRBs") [configuredWith "DRBs"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalResumeRestores.watch : Watch generalResumeRestores where read := rrcDeeds (generalRestored.map (·.1))

def generalOtherKeys : List Act := [kRrcInt, kRrcEnc, kUpInt, kUpEnc].map derives

/-- With KgNB, its four keys change upon a reconfiguration with sync that includes masterKeyUpdate and upon connection re-establishment: the UE derives new keys for the integrity protection and the ciphering of RRC signalling and of user data. -/
abbrev generalOtherKeysChange : Rule (RrcDeed generalOtherKeys) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReestablishment ∨ (x.got rrcReconfiguration ∧ x.message.has generalWithSync ∧ x.message.has generalMasterKeyUpdate)
  demands x := x.done = true
  respected := gets { name := rrcReestablishment } (derives kRrcInt)
  broken := gets { name := rrcReestablishment } (derives kUpEnc) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalOtherKeysChange.watch : Watch generalOtherKeysChange where read := rrcDeeds generalOtherKeys

/-! ## Re-establishment, release, RRC_IDLE and RNA update (5.3.7.3, 5.3.7.4, 5.3.8.3, 5.3.11, 5.3.13.8) -/

/-- After selecting a cell while T311 runs, the UE applies a stored condRRCReconfig, and sets choCellId, only when the cell serves for conditional reconfiguration; it performs the LTM cell switch, and sets ltm-RecoveryCellId, only when the cell serves for LTM. -/
abbrev reestNoUndueRecovery : Rule (RrcDeed [reestApplyCondReconfig, reestChoCellId, actsAs "5.3.5.18.6", reestLtmRecoveryCellId]) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestCellChosen x = true ∧ ((x.deed ∈ [reestApplyCondReconfig, reestChoCellId] ∧ reestChoCase x = false) ∨ (x.deed ∈ [actsAs "5.3.5.18.6", reestLtmRecoveryCellId] ∧ reestLtmCase x = false))
  demands x := x.done = false
  respected := upon (meetsInRrc reestSuitableCell) reestApplyCondReconfig [timerRuns t311, reestDueTo reestRlf, reestChoCandidate] (done := false)
  broken := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.5.18.6") [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptLTM-Switch"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestNoUndueRecovery.watch : Watch reestNoUndueRecovery where read := rrcDeeds [reestApplyCondReconfig, reestChoCellId, actsAs "5.3.5.18.6", reestLtmRecoveryCellId]

/-- When the procedure follows something else than a radio link failure, a reconfiguration with sync failure, or a mobility from NR failure with voiceFallbackIndication, the UE does not set reestablishmentCellId in VarRLF-Report. -/
abbrev reestCellIdOnlyAfterFailure : Rule (RrcDeed [reestCellIdInReport]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestRequesting x = true ∧ (reestDue x reestRlf || reestAfterSync x || (reestDue x reestMobilityFailure && x.is reestVoiceFallback)) = false
  demands x := x.done = false
  respected := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) reestCellIdInReport [reestDueTo reestReconfig] (done := false))
  broken := reestLater [actsAs "5.3.7.4"] (upon (meetsInRrc reestSuitableCell) reestCellIdInReport [reestDueTo reestMobilityFailure])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestCellIdOnlyAfterFailure.watch : Watch reestCellIdOnlyAfterFailure where read := rrcDeeds [reestCellIdInReport]

/-- Deeds that only a suspension asks for. -/
def releaseOnlySuspended : List Act := [entersRrc inactiveState, releaseAppliesSuspendConfig, releaseSuspensionToUpper, releaseStoresContext, starts t380, releaseAsPaged] ++ releaseBearerDeeds

/-- With AS security activated and no suspendConfig in RRCRelease, the UE takes no step of the suspension: it applies no suspendConfig, suspends no bearer, stores no UE Inactive AS context, starts no T380, and does not enter RRC_INACTIVE. The steps that the release to RRC_IDLE also has are not judged here. -/
abbrev releaseNoSuspension : Rule (RrcDeed releaseOnlySuspended) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSecured x = true ∧ x.pending.has suspendConfig = false
  demands x := x.done = false
  respected := releaseAt (releaseMsg []) (entersRrc inactiveState) [asSecurityOn] (done := false)
  broken := releaseAt (releaseMsg []) (starts t380) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNoSuspension.watch : Watch releaseNoSuspension where read := rrcDeeds releaseOnlySuspended

/-- Without measIdleConfig in RRCRelease, or when T331 does not run, the UE neither stops T331 nor performs the actions of 5.7.8.3 because of this release. -/
abbrev releaseLeavesT331 : Rule (RrcDeed releaseIdleMeasurementStop) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSecured x = true ∧ (x.pending.has measIdleConfig && x.runs t331) = false
  demands x := x.done = false
  respected := releaseAt (releaseMsg []) (stops t331) [asSecurityOn, timerRuns t331] (done := false)
  broken := releaseAt (releaseMsg [(measIdleConfig, setupValue)]) (actsAs "5.7.8.3") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseLeavesT331.watch : Watch releaseLeavesT331 where read := rrcDeeds releaseIdleMeasurementStop

/-- Going to RRC_IDLE for another reason than an RRCRelease with waitTime, the UE neither starts T302 nor tells upper layers that access barring applies to all access categories but 0 and 2. The turn of an RRCReject, which has its own waitTime, is left out. -/
abbrev idleNoBarringWithoutWaitTime : Rule (RrcDeed releaseWaitDeeds) where
  sources := [⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseWaitAsks x = false ∧ idleTurn x = true ∧ x.got rrcReject = false
  demands x := x.done = false
  respected := idleAfter (starts t302) (done := false)
  broken := idleAfter barringExceptZeroAndTwo
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleNoBarringWithoutWaitTime.watch : Watch idleNoBarringWithoutWaitTime where read := rrcDeeds releaseWaitDeeds

/-- The UE starts a resumption with the cause rna-Update only when T380 expires, when SIB1 triggers the RNA update, or when barring is alleviated for Access Category 8 or 2 while pendingRNA-Update is true. SIB1 and the alleviation come here through the actions of 5.3.13.8, written first. -/
abbrev resumeRnaOnlyOnTrigger : Rule (RrcDeed [resumeRnaStart]) where
  sources := [⟨"38.331", "5.3.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.after (expires t380) = true ∨ (x.didEarlier (actsAs "5.3.13.8") = true ∧ (x.got inSib1 = true ∨ x.value "pendingRNA-Update" = some "true"))
  respected := upon (expires t380) resumeRnaStart [inRrc inactiveState]
  broken := upon (meetsInRrc "a paging occasion") resumeRnaStart [inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRnaOnlyOnTrigger.watch : Watch resumeRnaOnlyOnTrigger where read := rrcDeeds [resumeRnaStart]

/-! ## System information on demand (5.2.2.3.3, 5.2.2.3.3a, 5.2.2.3.6) -/

/-- Deed: for its SI request, the UE has lower layers use the PRACH preamble and resources that this configuration gives for this SI message, with this number of MSG1 repetitions (1 when the configuration is for none). -/
def siAsksWithPreamble (config message : String) (repetitions : Nat := 1) : Act := { verb := "has lower layers use the preamble and resources for the SI message", about := pack ((config, message), repetitions) }
def siPreambleAsked {l : List Act} (x : RrcDeed l) : (String × String) × Nat := unpack x.deed.about
/-- Fact: this number of MSG1 repetitions applies, as 38.321 selects it. -/
def siRepetitionsApply (n : Nat) : Act := (fact "with an applicable MSG1 repetition number selected").of (pack n)

/-- The preamble and resources of an SI request belong to an SI message that the UE requires, to operate in the cell or, by its upper layers, for positioning, and whose status is notBroadcasting; in a configuration for MSG1 repetition, to the repetition number that applies. -/
abbrev siPreambleOfRequired : Rule (RrcDeed [{ verb := (siAsksWithPreamble "" "").verb }]) where
  sources := [⟨"38.331", "5.2.2.3.3"⟩, ⟨"38.331", "5.2.2.3.3a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := (siPreambleAsked x).1.2 ∈ siToAsk x.known ∧ ((siPreambleAsked x).1.1.endsWith "MSG1-Repetition" = true → x.is (siRepetitionsApply (siPreambleAsked x).2) = true)
  respected := upon (siNeedsRequest siForCell) (siAsksWithPreamble "si-RequestConfig" "2") [siRequires "2", siOffAir "2"]
  broken := upon (siNeedsRequest siForCell) (siAsksWithPreamble "si-RequestConfig" "3") [siRequires "2", siOffAir "2", siRequires "3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siPreambleOfRequired.watch : Watch siPreambleOfRequired where read := rrcDeeds [{ verb := (siAsksWithPreamble "" "").verb }]

/-- Facts: a SIB, or a posSIB, that the UE has to ask for with DedicatedSIBRequest. -/
def siAsksSib (sib : String) : Act := { verb := "has to ask for the SIB", name := sib }
def siAsksPosSib (sib : String) : Act := { verb := "has to ask for the posSIB", name := sib }
/-- Stored value: what upper layers require of the periodic delivery of the posSIBs. -/
def siDeliveryNeed := "periodic delivery that upper layers require"
/-- The entries of these fields are the blocks of these facts, all of them and no other. -/
def siNamesExactly (known : List Act) (verb : String) (entries : List String) : Bool :=
  let wanted := (known.filter fun a => a.verb == verb).map (·.name)
  wanted.all entries.contains && entries.all wanted.contains

/-- The lists of DedicatedSIBRequest name the SIBs and the posSIBs that the UE asks for, all of them and no other; and deliveryStatusReq, when it is there, has the value that upper layers require. It is judged where the facts name the blocks that the UE lacks. -/
abbrev siDedicatedRequestNames : Rule (RrcDeed [submission dedicatedSibRequest]) where
  sources := [⟨"38.331", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits dedicatedSibRequest = true ∧ x.done = true ∧ (x.known.any fun a => a.verb == (siAsksSib "").verb || a.verb == (siAsksPosSib "").verb) = true
  demands x := siNamesExactly x.known (siAsksSib "").verb (x.sent.all "requestedSIB-List") = true ∧ siNamesExactly x.known (siAsksPosSib "").verb (x.sent.all "requestedPosSIB-List-r16" ++ x.sent.all "requestedPeriodicAD-PosSIB-List-r19") = true ∧ (x.sent.has "deliveryStatusReq" = true → x.sent.get "deliveryStatusReq" = x.value siDeliveryNeed)
  respected := upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }) [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"]
  broken := upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB13")] }) [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDedicatedRequestNames.watch : Watch siDedicatedRequestNames where read := rrcDeeds [submission dedicatedSibRequest]

/-! ## SIB1 (5.2.2.4.2, SIB1) -/

/-- The UE stores each SIB1 that it acquires, in every state, and also when SIB1 then bars the cell. -/
abbrev siKeepsSib1 : Rule (RrcDeed [storing "the acquired SIB1"]) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 = true
  demands x := x.done = true
  respected := siOn (siAcquired inSib1) (storing "the acquired SIB1") [inConnected]
  broken := siOn (siAcquired inSib1) (storing "the acquired SIB1") [inRrc idleState, atgAccess] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siKeepsSib1.watch : Watch siKeepsSib1 where read := rrcDeeds [storing "the acquired SIB1"]

/-- Fact, said before the cause: the evaluation of the barring criteria of 38.304 that this SIB1 makes necessary does not bar the cell. -/
def siEvaluationPasses := fact "finding the cell not barred by the evaluation that its SIB1 calls for"

/-- For a RedCap, eRedCap or 2Rx XR UE that had to evaluate the barring criteria and found the cell not barred by them, the other checks of SIB1 still count, as `siSib1Barring` has them for the UEs without evaluation: nes-CellDTX-DRX, the fit of the cell, the tracking area, the support for IAB and NCR, the bands of an aerial UE. When one fails, the UE considers the cell barred and re-selects; when none does, it does not. -/
abbrev siLaterChecksStillBar : Rule (RrcDeed (siSib1BarCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ siEvaluationDue (x.retag []) = true ∧ x.is siEvaluationPasses ∧ x.isNot siOtherBar ∧ x.isNot siSib1FromRelay
  demands x := x.done = siDue x siSib1BarCases
  respected := siOn (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) siCellBarred [inRrc idleState, twoRxXrUe, siEvaluationPasses]
  broken := siOn (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) siCellBarred [inRrc idleState, twoRxXrUe, siEvaluationPasses] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siLaterChecksStillBar.watch : Watch siLaterChecksStillBar where read := rrcDeeds (siSib1BarCases.map (·.1))

def sib1Standalone := fact "a cell that supports standalone operation"
def sib1MtSdt := fact "a cell that supports MT-SDT"
def sib1RedCapOrXr := fact "a cell that supports (e)RedCap or 2Rx XR UEs"
def sib1DisasterRoaming := fact "a cell that provides a configuration for disaster roaming"
def sib1OnFourRx := fact "a cell on a band where four receive antenna ports are mandated"
/-- The fields of SIB1 whose presence depends on something: when the field may be there, and when it has to be. -/
def sib1Presence : List (String × SiCase × SiCase) :=
  let needsMt : SiCase := fun x => x.is sib1MtSdt && !x.sent.has "sdt-ConfigCommon-r17"
  let edrx : SiCase := fun x => x.sent.has "eDRX-AllowedIdle"
  let ntn : SiCase := fun x => x.sent.says "cellBarredNTN" "notBarred"
  let xr : SiCase := fun x => x.sent.has "cellBarred2RxXR"
  let never : SiCase := fun _ => false
  [("intraFreqReselection2RxXR", xr, xr), ("t319a-r18", needsMt, needsMt), ("sdt-LogicalChannelSR-DelayTimer-r18", needsMt, never), ("eDRX-AllowedInactive-r17", edrx, never), ("eDRX-AllowedInactive-r18", edrx, never),
   ("barringExemptEmergencyCall", siAll [sib1RedCapOrXr], never), ("uac-BarringInfo-v1700", siAll [sib1DisasterRoaming], never), ("cellBarredFixedVSAT", ntn, never), ("cellBarredMobileVSAT", ntn, never),
   ("cellSelectionInfo", siAll [sib1Standalone], siAll [sib1Standalone])]
def sib1PresenceRight {l : List Act} (x : RrcDeed l) : Bool := sib1Presence.all fun (f, may, must) => if x.sent.has f then may (x.retag []) else !must (x.retag [])

/-- A cell puts each conditional field in SIB1 when its condition allows it, and always when it demands it: intraFreqReselection2RxXR exactly with cellBarred2RxXR; t319a-r18 exactly when the cell supports MT-SDT and has no sdt-ConfigCommon-r17, and sdt-LogicalChannelSR-DelayTimer-r18 only then; the two eDRX-AllowedInactive only with eDRX-AllowedIdle; barringExemptEmergencyCall only where (e)RedCap or 2Rx XR UEs are supported; uac-BarringInfo-v1700 only with a configuration for disaster roaming; the two fields for VSAT UEs only when cellBarredNTN is notBarred; cellSelectionInfo exactly in a cell for standalone operation. -/
abbrev sib1ConditionalPresence : Rule (RrcDeed [submission inSib1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits inSib1 = true ∧ x.done = true
  demands x := sib1PresenceRight x = true
  respected := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarred2RxXR", "barred"), ("intraFreqReselection2RxXR", "allowed")] }) [sib1OnFourRx]
  broken := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarred2RxXR", "barred")] }) [sib1OnFourRx]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1ConditionalPresence.watch : Watch sib1ConditionalPresence where read := rrcDeeds [submission inSib1]

/-- Only a cell on a band where four receive antenna ports are mandated may have cellBarred2RxXR or intraFreqReselection2RxXR in SIB1. -/
abbrev sib1TwoRxOnlyOnFourRxBand : Rule (RrcDeed [submission inSib1]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits inSib1 = true ∧ x.done = true
  demands x := x.sent.has "cellBarred2RxXR" = true ∨ x.sent.has "intraFreqReselection2RxXR" = true → x.is sib1OnFourRx = true
  respected := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarred2RxXR", "barred"), ("intraFreqReselection2RxXR", "allowed")] }) [sib1OnFourRx]
  broken := upon (meetsInRrc "time to broadcast") (submitsRrc { name := inSib1, fields := [("cellBarred2RxXR", "barred")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1TwoRxOnlyOnFourRxBand.watch : Watch sib1TwoRxOnlyOnFourRxBand where read := rrcDeeds [submission inSib1]

def sib1HyperSfnTurns := meetsInRrc "change of hyperSFN, and of nothing else, in the system information"

/-- A new value of hyperSFN alone is no change of system information: the network should send no change indication for it. -/
abbrev sib1HyperSfnNotIndicated : Rule (RrcDeed [siSendsChange]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .should
  actors := ["network"]
  applies x := x.after sib1HyperSfnTurns = true
  demands x := x.done = false
  respected := upon sib1HyperSfnTurns siSendsChange (done := false)
  broken := upon sib1HyperSfnTurns siSendsChange
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1HyperSfnNotIndicated.watch : Watch sib1HyperSfnNotIndicated where read := rrcDeeds [siSendsChange]

/-- Fact: this field of the SIB1 of the cell has this value. -/
def sib1Says (field value : String) : Act := { verb := "reads in SIB1 the value", name := field, value := value }
/-- Deed: the UE lets this field of SIB1 count for it. -/
def sib1Heeds (field : String) : Act := carriesOut ("use of " ++ field ++ " of SIB1")
def sib1SupportsTwoRxXr := supporting "supportOf2RxXR on the selected frequency band"
/-- The fields that a UE has to ignore, with when: those for another kind of UE, and, for an (e)RedCap UE, the field for the other number of Rx branches when its own says notBarred. -/
def sib1Ignored : List (Act × SiCase) :=
  let other (kind branches : Act) (own : String) : SiCase := fun x => x.isNot kind || (x.is branches && x.is (sib1Says own "notBarred"))
  [(sib1Heeds "cellBarred2RxXR", siNone [sib1SupportsTwoRxXr]), (sib1Heeds "intraFreqReselection2RxXR", siNone [twoRxXrUe]),
   (sib1Heeds "cellBarredRedCap1Rx", other redCapUe twoRxBranches "cellBarredRedCap2Rx"), (sib1Heeds "cellBarredRedCap2Rx", other redCapUe oneRxBranch "cellBarredRedCap1Rx"),
   (sib1Heeds "cellBarred-eRedCap1Rx", other eRedCapUe twoRxBranches "cellBarred-eRedCap2Rx"), (sib1Heeds "cellBarred-eRedCap2Rx", other eRedCapUe oneRxBranch "cellBarred-eRedCap1Rx"),
   (sib1Heeds "cellBarredFixedVSAT", siNone [fixedVsatUe, mobileVsatUe]), (sib1Heeds "cellBarredMobileVSAT", siNone [fixedVsatUe, mobileVsatUe])]

/-- A UE ignores the barring fields of SIB1 that are not for it: those for 2Rx XR, RedCap, eRedCap or VSAT UEs when it is none, cellBarred2RxXR when it does not indicate supportOf2RxXR for the band, and, for a RedCap or eRedCap UE, the field for the other number of Rx branches when the one for its own number says notBarred. -/
abbrev sib1IgnoresFieldsOfOthers : Rule (RrcDeed (sib1Ignored.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x sib1Ignored = true
  demands x := x.done = false
  respected := upon (meetsInRrc "the reading of SIB1") (sib1Heeds "cellBarredRedCap1Rx") [redCapUe, twoRxBranches, sib1Says "cellBarredRedCap2Rx" "notBarred"] (done := false)
  broken := upon (meetsInRrc "the reading of SIB1") (sib1Heeds "cellBarredRedCap1Rx")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1IgnoresFieldsOfOthers.watch : Watch sib1IgnoresFieldsOfOthers where read := rrcDeeds (sib1Ignored.map (·.1))

/-- What the absence of a field of SIB1 tells the UE that it concerns. -/
def sib1Absent : List (Act × SiCase) :=
  let none_ (kind : Act) (field : String) : SiCase := fun x => x.is kind && x.isNot (sibHas inSib1 field)
  [(considering "the cell" "not allowed for connectivity to NTN", none_ siNtnCapable "cellBarredNTN"), (considering "the cell" "not allowed for connectivity to ATG", none_ siAtgCapable "cellBarredATG"),
   (considering "the cell" "not allowed for fixed VSAT UEs", none_ fixedVsatUe "cellBarredFixedVSAT"), (considering "the cell" "not allowed for mobile VSAT UEs", none_ mobileVsatUe "cellBarredMobileVSAT"),
   (considering "the cell" "barred, without support for RedCap", none_ redCapUe "intraFreqReselectionRedCap"), (considering "the cell" "barred, without support for eRedCap", none_ eRedCapUe "intraFreqReselection-eRedCap")]

/-- When SIB1 lacks cellBarredNTN, cellBarredATG, cellBarredFixedVSAT or cellBarredMobileVSAT, the UE that the field concerns takes the cell as not allowed for that access; when it lacks intraFreqReselectionRedCap or intraFreqReselection-eRedCap, the RedCap or the eRedCap UE treats the cell as barred. -/
abbrev sib1AbsenceCloses : Rule (RrcDeed (sib1Absent.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x sib1Absent = true
  demands x := x.done = true
  respected := upon (meetsInRrc "the reading of SIB1") (considering "the cell" "not allowed for connectivity to NTN") [siNtnCapable]
  broken := upon (meetsInRrc "the reading of SIB1") (considering "the cell" "barred, without support for RedCap") [redCapUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1AbsenceCloses.watch : Watch sib1AbsenceCloses where read := rrcDeeds (sib1Absent.map (·.1))

def sib1Camping := meetsInRrc "a measurement occasion while camping in the cell"
def sib1Completes := meetsInRrc "completion of an establishment or a resumption in the cell"
/-- Kinds of measurements, each with the field of SIB1 that concerns them. -/
def sib1NrIdle := "NR idle/inactive measurements"
def sib1EutraIdle := "E-UTRA idle/inactive measurements"
def sib1Reselection := "NR reselection measurements"
def sib1MeasFields : List (String × String) := [(sib1NrIdle, "idleModeMeasurementsNR"), (sib1EutraIdle, "idleModeMeasurementsEUTRA"), (sib1Reselection, "reselectionMeasurementsNR")]
/-- Fact: the UE has results of these measurements whose availability it can announce: of a cell other than the PCell for NR, and not asked for by the network in the same procedure. -/
def sib1Results (kind : String) : Act := hasInfoIn "the measurements to announce" kind
def sib1Measures (kind : String) : Act := carriesOut ("performance of " ++ kind)
def sib1Announces (kind : String) : Act := carriesOut ("report of the availability of " ++ kind)
def sib1Measuring : List (Act × SiCase) :=
  ([sib1NrIdle, sib1EutraIdle].map fun k => (sib1Measures k, fun x => x.after sib1Camping && x.is (configuredWith k) && x.isNot sdtOngoing && (sib1MeasFields.lookup k).any fun f => x.is (sibHas inSib1 f))) ++
  sib1MeasFields.map fun (k, f) => (sib1Announces k, fun x => x.after sib1Completes && x.is (configuredWith k) && x.is (sib1Results k) && x.is (sibHas inSib1 f))

/-- In a cell whose SIB1 has idleModeMeasurementsNR or idleModeMeasurementsEUTRA, a UE configured for these idle/inactive measurements performs them while it camps there, outside SDT (4.2.1), and announces that it has results when it establishes or resumes a connection there. With reselectionMeasurementsNR, it announces the results of its NR reselection measurements in the same way. -/
abbrev sib1AsksForMeasurements : Rule (RrcDeed (sib1Measuring.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x sib1Measuring = true
  demands x := x.done = true
  respected := upon sib1Camping (sib1Measures sib1NrIdle) [inRrc idleState, configuredWith sib1NrIdle, sibHas inSib1 "idleModeMeasurementsNR"]
  broken := upon sib1Completes (sib1Announces sib1Reselection) [configuredWith sib1Reselection, sib1Results sib1Reselection, sibHas inSib1 "reselectionMeasurementsNR"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1AsksForMeasurements.watch : Watch sib1AsksForMeasurements where read := rrcDeeds (sib1Measuring.map (·.1))

/-- The value that the UE applies when a field is absent, with when it does. -/
def sib1Defaults : List (Act × SiCase) :=
  let gone (f : String) : SiCase := siNone [sibHas inSib1 f]
  let instead (f g : String) : SiCase := fun x => x.isNot (sibHas inSib1 f) && x.is (sibHas inSib1 g)
  [(applying "negative infinity for Qqualmin", gone "q-QualMin"), (applying "0 dB for Qqualminoffset", gone "q-QualMinOffset"), (applying "0 dB for Qrxlevminoffset", gone "q-RxLevMinOffset"),
   (applying "t319a-r17 for MT-SDT", instead "t319a-r18" "t319a-r17"), (applying "sdt-RSRP-Threshold for MT-SDT", instead "mt-SDT-RSRP-Threshold" "sdt-RSRP-Threshold"),
   (applying "sdt-LogicalChannelSR-DelayTimer-r17 for MT-SDT", instead "sdt-LogicalChannelSR-DelayTimer-r18" "sdt-LogicalChannelSR-DelayTimer-r17")]
def sib1NeedsValue := meetsInRrc "use of a parameter of SIB1"

/-- When SIB1 lacks a field, the UE applies its default: negative infinity for Qqualmin, 0 dB for Qqualminoffset and for Qrxlevminoffset; for MT-SDT, what sdt-ConfigCommon gives in the place of t319a-r18, mt-SDT-RSRP-Threshold and sdt-LogicalChannelSR-DelayTimer-r18. -/
abbrev sib1DefaultValues : Rule (RrcDeed (sib1Defaults.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after sib1NeedsValue ∧ siDue x sib1Defaults = true
  demands x := x.done = true
  respected := upon sib1NeedsValue (applying "negative infinity for Qqualmin")
  broken := upon sib1NeedsValue (applying "t319a-r17 for MT-SDT") [sibHas inSib1 "t319a-r17"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1DefaultValues.watch : Watch sib1DefaultValues where read := rrcDeeds (sib1Defaults.map (·.1))

/-! ## SDAP-Config -/

/-- One SDAP-Config, with the DRB that it configures. `toAdd`, `toRelease`: the QFIs of mappedQoS-FlowsToAdd and mappedQoS-FlowsToRelease.
From: 38.331 SDAP-Config -/
structure SdapInstance where
  session : Nat := 1
  drb : Nat := 1
  isDefault : Bool := false
  toAdd : List Nat := []
  toRelease : List Nat := []
  headerUl : Bool := true
  headerDl : Bool := false
deriving DecidableEq
instance : Packs SdapInstance where
  pack i := join [pack i.session, pack i.drb, pack i.isDefault, pack i.toAdd, pack i.toRelease, pack i.headerUl, pack i.headerDl]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩

/-- Deed of the network: one RRC message with these instances of SDAP-Config, which also releases these DRBs. -/
def sdapSends (instances : List SdapInstance) (released : List Nat := []) : Act := { verb := "configures SDAP with", about := pack (instances, released) }
/-- Fact of the network: this DRB is established, with this SDAP-Config. -/
def sdapStanding (i : SdapInstance) : Act := { verb := "has established with the SDAP-Config", about := pack i }
def sdapSent {l : List Act} (x : RrcDeed l) : List SdapInstance := (unpack x.deed.about : List SdapInstance × List Nat).1
def sdapReleased {l : List Act} (x : RrcDeed l) : List Nat := (unpack x.deed.about : List SdapInstance × List Nat).2
def sdapBefore {l : List Act} (x : RrcDeed l) : List SdapInstance := (x.known.filter fun a => a.verb == (sdapStanding {}).verb).map fun a => unpack a.about
/-- The instances configured after the message: those that it has, and the earlier ones of the other DRBs that stay. -/
def sdapAfter {l : List Act} (x : RrcDeed l) : List SdapInstance := sdapSent x ++ (sdapBefore x).filter fun i => !(sdapSent x).any (·.drb == i.drb) && !(sdapReleased x).contains i.drb
def sdapAllDifferent : List Nat → Bool
  | [] => true
  | q :: r => !r.contains q && sdapAllDifferent r
/-- A message that moves a QoS flow to a new DRB, which every rule on SDAP-Config judges. -/
def sdapMoves : RrcDeed [{ verb := (sdapSends []).verb }] := upon (meetsInRrc "a QoS flow to remap") (sdapSends [{ drb := 2, toAdd := [5] }]) [sdapStanding { drb := 1, isDefault := true, toAdd := [5, 6] }]

/-- Of all the SDAP-Config configured for one PDU session, at most one has defaultDRB set to true. -/
abbrev sdapOneDefaultDrb : Rule (RrcDeed [{ verb := (sdapSends []).verb }]) where
  sources := [⟨"38.331", "SDAP-Config"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := ∀ a ∈ sdapAfter x, ∀ b ∈ sdapAfter x, a.session = b.session → a.isDefault = true → b.isDefault = true → a.drb = b.drb
  respected := sdapMoves
  broken := upon (meetsInRrc "a second DRB") (sdapSends [{ drb := 2, isDefault := true }]) [sdapStanding { drb := 1, isDefault := true }]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdapOneDefaultDrb.watch : Watch sdapOneDefaultDrb where read := rrcDeeds [{ verb := (sdapSends []).verb }]

/-- A QFI is in mappedQoS-FlowsToAdd at most once among the instances of one PDU session: a message does not map the same QoS flow to two DRBs, nor twice to one. -/
abbrev sdapFlowAddedOnce : Rule (RrcDeed [{ verb := (sdapSends []).verb }]) where
  sources := [⟨"38.331", "SDAP-Config"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := ∀ a ∈ sdapSent x, sdapAllDifferent (((sdapSent x).filter (·.session == a.session)).flatMap (·.toAdd)) = true
  respected := sdapMoves
  broken := upon (meetsInRrc "new bearers") (sdapSends [{ drb := 1, toAdd := [5] }, { drb := 2, toAdd := [5] }])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdapFlowAddedOnce.watch : Watch sdapFlowAddedOnce where read := rrcDeeds [{ verb := (sdapSends []).verb }]

/-- To move a QoS flow to another DRB, the network puts its QFI in mappedQoS-FlowsToAdd of the new DRB only, and not in mappedQoS-FlowsToRelease of the old one. -/
abbrev sdapRemapsByAddition : Rule (RrcDeed [{ verb := (sdapSends []).verb }]) where
  sources := [⟨"38.331", "SDAP-Config"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := ∀ a ∈ sdapSent x, ∀ b ∈ sdapSent x, a.session = b.session → a.drb ≠ b.drb → ∀ q ∈ a.toAdd, q ∉ b.toRelease
  respected := sdapMoves
  broken := upon (meetsInRrc "a QoS flow to remap") (sdapSends [{ drb := 2, toAdd := [5] }, { drb := 1, toRelease := [5] }])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdapRemapsByAddition.watch : Watch sdapRemapsByAddition where read := rrcDeeds [{ verb := (sdapSends []).verb }]

/-- sdap-HeaderUL and sdap-HeaderDL of a DRB keep their values once it is established. A DRB that the message releases and adds again is a new one. -/
abbrev sdapHeadersStay : Rule (RrcDeed [{ verb := (sdapSends []).verb }]) where
  sources := [⟨"38.331", "SDAP-Config"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true
  demands x := ∀ a ∈ sdapSent x, a.drb ∉ sdapReleased x → ∀ b ∈ sdapBefore x, a.drb = b.drb → a.headerUl = b.headerUl ∧ a.headerDl = b.headerDl
  respected := sdapMoves
  broken := upon (meetsInRrc "a reconfiguration") (sdapSends [{ drb := 1, headerDl := true }]) [sdapStanding { drb := 1 }]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdapHeadersStay.watch : Watch sdapHeadersStay where read := rrcDeeds [{ verb := (sdapSends []).verb }]

/-! ## Pairs -/

def sdapOneDefaultDrb_with_sdapFlowAddedOnce : Agree sdapOneDefaultDrb sdapFlowAddedOnce := ⟨sdapMoves, by decide +kernel⟩
def sdapOneDefaultDrb_with_sdapRemapsByAddition : Agree sdapOneDefaultDrb sdapRemapsByAddition := ⟨sdapMoves, by decide +kernel⟩
def sdapOneDefaultDrb_with_sdapHeadersStay : Agree sdapOneDefaultDrb sdapHeadersStay := ⟨sdapMoves, by decide +kernel⟩
def sdapFlowAddedOnce_with_sdapRemapsByAddition : Agree sdapFlowAddedOnce sdapRemapsByAddition := ⟨sdapMoves, by decide +kernel⟩
def sdapFlowAddedOnce_with_sdapHeadersStay : Agree sdapFlowAddedOnce sdapHeadersStay := ⟨sdapMoves, by decide +kernel⟩
def sdapRemapsByAddition_with_sdapHeadersStay : Agree sdapRemapsByAddition sdapHeadersStay := ⟨sdapMoves, by decide +kernel⟩
def sib1FeaturePriorities_with_sib1ConditionalPresence : Agree sib1FeaturePriorities sib1ConditionalPresence := ⟨sib1Full, by decide +kernel⟩
def sib1FeaturePriorities_with_sib1TwoRxOnlyOnFourRxBand : Agree sib1FeaturePriorities sib1TwoRxOnlyOnFourRxBand := ⟨sib1Full, by decide +kernel⟩
def sib1TimersInPCell_with_sib1ConditionalPresence : Agree sib1TimersInPCell sib1ConditionalPresence := ⟨sib1Full, by decide +kernel⟩
def sib1TimersInPCell_with_sib1TwoRxOnlyOnFourRxBand : Agree sib1TimersInPCell sib1TwoRxOnlyOnFourRxBand := ⟨sib1Full, by decide +kernel⟩
def sib1NtnBarring_with_sib1ConditionalPresence : Agree sib1NtnBarring sib1ConditionalPresence := ⟨sib1Full, by decide +kernel⟩
def sib1NtnBarring_with_sib1TwoRxOnlyOnFourRxBand : Agree sib1NtnBarring sib1TwoRxOnlyOnFourRxBand := ⟨sib1Full, by decide +kernel⟩
def sib1ConditionalPresence_with_sib1TwoRxOnlyOnFourRxBand : Agree sib1ConditionalPresence sib1TwoRxOnlyOnFourRxBand := ⟨sib1Full, by decide +kernel⟩
def resumeForRna_with_resumeRnaOnlyOnTrigger : Agree resumeForRna resumeRnaOnlyOnTrigger := ⟨upon (expires t380) resumeRnaStart [inRrc inactiveState, setupEssentialSi], by decide +kernel⟩
def siDedicatedRequestContent_with_siDedicatedRequestNames : Agree siDedicatedRequestContent siDedicatedRequestNames := ⟨upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }) [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"], by decide +kernel⟩
theorem reestRequestCellId_apart_reestCellIdOnlyAfterFailure : Apart reestRequestCellId reestCellIdOnlyAfterFailure := ⟨fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2)⟩
theorem releaseStopsT331_apart_releaseLeavesT331 : Apart releaseStopsT331 releaseLeavesT331 := ⟨fun _ h k => Bool.noConfusion ((Bool.and_eq_true_iff.mpr ⟨h.2.1, h.2.2.1⟩).symm.trans k.2)⟩
theorem releaseWaitTime_apart_idleNoBarringWithoutWaitTime : Apart releaseWaitTime idleNoBarringWithoutWaitTime := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseNoWaitTime_apart_idleNoBarringWithoutWaitTime : Apart releaseNoWaitTime idleNoBarringWithoutWaitTime :=
  ⟨fun _ h k => by have a := h.2.1; rw [releaseSuspendTurn, k.2.1] at a; simp at a⟩
theorem siSib1Barring_apart_siLaterChecksStillBar : Apart siSib1Barring siLaterChecksStillBar := ⟨fun _ h k => h.2.2.2.1 k.2.1⟩
theorem siNoIndicationForPosSib_apart_sib1HyperSfnNotIndicated : Apart siNoIndicationForPosSib sib1HyperSfnNotIndicated :=
  ⟨fun x h k => by
    have a := h.1; simp only [RrcDeed.after, siPosSibChange, sib1HyperSfnTurns, meetsInRrc, Bool.and_eq_true, beq_iff_eq] at a k
    exact absurd (a.1.2.symm.trans k.1.2) (by decide)⟩

/-! ## Scenarios -/

/-- A UE in RRC_INACTIVE, in SDT then not; a Remote UE; a connected UE that executes a clause, resumes and re-establishes; and the network that ranks its bearers and moves a QoS flow. -/
def clauseStatesScenario : List Event := siCourse
  [siPlay (meetsInRrc "a look at the UE") [inRrc inactiveState, remoteCapable] generalStateCases, siPlain (meetsInRrc "a paging occasion") [inRrc inactiveState, sdtOngoing] [] generalPagingKinds,
   siPlain (meetsInRrc "a message to send") [remoteUe, srb2Up] [generalRelayChannels, generalCarriesOn "SRB2" generalNasOnly] [generalUuChannels],
   siPlay generalExecution [generalNames "timers"] generalFollowed ++ siPlay generalResumption [configuredWith "DRBs"] generalRestored ++ uponCause (receivesRrc { name := rrcReestablishment }) generalOtherKeys ++
     siPlain (receivesRrc { name := rrcReconfiguration }) [generalListExtended] [generalTreatsAlike]]
def clauseNetworkScenario : List Event :=
  FiveG.Nas.story 1 "NW" (aNetwork ++ knowing [sdapStanding { drb := 1, isDefault := true, toAdd := [5, 6] }] ++ uponCause (meetsInRrc "a QoS flow to remap") [generalGivesPriorities [("SRB1", 1), ("SRB2", 3)], sdapSends [{ drb := 2, toAdd := [5] }]] ++ settling)
/-- A cell sends its SIB1, whose hyperSFN then changes. -/
def clauseCellScenario : List Event :=
  FiveG.Nas.story 1 "Cell" (aNetwork ++ knowing [sib1OnFourRx, sib1Standalone] ++ uponCause (meetsInRrc "time to broadcast") [submitsRrc { name := inSib1, fields := [("cellSelectionInfo", present), ("cellBarred2RxXR", "barred"), ("intraFreqReselection2RxXR", "allowed")] }] ++
    uponCause sib1HyperSfnTurns [] [siSendsChange] ++ settling)
/-- A UE selects a cell that serves for no recovery; another is released, without suspension; a third leaves for RRC_IDLE; a fourth updates its RNA; a fifth asks for an SI message, a sixth for a SIB. -/
def clauseTurnsScenario : List Event := siCourse
  [siPlain (meetsInRrc reestSuitableCell) [inConnected, timerRuns t311, reestDueTo reestReconfig] [actsAs "5.3.7.4"] [reestApplyCondReconfig, reestChoCellId, actsAs "5.3.5.18.6", reestLtmRecoveryCellId, reestCellIdInReport],
   siPlain (receivesRrc (releaseMsg [])) [inConnected, asSecurityOn, timerRuns t331] [] ++ uponCause (meetsInRrc releaseDelayOver) [] (releaseOnlySuspended ++ releaseIdleMeasurementStop),
   siPlain (expires t346g) [inConnected] [goesToIdle causeOther] releaseWaitDeeds, siPlain (expires t380) [inRrc inactiveState, setupEssentialSi] [resumeRnaStart],
   siPlain (siNeedsRequest siForCell) [inRrc idleState, siRequires "2", siOffAir "2"] [siAsksWithPreamble "si-RequestConfig" "2"],
   siPlain siLacksSome [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"] [submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }]]
/-- A 2Rx XR UE whose evaluation leaves the cell open finds that the cell does not fit it; a RedCap UE reads a SIB1 without its field; a third measures in RRC_IDLE. -/
def clauseSib1Scenario : List Event := siCourse
  [siPlay (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) [inRrc idleState, twoRxXrUe, siEvaluationPasses] ((storing "the acquired SIB1", siAlways) :: siSib1BarCases),
   siPlay (meetsInRrc "the reading of SIB1") [redCapUe, oneRxBranch] (sib1Absent ++ [(sib1Heeds "cellBarred2RxXR", fun _ => false)]) ++ siTurn sib1NeedsValue [] sib1Defaults,
   siPlay sib1Camping [inRrc idleState, configuredWith sib1NrIdle, sibHas inSib1 "idleModeMeasurementsNR"] sib1Measuring]

def clauseStatesSubject : Subject where
  title := "What a UE does in each RRC state, on which bearers, and what a clause under execution brings"
  members := [⟨generalDoesInState.watch⟩, ⟨generalLeavesPagingInSdt.watch⟩, ⟨generalContentsOfSrbs.watch⟩, ⟨generalSrbsThroughRelay.watch⟩, ⟨generalTreatsListAlike.watch⟩, ⟨generalFollowsApplicable.watch⟩, ⟨generalResumeRestores.watch⟩, ⟨generalOtherKeysChange.watch⟩]
  scenario := clauseStatesScenario
  together := Or.inr (by decide +kernel)

def clauseNetworkSubject : Subject where
  title := "Priorities of the SRBs, and SDAP-Config"
  members := [⟨generalSrbPriorities.watch⟩, ⟨sdapOneDefaultDrb.watch⟩, ⟨sdapFlowAddedOnce.watch⟩, ⟨sdapRemapsByAddition.watch⟩, ⟨sdapHeadersStay.watch⟩]
  scenario := clauseNetworkScenario
  together := Or.inr (by decide +kernel)

def clauseCellSubject : Subject where
  title := "SIB1: the fields that depend on a condition"
  members := [⟨sib1ConditionalPresence.watch⟩, ⟨sib1TwoRxOnlyOnFourRxBand.watch⟩, ⟨sib1HyperSfnNotIndicated.watch⟩]
  scenario := clauseCellScenario
  together := Or.inr (by decide +kernel)

def clauseTurnsSubject : Subject where
  title := "What 5.2.2.3, 5.3.7, 5.3.8, 5.3.11 and 5.3.13.8 leave undone or ask precisely"
  members := [⟨reestNoUndueRecovery.watch⟩, ⟨reestCellIdOnlyAfterFailure.watch⟩, ⟨releaseNoSuspension.watch⟩, ⟨releaseLeavesT331.watch⟩, ⟨idleNoBarringWithoutWaitTime.watch⟩, ⟨resumeRnaOnlyOnTrigger.watch⟩, ⟨siPreambleOfRequired.watch⟩, ⟨siDedicatedRequestNames.watch⟩]
  scenario := clauseTurnsScenario
  together := Or.inr (by decide +kernel)

def clauseSib1Subject : Subject where
  title := "SIB1: stored, checked after an evaluation, and what absent fields mean"
  members := [⟨siKeepsSib1.watch⟩, ⟨siLaterChecksStillBar.watch⟩, ⟨sib1IgnoresFieldsOfOthers.watch⟩, ⟨sib1AbsenceCloses.watch⟩, ⟨sib1AsksForMeasurements.watch⟩, ⟨sib1DefaultValues.watch⟩]
  scenario := clauseSib1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
