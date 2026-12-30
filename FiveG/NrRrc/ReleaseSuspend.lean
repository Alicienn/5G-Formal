import FiveG.NrRrc.Release

/-! The branch of 38.331 5.3.8.3 where RRCRelease has suspendConfig, and the expiries of 5.3.8.4 to 5.3.8.6.
The steps that this branch shares with the actions upon going to RRC_IDLE have one rule each, citing both clauses, in `FiveG/NrRrc/Idle.lean`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-- To write a situation shortly: this deed, 60 ms after an RRCRelease with suspendConfig and these other fields, with AS security activated. -/
def releaseSuspendAt {l : List Act} (fields : List (String × String)) (deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l :=
  releaseAt (releaseMsg ((suspendConfig, present) :: fields)) deed (asSecurityOn :: known) done

/-! ## The configuration in RRC_INACTIVE -/

def releaseMacReset := carriesOut "reset of MAC and release of the default MAC Cell Group configuration, if any"
def releaseFirstSuspendSteps : List Act := [releaseMacReset, releaseAppliesSuspendConfig]

/-- The UE resets MAC, releases the default MAC Cell Group configuration it may have, and applies suspendConfig, all of it but nextHopChainingCount. -/
abbrev releaseSuspendFirst : Rule (RrcDeed releaseFirstSuspendSteps) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSuspendTurn x = true ∧ x.deed ∈ releaseFirstSuspendSteps
  demands x := x.done = true
  respected := releaseSuspendAt [] releaseMacReset
  broken := releaseSuspendAt [] releaseAppliesSuspendConfig (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSuspendFirst.watch : Watch releaseSuspendFirst where read := rrcDeeds releaseFirstSuspendSteps

/-- The steps of an SDT configuration, each with the field that it needs besides sdt-Config. -/
def releaseSdtSteps : List (String × Act) :=
  [("sdt-Config", considering "each DRB of sdt-DRB-List" "configured for SDT"), ("sdt-SRB2-Indication", considering "SRB2" "configured for SDT"),
    ("sdt-Config", reestablishing "RLC entity of each RLC bearer not suspended, but those of broadcast and multicast MRBs"),
    ("sdt-Config", carriesOut "PDCP SDU discard for SRB1, and for SRB2 if it is resumed"),
    ("sdt-MAC-PHY-CG-Config", applying "configured grant resources for SDT on the PCell"), ("sdt-MAC-PHY-CG-Config", tellsMac "start cg-SDT-TimeAlignmentTimer")]
def releaseSdtDeeds : List Act := releaseSdtSteps.map (·.2)
def releaseSdtAsks {l : List Act} (x : RrcDeed l) : Bool := x.pending.has "sdt-Config" && releaseSdtSteps.any (fun (f, d) => x.pending.has f && x.deed == d)

/-- With sdt-Config, the UE takes the DRBs of sdt-DRB-List, and SRB2 if sdt-SRB2-Indication is there, as configured for SDT; re-establishes the RLC entity of each RLC bearer that is not suspended, those of broadcast and multicast MRBs apart; has PDCP discard SDUs on SRB1, and on SRB2 if resumed; and with sdt-MAC-PHY-CG-Config, configures the PCell with the configured grant resources for SDT and has MAC start cg-SDT-TimeAlignmentTimer. -/
abbrev releaseSdtConfig : Rule (RrcDeed releaseSdtDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSdtAsks x = true ∧ releaseSuspendTurn x = true
  demands x := x.done = true
  respected := releaseSuspendAt [("sdt-Config", present)] (considering "each DRB of sdt-DRB-List" "configured for SDT")
  broken := releaseSuspendAt [("sdt-Config", present), ("sdt-MAC-PHY-CG-Config", present)] (tellsMac "start cg-SDT-TimeAlignmentTimer") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSdtConfig.watch : Watch releaseSdtConfig where read := rrcDeeds releaseSdtDeeds

/-- Without sdt-Config, or without the field that a step needs, the UE does not take that step of SDT. -/
abbrev releaseSdtNotOther : Rule (RrcDeed releaseSdtDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSdtAsks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseSdtDeeds
  demands x := x.done = false
  respected := releaseSuspendAt [("sdt-Config", present)] (tellsMac "start cg-SDT-TimeAlignmentTimer") (done := false)
  broken := releaseSuspendAt [] (considering "SRB2" "configured for SDT")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSdtNotOther.watch : Watch releaseSdtNotOther where read := rrcDeeds releaseSdtDeeds

def releaseSrsInactive := "srs-PosRRC-Inactive"
def releaseSrsHopping := "srs-PosTx-Hopping"
def releaseSrsNonPre := "srs-PosRRC-InactiveValidityAreaNonPreConfig"
def releaseSrsPreList := "srs-PosRRC-InactiveValidityAreaPreConfigList"
def releaseAppliesSrs := applying "SRS for positioning configuration in RRC_INACTIVE"
/-- Each step of the SRS for positioning in RRC_INACTIVE, with when it is asked. -/
def releaseSrsSteps (m : RrcMessage) : List (Bool × Act) :=
  [(m.has releaseSrsInactive || m.has releaseSrsHopping || m.says releaseSrsNonPre setupValue, releaseAppliesSrs),
    (m.has releaseSrsInactive || m.has releaseSrsHopping, tellsMac "start inactivePosSRS-TimeAlignmentTimer"),
    (m.says releaseSrsNonPre setupValue, tellsMac "start inactivePosSRS-ValidityAreaTAT"),
    (m.says releaseSrsNonPre releaseValue, releasing releaseSrsNonPre),
    (m.says releaseSrsPreList setupValue, storing releaseSrsPreList), (m.says releaseSrsPreList setupValue, actsAs "5.7.20"),
    (m.says releaseSrsPreList releaseValue, discarding "every srs-PosRRC-InactiveValidityAreaPreConfigList")]
def releaseSrsDeeds : List Act := (releaseSrsSteps {}).map (·.2)
def releaseSrsAsks {l : List Act} (x : RrcDeed l) : Bool := (releaseSrsSteps x.pending).any (fun (b, d) => b && x.deed == d)

/-- With srs-PosRRC-Inactive or srs-PosTx-Hopping, the UE applies the SRS for positioning configuration in RRC_INACTIVE and has MAC start inactivePosSRS-TimeAlignmentTimer. With the non-preconfigured validity area set to setup, it applies that configuration and has MAC start inactivePosSRS-ValidityAreaTAT; set to release, it releases it. With the preconfigured list set to setup, it stores the list and acts as 5.7.20 says; set to release, it removes every such list. -/
abbrev releaseSrsPositioning : Rule (RrcDeed releaseSrsDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSrsAsks x = true ∧ releaseSuspendTurn x = true
  demands x := x.done = true
  respected := releaseSuspendAt [(releaseSrsPreList, setupValue)] (actsAs "5.7.20")
  broken := releaseSuspendAt [(releaseSrsHopping, present)] releaseAppliesSrs (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSrsPositioning.watch : Watch releaseSrsPositioning where read := rrcDeeds releaseSrsDeeds

/-- A step of the SRS for positioning in RRC_INACTIVE whose field is not there, or not set so, is not taken. -/
abbrev releaseSrsNotOther : Rule (RrcDeed releaseSrsDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSrsAsks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseSrsDeeds
  demands x := x.done = false
  respected := releaseSuspendAt [(releaseSrsInactive, present)] (actsAs "5.7.20") (done := false)
  broken := releaseSuspendAt [(releaseSrsPreList, setupValue)] (discarding "every srs-PosRRC-InactiveValidityAreaPreConfigList")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSrsNotOther.watch : Watch releaseSrsNotOther where read := rrcDeeds releaseSrsDeeds

/-! ## SRB1 of a remote UE -/

/-- Fact: the L2 U2N Remote UE has determined that its PC5-RRC connection with the relay UE is to be released. The choice is its own (NOTE 3). -/
def releaseDropsPc5 := fact "determining that the PC5-RRC connection with the U2N Relay UE is released"
def releaseSlRlcSrb1 := establishing "SL RLC entity for SRB1, or re-establishes it"
def releaseRlcSrb1 := reestablishing "RLC entities for SRB1"
def releaseSrb1Deeds : List Act := [pc5Release, releaseSlRlcSrb1, releaseRlcSrb1]
/-- What the branch asks for SRB1: a remote UE without MP asks upper layers to release the PC5 unicast link, or else keeps the PC5-RRC connection and sets up again the SL RLC entity of SRB1; any other UE re-establishes the RLC of SRB1. -/
def releaseSrb1Asks {l : List Act} (x : RrcDeed l) : Bool :=
  let remote := x.is remoteUe && x.isNot mpConfigured
  (remote && x.is releaseDropsPc5 && x.deed == pc5Release) || (remote && x.isNot releaseDropsPc5 && x.deed == releaseSlRlcSrb1) || (!remote && x.deed == releaseRlcSrb1)

/-- An L2 U2N Remote UE not configured with MP asks upper layers to trigger the release of the PC5 unicast link, if it has determined to release the PC5-RRC connection, and otherwise establishes or re-establishes the SL RLC entity of SRB1; any other UE re-establishes the RLC entities of SRB1. -/
abbrev releaseSrb1 : Rule (RrcDeed releaseSrb1Deeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSrb1Asks x = true ∧ releaseSuspendTurn x = true
  demands x := x.done = true
  respected := releaseSuspendAt [] releaseRlcSrb1
  broken := releaseSuspendAt [] releaseSlRlcSrb1 [remoteUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSrb1.watch : Watch releaseSrb1 where read := rrcDeeds releaseSrb1Deeds

/-- The UE does not take the steps of the branches that do not hold. -/
abbrev releaseSrb1NotOther : Rule (RrcDeed releaseSrb1Deeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSrb1Asks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseSrb1Deeds
  demands x := x.done = false
  respected := releaseSuspendAt [] releaseSlRlcSrb1 (done := false)
  broken := releaseSuspendAt [] releaseSlRlcSrb1
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSrb1NotOther.watch : Watch releaseSrb1NotOther where read := rrcDeeds releaseSrb1Deeds

/-! ## The UE Inactive AS context -/

/-- The RRCRelease answers an RRCResumeRequest or an RRCResumeRequest1. -/
def releaseOnResume {l : List Act} (x : RrcDeed l) : Bool := x.answers [rrcResumeRequest, rrcResumeRequest1]

def releaseKeepsKeys := storing "current KgNB and KRRCint keys in the stored UE Inactive AS context, in place of those there"
def releaseKeepsNcc := storing "nextHopChainingCount of RRCRelease in the stored UE Inactive AS context"
def releaseKeepsCellId := storing "cellIdentity of the cell of RRCRelease in the stored UE Inactive AS context"
def releaseKeepsRemoteIds := storing "sl-UEIdentityRemote as C-RNTI, and sl-PhysCellId of the discovery message of the relay as physical cell identity, in the stored UE Inactive AS context"
def releaseKeepsCellIds := storing "C-RNTI and physical cell identity of the cell of RRCRelease in the stored UE Inactive AS context"
def releaseNccOfKey := setsValue "nextHopChainingCount" "value associated with the current KgNB"
def releaseCsiLogConfig := releasing "CSI logged measurement configuration"
def releaseLoggedAssist := releasing "loggedDataCollectionAssistanceConfig"
def releaseStoresContext := storing "UE Inactive AS context: nextHopChainingCount of RRCRelease, current KgNB and KRRCint, ROHC, EHC and UDC states, QoS flow to DRB mapping rules, application layer measurement configuration, C-RNTI and identities of the source PCell, ncr-FwdConfig, spCellConfigCommon of the NR PSCell, all other parameters but those excepted"
def releaseStoresContainers := storing "application layer measurement report containers whose transmission lower layers have not confirmed"
/-- The deeds of one branch or the other, that the other does not ask. -/
def releaseContextDeeds : List Act :=
  [releaseKeepsKeys, releaseKeepsNcc, releaseKeepsCellId, releaseKeepsRemoteIds, releaseKeepsCellIds, releaseNccOfKey, releaseCsiLogConfig, releaseLoggedAssist, releaseStoresContext, releaseStoresContainers]
def releaseResumeDeeds : List Act := [stops t319, stops t319a, sdtOver] ++ releaseContextDeeds

/-- What the context asks. In answer to a resume request: stop T319 if it runs; keep the current keys, the nextHopChainingCount received and the identity of the cell in the stored context, with the C-RNTI and physical cell identity of the relay (with sl-UEIdentityRemote) or of the cell; take the nextHopChainingCount of the current KgNB; stop T319a if it runs and end SDT. Otherwise: release the CSI logged measurement configuration and loggedDataCollectionAssistanceConfig if configured, and store the context and the containers not confirmed. -/
def releaseResumeAsks {l : List Act} (x : RrcDeed l) : Bool :=
  let remote := x.pending.has "sl-UEIdentityRemote"
  (releaseOnResume x && ((x.runs t319 && x.deed == stops t319) || (x.runs t319a && x.deed == stops t319a) || [releaseKeepsKeys, releaseKeepsNcc, releaseKeepsCellId, releaseNccOfKey, sdtOver].contains x.deed ||
      (remote && x.deed == releaseKeepsRemoteIds) || (!remote && x.deed == releaseKeepsCellIds))) ||
    (!releaseOnResume x && ((x.is (configuredWith "CSI logged measurement configuration") && x.deed == releaseCsiLogConfig) ||
      (x.is (configuredWith "loggedDataCollectionAssistanceConfig") && x.deed == releaseLoggedAssist) || [releaseStoresContext, releaseStoresContainers].contains x.deed))

/-- The UE in answer to a resume request: T319 stopped, the stored context updated, nextHopChainingCount taken from the current KgNB, T319a stopped and SDT over. Otherwise: logged configurations released, the context and the containers stored. -/
abbrev releaseContext : Rule (RrcDeed releaseResumeDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseResumeAsks x = true ∧ releaseSuspendTurn x = true
  demands x := x.done = true
  respected := releaseSuspendAt [] releaseStoresContext
  broken := { (releaseSuspendAt [] releaseKeepsKeys (done := false) : RrcDeed releaseResumeDeeds) with answered := { name := rrcResumeRequest } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseContext.watch : Watch releaseContext where read := rrcDeeds releaseResumeDeeds

/-- The deeds of the context that the case does not ask are left out: those of the other branch, and of the other identity. -/
abbrev releaseContextNotOther : Rule (RrcDeed releaseResumeDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseResumeAsks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseContextDeeds
  demands x := x.done = false
  respected := releaseSuspendAt [] releaseKeepsKeys (done := false)
  broken := releaseSuspendAt [] releaseKeepsKeys
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseContextNotOther.watch : Watch releaseContextNotOther where read := rrcDeeds releaseResumeDeeds

/-! ## Bearers and the last steps -/

/-- Each step on the bearers, with the fact it needs, if any. -/
def releaseBearerSteps : List (Option Act × Act) :=
  [(none, suspending "all SRBs and DRBs, but SRB0 and broadcast MRBs"), (none, suspending "multicast MRBs of the multicast sessions not configured for reception in RRC_INACTIVE"),
    (none, tellsLower "PDCP suspend of all DRBs, and of the multicast MRBs of sessions not configured for reception in RRC_INACTIVE"),
    (some (configuredWith "Uu Relay RLC channel"), releasing "Uu Relay RLC channels"), (some (configuredWith "PC5 Relay RLC channel"), releasing "PC5 Relay RLC channels"),
    (some (configuredWith "SRAP entity"), releasing "SRAP entity")]
def releaseBearerDeeds : List Act := releaseBearerSteps.map (·.2)

/-- The UE suspends all SRBs and DRBs but SRB0 and broadcast MRBs, and the multicast MRBs of sessions not configured for reception in RRC_INACTIVE; indicates PDCP suspend to lower layers for the DRBs and those MRBs; releases the Uu and PC5 Relay RLC channels and the SRAP entity it has. -/
abbrev releaseSuspendsBearers : Rule (RrcDeed releaseBearerDeeds) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseSuspendTurn x = true ∧ releaseBearerSteps.any (fun (f, d) => (f.all x.is) && x.deed == d)
  demands x := x.done = true
  respected := releaseSuspendAt [] (suspending "all SRBs and DRBs, but SRB0 and broadcast MRBs")
  broken := releaseSuspendAt [] (releasing "SRAP entity") [configuredWith "SRAP entity"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSuspendsBearers.watch : Watch releaseSuspendsBearers where read := rrcDeeds releaseBearerDeeds

def releaseSuspensionToUpper := informsUpper "suspension of the RRC connection"
def releaseAsPaged := actsAs "5.3.2.3" "Paging with a PagingRecord whose ue-Identity matches the stored fullI-RNTI"
/-- Fact: the multicast PTM configuration is given for a multicast session whose G-RNTI the UE still monitors, and the UE selects the cell where the session was configured in RRC_CONNECTED. -/
def releaseSameMulticastCell := fact "selecting the cell of a multicast session configured with PTM in RRC_CONNECTED, whose G-RNTI it is not told to stop monitoring"
def releaseMcch := fact "seeing multicast MCCH present"
def releaseLastSteps : List Act := [starts t380, releaseSuspensionToUpper, releaseAsPaged, actsAs "5.10.3", actsAs "5.10.1.2"]
/-- What the last steps ask: T380 with t380; the indication to upper layers; the actions of a Paging for the UE with resumeIndication; with multicastConfigInactive set to setup and the same multicast cell, the multicast PTM configuration, and the multicast MCCH-RNTI if MCCH is there. -/
def releaseLastAsks {l : List Act} (x : RrcDeed l) : Bool :=
  let ptm := x.pending.says multicastConfigInactive setupValue && x.is releaseSameMulticastCell
  (x.pending.has t380Field && x.deed == starts t380) || x.deed == releaseSuspensionToUpper || (x.pending.has resumeIndication && x.deed == releaseAsPaged) ||
    (ptm && x.deed == actsAs "5.10.3") || (ptm && x.is releaseMcch && x.deed == actsAs "5.10.1.2")

/-- The UE starts T380 with t380 if the message has it, indicates the suspension to upper layers, acts as if paged for its fullI-RNTI (5.3.2.3) if suspendConfig has resumeIndication, and, with multicastConfigInactive set to setup and the same multicast cell, applies the multicast PTM configuration (5.10.3) and monitors the multicast MCCH-RNTI if MCCH is present (5.10.1.2). -/
abbrev releaseSuspendLast : Rule (RrcDeed releaseLastSteps) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseLastAsks x = true ∧ releaseSuspendTurn x = true
  demands x := x.done = true
  respected := releaseSuspendAt [(resumeIndication, present)] releaseAsPaged
  broken := releaseSuspendAt [] releaseSuspensionToUpper (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSuspendLast.watch : Watch releaseSuspendLast where read := rrcDeeds releaseLastSteps

/-- Without t380 the UE does not start T380; without resumeIndication it does not act as if paged; without the multicast conditions it neither applies the PTM configuration nor monitors the MCCH-RNTI. -/
abbrev releaseSuspendLastNotOther : Rule (RrcDeed releaseLastSteps) where
  sources := [⟨"38.331", "5.3.8.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := releaseLastAsks x = false ∧ releaseSuspendTurn x = true ∧ x.deed ∈ releaseLastSteps
  demands x := x.done = false
  respected := releaseSuspendAt [] releaseAsPaged (done := false)
  broken := releaseSuspendAt [] (starts t380)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSuspendLastNotOther.watch : Watch releaseSuspendLastNotOther where read := rrcDeeds releaseLastSteps

/-! ## Expiries -/

/-- Fact: the UE has stored cell reselection priorities from cellReselectionPriorities, or inherited from another RAT. -/
def releaseDedicatedPriorities := fact "storing dedicated cell reselection priority information"
def releaseDropsPriorities := discarding "cell reselection priority information of cellReselectionPriorities, or inherited from another RAT"
def releaseT320Deeds : List Act := [releaseDropsPriorities, releaseAppliesBroadcastPriorities]

/-- When T320 expires, the UE discards the stored priorities of cellReselectionPriorities or of another RAT, if any, and applies those broadcast in the system information. -/
abbrev releaseT320Expiry : Rule (RrcDeed releaseT320Deeds) where
  sources := [⟨"38.331", "5.3.8.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t320) ∧ ((x.is releaseDedicatedPriorities ∧ x.deed = releaseDropsPriorities) ∨ x.deed = releaseAppliesBroadcastPriorities)
  demands x := x.done = true
  respected := upon (expires t320) releaseAppliesBroadcastPriorities
  broken := upon (expires t320) releaseDropsPriorities [releaseDedicatedPriorities] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseT320Expiry.watch : Watch releaseT320Expiry where read := rrcDeeds releaseT320Deeds

/-- On the expiry of DataInactivityTimer from lower layers in RRC_CONNECTED, the UE performs the actions upon going to RRC_IDLE with the release cause 'RRC connection failure'. -/
abbrev releaseInactivityIdle : Rule (RrcDeed releaseIdleCalls) where
  sources := [⟨"38.331", "5.3.8.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (toldByLower dataInactivityExpiry) ∧ x.is inConnected ∧ x.deed = goesToIdle causeFailure
  demands x := x.done = true
  respected := upon (toldByLower dataInactivityExpiry) (goesToIdle causeFailure) [inConnected]
  broken := upon (toldByLower dataInactivityExpiry) (goesToIdle causeFailure) [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseInactivityIdle.watch : Watch releaseInactivityIdle where read := rrcDeeds releaseIdleCalls

/-- Outside RRC_CONNECTED, the expiry of DataInactivityTimer does not lead to the actions upon going to RRC_IDLE with 'RRC connection failure'. -/
abbrev releaseInactivityOnlyConnected : Rule (RrcDeed releaseIdleCalls) where
  sources := [⟨"38.331", "5.3.8.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (toldByLower dataInactivityExpiry) ∧ x.isNot inConnected ∧ x.deed = goesToIdle causeFailure
  demands x := x.done = false
  respected := upon (toldByLower dataInactivityExpiry) (goesToIdle causeFailure) [inRrc inactiveState] (done := false)
  broken := upon (toldByLower dataInactivityExpiry) (goesToIdle causeFailure) [inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseInactivityOnlyConnected.watch : Watch releaseInactivityOnlyConnected where read := rrcDeeds releaseIdleCalls

/-- When T346g expires, the UE performs the actions upon going to RRC_IDLE with the release cause 'other'. -/
abbrev releaseT346gIdle : Rule (RrcDeed releaseIdleCalls) where
  sources := [⟨"38.331", "5.3.8.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t346g) ∧ x.deed = goesToIdle causeOther
  demands x := x.done = true
  respected := upon (expires t346g) (goesToIdle causeOther)
  broken := upon (expires t346g) (goesToIdle causeOther) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseT346gIdle.watch : Watch releaseT346gIdle where read := rrcDeeds releaseIdleCalls

/-! ## Pairs -/

theorem releaseSdtConfig_apart_releaseSdtNotOther : Apart releaseSdtConfig releaseSdtNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseSrsPositioning_apart_releaseSrsNotOther : Apart releaseSrsPositioning releaseSrsNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseSuspendLast_apart_releaseSuspendLastNotOther : Apart releaseSuspendLast releaseSuspendLastNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseGoesIdle_apart_releaseInactivityOnlyConnected : Apart releaseGoesIdle releaseInactivityOnlyConnected := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.2.2 (by decide +kernel)⟩
theorem releaseNotIdleWhenSuspended_apart_releaseInactivityOnlyConnected : Apart releaseNotIdleWhenSuspended releaseInactivityOnlyConnected := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.2.2 (by decide +kernel)⟩
theorem releaseInactivityIdle_apart_releaseInactivityOnlyConnected : Apart releaseInactivityIdle releaseInactivityOnlyConnected := ⟨fun x h k => x.notBoth inConnected h.2.1 k.2.1⟩
theorem releaseT346gIdle_apart_releaseInactivityOnlyConnected : Apart releaseT346gIdle releaseInactivityOnlyConnected := ⟨fun x h k => releaseDeedsDiffer x h.2 k.2.2 (by decide +kernel)⟩
theorem releaseSrb1_apart_releaseSrb1NotOther : Apart releaseSrb1 releaseSrb1NotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseContext_apart_releaseContextNotOther : Apart releaseContext releaseContextNotOther := ⟨fun _ h k => Bool.noConfusion (h.1.symm.trans k.1)⟩
theorem releaseGoesIdle_apart_releaseInactivityIdle : Apart releaseGoesIdle releaseInactivityIdle := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.2.2 (by decide +kernel)⟩
theorem releaseGoesIdle_apart_releaseT346gIdle : Apart releaseGoesIdle releaseT346gIdle := ⟨fun x h k => releaseNotExpiry x t346g h.2.1 k.1⟩
theorem releaseNotIdleWhenSuspended_apart_releaseInactivityIdle : Apart releaseNotIdleWhenSuspended releaseInactivityIdle := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.2.2 (by decide +kernel)⟩
theorem releaseNotIdleWhenSuspended_apart_releaseT346gIdle : Apart releaseNotIdleWhenSuspended releaseT346gIdle := ⟨fun x h k => releaseNotExpiry x t346g h.2.1 k.1⟩
theorem releaseInactivityIdle_apart_releaseT346gIdle : Apart releaseInactivityIdle releaseT346gIdle := ⟨fun x h k => releaseDeedsDiffer x h.2.2 k.2 (by decide +kernel)⟩

end FiveG.NrRrc
