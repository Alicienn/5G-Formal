import FiveG.NrRrc.SiCell
import FiveG.NrRrc.Reject
import FiveG.NrRrc.Idle
import FiveG.NrRrc.Sib1
import FiveG.NrRrc.Uac

/-! The resumption of a suspended RRC connection: when it may start, for sidelink, SDT and multicast, and what the UE does on initiating it (38.331 5.3.13.1a, 5.3.13.1b, 5.3.13.1d, 5.3.13.2).

## How a resumption is written

* The UE starts it with the deed `initiates "5.3.13" c`, where `c` is the resumeCause when the text gives it with the initiation, a purpose of sidelink, or empty. The steps of 5.3.13.2 and 5.3.13.3 follow in the same turn.
* What triggers it is a fact: `rejectUpperResume` (upper layers), `resumeForPaging`, `resumeOnRelease`, `rejectForMulticast`, `rejectRnaUpdate`, and the three needs for the positioning SRS. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops emergencyServiceOn)
open FiveG.NrIdle (inRrc inSib1)

/-! ## Words of these clauses -/

def resumeProcedure := "5.3.13"
def resumeStart := initiates resumeProcedure
def resumeForSlPrs := "to transmit SL-PRS for NR sidelink positioning"
def resumeRnaCause := "rna-Update"
def resumeSrsCause := "srs-PosConfigOrActivationReq"
/-- Every way in which the initiation is written. -/
def resumeStarts : List Act :=
  ["", setupForSlCommunication, setupForSlDiscovery, resumeForSlPrs, setupForV2x, "mps-PriorityAccess", "mcs-PriorityAccess", "highPriorityAccess", "mt-Access", "mt-SDT", resumeRnaCause].map (initiates resumeProcedure ·)
def resumeInitiated {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => a.verb == (initiates "").verb && a.name == resumeProcedure
/-- The access attempt was found barred since the cause. -/
def resumeBarred {l : List Act} (x : RrcDeed l) : Bool := setupBarred x || x.earlier.any fun a => FiveG.NrIdle.kind a == uacBarredKind
def resumeIsBarred := considering "the access attempt" "barred"
/-- The UE has initiated the procedure and goes on with it. -/
def resumeGoesOn {l : List Act} (x : RrcDeed l) : Bool := resumeInitiated x && !resumeBarred x

def resumeForPaging := fact "resuming in response to NG-RAN paging"
def resumeOnRelease := fact "resuming because RRCRelease had resumeIndication"
/-- The needs of upper layers for the positioning SRS: a preconfigured one of a validity area that has the cell, a configuration where none is stored for the cell, a semi-persistent one that is not preconfigured, in its validity area. -/
def resumeForPreSrs := fact "resuming to activate a preconfigured positioning SRS of srs-PosRRC-InactiveValidityAreaPreConfigList, camped in a cell of a srs-PosConfigValidityArea"
def resumeForSrsConfig := fact "resuming because it needs a positioning SRS configuration, with no srs-PosRRC-InactiveValidityAreaPreConfigList stored for the camped cell"
def resumeForSemiSrs := fact "resuming to activate the semi-persistent positioning SRS of srs-PosRRC-InactiveValidityAreaNonPreConfig, camped in a cell of its srs-PosConfigValidityArea"
def resumeAfterReselection := fact "resuming because of a cell re-selection as in 5.3.13.6"
def resumeAfterMps := fact "resuming after a release with redirect with mpsPriorityIndication"
def resumePreList := configuredWith "srs-PosRRC-InactiveValidityAreaPreConfigList"
def resumeNonPre := configuredWith "srs-PosRRC-InactiveValidityAreaNonPreConfig"

/-! ## 5.3.13.1a: sidelink and relays -/

def resumeSlPrsAsked := givenByUpper "configuration to perform NR sidelink positioning, with the indication to transmit SL-PRS"
def resumeSharedPool := sibHas "SIB12" "sl-PRS-ResourcesSharedSL-PRS-RP-r18 in sl-TxPoolSelectedNormal for the sidelink frequency, in its valid version"
def resumePosFreqListed := sibHas "SIB23" "sl-PosFreqInfoList with the sidelink frequency"
def resumePosPool := sibHas "SIB23" "sl-PRS-TxPoolSelectedNormal for the sidelink frequency, in its valid version"
/-- Each purpose of sidelink, with the only case in which a connection is resumed for it. -/
def resumeSidelinkCases : List (Act × SiCase) :=
  [(initiates resumeProcedure setupForSlCommunication, setupSlCommCase), (initiates resumeProcedure setupForSlDiscovery, setupSlDiscCase),
   (initiates resumeProcedure resumeForSlPrs, fun x => x.is resumeSlPrsAsked && ((x.is setupFreqListed && x.isNot resumeSharedPool) || (x.is resumePosFreqListed && x.isNot resumePosPool))), (initiates resumeProcedure setupForV2x, siAll [setupV2xConditions])]

/-- For sidelink, the UE resumes a connection only in these cases. To transmit communication: upper layers configured it, data is there, the frequency is in the list of SIB12 of the cell it camps on, and the valid SIB12 has no normal pool for it. To transmit discovery: the same with the field of SIB12 for the kind of discovery message configured, and neither a discovery nor a normal pool. To transmit SL-PRS when upper layers ask for it: the frequency is in SIB12 without shared SL-PRS resources in the normal pool, or in SIB23 without a normal SL-PRS pool. For V2X: the conditions of 36.331 5.3.3.1a are met. -/
abbrev resumeSidelinkOnly : Rule (RrcDeed (resumeSidelinkCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x resumeSidelinkCases ∧ ¬ siDue x resumeSidelinkCases
  demands x := x.done = false
  respected := upon (meetsInRrc "sidelink data") (initiates resumeProcedure setupForSlCommunication) [setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool] (done := false)
  broken := upon (meetsInRrc "sidelink data") (initiates resumeProcedure setupForSlCommunication) [setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeSidelinkOnly.watch : Watch resumeSidelinkOnly where read := rrcDeeds (resumeSidelinkCases.map (·.1))

/-- Once it has valid essential system information, an L2 U2N Relay UE in RRC_INACTIVE resumes its connection when a message comes from an L2 U2N Remote UE or a child UE on SL-RLC0 or SL-RLC1, or a RemoteUEInformationSidelink with connectionForMP from an L2 U2N Remote UE. -/
abbrev resumeForRelays : Rule (RrcDeed [resumeStart]) where
  sources := [⟨"38.331", "5.3.13.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is setupEssentialSi ∧ x.is relayUe ∧ (x.after (meetsInRrc setupFromRemoteOnRlc) ∨ (x.got remoteUEInformationSidelink ∧ x.message.has setupConnectionForMp)) ∧ x.deed = resumeStart
  demands x := x.done = true
  respected := upon (meetsInRrc setupFromRemoteOnRlc) resumeStart [relayUe, inRrc inactiveState, setupEssentialSi]
  broken := upon (meetsInRrc setupFromRemoteOnRlc) resumeStart [relayUe, inRrc inactiveState, setupEssentialSi] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeForRelays.watch : Watch resumeForRelays where read := rrcDeeds [resumeStart]

/-! ## 5.3.13.1b: SDT -/

def resumeSdtCommon := sibHas inSib1 "sdt-ConfigCommon"
def resumeSdtConfig := configuredWith "sdt-Config"
def resumeSdtDataOnly := fact "with all pending uplink data mapped to radio bearers configured for SDT"
def resumeNcdSsb := configuredWith "ncd-SSB-RedCapInitialBWP-SDT"
def resumeMoSdtOk := fact "told by lower layers that the conditions of 38.321 for MO-SDT are fulfilled"
def resumeMtSdtOk := fact "told by lower layers that the conditions of 38.321 for MT-SDT are fulfilled"
/-- The conditions for SDT hold, in the mobile originated case, when upper layers triggered the resumption, or in the mobile terminated one, in response to RAN paging. -/
def resumeSdtFulfilled : SiCase := fun x =>
  (x.is rejectUpperResume && siAll [resumeSdtCommon, resumeSdtConfig, resumeSdtDataOnly, resumeMoSdtOk] x && (x.isNot setupRedCapWithoutCdSsb || x.is resumeNcdSsb)) || (x.is resumeForPaging && x.is resumeMtSdtOk)
def resumeChecksSdt := meetsInRrc "request to lower layers to check the conditions for SDT"
def resumeTellsCases : List (Act × SiCase) :=
  [(tellsLower "resume procedure initiated for the mobile originated case", siAll [rejectUpperResume]), (tellsLower "resume procedure initiated for the mobile terminated case", siAll [resumeForPaging])]
/-- When RRC has lower layers check the conditions for SDT, it tells them whether the resumption is mobile originated, that is, started by upper layers, or mobile terminated, in response to RAN paging, and never the other one. -/
abbrev resumeTellsSdtCase : Rule (RrcDeed (resumeTellsCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.1b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after resumeChecksSdt ∧ siInCases x resumeTellsCases
  demands x := x.done = siDue x resumeTellsCases
  respected := upon resumeChecksSdt (tellsLower "resume procedure initiated for the mobile originated case") [rejectUpperResume]
  broken := upon resumeChecksSdt (tellsLower "resume procedure initiated for the mobile originated case") [rejectUpperResume] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeTellsSdtCase.watch : Watch resumeTellsSdtCase where read := rrcDeeds (resumeTellsCases.map (·.1))

/-! ## 5.3.13.1d: multicast -/

def resumeNotProvided := fact "told by mbs-NeighbourCellList of the previous cell that a joined multicast session, whose G-RNTI it is not told to stop monitoring, is not provided for RRC_INACTIVE in the serving cell"
def resumeWeakSignal := fact "measuring RSRP or RSRQ below the threshold of thresholdIndex for a joined multicast session whose G-RNTI it is not told to stop monitoring"
def resumeWithoutPtm := fact "after a cell re-selection, or a selection of another cell than that of the multicast configuration, without PTM configuration on the multicast MCCH for a joined session whose G-RNTI it is not told to stop monitoring"
/-- The occasions to resume for multicast: another clause calls 5.3.13.1d, on SIB1, on Paging or when barring ends; or one of the three situations above. -/
def resumeMulticastDue {l : List Act} (x : RrcDeed l) : Bool := x.didEarlier (actsAs "5.3.13.1d") || x.is resumeNotProvided || x.is resumeWeakSignal || x.is resumeWithoutPtm
def resumeMulticastCause {l : List Act} (x : RrcDeed l) : String :=
  if x.is pagingAi1 then "mps-PriorityAccess" else if x.is pagingAi2 then "mcs-PriorityAccess" else if x.is pagingAiHigh then "highPriorityAccess" else "mt-Access"
def resumeMulticastStarts : List Act := ["mps-PriorityAccess", "mcs-PriorityAccess", "highPriorityAccess", "mt-Access"].map (initiates resumeProcedure ·)

/-- In RRC_INACTIVE, a UE configured to receive MBS multicast there, with valid essential system information, initiates the resumption when SIB1 or Paging triggers it for multicast; when, in a new cell, the multicast MCCH has no PTM configuration for a joined session; when mbs-NeighbourCellList of the previous cell says that a joined session is not provided for RRC_INACTIVE in the serving cell; or when RSRP or RSRQ is below the threshold for a joined session, each time for a session whose G-RNTI it is not told to stop monitoring. The resumeCause is mps-PriorityAccess with Access Identity 1, else mcs-PriorityAccess with 2, else highPriorityAccess with one from 11 to 15, else mt-Access, and no other. -/
abbrev resumeForMulticast : Rule (RrcDeed resumeMulticastStarts) where
  sources := [⟨"38.331", "5.3.13.1d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is setupEssentialSi ∧ x.is siMulticastInactive ∧ resumeMulticastDue x ∧ x.deed ∈ resumeMulticastStarts
  demands x := x.done = (x.deed.value == resumeMulticastCause x)
  respected := upon (meetsInRrc "a measurement") (initiates resumeProcedure "mcs-PriorityAccess") [inRrc inactiveState, setupEssentialSi, siMulticastInactive, resumeWeakSignal, pagingAi2]
  broken := upon (meetsInRrc "a measurement") (initiates resumeProcedure "mt-Access") [inRrc inactiveState, setupEssentialSi, siMulticastInactive, resumeWeakSignal, pagingAi2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeForMulticast.watch : Watch resumeForMulticast where read := rrcDeeds resumeMulticastStarts

/-! ## 5.3.13.2: who initiates, and when not to -/

def resumeRequest := "resume of a suspended RRC connection"
def resumeSrsNeed := meetsInRrc "need to resume for the positioning SRS in RRC_INACTIVE"
/-- In RRC_INACTIVE, with valid and up to date essential system information, the UE initiates the procedure when upper layers ask to resume the suspended connection, and when it needs to for the positioning SRS: a configuration, the activation of a preconfigured one, or that of a semi-persistent one that is not preconfigured. The other occasions of AS are stated with the clauses that ask for them. -/
abbrev resumeOnRequest : Rule (RrcDeed [resumeStart]) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is setupEssentialSi ∧ (x.after (askedByUpper resumeRequest) ∨ x.after resumeSrsNeed) ∧ x.deed = resumeStart
  demands x := x.done = true
  respected := upon (askedByUpper resumeRequest) resumeStart [inRrc inactiveState, setupEssentialSi]
  broken := upon (askedByUpper resumeRequest) resumeStart [inRrc inactiveState, setupEssentialSi] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeOnRequest.watch : Watch resumeOnRequest where read := rrcDeeds [resumeStart]

/-- The UE initiates no resumption without a suspended connection, that is, outside RRC_INACTIVE, nor before it has valid and up to date essential system information. -/
abbrev resumeNotWithoutSi : Rule (RrcDeed resumeStarts) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot (inRrc inactiveState) ∨ x.isNot setupEssentialSi) ∧ x.deed ∈ resumeStarts
  demands x := x.done = false
  respected := upon (askedByUpper resumeRequest) resumeStart [inRrc inactiveState] (done := false)
  broken := upon (askedByUpper resumeRequest) resumeStart [inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeNotWithoutSi.watch : Watch resumeNotWithoutSi where read := rrcDeeds resumeStarts

/-! ## 5.3.13.2: access control and cause -/

/-- The branch of the text that the trigger takes, the first that fits: `zero` for paging, resumeIndication and multicast, `upper` for upper layers, `rna` for an RNA update, `srs` for a cell re-selection with a validity area. -/
def resumeBranch {l : List Act} (x : RrcDeed l) : String :=
  if x.is resumeForPaging || x.is resumeOnRelease || x.is rejectForMulticast then "zero" else if x.is rejectUpperResume then "upper" else if x.is rejectRnaUpdate then "rna"
  else if (x.is resumePreList || x.is resumeNonPre) && x.is resumeAfterReselection then "srs" else "none"
def resumeUpperSrs {l : List Act} (x : RrcDeed l) : Bool := resumeBranch x == "upper" && x.isNot resumeAfterMps && (x.is resumeForPreSrs || x.is resumeForSrsConfig || x.is resumeForSemiSrs)
def resumeSelects (category : String) : Act := setsValue "Access Category selected for the resumption" category
def resumeAccessCases : List (Act × SiCase) :=
  [(resumeSelects "0", fun x => resumeBranch x == "zero"), (resumeSelects "2", fun x => x.is emergencyServiceOn && (resumeUpperSrs x || ["rna", "srs"].contains (resumeBranch x))),
   (resumeSelects "8", fun x => x.isNot emergencyServiceOn && ["rna", "srs"].contains (resumeBranch x)),
   (actsAs "5.3.14", fun x => resumeBranch x == "zero" || (resumeBranch x == "upper" && x.is setupCategoryGiven) || resumeBranch x == "rna")]

/-- On initiation the UE selects Access Category 0 when it answers NG-RAN paging, follows a resumeIndication of RRCRelease or resumes for multicast. For an RNA update, and for a cell re-selection with a validity area of the positioning SRS, it selects 2 when an emergency service is ongoing and 8 when not. Resuming by upper layers for the positioning SRS, it selects 2 during an emergency service. It selects none otherwise. It performs the unified access control of 5.3.14 in the first case, for an RNA update, and for upper layers when they provide an Access Category with Access Identities. For the re-selection case the text asks for no check, and this rule says nothing of it. -/
abbrev resumeChecksAccess : Rule (RrcDeed (resumeAccessCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeInitiated x ∧ x.isNot uacRelayTriggered ∧ ¬ (resumeBranch x = "srs" ∧ x.deed = actsAs "5.3.14") ∧ siInCases x resumeAccessCases
  demands x := x.done = siDue x resumeAccessCases
  respected := siAfterDeeds (upon (meetsInRrc "expiry of T380") (resumeSelects "8") [rejectRnaUpdate]) [resumeStart]
  broken := siAfterDeeds (upon (meetsInRrc "expiry of T380") (resumeSelects "8") [rejectRnaUpdate, emergencyServiceOn]) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeChecksAccess.watch : Watch resumeChecksAccess where read := rrcDeeds (resumeAccessCases.map (·.1))

/-- When upper layers triggered the resumption and gave NSAG information with the S-NSSAIs behind the attempt, the UE applies in Random Access the NSAG of highest priority among those of SIB1 associated with these S-NSSAIs; the other triggers do not ask for it. -/
abbrev resumeAppliesNsag : Rule (RrcDeed [setupNsagApplied]) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeGoesOn x ∧ x.deed = setupNsagApplied
  demands x := x.done = (resumeBranch x == "upper" && x.is setupNsagGiven)
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) setupNsagApplied [rejectUpperResume, setupNsagGiven]) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) setupNsagApplied [rejectUpperResume, setupNsagGiven] (done := false)) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeAppliesNsag.watch : Watch resumeAppliesNsag where read := rrcDeeds [setupNsagApplied]

/-- On initiation the UE sets pendingRNA-Update to true when the access attempt of an RNA update is barred, and in no other case. -/
abbrev resumeKeepsPendingRna : Rule (RrcDeed [rejectPendingRna]) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeInitiated x ∧ x.deed = rejectPendingRna
  demands x := x.done = (resumeBarred x && resumeBranch x == "rna")
  respected := siAfterDeeds (upon (meetsInRrc "expiry of T380") rejectPendingRna [rejectRnaUpdate]) [resumeStart, resumeIsBarred]
  broken := siAfterDeeds (upon (meetsInRrc "expiry of T380") rejectPendingRna [rejectForMulticast]) [resumeStart, resumeIsBarred]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeKeepsPendingRna.watch : Watch resumeKeepsPendingRna where read := rrcDeeds [rejectPendingRna]

def resumeCauseFromUpper (known : List Act) : Option String := (known.find? fun a => a.verb == (givenByUpper "").verb && a.name == resumeCause).map (·.value)
/-- The resumeCause that the text gives, or `none` where it leaves it to another clause or to the UE. -/
def resumeRightCause {l : List Act} (x : RrcDeed l) : Option String :=
  if x.is uacRelayTriggered then none
  else if x.is rejectForMulticast then some (resumeMulticastCause x)
  else if resumeBranch x == "upper" then (if x.is resumeAfterMps then some "mps-PriorityAccess" else if resumeUpperSrs x then some (if x.is emergencyServiceOn then "emergency" else resumeSrsCause) else resumeCauseFromUpper x.known)
  else if resumeBranch x == "rna" then some (if x.is emergencyServiceOn then "emergency" else resumeRnaCause)
  else if resumeBranch x == "srs" then some (if x.is emergencyServiceOn then "emergency" else resumeSrsCause) else none
/-- For the examples: a request with its three contents, and the values behind two of them. -/
def resumeExample (cause : String) (mac : String := "beef") : Act := submitsRrc { name := rrcResumeRequest, fields := [(sib1ResumeIdentity, "s"), ("resumeMAC-I", mac), (resumeCause, cause)] }
/-- Stored value: the 16 least significant bits of the MAC-I that the UE calculated for the request. -/
def resumeMacBits := "16 least significant bits of the MAC-I calculated for resumeMAC-I"
def resumeExampleValues : List (String × String) := [(pagingFullIRnti, "f"), (sib1ShortIRnti, "s"), (resumeMacBits, "beef")]
def resumeRequests : List Act := [submission rrcResumeRequest1, submission rrcResumeRequest]
def resumeSends {l : List Act} (x : RrcDeed l) : Bool := (x.submits rrcResumeRequest || x.submits rrcResumeRequest1) && x.done

/-- The request has this resumeCause. Triggered by upper layers: mps-PriorityAccess after a release with redirect with mpsPriorityIndication; for the positioning SRS, emergency during an emergency service and srs-PosConfigOrActivationReq otherwise; else the cause that upper layers gave. For an RNA update, emergency during an emergency service, else rna-Update. For a cell re-selection with a validity area of the positioning SRS, emergency during an emergency service, else srs-PosConfigOrActivationReq. For multicast, the cause of 5.3.13.1d. That of a relay UE connecting for another UE is its own choice, and that of an answer to paging is in 5.3.2.3. -/
abbrev resumeCauseSet : Rule (RrcDeed resumeRequests) where
  sources := [⟨"38.331", "5.3.13.1d"⟩, ⟨"38.331", "5.3.13.2"⟩, ⟨"38.331", "5.3.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeSends x ∧ (resumeRightCause x).isSome
  demands x := x.sent.get resumeCause = resumeRightCause x
  respected := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data") [rejectUpperResume, givenByUpper resumeCause "mo-Data"]) resumeExampleValues
  broken := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data") [rejectUpperResume, givenByUpper resumeCause "mo-Data", resumeAfterMps]) resumeExampleValues
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeCauseSet.watch : Watch resumeCauseSet where read := rrcDeeds resumeRequests

/-! ## 5.3.13.2: configuration -/

/-- Deed: the UE releases this from the UE Inactive AS context. The fact `configuredWith` says that it is stored there. -/
def resumeDrops (what : String) : Act := releasing (what ++ " from the UE Inactive AS context")
/-- Each configuration to release if it is stored. -/
def resumeDropped : List String :=
  ["delayBudgetReportingConfig", "overheatingAssistanceConfig", "idc-AssistanceConfig", "drx-PreferenceConfig", "maxBW-PreferenceConfig", "maxBW-PreferenceConfigFR2-2", "maxCC-PreferenceConfig", "maxMIMO-LayerPreferenceConfig",
   "maxMIMO-LayerPreferenceConfigFR2-2", "minSchedulingOffsetPreferenceConfig", "minSchedulingOffsetPreferenceConfigExt", "rlm-RelaxationReportingConfig", "bfd-RelaxationReportingConfig", "releasePreferenceConfig", "wlanNameList", "btNameList",
   "sensorNameList", "obtainCommonLocation", "referenceTimePreferenceReporting", "sl-AssistanceConfigNR", "musim-GapAssistanceConfig", "musim-GapConfig", "musim-GapPriorityAssistanceConfig", "musim-LeaveAssistanceConfig",
   "musim-CapabilityRestrictionConfig", "propDelayDiffReportConfig", "ul-GapFR2-PreferenceConfig", "rrm-MeasRelaxationReportingConfig", "multiRx-PreferenceReportingConfigFR2", "aerial-FlightPathAvailabilityConfig", "ul-TrafficInfoReportingConfig",
   "applicabilityReportConfig", "dataCollectionPreferenceConfig", "assisted-SSB-MTC-MG-Config", "gapOccasionCancelRatioReportConfig", "fbs-PreferenceReportingConfig", "successHO-Config", "successPSCell-Config configured by the PCell",
   "successPSCell-Config configured by the PSCell", "lpwus-OffsetPreferenceConfig"]
/-- Each timer to stop if it runs, for all cell groups where it has several instances. -/
def resumeStopped : List String :=
  [t342, t345, "T346a", "T346b", "T346c", "T346d", "T346e", "T346f", "T346h", "T346i", "T346j", "T346k", "T346l", "T346m", "T346n", "T346o", "T346p", "T346q"]
def resumeDropCases : List (Act × SiCase) := resumeDropped.map (fun c => (resumeDrops c, siAll [configuredWith c])) ++ resumeStopped.map (fun t => (stops t, fun x => x.runs t))

/-- On initiation, when the attempt is not barred, the UE releases from its UE Inactive AS context, if they are stored there, the configurations of assistance information and reports that the clause lists, for all cell groups, with the configurations of the successful handover and PSCell change reports; it stops, if they run, T342, T345 and every instance of the timers T346 that go with them, from a to f and from h to q. -/
abbrev resumeDropsAssistance : Rule (RrcDeed (resumeDropCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeGoesOn x ∧ siDue x resumeDropCases
  demands x := x.done = true
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (stops t345) [timerRuns t345]) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (resumeDrops "musim-GapConfig") [configuredWith "musim-GapConfig"] (done := false)) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeDropsAssistance.watch : Watch resumeDropsAssistance where read := rrcDeeds (resumeDropCases.map (·.1))

def resumeDualConnected := fact "in NE-DC or NR-DC"
def resumeKeepsScg := supporting "maintaining the SCG configuration upon connection resumption"
def resumeKeepsSCells := supporting "maintaining the MCG SCell configurations upon connection resumption"
def resumeMrDc := "MR-DC related configurations as in 5.3.5.10"
def resumeMcgSCells := "MCG SCells"
def resumeDefaultSlRlc1 := applying "default configuration of SL-RLC1 of 9.2.4 for SRB1"
def resumeDefaultPdcp := applying "default PDCP configuration of 9.2.1 for SRB1"
def resumeDefaultSrap := applying "default configuration of SRAP of 9.2.5 for SRB1"
def resumeDefaultSrb1 := applying "default SRB1 configuration of 9.2.1"
def resumeCgConfig := configuredWith "sdt-MAC-PHY-CG-Config"
def resumeOtherCgCell := fact "in another cell than the PCell where it received the stored sdt-MAC-PHY-CG-Config"
def resumeOtherNcdCell := fact "in another cell than the PCell where it received the stored ncd-SSB-RedCapInitialBWP-SDT"
def resumeStopsCgTimer := tellsMac "stop cg-SDT-TimeAlignmentTimer if it runs"
def resumeForSdt := considering "the resume procedure" "initiated for SDT"
def resumeSdtBegins := considering "SDT procedure" "ongoing"
def resumeThroughRelay : SiCase := siAny [remoteUe, intermediateRelay]
def resumeSetupCases : List (Act × SiCase) :=
  [(resumeDrops resumeMrDc, fun x => x.is resumeDualConnected && x.isNot resumeKeepsScg && x.is (configuredWith resumeMrDc)), (resumeDrops resumeMcgSCells, fun x => x.isNot resumeKeepsSCells && x.is (configuredWith resumeMcgSCells)),
   (srapIfNone, resumeThroughRelay), (resumeDefaultSlRlc1, resumeThroughRelay), (resumeDefaultPdcp, resumeThroughRelay), (resumeDefaultSrap, resumeThroughRelay),
   (defaultL1, fun x => !resumeThroughRelay x), (resumeDefaultSrb1, fun x => !resumeThroughRelay x), (defaultMacCellGroup, fun x => !resumeThroughRelay x),
   (slRlc0Specified, siAll [remoteUe]), (srb0SdapPdcp, siAll [remoteUe]), (ccchConfiguration, siNone [remoteUe]), (timeAlignmentCommon, siNone [remoteUe]),
   (releasing "stored sdt-MAC-PHY-CG-Config", siAll [resumeCgConfig, resumeOtherCgCell]), (releasing "stored ncd-SSB-RedCapInitialBWP-SDT", siAll [resumeNcdSsb, resumeOtherNcdCell]),
   (resumeForSdt, resumeSdtFulfilled), (resumeSdtBegins, resumeSdtFulfilled), (starts t319, fun x => !resumeSdtFulfilled x), (resumeStopsCgTimer, fun x => !resumeSdtFulfilled x || siAll [resumeCgConfig, resumeOtherCgCell] x),
   (tellsLower "TA report initiation", siAll [setupTaReporting]), (idleRnaFalse, siAlways)]

/-- On initiation, when the attempt is not barred, the UE releases from its stored context the MR-DC configurations if it is in NE-DC or NR-DC and cannot keep the SCG at a resumption, and the MCG SCells if it cannot keep them. Through a relay, as L2 U2N Remote UE or L2 Intermediate U2N Relay UE, it sets up SRAP and applies the default SL-RLC1, PDCP and SRAP configurations for SRB1; otherwise the default L1, SRB1 and MAC Cell Group ones. An L2 U2N Remote UE applies SL-RLC0 and the SDAP and PDCP configuration of SRB0, any other UE the CCCH configuration and timeAlignmentTimerCommon. In another cell than the one that gave them, it releases sdt-MAC-PHY-CG-Config, MAC stopping its timer, and ncd-SSB-RedCapInitialBWP-SDT.
    When the conditions of 5.3.13.1b hold it takes the procedure as initiated for SDT and SDT as ongoing; these are, by upper layers: sdt-ConfigCommon in SIB1, sdt-Config, all pending data on SDT bearers, the NCD-SSB configuration for an (e)RedCap UE whose own initial BWP has no CD-SSB, and the agreement of lower layers for MO-SDT; on RAN paging: that of lower layers for MT-SDT. When they do not hold it starts T319 and MAC stops cg-SDT-TimeAlignmentTimer. It indicates a TA report to lower layers where this is enabled and supported, and sets pendingRNA-Update to false. Each step is left out where its condition fails. -/
abbrev resumeSetsUp : Rule (RrcDeed (resumeSetupCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.1b"⟩, ⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeGoesOn x ∧ siInCases x resumeSetupCases
  demands x := x.done = siDue x resumeSetupCases
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (starts t319) [rejectUpperResume]) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (starts t319) [resumeForPaging, resumeMtSdtOk]) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeSetsUp.watch : Watch resumeSetsUp where read := rrcDeeds (resumeSetupCases.map (·.1))

def resumeFirstSent := toldByLower "first transmission of the CCCH message"
/-- For SDT, the UE starts T319a when lower layers first transmit the CCCH message, and not when the resumption is not for SDT. -/
abbrev resumeStartsT319a : Rule (RrcDeed [starts t319a]) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after resumeFirstSent ∧ (x.answered.name = rrcResumeRequest ∨ x.answered.name = rrcResumeRequest1) ∧ x.deed = starts t319a
  demands x := x.done = x.is sdtOngoing
  respected := setupAnswering (upon resumeFirstSent (starts t319a) [sdtOngoing]) rrcResumeRequest
  broken := setupAnswering (upon resumeFirstSent (starts t319a)) rrcResumeRequest
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeStartsT319a.watch : Watch resumeStartsT319a where read := rrcDeeds [starts t319a]

/-- The UE starts T319 only when it initiates a resumption that is not for SDT and is not barred, and T319a only on the first transmission of the CCCH message for SDT. -/
abbrev resumeTimersOnlyThen : Rule (RrcDeed [starts t319, starts t319a]) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.deed ∈ [starts t319, starts t319a]
  demands x := if x.deed = starts t319 then resumeGoesOn x = true ∧ resumeSdtFulfilled (x.retag []) = false else x.after resumeFirstSent = true ∧ x.is sdtOngoing = true
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (starts t319) [rejectUpperResume]) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (starts t319a) [rejectUpperResume]) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeTimersOnlyThen.watch : Watch resumeTimersOnlyThen where read := rrcDeeds [starts t319, starts t319a]

def resumeRequestCases : List (Act × SiCase) := [(submission rrcResumeRequest1, siAll [sibHas inSib1 "useFullResumeID"]), (submission rrcResumeRequest, siNone [sibHas inSib1 "useFullResumeID"])]
/-- Once initiated and not barred, the resumption ends with the submission of one request: RRCResumeRequest1 when SIB1 has useFullResumeID, RRCResumeRequest when it has not. -/
abbrev resumeSubmits : Rule (RrcDeed (resumeRequestCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.2"⟩, ⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeGoesOn x ∧ siInCases x resumeRequestCases
  demands x := x.done = siDue x resumeRequestCases
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (submitsNamed rrcResumeRequest)) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (submitsNamed rrcResumeRequest1)) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeSubmits.watch : Watch resumeSubmits where read := rrcDeeds (resumeRequestCases.map (·.1))

def resumeLaterDeeds : List Act := (resumeDropCases ++ resumeSetupCases ++ resumeRequestCases).map (·.1)
/-- When the access attempt is barred the procedure ends: the UE does none of the later steps, starts no timer and submits no request. -/
abbrev resumeEndsWhenBarred : Rule (RrcDeed resumeLaterDeeds) where
  sources := [⟨"38.331", "5.3.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeInitiated x ∧ resumeBarred x ∧ siInCases x ((resumeDropCases ++ resumeSetupCases) ++ resumeRequestCases)
  demands x := x.done = false
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (submitsNamed rrcResumeRequest) [] (done := false)) [resumeStart, resumeIsBarred]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (starts t319)) [resumeStart, resumeIsBarred]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeEndsWhenBarred.watch : Watch resumeEndsWhenBarred where read := rrcDeeds resumeLaterDeeds

end FiveG.NrRrc
