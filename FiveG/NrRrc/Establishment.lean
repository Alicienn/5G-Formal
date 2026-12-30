import FiveG.NrRrc.Reading

/-! The RRC connection establishment, its purpose, its occasions for sidelink and relays, its initiation and the RRCSetupRequest (38.331 5.3.3.1 to 5.3.3.3). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc entersRrc)

/-! ## Words of these clauses -/

/-- The procedure, as the deed `initiates` names it. The value says for what, when it is for sidelink: `setupForSlCommunication`, `setupForSlDiscovery`, `setupForV2x`. -/
def setupProcedure := "RRC connection establishment"
def setupForSlCommunication := "to transmit NR sidelink communication"
def setupForSlDiscovery := "to transmit NR sidelink discovery"
def setupForV2x := "for V2X sidelink communication"

/-- To write a situation shortly: this deed after this cause, with these facts, after these deeds since the cause. -/
def setupSituation {l : List Act} (cause deed : Act) (known earlier : List Act) (done : Bool := true) : RrcDeed l :=
  { deed := deed, done := done, cause := cause, known := known, earlier := earlier, sent := sentBy deed }

/-- The UE initiated the establishment since the cause, for whatever purpose. -/
def setupInitiated {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => a.verb == (initiates "").verb && a.name == setupProcedure
/-- The deed initiates the establishment, for this purpose, or for any. -/
def setupIsInitiation {l : List Act} (x : RrcDeed l) : Bool := x.deed.verb == (initiates "").verb && x.deed.name == setupProcedure
/-- The access attempt was found barred since the cause, by the unified access control of 5.3.14. -/
def setupBarred {l : List Act} (x : RrcDeed l) : Bool := x.didEarlier (considering "the access attempt" "barred")
/-- The cause is the request of upper layers to establish an RRC connection. -/
def setupAsked {l : List Act} (x : RrcDeed l) : Bool := x.cause.verb == (askedByUpper "").verb && x.cause.name == establishmentRequest
/-- The UE acts as an L2 U2N Remote UE or as an L2 Intermediate U2N Relay UE. -/
def setupViaRelay {l : List Act} (x : RrcDeed l) : Bool := x.is remoteUe || x.is intermediateRelay

/-- Facts of the cell on which the UE camps, and of what upper layers configured, for sidelink (5.3.3.1a). The sidelink frequency is the one on which upper layers configured the UE to transmit. -/
def setupSlCommConfigured := givenByUpper "configuration to transmit NR sidelink communication"
def setupSlDiscConfigured := givenByUpper "configuration to transmit NR sidelink discovery"
def setupSlData := fact "with sidelink data available for the transmission that upper layers configured"
def setupFreqListed := sibHas "SIB12" "sl-FreqInfoList, or sl-FreqInfoListSizeExt, with the sidelink frequency"
def setupDiscFreqListed := sibHas "SIB12" "sl-FreqInfoList with the sidelink discovery frequency"
def setupNormalPool := sibHas "SIB12" "sl-TxPoolSelectedNormal for the sidelink frequency, in its valid version"
def setupDiscPool := sibHas "SIB12" "sl-DiscTxPoolSelected for the sidelink frequency, in its valid version"
/-- The kinds of discovery messages that upper layers may configure, each with the field of SIB12 that lets the UE connect for it. -/
def setupDiscoveryKinds : List (String × String) :=
  [("NR sidelink L2 U2U relay discovery messages", "sl-L2-U2U-Relay-r18"), ("NR sidelink L3 U2U relay discovery messages", "sl-L3-U2U-RelayDiscovery"),
   ("NR sidelink single hop L2 U2N relay discovery messages", "sl-L2U2N-Relay"), ("NR sidelink multi hop L2 relay discovery messages", "sl-L2U2N-MH-Relay"),
   ("NR sidelink L3 U2N relay discovery messages", "sl-L3U2N-RelayDiscovery"), ("NR sidelink non-relay discovery messages", "sl-NonRelayDiscovery")]
/-- One kind of discovery message is configured and its field is in SIB12. -/
def setupDiscoveryAllowed (known : List Act) : Bool := setupDiscoveryKinds.any fun (k, f) => known.contains (givenByUpper ("configuration to transmit " ++ k)) && known.contains (sibHas "SIB12" f)
def setupSlCommCase {l : List Act} (x : RrcDeed l) : Bool := x.is setupSlCommConfigured && x.is setupSlData && x.is setupFreqListed && x.isNot setupNormalPool
def setupSlDiscCase {l : List Act} (x : RrcDeed l) : Bool :=
  x.is setupSlDiscConfigured && x.is setupSlData && setupDiscoveryAllowed x.known && x.is setupDiscFreqListed && x.isNot setupDiscPool && x.isNot setupNormalPool
def setupV2xConditions := fact "meeting the conditions of 36.331 5.3.3.1a for V2X sidelink communication"
/-- What makes an L2 U2N Relay UE, or an N3C relay UE, in RRC_IDLE connect. -/
def setupFromRemoteOnRlc := "a message from an L2 U2N Remote UE or a child U2N Relay UE on SL-RLC0 or SL-RLC1"
def setupConnectionForMp := "connectionForMP"
def setupN3cIndication := "indication of an N3C remote UE to enter RRC_CONNECTED"
def setupEssentialSi := fact "holding valid and up to date essential system information, as 5.2.2.2 asks"
def setupCategoryGiven := givenByUpper "an Access Category and one or more Access Identities with the request"
def setupNsagGiven := givenByUpper "NSAG information and the S-NSSAIs that trigger the access attempt"
def setupNsagApplied := applying "NSAG of highest NSAG priority among those of SIB1 for the S-NSSAIs of the attempt, in the Random Access procedure"
def setupAfterMpsRedirect := fact "establishing as the result of a release with redirect with mpsPriorityIndication, in NR or E-UTRAN"
def setupTaReporting := fact "with ta-Report or ta-ReportATG configured as enabled, supporting TA reporting"
def setupRedCapWithoutCdSsb := fact "an (e)RedCap UE whose RedCap-specific initial downlink BWP is not associated with CD-SSB"
def setupKeepsReselecting := carriesOut "cell re-selection related measurements and cell re-selection evaluation"
def setupReselectionDue := fact "fulfilling the conditions for cell re-selection"
def setupReselects := actsAs "5.3.3.6" "cell re-selection"

/-! ## 5.3.3.1: the network -/

/-- The network may answer a request to resume or to re-establish the RRC connection with RRCSetup when it cannot retrieve or verify the UE context. -/
abbrev setupAsFallback : Rule (RrcDeed [submission rrcSetup]) where
  sources := [⟨"38.331", "5.3.3.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.gotOne [rrcResumeRequest, rrcResumeRequest1, rrcReestablishmentRequest] ∧ x.is (networkSees "unable to retrieve or verify the UE context") ∧ x.submits rrcSetup
  demands x := x.done = true
  respected := gets { name := rrcReestablishmentRequest } (submitsRrc { name := rrcSetup }) [networkSees "unable to retrieve or verify the UE context"]
  broken := gets { name := rrcReestablishmentRequest } (submitsRrc { name := rrcSetup }) [networkSees "unable to retrieve or verify the UE context"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupAsFallback.watch : Watch setupAsFallback where read := rrcDeeds [submission rrcSetup]

/-! ## 5.3.3.1a: occasions for sidelink, relays and N3C -/

/-- The UE initiates an establishment to transmit NR sidelink communication only when upper layers configured it to, data is there, the sidelink frequency is in the frequency list of SIB12 of the cell it camps on, and the valid SIB12 has no normal selected pool for it. -/
abbrev setupSlCommunicationOnly : Rule (RrcDeed [initiates setupProcedure setupForSlCommunication]) where
  sources := [⟨"38.331", "5.3.3.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = initiates setupProcedure setupForSlCommunication ∧ ¬ setupSlCommCase x
  demands x := x.done = false
  respected := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForSlCommunication) [setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool] (done := false)
  broken := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForSlCommunication) [setupSlCommConfigured, setupSlData, setupFreqListed, setupNormalPool]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupSlCommunicationOnly.watch : Watch setupSlCommunicationOnly where read := rrcDeeds [initiates setupProcedure setupForSlCommunication]

/-- The UE initiates an establishment to transmit NR sidelink discovery only when upper layers configured it to, data is there, one kind of discovery message is configured whose field is in SIB12, the discovery frequency is in sl-FreqInfoList of SIB12 of the cell it camps on, and the valid SIB12 has neither a discovery pool nor a normal pool for it. -/
abbrev setupSlDiscoveryOnly : Rule (RrcDeed [initiates setupProcedure setupForSlDiscovery]) where
  sources := [⟨"38.331", "5.3.3.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = initiates setupProcedure setupForSlDiscovery ∧ ¬ setupSlDiscCase x
  demands x := x.done = false
  respected := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForSlDiscovery) [setupSlDiscConfigured, setupSlData, setupDiscFreqListed] (done := false)
  broken := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForSlDiscovery) [setupSlDiscConfigured, setupSlData, setupDiscFreqListed]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupSlDiscoveryOnly.watch : Watch setupSlDiscoveryOnly where read := rrcDeeds [initiates setupProcedure setupForSlDiscovery]

/-- For V2X sidelink communication, the UE initiates an RRC connection only when the conditions of 36.331 5.3.3.1a are met. -/
abbrev setupV2xOnly : Rule (RrcDeed [initiates setupProcedure setupForV2x]) where
  sources := [⟨"38.331", "5.3.3.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = initiates setupProcedure setupForV2x ∧ x.isNot setupV2xConditions
  demands x := x.done = false
  respected := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForV2x) [] (done := false)
  broken := upon (meetsInRrc "sidelink data") (initiates setupProcedure setupForV2x) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupV2xOnly.watch : Watch setupV2xOnly where read := rrcDeeds [initiates setupProcedure setupForV2x]

/-- An L2 U2N Relay UE in RRC_IDLE initiates an establishment when it receives a message from an L2 U2N Remote UE or a child U2N Relay UE on SL-RLC0 or SL-RLC1, or a RemoteUEInformationSidelink with connectionForMP from an L2 U2N Remote UE. An N3C relay UE in RRC_IDLE does when an N3C remote UE tells it to enter RRC_CONNECTED. -/
abbrev setupForRelays : Rule (RrcDeed [initiates setupProcedure]) where
  sources := [⟨"38.331", "5.3.3.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState idleState ∧ x.deed = initiates setupProcedure ∧
    ((x.is relayUe ∧ (x.after (meetsInRrc setupFromRemoteOnRlc) ∨ (x.got remoteUEInformationSidelink ∧ x.message.has setupConnectionForMp))) ∨ (x.is n3cRelay ∧ x.after (meetsInRrc setupN3cIndication)))
  demands x := x.done = true
  respected := upon (meetsInRrc setupFromRemoteOnRlc) (initiates setupProcedure) [relayUe, inRrc idleState]
  broken := upon (meetsInRrc setupFromRemoteOnRlc) (initiates setupProcedure) [relayUe, inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupForRelays.watch : Watch setupForRelays where read := rrcDeeds [initiates setupProcedure]

/-! ## 5.3.3.2: initiation -/

/-- The UE initiates the procedure when upper layers ask for an RRC connection while it is in RRC_IDLE and has acquired essential system information. -/
abbrev setupOnRequest : Rule (RrcDeed [initiates setupProcedure]) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupAsked x ∧ x.inState idleState ∧ x.is setupEssentialSi ∧ x.deed = initiates setupProcedure
  demands x := x.done = true
  respected := upon (askedByUpper establishmentRequest) (initiates setupProcedure) [inRrc idleState, setupEssentialSi]
  broken := upon (askedByUpper establishmentRequest) (initiates setupProcedure) [inRrc idleState, setupEssentialSi] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupOnRequest.watch : Watch setupOnRequest where read := rrcDeeds [initiates setupProcedure]

/-- The UE never initiates the establishment outside RRC_IDLE, nor without valid and up to date essential system information. -/
abbrev setupOnlyIdleWithSi : Rule (RrcDeed [initiates setupProcedure, initiates setupProcedure setupForSlCommunication, initiates setupProcedure setupForSlDiscovery, initiates setupProcedure setupForV2x]) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupIsInitiation x ∧ (x.isNot (inRrc idleState) ∨ x.isNot setupEssentialSi)
  demands x := x.done = false
  respected := upon (askedByUpper establishmentRequest) (initiates setupProcedure) [inConnected, setupEssentialSi] (done := false)
  broken := upon (askedByUpper establishmentRequest) (initiates setupProcedure) [inConnected, setupEssentialSi]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupOnlyIdleWithSi.watch : Watch setupOnlyIdleWithSi where read := rrcDeeds [initiates setupProcedure, initiates setupProcedure setupForSlCommunication, initiates setupProcedure setupForSlDiscovery, initiates setupProcedure setupForV2x]

/-- On initiation, when upper layers gave an Access Category and Access Identities, the UE performs the unified access control of 5.3.14 with them. -/
abbrev setupChecksAccess : Rule (RrcDeed [actsAs "5.3.14"]) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ x.is setupCategoryGiven ∧ x.deed = actsAs "5.3.14"
  demands x := x.done = true
  respected := setupSituation (askedByUpper establishmentRequest) (actsAs "5.3.14") [setupCategoryGiven] [initiates setupProcedure]
  broken := setupSituation (askedByUpper establishmentRequest) (actsAs "5.3.14") [setupCategoryGiven] [initiates setupProcedure] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupChecksAccess.watch : Watch setupChecksAccess where read := rrcDeeds [actsAs "5.3.14"]

/-- On initiation, when upper layers gave NSAG information and the S-NSSAIs that trigger the attempt, the UE applies in Random Access the NSAG of highest priority among those of SIB1 associated with these S-NSSAIs. -/
abbrev setupAppliesNsag : Rule (RrcDeed [setupNsagApplied]) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ ¬ setupBarred x ∧ x.is setupNsagGiven ∧ x.deed = setupNsagApplied
  demands x := x.done = true
  respected := setupSituation (askedByUpper establishmentRequest) setupNsagApplied [setupNsagGiven] [initiates setupProcedure]
  broken := setupSituation (askedByUpper establishmentRequest) setupNsagApplied [setupNsagGiven] [initiates setupProcedure] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupAppliesNsag.watch : Watch setupAppliesNsag where read := rrcDeeds [setupNsagApplied]

/-- The configuration that the UE takes on initiation: through a relay, a SRAP entity if it has none, SL-RLC0 and the SDAP and PDCP configuration of SRB0; otherwise the default L1 values, the default MAC Cell Group configuration, the CCCH configuration and timeAlignmentTimerCommon. -/
def setupViaRelaySteps : List Act := [srapIfNone, slRlc0Specified, srb0SdapPdcp]
def setupDirectSteps : List Act := [defaultL1, defaultMacCellGroup, ccchConfiguration, timeAlignmentCommon]

/-- Once the establishment is initiated and the attempt is not barred, a UE acting as L2 U2N Remote UE or L2 Intermediate U2N Relay UE sets up the relay path for SRB0; any other UE applies the default configuration of the cell. Then the UE starts T300 and submits RRCSetupRequest. -/
abbrev setupInitialSteps : Rule (RrcDeed (setupViaRelaySteps ++ setupDirectSteps ++ [starts t300, submission rrcSetupRequest])) where
  sources := [⟨"38.331", "5.3.3.2"⟩, ⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ ¬ setupBarred x ∧
    ((setupViaRelay x ∧ x.deed ∈ setupViaRelaySteps) ∨ (¬ setupViaRelay x ∧ x.deed ∈ setupDirectSteps) ∨ x.deed = starts t300 ∨ x.submits rrcSetupRequest)
  demands x := x.done = true
  respected := setupSituation (askedByUpper establishmentRequest) (starts t300) [] [initiates setupProcedure]
  broken := setupSituation (askedByUpper establishmentRequest) (submitsNamed rrcSetupRequest) [] [initiates setupProcedure, starts t300] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupInitialSteps.watch : Watch setupInitialSteps where read := rrcDeeds (setupViaRelaySteps ++ setupDirectSteps ++ [starts t300, submission rrcSetupRequest])

/-- The two branches exclude each other: a UE acting through a relay does not apply the default configuration of the cell, and another UE does not set up the relay path. -/
abbrev setupOneBranch : Rule (RrcDeed (setupViaRelaySteps ++ setupDirectSteps)) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ ((setupViaRelay x ∧ x.deed ∈ setupDirectSteps) ∨ (¬ setupViaRelay x ∧ x.deed ∈ setupViaRelaySteps))
  demands x := x.done = false
  respected := setupSituation (askedByUpper establishmentRequest) slRlc0Specified [] [initiates setupProcedure] (done := false)
  broken := setupSituation (askedByUpper establishmentRequest) slRlc0Specified [] [initiates setupProcedure]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupOneBranch.watch : Watch setupOneBranch where read := rrcDeeds (setupViaRelaySteps ++ setupDirectSteps)

/-- When the access attempt is barred, the procedure ends: the UE neither starts T300 nor submits RRCSetupRequest. -/
abbrev setupEndsWhenBarred : Rule (RrcDeed [starts t300, submission rrcSetupRequest]) where
  sources := [⟨"38.331", "5.3.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ setupBarred x ∧ (x.deed = starts t300 ∨ x.submits rrcSetupRequest)
  demands x := x.done = false
  respected := setupSituation (askedByUpper establishmentRequest) (submitsNamed rrcSetupRequest) [] [initiates setupProcedure, considering "the access attempt" "barred"] (done := false)
  broken := setupSituation (askedByUpper establishmentRequest) (starts t300) [] [initiates setupProcedure, considering "the access attempt" "barred"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupEndsWhenBarred.watch : Watch setupEndsWhenBarred where read := rrcDeeds [starts t300, submission rrcSetupRequest]

/-! ## 5.3.3.3: the RRCSetupRequest -/

/-- The ue-Identity of RRCSetupRequest: ng-5G-S-TMSI-Part1 when upper layers gave a 5G-S-TMSI; otherwise a random value of 39 bits. -/
def setupIdentityRight (known : List Act) (m : RrcMessage) : Bool :=
  if known.contains (givenByUpper "5G-S-TMSI") then m.get ueIdentity == some ng5GSTmsiPart1
  else m.get ueIdentity == some randomValue && (m.number randomValue).any (· < 2 ^ 39)

/-- The UE sets the ue-Identity of RRCSetupRequest to ng-5G-S-TMSI-Part1 when upper layers provide a 5G-S-TMSI, and otherwise to a random value that it draws from 0 to 2 to the power 39 minus one. -/
abbrev setupRequestIdentity : Rule (RrcDeed [submission rrcSetupRequest]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits rrcSetupRequest ∧ x.done = true
  demands x := setupIdentityRight x.known x.sent
  respected := upon (askedByUpper establishmentRequest) (submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, randomValue)], numbers := [(randomValue, 77)] })
  broken := upon (askedByUpper establishmentRequest) (submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, randomValue)], numbers := [(randomValue, 77)] }) [givenByUpper "5G-S-TMSI"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupRequestIdentity.watch : Watch setupRequestIdentity where read := rrcDeeds [submission rrcSetupRequest]

/-- The establishment cause that upper layers gave, if they gave one. -/
def setupCauseFromUpper (known : List Act) : Option String := (known.find? fun a => a.verb == (givenByUpper "").verb && a.name == establishmentCause).map (·.value)

/-- The establishmentCause is mps-PriorityAccess when the establishment results from a release with redirect with mpsPriorityIndication, in NR or E-UTRAN; otherwise it is the one that upper layers gave. -/
abbrev setupRequestCause : Rule (RrcDeed [submission rrcSetupRequest]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits rrcSetupRequest ∧ x.done = true ∧ (x.is setupAfterMpsRedirect ∨ (setupCauseFromUpper x.known).isSome)
  demands x := x.sent.get establishmentCause = if x.is setupAfterMpsRedirect then some "mps-PriorityAccess" else setupCauseFromUpper x.known
  respected := upon (askedByUpper establishmentRequest) (submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, randomValue), (establishmentCause, "mo-Data")], numbers := [(randomValue, 77)] }) [givenByUpper establishmentCause "mo-Data"]
  broken := upon (askedByUpper establishmentRequest) (submitsRrc { name := rrcSetupRequest, fields := [(establishmentCause, "mo-Data")] }) [givenByUpper establishmentCause "mo-Data", setupAfterMpsRedirect]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupRequestCause.watch : Watch setupRequestCause where read := rrcDeeds [submission rrcSetupRequest]

/-- With ta-Report or ta-ReportATG enabled and support of TA reporting, the UE indicates the initiation of a TA report to lower layers when it prepares RRCSetupRequest. -/
abbrev setupTaReport : Rule (RrcDeed [tellsLower "TA report initiation"]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupInitiated x ∧ ¬ setupBarred x ∧ x.is setupTaReporting ∧ x.deed = tellsLower "TA report initiation"
  demands x := x.done = true
  respected := setupSituation (askedByUpper establishmentRequest) (tellsLower "TA report initiation") [setupTaReporting] [initiates setupProcedure]
  broken := setupSituation (askedByUpper establishmentRequest) (tellsLower "TA report initiation") [setupTaReporting] [initiates setupProcedure] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupTaReport.watch : Watch setupTaReport where read := rrcDeeds [tellsLower "TA report initiation"]

/-- The establishment is under way: T300 runs, or was started since the cause. -/
def setupWaiting {l : List Act} (x : RrcDeed l) : Bool := x.runs t300 || x.didEarlier (starts t300)

/-- While it waits for the answer, an (e)RedCap UE whose RedCap-specific initial downlink BWP has no CD-SSB may go on with the measurements and the evaluation of cell re-selection. -/
abbrev setupRedCapMayReselect : Rule (RrcDeed [setupKeepsReselecting]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := setupWaiting x ∧ x.is setupRedCapWithoutCdSsb ∧ x.deed = setupKeepsReselecting
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [timerRuns t300, setupRedCapWithoutCdSsb]
  broken := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [timerRuns t300, setupRedCapWithoutCdSsb] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupRedCapMayReselect.watch : Watch setupRedCapMayReselect where read := rrcDeeds [setupKeepsReselecting]

/-- Any other UE goes on with them. -/
abbrev setupKeepsMeasuring : Rule (RrcDeed [setupKeepsReselecting]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupWaiting x ∧ x.isNot setupRedCapWithoutCdSsb ∧ x.deed = setupKeepsReselecting
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [timerRuns t300]
  broken := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [timerRuns t300] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupKeepsMeasuring.watch : Watch setupKeepsMeasuring where read := rrcDeeds [setupKeepsReselecting]

/-- When the conditions for cell re-selection are fulfilled while it waits, the UE performs the cell re-selection as 5.3.3.6 says. -/
abbrev setupReselectsWhenDue : Rule (RrcDeed [setupReselects]) where
  sources := [⟨"38.331", "5.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := setupWaiting x ∧ x.is setupReselectionDue ∧ x.deed = setupReselects
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") setupReselects [timerRuns t300, setupReselectionDue]
  broken := upon (meetsInRrc "measurement occasion") setupReselects [timerRuns t300, setupReselectionDue] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupReselectsWhenDue.watch : Watch setupReselectsWhenDue where read := rrcDeeds [setupReselects]

/-! ## Pairs -/

theorem setupRedCapMayReselect_apart_setupKeepsMeasuring : Apart setupRedCapMayReselect setupKeepsMeasuring := ⟨fun x h k => x.notBoth setupRedCapWithoutCdSsb h.2.1 k.2.1⟩
def setupRequestIdentity_with_setupRequestCause : Agree setupRequestIdentity setupRequestCause :=
  ⟨upon (askedByUpper establishmentRequest) (submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, ng5GSTmsiPart1), (establishmentCause, "mo-Data")] })
    [givenByUpper "5G-S-TMSI", givenByUpper establishmentCause "mo-Data"], by decide +kernel⟩
/-- A request of upper layers is neither a message from a relay path nor an RRC message. -/
theorem setupAskedNotOther {l : List Act} (x : RrcDeed l) (k : setupAsked x = true) (s n : String) : x.after (meetsInRrc s) = false ∧ x.got n = false := by
  simp only [setupAsked, Bool.and_eq_true, beq_iff_eq] at k
  simp [RrcDeed.after, RrcDeed.got, k.1, meetsInRrc, receivesRrc, askedByUpper]
theorem setupForRelays_apart_setupOnRequest : Apart setupForRelays setupOnRequest := ⟨fun x h k => by
  have e1 := setupAskedNotOther x k.1 setupFromRemoteOnRlc remoteUEInformationSidelink
  have e2 := setupAskedNotOther x k.1 setupN3cIndication remoteUEInformationSidelink
  simp [e1.1, e1.2, e2.1] at h⟩

end FiveG.NrRrc
