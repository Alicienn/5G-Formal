import FiveG.NrRrc.Security

/-! What 38.331 asks in general: the RRC states and the signalling radio bearers (clause 4.2), the general requirements and those of MR-DC (5.1), and the overview of connection control and AS security (5.3.1).

## Words of these clauses

* An RRCReconfiguration that the network sends gives, for each bearer that it adds, the field `srb-ToAddMod` with the SRB number, `drb-ToAddMod` with the DRB, `mrb-ToAddMod` with the multicast MRB; for each one it releases, `drb-ToRelease` or `mrb-ToRelease`.
  `splitSRB` with the SRB number for each split SRB that it configures; `integrityProtection` with the DRB for each DRB with integrity protection enabled; and, present when they are there, `reconfigurationWithSync`, `securityAlgorithmConfig`, `dedicatedNAS-MessageList`, `radioBearerConfig`, `sk-Counter`.
* On a network node, the facts `established "DRB n"` and `established "MRB n"` name the bearers that it has set up for the UE, and `iabMt`, `ncrMt` say what the UE that it serves is.
* `generalProtects m p` is a deed of the node that submitted `m`: PDCP protects it with `p`, one of `generalProtections`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word)
open FiveG.Gtpu (Packs pack unpack)

/-! ### Names -/

def generalSrbAdd := "srb-ToAddMod"
def generalDrbAdd := "drb-ToAddMod"
def generalMrbAdd := "mrb-ToAddMod"
def generalDrbRelease := "drb-ToRelease"
def generalMrbRelease := "mrb-ToRelease"
def generalSplitSrb := "splitSRB"
def generalDrbIntegrity := "integrityProtection"
def generalWithSync := "reconfigurationWithSync"
def generalAlgorithms := "securityAlgorithmConfig"
def generalNasList := "dedicatedNAS-MessageList"
def generalBearerConfig := "radioBearerConfig"
def generalSkCounter := "sk-Counter"
def generalNasMessage := "dedicatedNAS-Message"

/-- The three ways in which PDCP may protect an RRC message. -/
def generalBoth := "integrity protection and ciphering"
def generalIntegrityOnly := "integrity protection only"
def generalUnprotected := "neither integrity protection nor ciphering"
def generalProtections : List String := [generalBoth, generalIntegrityOnly, generalUnprotected]
/-- Deed of the node that submitted the message: PDCP protects it in this way. -/
def generalProtects (m : RrcMessage) (p : String) : Act := { verb := "has PDCP protect the message", name := m.name, value := p, about := pack m }
/-- The messages whose protection the rules judge: those of the UE, and those of the network that clause 5.3 names. -/
def generalProtectedNames : List String := ueMessages ++ [rrcSetup, rrcReject, rrcReestablishment, rrcResume, rrcRelease, rrcReconfiguration, securityModeCommand, counterCheck, paging]
def generalProtectionKinds : List Act := generalProtectedNames.flatMap fun n => generalProtections.map fun p => FiveG.NrIdle.kind (generalProtects { name := n } p)
/-- Where a message goes: on SRB0 over CCCH (`ccch`); the command that activates AS security and its successful answer (`activation`); any other (`other`). -/
def generalClass (name : String) : String :=
  if [rrcSetupRequest, rrcResumeRequest, rrcResumeRequest1, rrcReestablishmentRequest, rrcSystemInfoRequest, rrcSetup, rrcReject].contains name then "ccch"
  else if [securityModeCommand, securityModeComplete].contains name then "activation" else "other"

/-- The message of a protection deed. -/
def generalContent {l : List Act} (x : RrcDeed l) : RrcMessage := unpack x.deed.about

/-! ## The RRC states (4.2.1) -/

def generalShortMessages := carriesOut "monitoring of Short Messages sent with P-RNTI over DCI"
def generalCnPaging := carriesOut "monitoring of a paging channel for CN paging with 5G-S-TMSI"
def generalRanPaging := carriesOut "monitoring of a paging channel for RAN paging with fullI-RNTI"
def generalTmgiPaging := carriesOut "monitoring of a paging channel for paging with TMGI"
def generalDataMonitoring := carriesOut "monitoring of the control channels of the shared data channel"
def generalLogging := carriesOut "logging of available measurements with location and time"
def generalIdleMeasurements := carriesOut "idle/inactive measurements"
def generalExtendedCgSdt := fact "in SDT with CG-SDT selected and cg-SDT-PeriodicityExt configured"
def generalMulticastByUpper := givenByUpper "configuration for MBS multicast reception"

/-- In RRC_IDLE and RRC_INACTIVE, the UE monitors Short Messages sent with P-RNTI over DCI; in RRC_CONNECTED, when it is configured to. -/
abbrev generalMonitorsShortMessages : Rule (RrcDeed [generalShortMessages]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState idleState ∨ x.inState inactiveState ∨ (x.inState connectedState ∧ x.is (configuredWith "monitoring of Short Messages in RRC_CONNECTED"))
  demands x := x.done = true
  respected := upon (meetsInRrc "a paging occasion") generalShortMessages [FiveG.NrIdle.inRrc idleState]
  broken := upon (meetsInRrc "a paging occasion") generalShortMessages [FiveG.NrIdle.inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMonitorsShortMessages.watch : Watch generalMonitorsShortMessages where read := rrcDeeds [generalShortMessages]

/-- Unless it acts as L2 U2N Remote UE, the UE monitors a paging channel: in RRC_IDLE for CN paging with 5G-S-TMSI; in RRC_INACTIVE for CN paging with 5G-S-TMSI and for RAN paging with fullI-RNTI, when no SDT procedure is ongoing, or when one is, T319a does not run, CG-SDT is selected and cg-SDT-PeriodicityExt is configured. -/
abbrev generalMonitorsPaging : Rule (RrcDeed [generalCnPaging, generalRanPaging]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot remoteUe ∧ ((x.deed = generalCnPaging ∧ x.inState idleState) ∨
    (x.inState inactiveState ∧ (x.isNot sdtOngoing ∨ (¬ x.runs t319a ∧ x.is generalExtendedCgSdt))))
  demands x := x.done = true
  respected := upon (meetsInRrc "a paging occasion") generalRanPaging [FiveG.NrIdle.inRrc inactiveState]
  broken := upon (meetsInRrc "a paging occasion") generalRanPaging [FiveG.NrIdle.inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMonitorsPaging.watch : Watch generalMonitorsPaging where read := rrcDeeds [generalCnPaging, generalRanPaging]

/-- A UE that upper layers configured for MBS multicast reception monitors a paging channel for paging with TMGI in RRC_IDLE, and in RRC_INACTIVE while no SDT procedure is ongoing. -/
abbrev generalMonitorsTmgiPaging : Rule (RrcDeed [generalTmgiPaging]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is generalMulticastByUpper ∧ (x.inState idleState ∨ (x.inState inactiveState ∧ x.isNot sdtOngoing))
  demands x := x.done = true
  respected := upon (meetsInRrc "a paging occasion") generalTmgiPaging [generalMulticastByUpper, FiveG.NrIdle.inRrc idleState]
  broken := upon (meetsInRrc "a paging occasion") generalTmgiPaging [generalMulticastByUpper, FiveG.NrIdle.inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMonitorsTmgiPaging.watch : Watch generalMonitorsTmgiPaging where read := rrcDeeds [generalTmgiPaging]

/-- The UE monitors the control channels of the shared data channel, to find whether data is scheduled for it, in RRC_CONNECTED, and in RRC_INACTIVE while T319a runs. -/
abbrev generalMonitorsData : Rule (RrcDeed [generalDataMonitoring]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState connectedState ∨ (x.inState inactiveState ∧ x.runs t319a)
  demands x := x.done = true
  respected := upon (meetsInRrc "a monitoring occasion") generalDataMonitoring [inConnected]
  broken := upon (meetsInRrc "a monitoring occasion") generalDataMonitoring [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMonitorsData.watch : Watch generalMonitorsData where read := rrcDeeds [generalDataMonitoring]

/-- In RRC_INACTIVE, a UE does not send an SI request while an SDT procedure is ongoing. -/
abbrev generalNoSiRequestInSdt : Rule (RrcDeed [submission rrcSystemInfoRequest]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits rrcSystemInfoRequest ∧ x.inState inactiveState ∧ x.is sdtOngoing
  demands x := x.done = false
  respected := upon (meetsInRrc "need of system information") (submitsNamed rrcSystemInfoRequest) [FiveG.NrIdle.inRrc inactiveState, sdtOngoing] (done := false)
  broken := upon (meetsInRrc "need of system information") (submitsRrc { name := rrcSystemInfoRequest }) [FiveG.NrIdle.inRrc inactiveState, sdtOngoing]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNoSiRequestInSdt.watch : Watch generalNoSiRequestInSdt where read := rrcDeeds [submission rrcSystemInfoRequest]

/-- A UE configured for logged measurements logs the available ones with location and time, and one configured for idle/inactive measurements performs them, in RRC_IDLE and, while no SDT procedure is ongoing, in RRC_INACTIVE. -/
abbrev generalLogsWhenConfigured : Rule (RrcDeed [generalLogging, generalIdleMeasurements]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.deed = generalLogging ∧ x.is (configuredWith "logged measurement configuration")) ∨ (x.deed = generalIdleMeasurements ∧ x.is (configuredWith "idle/inactive measurement configuration"))) ∧
    x.isNot sdtOngoing ∧ (x.inState idleState ∨ x.inState inactiveState)
  demands x := x.done = true
  respected := upon (meetsInRrc "a measurement occasion") generalLogging [configuredWith "logged measurement configuration", FiveG.NrIdle.inRrc idleState]
  broken := upon (meetsInRrc "a measurement occasion") generalLogging [configuredWith "logged measurement configuration", FiveG.NrIdle.inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalLogsWhenConfigured.watch : Watch generalLogsWhenConfigured where read := rrcDeeds [generalLogging, generalIdleMeasurements]

/-- In RRC_INACTIVE, while an SDT procedure is ongoing, the UE neither logs measurements nor performs idle/inactive measurements. -/
abbrev generalNoLoggingInSdt : Rule (RrcDeed [generalLogging, generalIdleMeasurements]) where
  sources := [⟨"38.331", "4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.is sdtOngoing
  demands x := x.done = false
  respected := upon (meetsInRrc "a measurement occasion") generalIdleMeasurements [FiveG.NrIdle.inRrc inactiveState, sdtOngoing] (done := false)
  broken := upon (meetsInRrc "a measurement occasion") generalIdleMeasurements [FiveG.NrIdle.inRrc inactiveState, sdtOngoing]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNoLoggingInSdt.watch : Watch generalNoLoggingInSdt where read := rrcDeeds [generalLogging, generalIdleMeasurements]

/-! ## Signalling radio bearers (4.2.2), and the protection of RRC messages (4.2.2, 5.3.1) -/

/-- Once AS security is activated, every RRC message on SRB1 to SRB6 is integrity protected and ciphered by PDCP, those that carry NAS messages included; the activation command and its successful answer are left to the next rule.
Two messages are left out: Paging, which is on no signalling radio bearer, and RRCReestablishment, which comes on SRB1 while its ciphering is suspended (5.3.7.4). -/
abbrev generalProtectedOnceActive : Rule (RrcDeed generalProtectionKinds) where
  sources := [⟨"38.331", "4.2.2"⟩, ⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.done = true ∧ x.deed.name ∉ [paging, rrcReestablishment]) ∧ x.is asSecurityOn ∧ generalClass x.deed.name = "other"
  demands x := x.deed.value = generalBoth
  respected := upon (meetsInRrc "a report to send") (generalProtects { name := measurementReport } generalBoth) [asSecurityOn]
  broken := upon (meetsInRrc "a report to send") (generalProtects { name := measurementReport } generalIntegrityOnly) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalProtectedOnceActive.watch : Watch generalProtectedOnceActive where read := rrcDeeds generalProtectionKinds

/-- The command that activates AS security, and its successful answer, are integrity protected and not ciphered: ciphering starts once the procedure is complete. -/
abbrev generalActivationIntegrityOnly : Rule (RrcDeed generalProtectionKinds) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true ∧ generalClass x.deed.name = "activation"
  demands x := x.deed.value = generalIntegrityOnly
  respected := gets { name := securityModeCommand } (generalProtects { name := securityModeComplete } generalIntegrityOnly)
  broken := gets { name := securityModeCommand } (generalProtects { name := securityModeComplete } generalBoth)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalActivationIntegrityOnly.watch : Watch generalActivationIntegrityOnly where read := rrcDeeds generalProtectionKinds

/-- Neither integrity protection nor ciphering applies to SRB0: messages over CCCH go unprotected. -/
abbrev generalSrb0Unprotected : Rule (RrcDeed generalProtectionKinds) where
  sources := [⟨"38.331", "5.3.1.2"⟩, ⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true ∧ generalClass x.deed.name = "ccch"
  demands x := x.deed.value = generalUnprotected
  respected := upon (askedByUpper establishmentRequest) (generalProtects { name := rrcSetupRequest } generalUnprotected)
  broken := upon (askedByUpper establishmentRequest) (generalProtects { name := rrcSetupRequest } generalIntegrityOnly)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb0Unprotected.watch : Watch generalSrb0Unprotected where read := rrcDeeds generalProtectionKinds

/-- The network applies integrity protection and ciphering to the RRCReconfiguration that sets up SRB2, DRBs or multicast MRBs, even before the UE confirms the AS security activation, and to the RRCRelease that suspends the connection. -/
abbrev generalNetworkProtectsSetup : Rule (RrcDeed generalProtectionKinds) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ generalClass x.deed.name = "other" ∧
    ((x.deed.name = rrcReconfiguration ∧ ((generalContent x).says generalSrbAdd "2" ∨ (generalContent x).has generalDrbAdd ∨ (generalContent x).has generalMrbAdd)) ∨
      (x.deed.name = rrcRelease ∧ (generalContent x).has suspendConfig))
  demands x := x.deed.value = generalBoth
  respected := upon (meetsInRrc "UE context from the 5GC") (generalProtects { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] } generalBoth)
  broken := upon (meetsInRrc "UE context from the 5GC") (generalProtects { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] } generalIntegrityOnly)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNetworkProtectsSetup.watch : Watch generalNetworkProtectsSetup where read := rrcDeeds generalProtectionKinds

/-! ### What the network configures -/

/-- The bearers that the network has set up and that the message does not release, with those that it adds. -/
def generalBearersLeft {l : List Act} (x : RrcDeed l) (m : RrcMessage) : Nat :=
  (x.known.filter fun a => a.verb == (established "").verb && (a.name.startsWith "DRB " || a.name.startsWith "MRB ") &&
    !(m.all generalDrbRelease ++ m.all generalMrbRelease).any fun i => a.name == "DRB " ++ i || a.name == "MRB " ++ i).length + (m.all generalDrbAdd).length + (m.all generalMrbAdd).length
def generalAddsBearer (m : RrcMessage) : Bool := m.has generalDrbAdd || m.has generalMrbAdd
/-- SRB2 comes with at least one DRB or multicast MRB, except for an IAB-MT or an NCR-MT; a first DRB or multicast MRB comes with SRB2. -/
def generalSrb2Paired {l : List Act} (x : RrcDeed l) : Bool :=
  (!x.sent.says generalSrbAdd "2" || generalAddsBearer x.sent || x.is iabMt || x.is ncrMt) && (!generalAddsBearer x.sent || x.is srb2Up || x.sent.says generalSrbAdd "2")
def generalInDc := networkSees "UE in (NG)EN-DC or NR-DC"
def generalSnInNrDc := networkSees "SN serving the SCG of a UE in NR-DC"
def generalNia0 := networkSees "nia0 in use for the SRBs"
def generalScgInNrDc := networkSees "UE in NR-DC with an SCG"
def generalSnMcgBearers := networkSees "SN terminated MCG bearers in use"

/-- One RRCReconfiguration that the network sends right, and that every rule about it judges. -/
def generalRichReconfiguration : RrcMessage :=
  { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalSrbAdd, "3"), (generalSrbAdd, "4"), (generalSrbAdd, "5"), (generalSrbAdd, "6"), (generalDrbAdd, "1"), (generalDrbRelease, "2"),
      (generalSplitSrb, "1"), (generalWithSync, present), (generalAlgorithms, present), (generalSkCounter, present)] }
def generalRichFacts : List Act := [asSecurityOn, generalInDc, generalSnInNrDc, generalNia0, generalScgInNrDc, established "DRB 2"]
def generalRichSituation : RrcDeed [submission rrcReconfiguration] :=
  { (upon (meetsInRrc "need of new bearers") (submitsRrc generalRichReconfiguration) generalRichFacts : RrcDeed [submission rrcReconfiguration]) with earlier := [submitsRrc { name := securityModeCommand }] }

/-- The network adds SRB4 or SRB6 only once AS security is activated. -/
abbrev generalSrb4And6AfterSecurity : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ (x.sent.says generalSrbAdd "4" ∨ x.sent.says generalSrbAdd "6")
  demands x := x.is asSecurityOn
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "4")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb4And6AfterSecurity.watch : Watch generalSrb4And6AfterSecurity where read := rrcDeeds [submission rrcReconfiguration]

/-- Only the SN that serves the SCG of a UE in NR-DC adds SRB5, and only once AS security is activated. -/
abbrev generalSrb5BySn : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ x.sent.says generalSrbAdd "5"
  demands x := x.is asSecurityOn ∧ x.is generalSnInNrDc
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "5")] }) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb5BySn.watch : Watch generalSrb5BySn where read := rrcDeeds [submission rrcReconfiguration]

/-- SRB3 serves a UE in (NG)EN-DC or NR-DC: the network adds it to no other UE. -/
abbrev generalSrb3InDc : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ x.sent.says generalSrbAdd "3"
  demands x := x.is generalInDc
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "3")] }) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb3InDc.watch : Watch generalSrb3InDc where read := rrcDeeds [submission rrcReconfiguration]

/-- The network may add SRB2 once AS security is activated. -/
abbrev generalSrb2AfterSecurity : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ x.sent.says generalSrbAdd "2" ∧ x.is asSecurityOn
  demands x := x.done = true
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc generalRichReconfiguration) generalRichFacts (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb2AfterSecurity.watch : Watch generalSrb2AfterSecurity where read := rrcDeeds [submission rrcReconfiguration]

/-- The network configures no split SRB0, SRB3, SRB4, SRB5 or SRB6. -/
abbrev generalNoSplitOfOthers : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration
  demands x := ∀ n ∈ ["0", "3", "4", "5", "6"], x.sent.says generalSplitSrb n = false
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSplitSrb, "3")] }) [generalInDc]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNoSplitOfOthers.watch : Watch generalNoSplitOfOthers where read := rrcDeeds [submission rrcReconfiguration]

/-- SRB2 and at least one DRB or multicast MRB are configured in the same RRCReconfiguration: the network adds SRB2 with one of them, and its first DRB or multicast MRB with SRB2. For an IAB-MT or an NCR-MT, SRB2 may come without them. -/
abbrev generalSrb2WithBearer : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ (x.sent.says generalSrbAdd "2" ∨ generalAddsBearer x.sent)
  demands x := generalSrb2Paired x = true
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2")] }) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSrb2WithBearer.watch : Watch generalSrb2WithBearer where read := rrcDeeds [submission rrcReconfiguration]

/-- The network does not release all the DRBs and multicast MRBs of a UE while it keeps the RRC connection, except for an IAB-MT or an NCR-MT, which may keep SRB2 alone. -/
abbrev generalKeepsABearer : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ (x.sent.has generalDrbRelease ∨ x.sent.has generalMrbRelease) ∧ x.isNot iabMt ∧ x.isNot ncrMt
  demands x := generalBearersLeft x x.sent > 0
  respected := generalRichSituation
  broken := upon (meetsInRrc "end of a PDU session") (submitsRrc { name := rrcReconfiguration, fields := [(generalDrbRelease, "2")] }) [established "DRB 2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalKeepsABearer.watch : Watch generalKeepsABearer where read := rrcDeeds [submission rrcReconfiguration]

/-- Fact of the network: the securityAlgorithmConfig that it sends repeats the algorithms that the UE uses already, as when it adds the first bearers after the SecurityModeCommand. -/
def generalSameAlgorithms := networkSees "the algorithms of the securityAlgorithmConfig in use already"

/-- The network changes the integrity protection and ciphering algorithms only with a reconfiguration with sync. A securityAlgorithmConfig that repeats the algorithms in use changes nothing, and needs none. -/
abbrev generalAlgorithmsWithSync : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ x.sent.has generalAlgorithms ∧ x.isNot generalSameAlgorithms
  demands x := x.sent.has generalWithSync = true
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of other algorithms") (submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present)] }) [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalAlgorithmsWithSync.watch : Watch generalAlgorithmsWithSync where read := rrcDeeds [submission rrcReconfiguration]

/-- While the NULL integrity algorithm nia0 is used for the SRBs, integrity protection is disabled for the DRBs: the network enables it for none. -/
abbrev generalNoDrbIntegrityWithNia0 : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits rrcReconfiguration ∧ x.is generalNia0
  demands x := x.sent.has generalDrbIntegrity = false
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc { name := rrcReconfiguration, fields := [(generalDrbIntegrity, "1")] }) [generalNia0]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNoDrbIntegrityWithNia0.watch : Watch generalNoDrbIntegrityWithNia0 where read := rrcDeeds [submission rrcReconfiguration]

/-- The network may give an sk-Counter to a UE in NR-DC with an SCG even when no DRB uses the secondary key, so that SRB3 can be configured, and to a UE without SCG when SN terminated MCG bearers are used. -/
abbrev generalMayGiveSkCounter : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ x.sent.has generalSkCounter ∧ (x.is generalScgInNrDc ∨ x.is generalSnMcgBearers)
  demands x := x.done = true
  respected := generalRichSituation
  broken := upon (meetsInRrc "need of new bearers") (submitsRrc generalRichReconfiguration) generalRichFacts (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMayGiveSkCounter.watch : Watch generalMayGiveSkCounter where read := rrcDeeds [submission rrcReconfiguration]

/-- In downlink, a NAS message rides in an RRC message only for the procedure that it depends on: the establishment, modification or release of bearers. -/
abbrev generalDownlinkPiggyback : Rule (RrcDeed [submission rrcReconfiguration, submission rrcResume]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.sent.has generalNasList
  demands x := x.sent.has generalBearerConfig = true
  respected := upon (meetsInRrc "a PDU session to set up") (submitsRrc { name := rrcReconfiguration, fields := [(generalNasList, present), (generalBearerConfig, present)] })
  broken := upon (meetsInRrc "a NAS message to send") (submitsRrc { name := rrcReconfiguration, fields := [(generalNasList, present)] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalDownlinkPiggyback.watch : Watch generalDownlinkPiggyback where read := rrcDeeds [submission rrcReconfiguration, submission rrcResume]

/-- The messages of the UE that may not carry a NAS message: all but RRCSetupComplete and RRCResumeComplete, which carry the initial one, and ULInformationTransfer, which only transfers NAS messages. -/
def generalNoNasMessages : List Act := (ueMessages.filter fun n => ![rrcSetupComplete, rrcResumeComplete, ulInformationTransfer].contains n).map submission

/-- In uplink, a NAS message rides in an RRC message only as the initial NAS message of a connection setup or resume. -/
abbrev generalUplinkPiggyback : Rule (RrcDeed generalNoNasMessages) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.sent.has generalNasMessage
  demands x := x.done = false
  respected := gets { name := rrcReconfiguration } (submitsRrc { name := rrcReconfigurationComplete, fields := [(generalNasMessage, present)] }) (done := false)
  broken := gets { name := rrcReconfiguration } (submitsRrc { name := rrcReconfigurationComplete, fields := [(generalNasMessage, present)] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalUplinkPiggyback.watch : Watch generalUplinkPiggyback where read := rrcDeeds generalNoNasMessages

/-- The channel access priority class that a node uses for an SRB. -/
def generalCapc (srb capc : String) : Act := { verb := "uses for the SRB the channel access priority class", name := srb, value := capc }
def generalCapcKinds : List Act := ["SRB0", "SRB1", "SRB3"].flatMap fun s => ["1", "2", "3", "4"].map (generalCapc s)
def generalSharedFr1 := fact "operating with shared spectrum channel access in FR1"

/-- With shared spectrum channel access in FR1, SRB0, SRB1 and SRB3 have the highest priority channel access priority class, 1. -/
abbrev generalCapcOne : Rule (RrcDeed generalCapcKinds) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true ∧ x.is generalSharedFr1
  demands x := x.deed.value = "1"
  respected := upon (meetsInRrc "a message to send") (generalCapc "SRB1" "1") [generalSharedFr1]
  broken := upon (meetsInRrc "a message to send") (generalCapc "SRB1" "2") [generalSharedFr1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalCapcOne.watch : Watch generalCapcOne where read := rrcDeeds generalCapcKinds

/-! ## General requirements (5.1.2) -/

def generalAllUeMessages : List Act := ueMessages.map submission

/-- A response that carries an rrc-TransactionIdentifier has the value of the message of the network that triggered it. -/
abbrev generalEchoesTransaction : Rule (RrcDeed generalAllUeMessages) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.cause.verb = (receivesRrc {}).verb ∧ x.message.has rrcTransactionIdentifier ∧ x.sent.has rrcTransactionIdentifier
  demands x := x.sent.get rrcTransactionIdentifier = x.message.get rrcTransactionIdentifier
  respected := gets { name := counterCheck, fields := [(rrcTransactionIdentifier, "2")] } (submitsRrc { name := counterCheckResponse, fields := [(rrcTransactionIdentifier, "2")] })
  broken := gets { name := counterCheck, fields := [(rrcTransactionIdentifier, "2")] } (submitsRrc { name := counterCheckResponse, fields := [(rrcTransactionIdentifier, "3")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalEchoesTransaction.watch : Watch generalEchoesTransaction where read := rrcDeeds generalAllUeMessages

/-- Deeds about a field of the message received, named in `about`: the UE applies the configuration that it brings and starts using its resources; it clears the corresponding configuration and stops using its resources. -/
def generalTakesField (field : String) : Act := { verb := "applies the received configuration of the field", about := letters field }
def generalClearsField (field : String) : Act := { verb := "clears the configuration of the field and stops using its resources", about := letters field }

/-- On a field whose choice is setup, the UE applies the configuration received and starts using the resources that go with it, unless a clause says otherwise. -/
abbrev generalAppliesSetup : Rule (RrcDeed [generalTakesField ""]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (receivesRrc {}).verb ∧ x.message.says (word x.deed.about) setupValue
  demands x := x.done = true
  respected := gets { name := rrcReconfiguration, fields := [("measGapConfig", setupValue)] } (generalTakesField "measGapConfig")
  broken := gets { name := rrcReconfiguration, fields := [("measGapConfig", setupValue)] } (generalTakesField "measGapConfig") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalAppliesSetup.watch : Watch generalAppliesSetup where read := rrcDeeds [generalTakesField ""]

/-- On a field whose choice is release, the UE clears the corresponding configuration and stops using the resources that go with it. -/
abbrev generalClearsRelease : Rule (RrcDeed [generalClearsField ""]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (receivesRrc {}).verb ∧ x.message.says (word x.deed.about) releaseValue
  demands x := x.done = true
  respected := gets { name := rrcReconfiguration, fields := [("measGapConfig", releaseValue)] } (generalClearsField "measGapConfig")
  broken := gets { name := rrcReconfiguration, fields := [("measGapConfig", releaseValue)] } (generalClearsField "measGapConfig") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalClearsRelease.watch : Watch generalClearsRelease where read := rrcDeeds [generalClearsField ""]

/-- Deed: the UE uses this list, made of the entries of the original field and of its extension field, both named in `about`. -/
def generalUsesList (original extension : String) (entries : List String) : Act := { verb := "uses the combined list", about := pack ((original, extension), entries) }
def generalListOf {l : List Act} (x : RrcDeed l) : (String × String) × List String := unpack x.deed.about

/-- When an extension field brings entries beyond those of the original field, the UE uses one list: the original entries followed by the additional ones, each in its order, and treats it as the original field, unless a clause says otherwise. -/
abbrev generalCombinesLists : Rule (RrcDeed [FiveG.NrIdle.kind (generalUsesList "" "" [])]) where
  sources := [⟨"38.331", "5.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.cause.verb = (receivesRrc {}).verb
  demands x := (generalListOf x).2 = x.message.all (generalListOf x).1.1 ++ x.message.all (generalListOf x).1.2
  respected := gets { name := rrcReconfiguration, fields := [("list", "a"), ("listExt", "c"), ("list", "b")] } (generalUsesList "list" "listExt" ["a", "b", "c"])
  broken := gets { name := rrcReconfiguration, fields := [("list", "a"), ("listExt", "c"), ("list", "b")] } (generalUsesList "list" "listExt" ["c", "a", "b"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalCombinesLists.watch : Watch generalCombinesLists where read := rrcDeeds [FiveG.NrIdle.kind (generalUsesList "" "" [])]

/-! ## MR-DC (5.1.3) -/

def generalModes : List String := ["EN-DC", "NGEN-DC", "NE-DC", "NR-DC", "MR-DC"]
def generalConsidersMode (mode : String) : Act := considering "itself in" mode
def generalModeKinds : List Act := generalModes.map generalConsidersMode
def generalNrScgOfLte := configuredWith "nr-SecondaryCellGroupConfig of 36.331"
def generalToEpc := fact "connected to EPC"
def generalTo5gc := fact "connected to 5GC"
def generalEutraScg := configuredWith "mrdc-SecondaryCellGroup" "eutra-SCG"
def generalNrScg := configuredWith "mrdc-SecondaryCellGroup" "nr-SCG"
/-- Whether the facts put the UE in this mode. -/
def generalModeHolds (known : List Act) (mode : String) : Bool :=
  let en := known.contains generalNrScgOfLte && known.contains generalToEpc
  let ngen := known.contains generalNrScgOfLte && known.contains generalTo5gc
  let ne := known.contains generalEutraScg; let nr := known.contains generalNrScg
  if mode == "EN-DC" then en else if mode == "NGEN-DC" then ngen else if mode == "NE-DC" then ne else if mode == "NR-DC" then nr else if mode == "MR-DC" then en || ngen || ne || nr else false

/-- The UE takes itself to be in EN-DC exactly when it has an nr-SecondaryCellGroupConfig of 36.331 and is connected to EPC; in NGEN-DC, the same connected to 5GC; in NE-DC exactly with mrdc-SecondaryCellGroup set to eutra-SCG; in NR-DC exactly with it set to nr-SCG; in MR-DC exactly when it is in one of these. -/
abbrev generalDcModes : Rule (RrcDeed generalModeKinds) where
  sources := [⟨"38.331", "5.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.done = generalModeHolds x.known x.deed.value
  respected := upon (meetsInRrc "a configuration") (generalConsidersMode "MR-DC") [generalNrScg]
  broken := upon (meetsInRrc "a configuration") (generalConsidersMode "NE-DC") [generalNrScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalDcModes.watch : Watch generalDcModes where read := rrcDeeds generalModeKinds

/-! ## Connection control (5.3.1.1) -/

/-- The UE sends a measurement report only once AS security is activated. -/
abbrev generalReportsAfterSecurity : Rule (RrcDeed [submission measurementReport]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits measurementReport ∧ x.isNot asSecurityOn
  demands x := x.done = false
  respected := upon (meetsInRrc "a report triggered") (submitsNamed measurementReport) (done := false)
  broken := upon (meetsInRrc "a report triggered") (submitsRrc { name := measurementReport })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalReportsAfterSecurity.watch : Watch generalReportsAfterSecurity where read := rrcDeeds [submission measurementReport]

/-- The UE accepts a reconfiguration with sync only once AS security is activated: before, it does not complete it. -/
abbrev generalSyncNeedsSecurity : Rule (RrcDeed [submission rrcReconfigurationComplete]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReconfiguration ∧ x.message.has generalWithSync ∧ x.isNot asSecurityOn ∧ x.submits rrcReconfigurationComplete
  demands x := x.done = false
  respected := gets { name := rrcReconfiguration, fields := [(generalWithSync, present)] } (submitsNamed rrcReconfigurationComplete) (done := false)
  broken := gets { name := rrcReconfiguration, fields := [(generalWithSync, present)] } (submitsRrc { name := rrcReconfigurationComplete })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalSyncNeedsSecurity.watch : Watch generalSyncNeedsSecurity where read := rrcDeeds [submission rrcReconfigurationComplete]

/-- The network has sent a SecurityModeCommand since the cause. -/
def generalCommandSentEarlier {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => a.verb == (submitsRrc {}).verb && a.name == securityModeCommand

/-- The network may start setting up SRB2, DRBs and multicast MRBs once it has initiated the AS security activation, before the UE confirms it. -/
abbrev generalMaySetUpBeforeConfirmation : Rule (RrcDeed [submission rrcReconfiguration]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ generalCommandSentEarlier x = true ∧ (x.sent.says generalSrbAdd "2" ∨ generalAddsBearer x.sent)
  demands x := x.done = true
  respected := generalRichSituation
  broken := { generalRichSituation with done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalMaySetUpBeforeConfirmation.watch : Watch generalMaySetUpBeforeConfirmation where read := rrcDeeds [submission rrcReconfiguration]

def generalBearerSetupFailed := meetsInRrc "failure of the radio bearer establishment"

/-- When the initial AS security activation fails, or the establishment of the radio bearers does, the network should release the RRC connection. -/
abbrev generalReleaseOnFailure : Rule (RrcDeed [submission rrcRelease]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .should
  actors := ["network"]
  applies x := (x.got securityModeFailure ∨ x.after generalBearerSetupFailed) ∧ x.submits rrcRelease
  demands x := x.done = true
  respected := gets { name := securityModeFailure } (submitsRrc { name := rrcRelease })
  broken := gets { name := securityModeFailure } (submitsRrc { name := rrcRelease }) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalReleaseOnFailure.watch : Watch generalReleaseOnFailure where read := rrcDeeds [submission rrcRelease]

/-- To a request to resume, the network may answer by resuming the connection (RRCResume), by rejecting it (RRCReject, with a wait timer), by suspending it again or releasing it (RRCRelease), or by having the UE start NAS level recovery (RRCSetup). -/
abbrev generalResumeAnswers : Rule (RrcDeed [submission rrcResume, submission rrcReject, submission rrcRelease, submission rrcSetup]) where
  sources := [⟨"38.331", "5.3.1.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.gotOne [rrcResumeRequest, rrcResumeRequest1]
  demands x := x.done = true
  respected := gets { name := rrcResumeRequest } (submitsRrc { name := rrcResume })
  broken := gets { name := rrcResumeRequest } (submitsRrc { name := rrcResume }) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalResumeAnswers.watch : Watch generalResumeAnswers where read := rrcDeeds [submission rrcResume, submission rrcReject, submission rrcRelease, submission rrcSetup]

/-! ## AS security (5.3.1.2) -/

/-- Integrity protection and ciphering of RRC signalling start together: a UE that has integrity protection applied by a cause also has ciphering configured by it. -/
abbrev generalCipheringWithIntegrity : Rule (RrcDeed [cipheringAfter]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier integrityAtOnce
  demands x := x.done = true
  respected := { deed := cipheringAfter, cause := receivesRrc { name := securityModeCommand }, earlier := [integrityAtOnce] }
  broken := { deed := cipheringAfter, done := false, cause := receivesRrc { name := securityModeCommand }, earlier := [integrityAtOnce] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalCipheringWithIntegrity.watch : Watch generalCipheringWithIntegrity where read := rrcDeeds [cipheringAfter]

def generalDeactivates := asksLower "deactivate integrity protection or ciphering of the SRBs"

/-- Once activated, integrity protection and ciphering of the SRBs are never deactivated; switching to nea0 remains possible. -/
abbrev generalNeverDeactivated : Rule (RrcDeed [generalDeactivates]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.is asSecurityOn
  demands x := x.done = false
  respected := upon (meetsInRrc "a reconfiguration") generalDeactivates [asSecurityOn] (done := false)
  broken := upon (meetsInRrc "a reconfiguration") generalDeactivates [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNeverDeactivated.watch : Watch generalNeverDeactivated where read := rrcDeeds [generalDeactivates]

def generalLimitedService := networkSees "UE in limited service mode"

/-- The NULL integrity algorithm nia0 is used only for a UE in limited service mode, and then with the NULL ciphering algorithm nea0. -/
abbrev generalNia0Limited : Rule (RrcDeed [submission securityModeCommand]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.submits securityModeCommand ∧ x.sent.says integrityProtAlgorithm "nia0"
  demands x := x.is generalLimitedService ∧ x.sent.says cipheringAlgorithm "nea0"
  respected := upon (meetsInRrc "UE context from the 5GC") (submitsRrc { name := securityModeCommand, fields := [(integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0")] }) [generalLimitedService, inConnected]
  broken := upon (meetsInRrc "UE context from the 5GC") (submitsRrc { name := securityModeCommand, fields := [(integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea2")] }) [generalLimitedService, inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNia0Limited.watch : Watch generalNia0Limited where read := rrcDeeds [submission securityModeCommand]

def generalMasterKeyUpdate := "masterKeyUpdate"

/-- The AS keys change upon a reconfiguration with sync that includes masterKeyUpdate, and upon connection re-establishment: the UE derives a new KgNB. -/
abbrev generalKeysChange : Rule (RrcDeed [derives kgnb]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReestablishment ∨ (x.got rrcReconfiguration ∧ x.message.has generalWithSync ∧ x.message.has generalMasterKeyUpdate)
  demands x := x.done = true
  respected := gets { name := rrcReestablishment } (derives kgnb)
  broken := gets { name := rrcReestablishment } (derives kgnb) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalKeysChange.watch : Watch generalKeysChange where read := rrcDeeds [derives kgnb]

/-- Deed: the node gives lower layers this value as the input BEARER of ciphering and integrity protection of the SRB with this srb-Identity. -/
def generalGivesBearer (srb bearer : Nat) : Act := { verb := "gives lower layers the BEARER input of the SRB", about := pack (srb, bearer) }
def generalBearerOf {l : List Act} (x : RrcDeed l) : Nat × Nat := unpack x.deed.about

/-- For an SRB, the value given to lower layers for the 5-bit BEARER input is its srb-Identity with zeros as most significant bits: the same number. -/
abbrev generalBearerIsSrbIdentity : Rule (RrcDeed [FiveG.NrIdle.kind (generalGivesBearer 0 0)]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true
  demands x := (generalBearerOf x).2 = (generalBearerOf x).1 ∧ (generalBearerOf x).1 < 32
  respected := upon (meetsInRrc "SRB2 set up") (generalGivesBearer 2 2)
  broken := upon (meetsInRrc "SRB2 set up") (generalGivesBearer 2 3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalBearerIsSrbIdentity.watch : Watch generalBearerIsSrbIdentity where read := rrcDeeds [FiveG.NrIdle.kind (generalGivesBearer 0 0)]

/-! ## Pairs -/

theorem generalActivation_isNot_other : "activation" ≠ "other" := by decide
theorem generalCcch_isNot_other : "ccch" ≠ "other" := by decide
theorem generalCcch_isNot_activation : "ccch" ≠ "activation" := by decide

theorem generalProtectedOnceActive_apart_generalActivationIntegrityOnly : Apart generalProtectedOnceActive generalActivationIntegrityOnly :=
  ⟨fun _ h k => generalActivation_isNot_other (k.2.symm.trans h.2.2)⟩
theorem generalProtectedOnceActive_apart_generalSrb0Unprotected : Apart generalProtectedOnceActive generalSrb0Unprotected :=
  ⟨fun _ h k => generalCcch_isNot_other (k.2.symm.trans h.2.2)⟩
theorem generalActivationIntegrityOnly_apart_generalSrb0Unprotected : Apart generalActivationIntegrityOnly generalSrb0Unprotected :=
  ⟨fun _ h k => generalCcch_isNot_activation (k.2.symm.trans h.2)⟩
theorem generalActivationIntegrityOnly_apart_generalNetworkProtectsSetup : Apart generalActivationIntegrityOnly generalNetworkProtectsSetup :=
  ⟨fun _ h k => generalActivation_isNot_other (h.2.symm.trans k.2.1)⟩
theorem generalSrb0Unprotected_apart_generalNetworkProtectsSetup : Apart generalSrb0Unprotected generalNetworkProtectsSetup :=
  ⟨fun _ h k => generalCcch_isNot_other (h.2.symm.trans k.2.1)⟩
/-- The reconfiguration that sets up SRB2 and a DRB, once AS security is on. -/
def generalProtectedOnceActive_with_generalNetworkProtectsSetup : Agree generalProtectedOnceActive generalNetworkProtectsSetup :=
  ⟨upon (meetsInRrc "UE context from the 5GC") (generalProtects { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] } generalBoth) [asSecurityOn], by decide +kernel⟩

theorem generalLogsWhenConfigured_apart_generalNoLoggingInSdt : Apart generalLogsWhenConfigured generalNoLoggingInSdt := ⟨fun x h k => x.notBoth sdtOngoing k.2 h.2.1⟩

/-- A command with nia0 and nea0, to a UE in limited service mode that has only SRB1. -/
def generalNia0Limited_with_commandOnlyOverSrb1 : Agree generalNia0Limited commandOnlyOverSrb1 :=
  ⟨upon (meetsInRrc "UE context from the 5GC") (submitsRrc { name := securityModeCommand, fields := [(integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0")] }) [generalLimitedService, inConnected], by decide +kernel⟩

/-! The rules on an RRCReconfiguration of the network all judge `generalRichSituation`, and all respect it. -/
def generalSrb4And6AfterSecurity_with_generalSrb5BySn : Agree generalSrb4And6AfterSecurity generalSrb5BySn := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalSrb3InDc : Agree generalSrb4And6AfterSecurity generalSrb3InDc := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalSrb2AfterSecurity : Agree generalSrb4And6AfterSecurity generalSrb2AfterSecurity := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalNoSplitOfOthers : Agree generalSrb4And6AfterSecurity generalNoSplitOfOthers := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalSrb2WithBearer : Agree generalSrb4And6AfterSecurity generalSrb2WithBearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalKeepsABearer : Agree generalSrb4And6AfterSecurity generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalAlgorithmsWithSync : Agree generalSrb4And6AfterSecurity generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalNoDrbIntegrityWithNia0 : Agree generalSrb4And6AfterSecurity generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalMayGiveSkCounter : Agree generalSrb4And6AfterSecurity generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb4And6AfterSecurity_with_generalMaySetUpBeforeConfirmation : Agree generalSrb4And6AfterSecurity generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalSrb3InDc : Agree generalSrb5BySn generalSrb3InDc := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalSrb2AfterSecurity : Agree generalSrb5BySn generalSrb2AfterSecurity := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalNoSplitOfOthers : Agree generalSrb5BySn generalNoSplitOfOthers := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalSrb2WithBearer : Agree generalSrb5BySn generalSrb2WithBearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalKeepsABearer : Agree generalSrb5BySn generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalAlgorithmsWithSync : Agree generalSrb5BySn generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalNoDrbIntegrityWithNia0 : Agree generalSrb5BySn generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalMayGiveSkCounter : Agree generalSrb5BySn generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb5BySn_with_generalMaySetUpBeforeConfirmation : Agree generalSrb5BySn generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalSrb2AfterSecurity : Agree generalSrb3InDc generalSrb2AfterSecurity := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalNoSplitOfOthers : Agree generalSrb3InDc generalNoSplitOfOthers := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalSrb2WithBearer : Agree generalSrb3InDc generalSrb2WithBearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalKeepsABearer : Agree generalSrb3InDc generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalAlgorithmsWithSync : Agree generalSrb3InDc generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalNoDrbIntegrityWithNia0 : Agree generalSrb3InDc generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalMayGiveSkCounter : Agree generalSrb3InDc generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb3InDc_with_generalMaySetUpBeforeConfirmation : Agree generalSrb3InDc generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalNoSplitOfOthers : Agree generalSrb2AfterSecurity generalNoSplitOfOthers := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalSrb2WithBearer : Agree generalSrb2AfterSecurity generalSrb2WithBearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalKeepsABearer : Agree generalSrb2AfterSecurity generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalAlgorithmsWithSync : Agree generalSrb2AfterSecurity generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalNoDrbIntegrityWithNia0 : Agree generalSrb2AfterSecurity generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalMayGiveSkCounter : Agree generalSrb2AfterSecurity generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2AfterSecurity_with_generalMaySetUpBeforeConfirmation : Agree generalSrb2AfterSecurity generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalSrb2WithBearer : Agree generalNoSplitOfOthers generalSrb2WithBearer := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalKeepsABearer : Agree generalNoSplitOfOthers generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalAlgorithmsWithSync : Agree generalNoSplitOfOthers generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalNoDrbIntegrityWithNia0 : Agree generalNoSplitOfOthers generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalMayGiveSkCounter : Agree generalNoSplitOfOthers generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalNoSplitOfOthers_with_generalMaySetUpBeforeConfirmation : Agree generalNoSplitOfOthers generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2WithBearer_with_generalKeepsABearer : Agree generalSrb2WithBearer generalKeepsABearer := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2WithBearer_with_generalAlgorithmsWithSync : Agree generalSrb2WithBearer generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2WithBearer_with_generalNoDrbIntegrityWithNia0 : Agree generalSrb2WithBearer generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2WithBearer_with_generalMayGiveSkCounter : Agree generalSrb2WithBearer generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalSrb2WithBearer_with_generalMaySetUpBeforeConfirmation : Agree generalSrb2WithBearer generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalKeepsABearer_with_generalAlgorithmsWithSync : Agree generalKeepsABearer generalAlgorithmsWithSync := ⟨generalRichSituation, by decide +kernel⟩
def generalKeepsABearer_with_generalNoDrbIntegrityWithNia0 : Agree generalKeepsABearer generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalKeepsABearer_with_generalMayGiveSkCounter : Agree generalKeepsABearer generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalKeepsABearer_with_generalMaySetUpBeforeConfirmation : Agree generalKeepsABearer generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalAlgorithmsWithSync_with_generalNoDrbIntegrityWithNia0 : Agree generalAlgorithmsWithSync generalNoDrbIntegrityWithNia0 := ⟨generalRichSituation, by decide +kernel⟩
def generalAlgorithmsWithSync_with_generalMayGiveSkCounter : Agree generalAlgorithmsWithSync generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalAlgorithmsWithSync_with_generalMaySetUpBeforeConfirmation : Agree generalAlgorithmsWithSync generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalNoDrbIntegrityWithNia0_with_generalMayGiveSkCounter : Agree generalNoDrbIntegrityWithNia0 generalMayGiveSkCounter := ⟨generalRichSituation, by decide +kernel⟩
def generalNoDrbIntegrityWithNia0_with_generalMaySetUpBeforeConfirmation : Agree generalNoDrbIntegrityWithNia0 generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩
def generalMayGiveSkCounter_with_generalMaySetUpBeforeConfirmation : Agree generalMayGiveSkCounter generalMaySetUpBeforeConfirmation := ⟨generalRichSituation, by decide +kernel⟩

end FiveG.NrRrc
