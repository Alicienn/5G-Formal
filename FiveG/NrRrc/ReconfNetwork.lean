import FiveG.NrRrc.ReconfWords

/-! When the network starts an RRC reconfiguration and what it may put in it (38.331 5.3.5.1, 5.3.5.2, 5.3.5.5.1).

The facts on a network node are what it knows of the UE that it serves. Beside the fields of `ReconfWords.lean`, `conditionalReconfiguration` has the kinds of its entries as values (CHO, CPA, CPC, subsequent CPAC), and `reconfLtmFor` the cell group that the LTM candidates of `ltm-Config` are for. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)

def dlInformationTransferMrdc := "DLInformationTransferMRDC"
def reconfLtmFor := "cell group of the candidates of ltm-Config"
/-- What these rules are about: an RRCReconfiguration, sent as such or in a DLInformationTransferMRDC. -/
def reconfSendings : List Act := [submission rrcReconfiguration, submission dlInformationTransferMrdc]

/-- Facts: SRB2, or the DRBs and multicast MRBs that count with it, are suspended; a DRB is set up, multicast MRBs left aside; the SCG has an RLC bearer set up; a BH RLC channel. -/
def reconfBearersSuspended := networkSees "SRB2, or the DRBs and multicast MRBs, suspended"
def reconfDrbUp := networkSees "a DRB set up"
def reconfScgBearer := networkSees "an RLC bearer set up in the SCG"
def reconfScgBhChannel := networkSees "a BH RLC channel set up in the SCG"
/-- Facts, said before the cause: the node, network or UE, sends the message on SRB3; the configuration that it sends needs the MN to take part. -/
def reconfOnSrb3 := fact "sending the message on SRB3"
def reconfNeedsMn := fact "sending a configuration that requires the MN to be involved"

/-- The message sets up something that waits for AS security: a radio bearer other than SRB1, a BH RLC channel, NCR-Fwd or the NCR-RNTI, a Uu Relay RLC channel, a PC5 Relay RLC channel of an L2 relay or remote UE, U2N or U2U, an SCG, an SCell, an indirect path for MP. Any PC5 Relay RLC channel in sl-RLC-ChannelToAddModList counts: SL-RLC0 and SL-RLC1, which need no security, have the configurations of 9.1.1.4 and 9.2.4 and are in no list. -/
def reconfSetsUpMore (m : RrcMessage) : Bool :=
  (m.all generalSrbAdd).any (· != "1") || generalAddsBearer m || m.has "sl-RLC-ChannelToAddModList" ||
  ["bh-RLC-ChannelToAddModList", "ncr-FwdConfig", "ncr-RNTI", "uu-RelayRLC-ChannelToAddModList", "secondaryCellGroup", "mrdc-SecondaryCellGroupConfig", "sCellToAddModList", "sl-IndirectPathAddChange",
   "n3c-IndirectPathAddChange", "n3c-ExtIndirectPathAddChange"].any (reconfSets m)
/-- AS security is activated, and SRB2 is set up and not suspended, with a DRB or multicast MRB; one of these kinds of UE needs SRB2 only. -/
def reconfBearersReady {l : List Act} (x : RrcDeed l) (srb2Enough : List Act) : Bool :=
  x.is asSecurityOn && x.is srb2Up && (x.is drbUp || srb2Enough.any x.is) && x.isNot reconfBearersSuspended
/-- An RLC bearer, or also a BH RLC channel, is set up in the SCG, if only by the message itself. -/
def reconfScgServed {l : List Act} (x : RrcDeed l) (channelEnough : Bool) : Bool :=
  x.is reconfScgBearer || x.sent.has "rlc-BearerToAddModList" || (channelEnough && (x.is reconfScgBhChannel || x.sent.has "bh-RLC-ChannelToAddModList"))
def reconfEarly {l : List Act} (x : RrcDeed l) : Bool := reconfSetsUpMore x.sent && x.isNot asSecurityOn
def reconfTooSoon {l : List Act} (x : RrcDeed l) : Bool :=
  let conditional (k : String) := x.sent.says "conditionalReconfiguration" k
  (reconfSyncs x.sent "SCG" && !reconfScgServed x true) || (reconfSyncs x.sent "MCG" && !reconfBearersReady x [iabMt, ncrMt]) ||
  (conditional "CPC" && !reconfScgServed x false) || (["CHO", "CPA", "subsequent CPAC"].any conditional && !reconfBearersReady x [iabMt]) ||
  (reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "MCG" && !(reconfBearersReady x [] && x.is reconfDrbUp)) ||
  (((reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "SCG") || reconfSets x.sent "ltm-ConfigNRDC") && !reconfScgServed x false)
/-- The fields of RRCReconfiguration that do not go on SRB3: all but measConfig, radioBearerConfig, conditionalReconfiguration, ltm-Config, bap-Config, iab-IP-AddressConfigurationList, otherConfig, appLayerMeasConfig and secondaryCellGroup. -/
def reconfNotOnSrb3 : List String :=
  ["masterCellGroup", "fullConfig", "dedicatedNAS-MessageList", "masterKeyUpdate", "dedicatedSIB1-Delivery", "dedicatedSystemInformationDelivery", "mrdc-SecondaryCellGroupConfig", "radioBearerConfig2", "sk-Counter",
   "daps-SourceRelease", "t316", "needForGapsConfigNR", "onDemandSIB-Request", "dedicatedPosSysInfoDelivery", "sl-ConfigDedicatedNR", "sl-ConfigDedicatedEUTRA-Info", "targetCellSMTC-SCG", "sl-L2RelayUE-Config",
   "sl-L2RemoteUE-Config", "dedicatedPagingDelivery", "needForGapNCSG-ConfigNR", "needForGapNCSG-ConfigEUTRA", "musim-GapConfig", "ul-GapFR2-Config", "scg-State", "ue-TxTEG-RequestUL-TDOA-Config",
   "needForInterruptionConfigNR", "aerial-Config", "sl-IndirectPathAddChange", "n3c-IndirectPathAddChange", "n3c-IndirectPathConfigRelay", "n3c-ExtIndirectPathAddChange", "srs-PosResourceSetAggBW-CombinationList",
   "onDemandPosSIB-RequestCtrlParam", "retainLoggedMeasurements", "ltm-ConfigNRDC"]
def reconfWrongOnSrb3 {l : List Act} (x : RrcDeed l) : Bool :=
  x.is reconfOnSrb3 && (reconfNotOnSrb3.any x.sent.has || (x.sent.has "ltm-Config" && x.isNot generalScgInNrDc))
def reconfForMn {l : List Act} (x : RrcDeed l) : Bool := x.is reconfOnSrb3 && x.is reconfNeedsMn
/-- Facts: the UE is in (NG)EN-DC, in NE-DC. -/
def reconfSeesEnDc := networkSees "UE in (NG)EN-DC"
def reconfSeesNeDc := networkSees "UE in NE-DC"
def reconfWrongGroups {l : List Act} (x : RrcDeed l) : Bool :=
  (x.sent.all "secondaryCellGroup").length + (x.sent.all "mrdc-SecondaryCellGroup").length > 1 || (x.is reconfSeesEnDc && x.sent.has "masterCellGroup") ||
  (x.is reconfSeesNeDc && (x.sent.has "secondaryCellGroup" || x.sent.says "mrdc-SecondaryCellGroup" "nr-SCG"))
def reconfWrongly {l : List Act} (x : RrcDeed l) : Bool := reconfEarly x || reconfTooSoon x || reconfWrongOnSrb3 x || reconfForMn x || reconfWrongGroups x

/-- To write a situation shortly: the network has, or has not, sent this RRCReconfiguration. -/
def reconfSent {l : List Act} (fields : List (String × String)) (known : List Act) (done : Bool := true) : RrcDeed l :=
  upon (meetsInRrc "need to change the connection") (submitsRrc (reconfMsg fields)) known done
/-- One message that no rule allows, and that the network does not send. -/
def reconfAllWrong : List (String × String) :=
  [(generalSrbAdd, "2"), (generalDrbAdd, "1"), ("secondaryCellGroup", present), (generalWithSync, present), ("masterCellGroup", present)]
def reconfWrongFacts : List Act := [reconfOnSrb3, reconfNeedsMn, reconfSeesEnDc]

/-- The network may start an RRC reconfiguration for a UE in RRC_CONNECTED, with a message that meets the conditions of 5.3.5.2. -/
abbrev reconfMayInitiate : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ x.is inConnected ∧ reconfWrongly x = false
  demands x := x.done = true
  respected := reconfSent [("secondaryCellGroup", present), ("mac-CellGroupConfig", present)] [inConnected, asSecurityOn, generalScgInNrDc, reconfOnSrb3]
  broken := reconfSent [] [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfMayInitiate.watch : Watch reconfMayInitiate where read := rrcDeeds reconfSendings

/-- The network does not start an RRC reconfiguration for a UE that is not in RRC_CONNECTED. -/
abbrev reconfOnlyConnected : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ x.isNot inConnected
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfOnlyConnected.watch : Watch reconfOnlyConnected where read := rrcDeeds reconfSendings

/-- Before AS security is activated, the network does not set up a radio bearer other than SRB1, a BH RLC channel, NCR-Fwd or the NCR-RNTI, a Uu Relay RLC channel, a PC5 Relay RLC channel other than SL-RLC0 and SL-RLC1, for L2 U2N relay and remote UEs as for L2 U2U ones, an SCG, an SCell, or an indirect path for MP. -/
abbrev reconfWaitsForSecurity : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ reconfEarly x = true
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [("sCellToAddModList", "1")] [inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfWaitsForSecurity.watch : Watch reconfWaitsForSecurity where read := rrcDeeds reconfSendings

/-- The network does not include, before its condition is met:
    reconfigurationWithSync for the SCG, while the SCG has neither an RLC bearer nor a BH RLC channel set up; for the MCG, before AS security is activated and SRB2 is set up and not suspended, with a DRB or multicast MRB, or alone for IAB and NCR;
    conditionalReconfiguration for CPC, while the SCG has no RLC bearer set up; for CHO, CPA or subsequent CPAC, before AS security is activated and SRB2 is set up and not suspended, with a DRB or multicast MRB, or alone for IAB;
    ltm-Config for LTM on the MCG, before AS security is activated and SRB2 and a DRB are set up and not suspended; ltm-Config or ltm-ConfigNRDC for LTM on the SCG, while the SCG has no RLC bearer set up. An RLC bearer that the message itself sets up counts. -/
abbrev reconfWaitsForBearers : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ reconfTooSoon x = true
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [("conditionalReconfiguration", "CHO")] [inConnected, asSecurityOn, srb2Up, drbUp, reconfBearersSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfWaitsForBearers.watch : Watch reconfWaitsForBearers where read := rrcDeeds reconfSendings

/-- An RRCReconfiguration on SRB3 that is not inside a DLInformationTransferMRDC has no other fields than measConfig, radioBearerConfig, conditionalReconfiguration, bap-Config, iab-IP-AddressConfigurationList, otherConfig, appLayerMeasConfig, secondaryCellGroup and, only in NR-DC, ltm-Config. -/
abbrev reconfSrb3Fields : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ reconfWrongOnSrb3 x = true
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [("sk-Counter", "1")] [inConnected, asSecurityOn, generalInDc, reconfOnSrb3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSrb3Fields.watch : Watch reconfSrb3Fields where read := rrcDeeds reconfSendings

/-- SRB3 does not serve for a configuration that requires the MN to be involved. -/
abbrev reconfSrb3WithoutMn : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ reconfForMn x = true
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [("measConfig", present)] [inConnected, asSecurityOn, generalInDc, reconfOnSrb3, reconfNeedsMn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSrb3WithoutMn.watch : Watch reconfSrb3WithoutMn where read := rrcDeeds reconfSendings

/-- The network configures a UE with one SCG at most. It does not give the MCG of a UE in (NG)EN-DC in a CellGroupConfig of NR, nor the SCG of a UE in NE-DC: 36.331 configures these. -/
abbrev reconfCellGroups : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ reconfWrongGroups x = true
  demands x := x.done = false
  respected := reconfSent reconfAllWrong reconfWrongFacts (done := false)
  broken := reconfSent [("masterCellGroup", present)] [inConnected, asSecurityOn, reconfSeesEnDc]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfCellGroups.watch : Watch reconfCellGroups where read := rrcDeeds reconfSendings

/-- What SRB3 may configure without the MN: measurements, UE assistance for power savings, the IP addresses of an IAB-node, the lower layers, BAP and RLF timers of the SCG, the PDCP and SDAP of the DRBs that use the secondary key, conditional PSCell change or subsequent CPAC, and LTM of the SCG in NR-DC. -/
def reconfSrb3Purpose (m : RrcMessage) : Bool :=
  ["measConfig", "otherConfig", "iab-IP-AddressConfigurationList", "secondaryCellGroup", "bap-Config", "radioBearerConfig", "conditionalReconfiguration", "ltm-Config"].any m.has &&
  !["CHO", "CPA"].any (m.says "conditionalReconfiguration") && !m.says reconfLtmFor "MCG"
/-- In (NG)EN-DC and NR-DC, the network may use SRB3, where the MN need not be involved, to configure measurements, the UE assistance for power savings, the IP addresses of an IAB-node, MAC, RLC, BAP, the physical layer and the RLF timers and constants of the SCG, the PDCP and SDAP of the DRBs associated with the S-KgNB, the PDCP of SRB3, conditional PSCell change or subsequent CPAC, and, in NR-DC only, the LTM configuration of the SCG. -/
abbrev reconfMayUseSrb3 : Rule (RrcDeed reconfSendings) where
  sources := [⟨"38.331", "5.3.5.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ x.is inConnected ∧ x.is reconfOnSrb3 ∧ (x.is generalInDc ∨ x.is generalScgInNrDc) ∧ reconfSrb3Purpose x.sent = true ∧ reconfWrongly x = false
  demands x := x.done = true
  respected := reconfSent [("secondaryCellGroup", present), ("mac-CellGroupConfig", present)] [inConnected, asSecurityOn, generalScgInNrDc, reconfOnSrb3]
  broken := reconfSent [("measConfig", present)] [inConnected, asSecurityOn, generalInDc, reconfOnSrb3] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfMayUseSrb3.watch : Watch reconfMayUseSrb3 where read := rrcDeeds reconfSendings

def reconfFastRecovery := fact "in fast MCG link recovery"
def ulInformationTransferMrdc := "ULInformationTransferMRDC"
/-- In (NG)EN-DC and NR-DC, SRB3 may carry the RRC messages between the MN and the UE during fast MCG link recovery. -/
abbrev reconfRecoveryOnSrb3 : Rule (RrcDeed [submission dlInformationTransferMrdc, submission ulInformationTransferMrdc]) where
  sources := [⟨"38.331", "5.3.5.1"⟩]
  strength := .may
  actors := ["network", "UE"]
  applies x := x.is reconfOnSrb3 ∧ x.is reconfFastRecovery
  demands x := x.done = true
  respected := upon (meetsInRrc "a message of the MN for the UE") (submitsRrc { name := dlInformationTransferMrdc }) [generalInDc, reconfOnSrb3, reconfFastRecovery]
  broken := upon (meetsInRrc "a message of the MN for the UE") (submitsRrc { name := dlInformationTransferMrdc }) [generalInDc, reconfOnSrb3, reconfFastRecovery] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfRecoveryOnSrb3.watch : Watch reconfRecoveryOnSrb3 where read := rrcDeeds [submission dlInformationTransferMrdc, submission ulInformationTransferMrdc]

/-- The fields of UEAssistanceInformation with a preference for power saving, as 5.7.4.1 names them: on DRX, the aggregated bandwidth, the secondary component carriers, the MIMO layers and the scheduling offset. Its other fields. -/
def reconfPowerFields : List String :=
  ["drx-Preference", "maxBW-Preference", "maxBW-PreferenceFR2-2", "maxCC-Preference", "maxMIMO-LayerPreference", "maxMIMO-LayerPreferenceFR2-2", "minSchedulingOffsetPreference", "minSchedulingOffsetPreferenceExt"]
def reconfOtherAssistance : List String :=
  ["delayBudgetReport", "overheatingAssistance", "idc-Assistance", "releasePreference", "sl-UE-AssistanceInformationNR", "referenceTimeInfoPreference", "ul-GapFR2-Preference", "musim-Assistance",
   "rlm-MeasRelaxationState", "bfd-MeasRelaxationState", "nonSDT-DataIndication", "scg-DeactivationPreference", "uplinkData", "rrm-MeasRelaxationFulfilment", "propagationDelayDifference", "idc-FDM-Assistance",
   "idc-TDM-Assistance", "multiRx-PreferenceFR2", "flightPathInfoAvailable", "ul-TrafficInfo", "n3c-RelayUE-InfoList", "sl-PRS-UE-AssistanceInformationNR", "gapOccasionCancelRatio", "lpwus-OffsetPreference",
   "applicabilityReportList", "dataCollectionPreference", "loggedDataCollectionAssistance", "assisted-SSB-MTC-MG-Report", "fbs-Preference"]
/-- The message is no UEAssistanceInformation, or one for power savings only. -/
def reconfForPower {l : List Act} (x : RrcDeed l) : Bool := x.sent.name != ueAssistanceInformation || (reconfPowerFields.any x.sent.has && !reconfOtherAssistance.any x.sent.has)
/-- In (NG)EN-DC and NR-DC, a UE may use SRB3 for measurement reports, for the reports of its assistance information for power savings, with no other assistance information in them, and, as IAB-node, for reports on its IP addresses, where the MN need not be involved. -/
abbrev reconfReportsOnSrb3 : Rule (RrcDeed [submission measurementReport, submission ueAssistanceInformation, submission iabOtherInformation]) where
  sources := [⟨"38.331", "5.3.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is reconfOnSrb3 ∧ x.isNot reconfNeedsMn ∧ (reconfInEnDc x ∨ reconfInNrDc x) ∧ x.is asSecurityOn ∧ reconfForPower x
  demands x := x.done = true
  respected := upon (meetsInRrc "a report triggered") (submitsRrc { name := measurementReport }) [generalNrScg, asSecurityOn, reconfOnSrb3]
  broken := upon (meetsInRrc "a report triggered") (submitsRrc { name := ueAssistanceInformation, fields := [("drx-Preference", present)] }) [generalNrScg, asSecurityOn, reconfOnSrb3] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReportsOnSrb3.watch : Watch reconfReportsOnSrb3 where read := rrcDeeds [submission measurementReport, submission ueAssistanceInformation, submission iabOtherInformation]

/-! ## Pairs: a permission never meets a prohibition -/

theorem reconfNotWrong {l : List Act} (x : RrcDeed l) (h : reconfWrongly x = false) :
    reconfEarly x = false ∧ reconfTooSoon x = false ∧ reconfWrongOnSrb3 x = false ∧ reconfForMn x = false ∧ reconfWrongGroups x = false := by
  simp only [reconfWrongly, Bool.or_eq_false_iff] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem reconfMayInitiate_apart_reconfOnlyConnected : Apart reconfMayInitiate reconfOnlyConnected := ⟨fun x h k => x.notBoth inConnected h.2.1 k.2⟩
theorem reconfMayInitiate_apart_reconfWaitsForSecurity : Apart reconfMayInitiate reconfWaitsForSecurity := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2).1.symm.trans k.2)⟩
theorem reconfMayInitiate_apart_reconfWaitsForBearers : Apart reconfMayInitiate reconfWaitsForBearers := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2).2.1.symm.trans k.2)⟩
theorem reconfMayInitiate_apart_reconfSrb3Fields : Apart reconfMayInitiate reconfSrb3Fields := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2).2.2.1.symm.trans k.2)⟩
theorem reconfMayInitiate_apart_reconfSrb3WithoutMn : Apart reconfMayInitiate reconfSrb3WithoutMn := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2).2.2.2.1.symm.trans k.2)⟩
theorem reconfMayInitiate_apart_reconfCellGroups : Apart reconfMayInitiate reconfCellGroups := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2).2.2.2.2.symm.trans k.2)⟩
theorem reconfMayUseSrb3_apart_reconfOnlyConnected : Apart reconfMayUseSrb3 reconfOnlyConnected := ⟨fun x h k => x.notBoth inConnected h.2.1 k.2⟩
theorem reconfMayUseSrb3_apart_reconfWaitsForSecurity : Apart reconfMayUseSrb3 reconfWaitsForSecurity := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2.2.2.2).1.symm.trans k.2)⟩
theorem reconfMayUseSrb3_apart_reconfWaitsForBearers : Apart reconfMayUseSrb3 reconfWaitsForBearers := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2.2.2.2).2.1.symm.trans k.2)⟩
theorem reconfMayUseSrb3_apart_reconfSrb3Fields : Apart reconfMayUseSrb3 reconfSrb3Fields := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2.2.2.2).2.2.1.symm.trans k.2)⟩
theorem reconfMayUseSrb3_apart_reconfSrb3WithoutMn : Apart reconfMayUseSrb3 reconfSrb3WithoutMn := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2.2.2.2).2.2.2.1.symm.trans k.2)⟩
theorem reconfMayUseSrb3_apart_reconfCellGroups : Apart reconfMayUseSrb3 reconfCellGroups := ⟨fun x h k => Bool.noConfusion ((reconfNotWrong x h.2.2.2.2.2).2.2.2.2.symm.trans k.2)⟩

/-! ## The subject -/

/-- A network node configures the SCG of a UE in NR-DC on SRB3, sends on SRB3 a message of the MN during the recovery of the MCG link, and leaves unsent the messages that no condition allows yet. A UE reports a measurement on SRB3. -/
def reconfNetworkScenario : List Event :=
  let need := meetsInRrc "need to change the connection"
  FiveG.Nas.story 1 "NW1" (aNetwork ++ siPlain need [inConnected, asSecurityOn, generalScgInNrDc, reconfOnSrb3, reconfFastRecovery] [submitsRrc (reconfMsg [("secondaryCellGroup", present), ("mac-CellGroupConfig", present)]), submitsRrc { name := dlInformationTransferMrdc }] ++ settling) ++
  FiveG.Nas.story 30 "NW2" (aNetwork ++ siPlain need reconfWrongFacts [] [submitsRrc (reconfMsg reconfAllWrong)] ++ settling) ++
  FiveG.Nas.story 60 "UE" (aUe ++ siPlain (meetsInRrc "a report triggered") [generalNrScg, asSecurityOn, reconfOnSrb3] [submitsRrc { name := measurementReport }] ++ settling)
def reconfNetworkSubject : Subject where
  title := "What the network puts in a reconfiguration, and when"
  members := [⟨reconfMayInitiate.watch⟩, ⟨reconfOnlyConnected.watch⟩, ⟨reconfWaitsForSecurity.watch⟩, ⟨reconfWaitsForBearers.watch⟩, ⟨reconfSrb3Fields.watch⟩, ⟨reconfSrb3WithoutMn.watch⟩, ⟨reconfCellGroups.watch⟩, ⟨reconfMayUseSrb3.watch⟩,
    ⟨reconfRecoveryOnSrb3.watch⟩, ⟨reconfReportsOnSrb3.watch⟩]
  scenario := reconfNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
