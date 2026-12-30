import FiveG.Nas.Registration.Vocabulary

/-! The capabilities in the REGISTRATION REQUEST of an initial registration, and the common procedures that the network initiates (24.501 5.5.1.2.2, 5.5.1.2.3) -/
namespace FiveG.Nas

def capabilitiesPositioningCases : List StepCase :=
  [([supports "LTE positioning protocol in N1 mode"], [onlyPeriodic], [setsCapability "LPP"]),
   ([supports "location services notification mechanisms in N1 mode"], [onlyPeriodic], [setsCapability "5G-LCS"]),
   ([supports "user plane positioning using LCS-UPP"], [onlyPeriodic], [setsCapability "LCS-UPP"]),
   ([supports "multiple LCS secured user plane connections"], [onlyPeriodic], [setsCapability "MLCSUP", setsCapability "LCS-UPP"]),
   ([supports "user plane positioning using SUPL"], [onlyPeriodic], [setsCapability "SUPL"]),
   ([supports "location service continuity between 5GS and EPS for deferred location"], [onlyPeriodic], [setsCapability "LCSCDL"]),
   ([supports "network verified UE location over satellite NG-RAN"], [onlyPeriodic], [setsCapability "NVL-SATNR"]),
   ([supports "ExtendedFacility IE for 5G LCS"], [onlyPeriodic], [setsCapability "EF5L"]),
   ([supports "event notification"], [onlyPeriodic], [setsCapability "EventNotification"])]

/-- In the 5GMM capability IE, the UE sets the bit of each positioning feature that it supports: LPP in N1 mode, LCS notification mechanisms, LCS-UPP, several LCS secured user plane connections (with the LCS-UPP bit), SUPL, continuity of deferred location with EPS, network verified location over satellite, the ExtendedFacility IE and event notification. -/
abbrev capabilitiesPositioning : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesPositioningCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supports "LTE positioning protocol in N1 mode", true)], deed := setsCapability "LPP", done := true }
  broken := { facts := [(onlyPeriodic, false), (supports "LTE positioning protocol in N1 mode", true)], deed := setsCapability "LPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesPositioning.watch : Watch capabilitiesPositioning where read := fun es => onlyAbout (capabilitiesPositioningCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesRangingCases : List StepCase :=
  [([rangesWithPc5, supports "ranging and sidelink positioning as target UE or SL reference UE"], [onlyPeriodic], [setsCapability "RSLP"]),
   ([rangesWithPc5, supports "ranging and sidelink positioning as located UE"], [onlyPeriodic], [setsCapability "RSLPL"]),
   ([rangesWithPc5, supports "ranging and sidelink positioning as SL positioning server UE"], [onlyPeriodic], [setsCapability "RSLPS"]),
   ([rangesWithPc5, supports "ranging and sidelink positioning with V2X capable UE"], [onlyPeriodic], [setsCapability "RSLPVU"]),
   ([rangesWithPc5, supports "ranging and sidelink positioning with 5G ProSe capable UE"], [onlyPeriodic], [setsCapability "RSLPPU"])]

/-- A UE that supports ranging and sidelink positioning, together with V2X communication over PC5 or with both 5G ProSe direct discovery and direct communication, sets a bit for each role that it supports: target or SL reference UE, located UE, SL positioning server UE; and one for each kind of UE with which it supports it: V2X capable, 5G ProSe capable. -/
abbrev capabilitiesRanging : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesRangingCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (rangesWithPc5, true), (supports "ranging and sidelink positioning as target UE or SL reference UE", true)], deed := setsCapability "RSLP", done := true }
  broken := { facts := [(onlyPeriodic, false), (rangesWithPc5, true), (supports "ranging and sidelink positioning as target UE or SL reference UE", true)], deed := setsCapability "RSLP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesRanging.watch : Watch capabilitiesRanging where read := fun es => onlyAbout (capabilitiesRangingCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesCiotCases : List StepCase :=
  [([nbN1], [onlyPeriodic], [setsCapability "Control plane CIoT 5GS optimization"]),
   ([supports "NB-S1 mode"], [onlyPeriodic], [setsCapability "Control plane CIoT EPS optimization, in the S1 UE network capability IE"]),
   ([supports "N3 data transfer and multiple user-plane resources in NB-N1 mode"], [onlyPeriodic], [setsCapability "Multiple user-plane resources support"]),
   ([supportsServiceGap], [onlyPeriodic], [setsCapability "SGC"]),
   ([supports "restriction on use of enhanced coverage"], [onlyPeriodic], [setsCapability "RestrictEC"])]

/-- In NB-N1 mode, the UE sets the Control plane CIoT 5GS optimization bit, and one capable of NB-S1 mode the bit for EPS in the S1 UE network capability IE. It sets the bits for multiple user-plane resources with N3 data transfer in NB-N1 mode, for the restriction on use of enhanced coverage and for service gap control if it supports them. -/
abbrev capabilitiesCiot : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesCiotCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (nbN1, true)], deed := setsCapability "Control plane CIoT 5GS optimization", done := true }
  broken := { facts := [(onlyPeriodic, false), (nbN1, true)], deed := setsCapability "Control plane CIoT 5GS optimization", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesCiot.watch : Watch capabilitiesCiot where read := fun es => onlyAbout (capabilitiesCiotCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesSlicesCases : List StepCase :=
  [([], [onlyPeriodic], [setsCapability "ER-NSSAI"]),
   ([supports "network slice-specific authentication and authorization"], [onlyPeriodic], [setsCapability "NSSAA"]),
   ([supportsReplacement], [onlyPeriodic], [setsCapability "NSR"]),
   ([supportsNssrg], [onlyPeriodic], [setsCapability "NSSRG"]),
   ([supportsNsag], [onlyPeriodic], [setsCapability "NSAG"]),
   ([supports "sending of REGISTRATION COMPLETE for the NSAG information IE"], [onlyPeriodic], [setsCapability "RCMAN"]),
   ([supportsPartialSlice], [onlyPeriodic], [setsCapability "PNS"]),
   ([supportsUsageControl], [onlyPeriodic], [setsCapability "NSUC"]),
   ([supportsTimeValidity], [onlyPeriodic], [setsCapability "TempNS"]),
   ([supportsLocationValidity], [onlyPeriodic], [setsCapability "SLVI"]),
   ([supportsLadnPerSlice], [onlyPeriodic], [setsCapability "LADN-DS"]),
   ([supports "slice-based N3IWF selection"], [onlyPeriodic], [setsCapability "SBNS"]),
   ([supports "slice-based TNGF selection"], [onlyPeriodic], [setsCapability "SBTS"])]

/-- The UE always sets the ER-NSSAI bit, and the bit of each slicing feature that it supports: NSSAA, slice replacement, NSSRG, NSAG and its acknowledgement by REGISTRATION COMPLETE, partial network slice, slice usage control, time validity and location validity of S-NSSAIs, LADN per DNN and S-NSSAI, slice-based selection of the N3IWF and of the TNGF. -/
abbrev capabilitiesSlices : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesSlicesCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false)], deed := setsCapability "ER-NSSAI", done := true }
  broken := { facts := [(onlyPeriodic, false)], deed := setsCapability "ER-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesSlices.watch : Watch capabilitiesSlices where read := fun es => onlyAbout (capabilitiesSlicesCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesNetworksCases : List StepCase :=
  [([supportsCag], [onlyPeriodic], [setsCapability "CAG"]),
   ([supportsExtendedCagList], [onlyPeriodic], [setsCapability "Ex-CAG"]),
   ([supports "enhanced CAG information"], [onlyPeriodic], [setsCapability "ECI"]),
   ([supportsMint], [onlyPeriodic], [setsCapability "MINT"]),
   ([supportsMintEps], [onlyPeriodic], [setsCapability "MINT-EPS"]),
   ([supportsEquivalentSnpns], [onlyPeriodic], [setsCapability "ESI"]),
   ([supports "unavailability period"], [onlyPeriodic], [setsCapability "UN-PER"]),
   ([supportsRanTiming], [onlyPeriodic], [setsCapability "RANtiming"]),
   ([supportsMpsUpdate], [onlyPeriodic], [setsCapability "MPSIU"]),
   ([supportsMcsUpdate], [onlyPeriodic], [setsCapability "MCSIU"]),
   ([supportsHpaep], [onlyPeriodic], [setsCapability "OPHPAE"]),
   ([supportsUtilizationControl], [overNon3gppNow, onlyPeriodic], [setsCapability "ATUC"]),
   ([supports "operator controlled lower selection-priority PLMN selector with access technology", supports "selected features that are normally applied in the satellite access"], [onlyPeriodic], [setsCapability "NonSATLSP"])]

/-- The UE sets the bit of each feature of network selection and access that it supports: CAG, extended CAG information list, enhanced CAG information, MINT, MINT-EPS, equivalent SNPNs, unavailability period, reconnection after a change of RAN timing synchronization status, update of the MPS and of the MCS indicator by configuration update, HPAEOP; over 3GPP access, access technology utilization control; and NonSATLSP if it supports both the operator controlled lower selection-priority PLMN list and the selected satellite features. -/
abbrev capabilitiesNetworks : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesNetworksCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supportsCag, true)], deed := setsCapability "CAG", done := true }
  broken := { facts := [(onlyPeriodic, false), (supportsCag, true)], deed := setsCapability "CAG", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesNetworks.watch : Watch capabilitiesNetworks where read := fun es => onlyAbout (capabilitiesNetworksCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitySorSnpnCases : List StepCase :=
  [([supportsCredentialsHolder, inHomeNetwork], [onlyPeriodic], [setsCapability "SSNPNSI"]),
   ([supportsCredentialsHolder, inForeignSnpn, supportsEquivalentSnpns], [onlyPeriodic], [setsCapability "SSNPNSI"])]

/-- A UE that supports access to an SNPN using credentials from a credentials holder sets the SSNPNSI bit in its HPLMN, an EHPLMN or its subscribed SNPN, and in a non-subscribed SNPN if it supports equivalent SNPNs. -/
abbrev capabilitySorSnpn : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitySorSnpnCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supportsCredentialsHolder, true), (inHomeNetwork, true)], deed := setsCapability "SSNPNSI", done := true }
  broken := { facts := [(onlyPeriodic, false), (supportsCredentialsHolder, true), (inHomeNetwork, true)], deed := setsCapability "SSNPNSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitySorSnpn.watch : Watch capabilitySorSnpn where read := fun es => onlyAbout (capabilitySorSnpnCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesPagingAssistanceCases : List StepCase :=
  [([supportsWus], [onlyPeriodic], [setsCapability "WUSA"]),
   ([supportsPeips], [registersForEmergency, forUpdate], [setsCapability "NR-PSSI"]),
   ([supportsLpWusps], [onlyPeriodic], [setsCapability "LP-WUSPSAI-SI"]),
   ([supportsLpWusDisabling], [onlyPeriodic], [setsCapability "LWD"]),
   ([supports "sending of REGISTRATION COMPLETE for the negotiated PEIPS assistance information"], [onlyPeriodic], [setsCapability "RCMP"]),
   ([forUpdate, supportsPeips], [onlyPeriodic, registeredForEmergency, hasEmergencySession], [setsCapability "NR-PSSI"])]

/-- The UE sets the WUSA bit if it supports WUS assistance information, the NR-PSSI bit if it supports PEIPS assistance information and the registration is not an emergency one, the LP-WUSPSAI-SI bit for LP-WUSPS assistance information, the LWD bit for LP-WUS disabling, and the RCMP bit if it supports the acknowledgement of the negotiated PEIPS assistance information by REGISTRATION COMPLETE. -/
abbrev capabilitiesPagingAssistance : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesPagingAssistanceCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supportsWus, true)], deed := setsCapability "WUSA", done := true }
  broken := { facts := [(onlyPeriodic, false), (supportsWus, true)], deed := setsCapability "WUSA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesPagingAssistance.watch : Watch capabilitiesPagingAssistance where read := fun es => onlyAbout (capabilitiesPagingAssistanceCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesV2xA2xCases : List StepCase :=
  [([supports "V2X over Uu"], [onlyPeriodic, disasterUpdate], [setsCapability "V2X-Uu"]),
   ([supports "V2X communication over E-UTRA-PC5"], [onlyPeriodic, disasterUpdate], [setsCapability "V2XCEPC5"]),
   ([supports "V2X communication over NR-PC5"], [onlyPeriodic, disasterUpdate], [setsCapability "V2XCNPC5"]),
   ([supportsUas], [onlyPeriodic], [setsCapability "UAS"]),
   ([supports "A2X over E-UTRA-PC5"], [onlyPeriodic], [setsCapability "A2XEPC5"]),
   ([supports "A2X over NR-PC5"], [onlyPeriodic], [setsCapability "A2XNPC5"]),
   ([supports "A2X over Uu"], [onlyPeriodic], [setsCapability "A2X-Uu"])]

/-- The UE sets the bit of each V2X, UAS and A2X feature that it supports: V2X over Uu, over E-UTRA-PC5 and over NR-PC5; UAS services; A2X over E-UTRA-PC5, over NR-PC5 and over Uu. -/
abbrev capabilitiesV2xA2x : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesV2xA2xCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (disasterUpdate, false), (supports "V2X over Uu", true)], deed := setsCapability "V2X-Uu", done := true }
  broken := { facts := [(onlyPeriodic, false), (disasterUpdate, false), (supports "V2X over Uu", true)], deed := setsCapability "V2X-Uu", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesV2xA2x.watch : Watch capabilitiesV2xA2x where read := fun es => onlyAbout (capabilitiesV2xA2xCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesProseCases : List StepCase :=
  [([supports "5G ProSe direct discovery"], [onlyPeriodic], [setsCapability "5G ProSe-dd"]),
   ([supports "5G ProSe direct communication"], [onlyPeriodic], [setsCapability "5G ProSe-dc"]),
   ([supports "acting as 5G ProSe layer-2 UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2relay"]),
   ([supports "acting as 5G ProSe layer-3 UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3relay"]),
   ([supports "acting as 5G ProSe layer-2 UE-to-network remote UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2rmt"]),
   ([supports "acting as 5G ProSe layer-3 UE-to-network remote UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3rmt"]),
   ([supports "acting as 5G ProSe layer-2 UE-to-UE relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2U2U relay"]),
   ([supports "acting as 5G ProSe layer-3 UE-to-UE relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3U2U relay"]),
   ([supports "acting as 5G ProSe layer-2 end UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2end"]),
   ([supports "acting as 5G ProSe layer-3 end UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3end"])]

/-- The UE sets the bit of each 5G ProSe feature that it supports: direct discovery and direct communication, and acting as layer-2 or layer-3 UE-to-network relay UE, UE-to-network remote UE, UE-to-UE relay UE or end UE. -/
abbrev capabilitiesProse : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesProseCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supports "5G ProSe direct discovery", true)], deed := setsCapability "5G ProSe-dd", done := true }
  broken := { facts := [(onlyPeriodic, false), (supports "5G ProSe direct discovery", true)], deed := setsCapability "5G ProSe-dd", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesProse.watch : Watch capabilitiesProse where read := fun es => onlyAbout (capabilitiesProseCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesMultiHopCases : List StepCase :=
  [([supports "acting as 5G ProSe multi-hop layer-3 UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3relay", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe multi-hop layer-3 UE-to-network remote UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3rmt", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe multi-hop layer-2 UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2relay", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe multi-hop layer-2 UE-to-network remote UE"], [onlyPeriodic], [setsCapability "5G ProSe-l2rmt", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe multi-hop layer-3 UE-to-UE relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3U2U relay", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe multi-hop layer-3 end UE"], [onlyPeriodic], [setsCapability "5G ProSe-l3end", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe layer-3 intermediate UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-L3IMrelay", setsCapability "5G ProSe-MCI"]),
   ([supports "acting as 5G ProSe layer-2 intermediate UE-to-network relay UE"], [onlyPeriodic], [setsCapability "5G ProSe-L2IMrelay", setsCapability "5G ProSe-MCI"])]

/-- For each multi-hop 5G ProSe role that it supports, the UE sets the bit of the single-hop role and the 5G ProSe-MCI bit; an intermediate UE-to-network relay UE of layer 3 or 2 sets the bit of its own role and the 5G ProSe-MCI bit. -/
abbrev capabilitiesMultiHop : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesMultiHopCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (supports "acting as 5G ProSe multi-hop layer-3 UE-to-network relay UE", true)], deed := setsCapability "5G ProSe-l3relay", done := true }
  broken := { facts := [(onlyPeriodic, false), (supports "acting as 5G ProSe multi-hop layer-3 UE-to-network relay UE", true)], deed := setsCapability "5G ProSe-l3relay", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesMultiHop.watch : Watch capabilitiesMultiHop where read := fun es => onlyAbout (capabilitiesMultiHopCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def capabilitiesMusimCases : List StepCase :=
  [([musimUe, supports "N1 NAS signalling connection release"], [onlyPeriodic], [setsCapability "N1 NAS signalling connection release"]),
   ([musimUe, supportsVoiceIndication], [onlyPeriodic], [setsCapability "paging indication for voice services"]),
   ([musimUe, supports "reject paging request"], [onlyPeriodic], [setsCapability "reject paging request"]),
   ([musimUe, supportsPagingRestriction, saysRejectPaging], [onlyPeriodic], [setsCapability "paging restriction"]),
   ([musimUe, supportsPagingRestriction, saysN1Release], [onlyPeriodic], [setsCapability "paging restriction"])]

/-- A MUSIM UE sets the bits of the N1 NAS signalling connection release, of the paging indication for voice services and of the reject paging request if it supports them; and that of the paging restriction if it supports it and sets that of the release, that of the reject paging request, or both. -/
abbrev capabilitiesMusim : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesMusimCases
  demands x := x.done = true
  respected := { facts := [(onlyPeriodic, false), (musimUe, true), (supports "N1 NAS signalling connection release", true)], deed := setsCapability "N1 NAS signalling connection release", done := true }
  broken := { facts := [(onlyPeriodic, false), (musimUe, true), (supports "N1 NAS signalling connection release", true)], deed := setsCapability "N1 NAS signalling connection release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesMusim.watch : Watch capabilitiesMusim where read := fun es => onlyAbout (capabilitiesMusimCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def musimOnlyWhatItSupportsCases : List StepCase :=
  [([musimUe], [supports "N1 NAS signalling connection release", onlyPeriodic], [setsCapability "N1 NAS signalling connection release"]),
   ([musimUe], [supportsVoiceIndication, onlyPeriodic], [setsCapability "paging indication for voice services"]),
   ([musimUe], [supports "reject paging request", onlyPeriodic], [setsCapability "reject paging request"]),
   ([musimUe], [supportsPagingRestriction, onlyPeriodic], [setsCapability "paging restriction"]),
   ([musimUe], [saysRejectPaging, saysN1Release, onlyPeriodic], [setsCapability "paging restriction"])]

/-- A MUSIM UE does not set these bits: not that of a feature that it does not support, nor that of the paging restriction when it sets neither that of the release nor that of the reject paging request. -/
abbrev musimOnlyWhatItSupports : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase musimOnlyWhatItSupportsCases
  demands x := x.done = false
  respected := { facts := [(onlyPeriodic, false), (musimUe, true), (supports "N1 NAS signalling connection release", false)], deed := setsCapability "N1 NAS signalling connection release", done := false }
  broken := { facts := [(onlyPeriodic, false), (musimUe, true), (supports "N1 NAS signalling connection release", false)], deed := setsCapability "N1 NAS signalling connection release", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def musimOnlyWhatItSupports.watch : Watch musimOnlyWhatItSupports where read := fun es => onlyAbout (musimOnlyWhatItSupportsCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

def mayStartCommonProceduresCases : List StepCase :=
  [([], [], [startsCommonProcedures])]

/-- Depending on what the REGISTRATION REQUEST says, the network may initiate 5GMM common procedures during the registration: identification, authentication, security procedures. -/
abbrev mayStartCommonProcedures : Rule (Step considersCommonProcedures) where
  sources := [⟨"24.501", "5.5.1.2.3"⟩, ⟨"24.501", "5.5.1.3.3"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayStartCommonProceduresCases
  demands x := x.done = true
  respected := { facts := [], deed := startsCommonProcedures, done := true }
  broken := { facts := [], deed := startsCommonProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartCommonProcedures.watch : Watch mayStartCommonProcedures where read := fun es => onlyAbout (mayStartCommonProceduresCases.flatMap (·.2.2)) (networkSteps considersCommonProcedures .whole es)

def bothControlsInRegistrationCases : List StepCase :=
  [([needsTwoSecurityControls], [forUpdate], [controlsWithinRegistration])]

/-- When two security mode control procedures are needed, one to get the entire unciphered REGISTRATION REQUEST and one for the selected EPS NAS security algorithms, both should be part of the ongoing registration. -/
abbrev bothControlsInRegistration : Rule (Step considersCommonProcedures) where
  sources := [⟨"24.501", "5.5.1.2.3"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase bothControlsInRegistrationCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (needsTwoSecurityControls, true)], deed := controlsWithinRegistration, done := true }
  broken := { facts := [(forUpdate, false), (needsTwoSecurityControls, true)], deed := controlsWithinRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothControlsInRegistration.watch : Watch bothControlsInRegistration where read := fun es => onlyAbout (bothControlsInRegistrationCases.flatMap (·.2.2)) (networkSteps considersCommonProcedures .whole es)

def maySkipAuthenticationCases : List StepCase :=
  [([emergencyWithoutAuthentication], [forUpdate], [skipsToSecurityControl])]

/-- For a registration of type emergency registration, an AMF configured to support unauthenticated SUCIs may skip the authentication, even without a 5G NAS security context, and go straight to the security mode control. -/
abbrev maySkipAuthentication : Rule (Step considersCommonProcedures) where
  sources := [⟨"24.501", "5.5.1.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase maySkipAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (emergencyWithoutAuthentication, true)], deed := skipsToSecurityControl, done := true }
  broken := { facts := [(forUpdate, false), (emergencyWithoutAuthentication, true)], deed := skipsToSecurityControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySkipAuthentication.watch : Watch maySkipAuthentication where read := fun es => onlyAbout (maySkipAuthenticationCases.flatMap (·.2.2)) (networkSteps considersCommonProcedures .whole es)

def capabilitiesWithheldCases : List StepCase :=
  [([registersForEmergency], [forUpdate], [setsCapability "NR-PSSI"]),
   ([overNon3gppNow], [forUpdate], [setsCapability "ATUC"])]

/-- In the REGISTRATION REQUEST of an initial registration, the UE does not set the NR-PSSI bit when it registers for emergency services, nor the ATUC bit when it sends the request over non-3GPP access. -/
abbrev capabilitiesWithheld : Rule (Step fillsInitialCapability) where
  sources := [⟨"24.501", "5.5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesWithheldCases
  demands x := x.done = false
  respected := { facts := [(registersForEmergency, true), (forUpdate, false)], deed := setsCapability "NR-PSSI", done := false }
  broken := { facts := [(registersForEmergency, true), (forUpdate, false)], deed := setsCapability "NR-PSSI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesWithheld.watch : Watch capabilitiesWithheld where read := fun es => onlyAbout (capabilitiesWithheldCases.flatMap (·.2.2)) (ueSteps fillsInitialCapability .whole es)

end FiveG.Nas
