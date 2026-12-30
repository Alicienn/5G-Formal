import FiveG.Nas.Registration.Capabilities
import FiveG.Nas.Story

/-! The subjects of: the capabilities in the REGISTRATION REQUEST of an initial registration, and the common procedures that the network initiates (24.501 5.5.1.2.2, 5.5.1.2.3) -/
namespace FiveG.Nas

def regCapabilities0p0Scenario : List Event :=
  story 1000 "Capab0p0r0c0" (know [isUe, supports "LTE positioning protocol in N1 mode"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LPP"] ++ ends)
  ++ story 1100 "Capab0p0r0c1" (know [isUe, supports "location services notification mechanisms in N1 mode"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G-LCS"] ++ ends)
  ++ story 1200 "Capab0p0r0c2" (know [isUe, supports "user plane positioning using LCS-UPP"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LCS-UPP"] ++ ends)
  ++ story 1300 "Capab0p0r0c3" (know [isUe, supports "multiple LCS secured user plane connections"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "MLCSUP", setsCapability "LCS-UPP"] ++ ends)
  ++ story 1400 "Capab0p0r0c4" (know [isUe, supports "user plane positioning using SUPL"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SUPL"] ++ ends)
  ++ story 1500 "Capab0p0r0c5" (know [isUe, supports "location service continuity between 5GS and EPS for deferred location"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LCSCDL"] ++ ends)
  ++ story 1600 "Capab0p0r0c6" (know [isUe, supports "network verified UE location over satellite NG-RAN"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NVL-SATNR"] ++ ends)
  ++ story 1700 "Capab0p0r0c7" (know [isUe, supports "ExtendedFacility IE for 5G LCS"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "EF5L"] ++ ends)
  ++ story 1800 "Capab0p0r0c8" (know [isUe, supports "event notification"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "EventNotification"] ++ ends)
  ++ story 1900 "Capab0p0r1c0" (know [isUe, rangesWithPc5, supports "ranging and sidelink positioning as target UE or SL reference UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RSLP"] ++ ends)
  ++ story 2000 "Capab0p0r1c1" (know [isUe, rangesWithPc5, supports "ranging and sidelink positioning as located UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RSLPL"] ++ ends)
  ++ story 2100 "Capab0p0r1c2" (know [isUe, rangesWithPc5, supports "ranging and sidelink positioning as SL positioning server UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RSLPS"] ++ ends)
  ++ story 2200 "Capab0p0r1c3" (know [isUe, rangesWithPc5, supports "ranging and sidelink positioning with V2X capable UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RSLPVU"] ++ ends)
  ++ story 2300 "Capab0p0r1c4" (know [isUe, rangesWithPc5, supports "ranging and sidelink positioning with 5G ProSe capable UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RSLPPU"] ++ ends)
  ++ story 2400 "Capab0p0r2c0" (know [isUe, nbN1] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "Control plane CIoT 5GS optimization"] ++ ends)
  ++ story 2500 "Capab0p0r2c1" (know [isUe, supports "NB-S1 mode"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "Control plane CIoT EPS optimization, in the S1 UE network capability IE"] ++ ends)
  ++ story 2600 "Capab0p0r2c2" (know [isUe, supports "N3 data transfer and multiple user-plane resources in NB-N1 mode"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "Multiple user-plane resources support"] ++ ends)
  ++ story 2700 "Capab0p0r2c3" (know [isUe, supportsServiceGap] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SGC"] ++ ends)
  ++ story 2800 "Capab0p0r2c4" (know [isUe, supports "restriction on use of enhanced coverage"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RestrictEC"] ++ ends)

def regCapabilities0p0Subject : Subject where
  title := "The capabilities that the UE indicates, part 1"
  members := [⟨capabilitiesPositioning.watch⟩, ⟨capabilitiesRanging.watch⟩, ⟨capabilitiesCiot.watch⟩]
  scenario := regCapabilities0p0Scenario
  together := Or.inr (by decide +kernel)

def regCapabilities0p1Scenario : List Event :=
  story 1000 "Capab0p1r0c0" (know [isUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "ER-NSSAI"] ++ ends)
  ++ story 1100 "Capab0p1r0c1" (know [isUe, supports "network slice-specific authentication and authorization"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NSSAA"] ++ ends)
  ++ story 1200 "Capab0p1r0c2" (know [isUe, supportsReplacement] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NSR"] ++ ends)
  ++ story 1300 "Capab0p1r0c3" (know [isUe, supportsNssrg] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NSSRG"] ++ ends)
  ++ story 1400 "Capab0p1r0c4" (know [isUe, supportsNsag] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NSAG"] ++ ends)
  ++ story 1500 "Capab0p1r0c5" (know [isUe, supports "sending of REGISTRATION COMPLETE for the NSAG information IE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RCMAN"] ++ ends)
  ++ story 1600 "Capab0p1r0c6" (know [isUe, supportsPartialSlice] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "PNS"] ++ ends)
  ++ story 1700 "Capab0p1r0c7" (know [isUe, supportsUsageControl] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NSUC"] ++ ends)
  ++ story 1800 "Capab0p1r0c8" (know [isUe, supportsTimeValidity] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "TempNS"] ++ ends)
  ++ story 1900 "Capab0p1r0c9" (know [isUe, supportsLocationValidity] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SLVI"] ++ ends)
  ++ story 2000 "Capab0p1r0c10" (know [isUe, supportsLadnPerSlice] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LADN-DS"] ++ ends)
  ++ story 2100 "Capab0p1r0c11" (know [isUe, supports "slice-based N3IWF selection"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SBNS"] ++ ends)
  ++ story 2200 "Capab0p1r0c12" (know [isUe, supports "slice-based TNGF selection"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SBTS"] ++ ends)
  ++ story 2300 "Capab0p1r1c0" (know [isUe, supportsCag] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "CAG"] ++ ends)
  ++ story 2400 "Capab0p1r1c1" (know [isUe, supportsExtendedCagList] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "Ex-CAG"] ++ ends)
  ++ story 2500 "Capab0p1r1c2" (know [isUe, supports "enhanced CAG information"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "ECI"] ++ ends)
  ++ story 2600 "Capab0p1r1c3" (know [isUe, supportsMint] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "MINT"] ++ ends)
  ++ story 2700 "Capab0p1r1c4" (know [isUe, supportsMintEps] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "MINT-EPS"] ++ ends)
  ++ story 2800 "Capab0p1r1c5" (know [isUe, supportsEquivalentSnpns] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "ESI"] ++ ends)
  ++ story 2900 "Capab0p1r1c6" (know [isUe, supports "unavailability period"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "UN-PER"] ++ ends)
  ++ story 3000 "Capab0p1r1c7" (know [isUe, supportsRanTiming] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RANtiming"] ++ ends)
  ++ story 3100 "Capab0p1r1c8" (know [isUe, supportsMpsUpdate] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "MPSIU"] ++ ends)
  ++ story 3200 "Capab0p1r1c9" (know [isUe, supportsMcsUpdate] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "MCSIU"] ++ ends)
  ++ story 3300 "Capab0p1r1c10" (know [isUe, supportsHpaep] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "OPHPAE"] ++ ends)
  ++ story 3400 "Capab0p1r1c11" (know [isUe, supportsUtilizationControl] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, overNon3gppNow] ++ on fillsInitialCapability [setsCapability "ATUC"] ++ ends)
  ++ story 3500 "Capab0p1r1c12" (know [isUe, supports "operator controlled lower selection-priority PLMN selector with access technology", supports "selected features that are normally applied in the satellite access"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "NonSATLSP"] ++ ends)
  ++ story 3600 "Capab0p1r2c0" (know [isUe, supportsCredentialsHolder, inHomeNetwork] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SSNPNSI"] ++ ends)
  ++ story 3700 "Capab0p1r2c1" (know [isUe, supportsCredentialsHolder, inForeignSnpn, supportsEquivalentSnpns] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "SSNPNSI"] ++ ends)

def regCapabilities0p1Subject : Subject where
  title := "The capabilities that the UE indicates, part 2"
  members := [⟨capabilitiesSlices.watch⟩, ⟨capabilitiesNetworks.watch⟩, ⟨capabilitySorSnpn.watch⟩]
  scenario := regCapabilities0p1Scenario
  together := Or.inr (by decide +kernel)

def regCapabilities0p2Scenario : List Event :=
  story 1000 "Capab0p2r0c0" (know [isUe, supportsWus] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "WUSA"] ++ ends)
  ++ story 1100 "Capab0p2r0c1" (know [isUe, supportsPeips] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, registersForEmergency] ++ on fillsInitialCapability [setsCapability "NR-PSSI"] ++ ends)
  ++ story 1200 "Capab0p2r0c2" (know [isUe, supportsLpWusps] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LP-WUSPSAI-SI"] ++ ends)
  ++ story 1300 "Capab0p2r0c3" (know [isUe, supportsLpWusDisabling] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "LWD"] ++ ends)
  ++ story 1400 "Capab0p2r0c4" (know [isUe, supports "sending of REGISTRATION COMPLETE for the negotiated PEIPS assistance information"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "RCMP"] ++ ends)
  ++ story 1500 "Capab0p2r1c0" (know [isUe, supports "V2X over Uu"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "V2X-Uu"] ++ ends)
  ++ story 1600 "Capab0p2r1c1" (know [isUe, supports "V2X communication over E-UTRA-PC5"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "V2XCEPC5"] ++ ends)
  ++ story 1700 "Capab0p2r1c2" (know [isUe, supports "V2X communication over NR-PC5"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "V2XCNPC5"] ++ ends)
  ++ story 1800 "Capab0p2r1c3" (know [isUe, supportsUas] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "UAS"] ++ ends)
  ++ story 1900 "Capab0p2r1c4" (know [isUe, supports "A2X over E-UTRA-PC5"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "A2XEPC5"] ++ ends)
  ++ story 2000 "Capab0p2r1c5" (know [isUe, supports "A2X over NR-PC5"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "A2XNPC5"] ++ ends)
  ++ story 2100 "Capab0p2r1c6" (know [isUe, supports "A2X over Uu"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "A2X-Uu"] ++ ends)
  ++ story 2200 "Capab0p2r2c0" (know [isUe, supports "5G ProSe direct discovery"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-dd"] ++ ends)
  ++ story 2300 "Capab0p2r2c1" (know [isUe, supports "5G ProSe direct communication"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-dc"] ++ ends)
  ++ story 2400 "Capab0p2r2c2" (know [isUe, supports "acting as 5G ProSe layer-2 UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2relay"] ++ ends)
  ++ story 2500 "Capab0p2r2c3" (know [isUe, supports "acting as 5G ProSe layer-3 UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3relay"] ++ ends)
  ++ story 2600 "Capab0p2r2c4" (know [isUe, supports "acting as 5G ProSe layer-2 UE-to-network remote UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2rmt"] ++ ends)
  ++ story 2700 "Capab0p2r2c5" (know [isUe, supports "acting as 5G ProSe layer-3 UE-to-network remote UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3rmt"] ++ ends)
  ++ story 2800 "Capab0p2r2c6" (know [isUe, supports "acting as 5G ProSe layer-2 UE-to-UE relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2U2U relay"] ++ ends)
  ++ story 2900 "Capab0p2r2c7" (know [isUe, supports "acting as 5G ProSe layer-3 UE-to-UE relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3U2U relay"] ++ ends)
  ++ story 3000 "Capab0p2r2c8" (know [isUe, supports "acting as 5G ProSe layer-2 end UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2end"] ++ ends)
  ++ story 3100 "Capab0p2r2c9" (know [isUe, supports "acting as 5G ProSe layer-3 end UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3end"] ++ ends)
  ++ story 3200 "Capab0p2r3c0" (know [isUe, supports "acting as 5G ProSe multi-hop layer-3 UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3relay", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3300 "Capab0p2r3c1" (know [isUe, supports "acting as 5G ProSe multi-hop layer-3 UE-to-network remote UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3rmt", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3400 "Capab0p2r3c2" (know [isUe, supports "acting as 5G ProSe multi-hop layer-2 UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2relay", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3500 "Capab0p2r3c3" (know [isUe, supports "acting as 5G ProSe multi-hop layer-2 UE-to-network remote UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l2rmt", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3600 "Capab0p2r3c4" (know [isUe, supports "acting as 5G ProSe multi-hop layer-3 UE-to-UE relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3U2U relay", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3700 "Capab0p2r3c5" (know [isUe, supports "acting as 5G ProSe multi-hop layer-3 end UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-l3end", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3800 "Capab0p2r3c6" (know [isUe, supports "acting as 5G ProSe layer-3 intermediate UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-L3IMrelay", setsCapability "5G ProSe-MCI"] ++ ends)
  ++ story 3900 "Capab0p2r3c7" (know [isUe, supports "acting as 5G ProSe layer-2 intermediate UE-to-network relay UE"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "5G ProSe-L2IMrelay", setsCapability "5G ProSe-MCI"] ++ ends)

def regCapabilities0p2Subject : Subject where
  title := "The capabilities that the UE indicates, part 3"
  members := [⟨capabilitiesPagingAssistance.watch⟩, ⟨capabilitiesV2xA2x.watch⟩, ⟨capabilitiesProse.watch⟩, ⟨capabilitiesMultiHop.watch⟩]
  scenario := regCapabilities0p2Scenario
  together := Or.inr (by decide +kernel)

def regCapabilities0p3Scenario : List Event :=
  story 1000 "Capab0p3r0c0" (know [isUe, musimUe, supports "N1 NAS signalling connection release"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "N1 NAS signalling connection release"] ++ ends)
  ++ story 1100 "Capab0p3r0c1" (know [isUe, musimUe, supportsVoiceIndication] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "paging indication for voice services"] ++ ends)
  ++ story 1200 "Capab0p3r0c2" (know [isUe, musimUe, supports "reject paging request"] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "reject paging request"] ++ ends)
  ++ story 1300 "Capab0p3r0c3" (know [isUe, musimUe, supportsPagingRestriction, saysRejectPaging] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "paging restriction"] ++ ends)
  ++ story 1400 "Capab0p3r0c4" (know [isUe, musimUe, supportsPagingRestriction, saysN1Release] ++ lack [forUpdate, onlyPeriodic, disasterUpdate] ++ on fillsInitialCapability [setsCapability "paging restriction"] ++ ends)
  ++ story 1500 "Capab0p3r1c0" (know [isUe, musimUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, supports "N1 NAS signalling connection release"] ++ on fillsInitialCapability [] [setsCapability "N1 NAS signalling connection release"] ++ ends)
  ++ story 1600 "Capab0p3r1c1" (know [isUe, musimUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, supportsVoiceIndication] ++ on fillsInitialCapability [] [setsCapability "paging indication for voice services"] ++ ends)
  ++ story 1700 "Capab0p3r1c2" (know [isUe, musimUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, supports "reject paging request"] ++ on fillsInitialCapability [] [setsCapability "reject paging request"] ++ ends)
  ++ story 1800 "Capab0p3r1c3" (know [isUe, musimUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, supportsPagingRestriction] ++ on fillsInitialCapability [] [setsCapability "paging restriction"] ++ ends)
  ++ story 1900 "Capab0p3r1c4" (know [isUe, musimUe] ++ lack [forUpdate, onlyPeriodic, disasterUpdate, saysRejectPaging, saysN1Release] ++ on fillsInitialCapability [] [setsCapability "paging restriction"] ++ ends)
  ++ story 3000 "Capab0p3r2c0" (know [isUe, registersForEmergency] ++ lack [forUpdate] ++ on fillsInitialCapability [] [setsCapability "NR-PSSI"] ++ ends)
  ++ story 3100 "Capab0p3r2c1" (know [isUe, overNon3gppNow] ++ lack [forUpdate] ++ on fillsInitialCapability [] [setsCapability "ATUC"] ++ ends)

def regCapabilities0p3Subject : Subject where
  title := "The capabilities that the UE indicates, part 4"
  members := [⟨capabilitiesMusim.watch⟩, ⟨musimOnlyWhatItSupports.watch⟩, ⟨capabilitiesWithheld.watch⟩]
  scenario := regCapabilities0p3Scenario
  together := Or.inr (by decide +kernel)

def regCapabilities1Scenario : List Event :=
  story 1000 "Capab1p0r0c0" (know [isNetwork] ++ lack [forUpdate] ++ on considersCommonProcedures [startsCommonProcedures] ++ ends)
  ++ story 1100 "Capab1p0r1c0" (know [isNetwork, needsTwoSecurityControls] ++ lack [forUpdate] ++ on considersCommonProcedures [controlsWithinRegistration] ++ ends)
  ++ story 1200 "Capab1p0r2c0" (know [isNetwork, emergencyWithoutAuthentication] ++ lack [forUpdate] ++ on considersCommonProcedures [skipsToSecurityControl] ++ ends)

def regCapabilities1Subject : Subject where
  title := "The common procedures during a registration"
  members := [⟨mayStartCommonProcedures.watch⟩, ⟨bothControlsInRegistration.watch⟩, ⟨maySkipAuthentication.watch⟩]
  scenario := regCapabilities1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
