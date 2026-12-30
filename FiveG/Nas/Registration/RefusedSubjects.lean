import FiveG.Nas.Registration.Refused
import FiveG.Nas.Story

/-! The subjects of: what the UE does after the REGISTRATION REJECT of an initial registration, where no other message with the same cause asks for the same (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.6A) -/
namespace FiveG.Nas

def regRefused0p0Scenario : List Event :=
  story 1000 "Refus0p0r0c0" (know [isUe, causeIs 76] ++ lack [withIntegrity] ++ on getsInitialReject [discardsRegistrationReject] ++ ends)
  ++ story 1100 "Refus0p0r0c1" (know [isUe, causeIs 78] ++ lack [withIntegrity] ++ on getsInitialReject [discardsRegistrationReject] ++ ends)
  ++ story 1200 "Refus0p0r0c2" (know [isUe, causeIs 81] ++ lack [withIntegrity] ++ on getsInitialReject [discardsRegistrationReject] ++ ends)
  ++ story 1300 "Refus0p0r0c3" (know [isUe, causeIs 82] ++ lack [withIntegrity] ++ on getsInitialReject [discardsRegistrationReject] ++ ends)
  ++ story 1400 "Refus0p0r0c4" (know [isUe, causeIs 62] ++ lack [withIntegrity] ++ on getsInitialReject [treatsAsUnprotected62] ++ ends)

def regRefused0p0Subject : Subject where
  title := "How the UE treats a REGISTRATION REJECT by its cause and its protection, part 1"
  members := [⟨discardsUnprotectedReject.watch⟩]
  scenario := regRefused0p0Scenario
  together := Or.inr (by decide +kernel)

def regRefused0p1Scenario : List Event :=
  story 1000 "Refus0p1r0c0" (know [isUe, causeIs 11, snpnCell, snpnMode] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1100 "Refus0p1r0c1" (know [isUe, causeIs 31, snpnCell, snpnMode] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1200 "Refus0p1r0c2" (know [isUe, causeIs 73, snpnCell, snpnMode] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1300 "Refus0p1r0c3" (know [isUe, causeIs 80, snpnCell, snpnMode] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1400 "Refus0p1r0c4" (know [isUe, causeIs 76, snpnCell, snpnMode, withIntegrity] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1500 "Refus0p1r0c5" (know [isUe, causeIs 15, over .non] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1600 "Refus0p1r0c6" (know [isUe, causeIs 31, over .non] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1700 "Refus0p1r0c7" (know [isUe, causeIs 36, over .non] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1800 "Refus0p1r0c8" (know [isUe, causeIs 80, over .non] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 1900 "Refus0p1r0c9" (know [isUe, causeIs 76, over .non, withIntegrity] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2000 "Refus0p1r0c10" (know [isUe, causeIs 72, over .gpp] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2100 "Refus0p1r0c11" (know [isUe, causeIs 74] ++ lack [snpnCell] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2200 "Refus0p1r0c12" (know [isUe, causeIs 75] ++ lack [snpnCell] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2300 "Refus0p1r0c13" (know [isUe, causeIs 75] ++ lack [uniqueSnpnIdentity] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2400 "Refus0p1r0c14" (know [isUe, causeIs 31] ++ lack [askedCiotAndS1] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2500 "Refus0p1r0c15" (know [isUe, causeIs 36] ++ lack [iabNode] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2600 "Refus0p1r0c16" (know [isUe, causeIs 10] ++ lack [actsForAun3] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2700 "Refus0p1r0c17" (know [isUe, causeIs 10] ++ lack [registersOverWireline] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2800 "Refus0p1r0c18" (know [isUe, causeIs 77] ++ lack [registersOverWireline] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 2900 "Refus0p1r0c19" (know [isUe, causeIs 77, actsForFnBrg] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3000 "Refus0p1r0c20" (know [isUe, causeIs 78, withIntegrity] ++ lack [satelliteCombination] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3100 "Refus0p1r0c21" (know [isUe, causeIs 79] ++ lack [registrationRequestHad "the CAA-level UAV ID"] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3200 "Refus0p1r0c22" (know [isUe, causeIs 80] ++ lack [registeredForDisasterNow] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3300 "Refus0p1r0c23" (know [isUe, causeIs 81, withIntegrity] ++ lack [usesN3iwf] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3400 "Refus0p1r0c24" (know [isUe, causeIs 81, withIntegrity] ++ lack [registrationRequestHad "support of slice-based N3IWF selection"] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3500 "Refus0p1r0c25" (know [isUe, causeIs 82, withIntegrity] ++ lack [usesTngf] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3600 "Refus0p1r0c26" (know [isUe, causeIs 82, withIntegrity] ++ lack [registrationRequestHad "support of slice-based TNGF selection"] ++ on getsInitialReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3700 "Refus0p1r1c0" (know [isUe] ++ lack [t3346InReject] ++ on getsCongestionReject [takesRejectAsAbnormalCase] ++ ends)
  ++ story 3800 "Refus0p1r2c0" (know [isUe, t3346InReject] ++ on getsCongestionReject [] [takesRejectAsAbnormalCase] ++ ends)

def regRefused0p1Subject : Subject where
  title := "How the UE treats a REGISTRATION REJECT by its cause and its protection, part 2"
  members := [⟨treatsRejectAsAbnormal.watch⟩, ⟨treatsCongestionAsAbnormal.watch⟩, ⟨takesT3346FromReject.watch⟩]
  scenario := regRefused0p1Scenario
  together := Or.inr (by decide +kernel)

def regRefused0p2Scenario : List Event :=
  story 1000 "Refus0p2r0c0" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [3]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1100 "Refus0p2r0c1" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [6]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1200 "Refus0p2r0c2" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [7]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1300 "Refus0p2r0c3" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [11]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1400 "Refus0p2r0c4" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [12]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1500 "Refus0p2r0c5" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [13]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1600 "Refus0p2r0c6" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [15]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1700 "Refus0p2r0c7" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [31]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1800 "Refus0p2r0c8" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [78]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsTaiList, asAttachReject eKsi] ++ ends)
  ++ story 1900 "Refus0p2r0c9" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [3]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2000 "Refus0p2r0c10" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [6]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2100 "Refus0p2r0c11" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [7]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2200 "Refus0p2r0c12" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [11]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2300 "Refus0p2r0c13" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [12]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2400 "Refus0p2r0c14" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [13]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2500 "Refus0p2r0c15" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [15]) [asAttachReject epsLastTai] ++ ends)
  ++ story 2600 "Refus0p2r0c16" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [11]) [asAttachReject attachCounter] ++ ends)
  ++ story 2700 "Refus0p2r0c17" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [12]) [asAttachReject attachCounter] ++ ends)
  ++ story 2800 "Refus0p2r0c18" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [13]) [asAttachReject attachCounter] ++ ends)
  ++ story 2900 "Refus0p2r0c19" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [15]) [asAttachReject attachCounter] ++ ends)
  ++ story 3000 "Refus0p2r0c20" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [31]) [asAttachReject attachCounter] ++ ends)
  ++ story 3100 "Refus0p2r0c21" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [78]) [asAttachReject attachCounter] ++ ends)
  ++ story 3200 "Refus0p2r0c22" (know [isUe, singleRegistration, iabNode, over .gpp] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [36]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject guti4g, asAttachReject epsLastTai, asAttachReject epsTaiList, asAttachReject eKsi, asAttachReject attachCounter] ++ ends)

def regRefused0p2Subject : Subject where
  title := "How the UE treats a REGISTRATION REJECT by its cause and its protection, part 3"
  members := [⟨handlesEmmAsAttachReject.watch⟩]
  scenario := regRefused0p2Scenario
  together := Or.inr (by decide +kernel)

def regRefused1Scenario : List Event :=
  story 1000 "Refus1p0r0c0" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1e] ++ on (registrationRejected [12]) [enters limitedService] ++ ends)
  ++ story 1100 "Refus1p0r0c1" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [12]) [enters limitedService] ++ ends)
  ++ story 1200 "Refus1p0r1c0" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1d] ++ on (registrationRejected [13]) [entersLimitedOrSearch] ++ ends)
  ++ story 1300 "Refus1p0r1c1" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [13]) [entersLimitedOrSearch] ++ ends)
  ++ story 1400 "Refus1p0r1c2" (know [isUe, over .gpp, registeredInS1Mode] ++ lack [forUpdate, singleRegistration] ++ on (registrationRejected [13]) [choosesNetworkAs483] ++ ends)
  ++ story 1500 "Refus1p0r1c3" (know [isUe, over .gpp] ++ lack [forUpdate, registeredInS1Mode] ++ on (registrationRejected [13]) [performs plmnOrSnpnSelection] ++ ends)
  ++ story 1600 "Refus1p0r1c4" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [13]) [performs plmnOrSnpnSelection] ++ ends)
  ++ story 1700 "Refus1p0r1c5" (know [isUe, over .non] ++ lack [forUpdate] ++ on (registrationRejected [13]) [performs networkSelection] ++ ends)
  ++ story 1800 "Refus1p0r2c0" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1d, integrityProtected] ++ on (registrationRejected [15]) [stores currentTaiRoaming, enters limitedService] ++ ends)
  ++ story 1900 "Refus1p0r2c1" (know [isUe] ++ lack [forUpdate, snpnMode, carries 0x1d, satelliteBarredCause, carries 0x63] ++ on (registrationRejected [15]) [stores currentTaiRoaming, enters limitedService] ++ ends)
  ++ story 2000 "Refus1p0r2c2" (know [isUe, snpnMode] ++ lack [forUpdate] ++ on (registrationRejected [15]) [enters limitedService] ++ ends)
  ++ story 2100 "Refus1p0r3c0" (know [isUe, carries 0x1d] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [15]) [] [stores currentTaiRoaming] ++ ends)
  ++ story 2200 "Refus1p0r3c1" (know [isUe, integrityProtected, satelliteBarredCause] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [15]) [] [stores currentTaiRoaming] ++ ends)
  ++ story 2300 "Refus1p0r3c2" (know [isUe, integrityProtected, carries 0x63] ++ lack [forUpdate, snpnMode] ++ on (registrationRejected [15]) [] [stores currentTaiRoaming] ++ ends)
  ++ story 2400 "Refus1p0r4c0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [15]) [performs cellSearch] ++ ends)
  ++ story 2500 "Refus1p0r4c1" (know [isUe, satelliteBarredCause, integrityProtected, satelliteDisablingAllowed] ++ lack [forUpdate] ++ on (registrationRejected [15]) [disablesSatellite] ++ ends)
  ++ story 2600 "Refus1p0r4c2" (know [isUe, satelliteBarredCause] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [15]) [ignoresExtendedCause] ++ ends)
  ++ story 2700 "Refus1p0r4c3" (know [isUe, satelliteBarredCause] ++ lack [forUpdate, satelliteDisablingAllowed] ++ on (registrationRejected [15]) [ignoresExtendedCause] ++ ends)
  ++ story 2800 "Refus1p0r5c0" (know [isUe, satelliteBarredCause] ++ lack [forUpdate, integrityProtected] ++ on (registrationRejected [15]) [] [disablesSatellite] ++ ends)
  ++ story 2900 "Refus1p0r5c1" (know [isUe, satelliteBarredCause] ++ lack [forUpdate, satelliteDisablingAllowed] ++ on (registrationRejected [15]) [] [disablesSatellite] ++ ends)

def regRefused1Subject : Subject where
  title := "A tracking area not allowed, and no suitable cell, in a REGISTRATION REJECT"
  members := [⟨noAreaLimits.watch⟩, ⟨noRoamingLimits.watch⟩, ⟨noCellLimits.watch⟩, ⟨refusedLeavesTai.watch⟩, ⟨noCellSearches.watch⟩, ⟨noCellKeepsSatellite.watch⟩]
  scenario := regRefused1Scenario
  together := Or.inr (by decide +kernel)

def regRefused2Scenario : List Event :=
  story 1000 "Refus2p0r0c0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [22]) [aborts registrationProcedure, setsUpdateStatus notUpdated, resets registrationCounter, performs staysInCell, performs cellReselection] ++ ends)
  ++ story 1100 "Refus2p0r0c1" (know [isUe] ++ lack [forUpdate, registeringForOnboarding] ++ on (registrationRejected [22]) [enters attemptingRegistration] ++ ends)
  ++ story 1200 "Refus2p0r0c2" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on (registrationRejected [22]) [entersAttemptingOrSearch] ++ ends)
  ++ story 1300 "Refus2p0r0c3" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [22]) [asAttachReject emmState, asAttachReject epsStatus, asAttachReject attachCounter] ++ ends)
  ++ story 1400 "Refus2p0r1c0" (know [isUe, registeringForOnboarding] ++ lack [forUpdate] ++ on (registrationRejected [22]) [enters plmnSearch, performs snpnSelectionAny] ++ ends)
  ++ story 1500 "Refus2p0r2c0" (know [isUe, initialStillNeeded] ++ lack [forUpdate] ++ on rejectBackOffOver [startsInitialAgain] ++ ends)
  ++ story 1600 "Refus2p0r3c0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [31]) [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, disablesN1 .gpp, entersNoCellDeregistered] ++ ends)
  ++ story 1700 "Refus2p0r3c1" (know [isUe, eutraWasDisabled] ++ lack [forUpdate] ++ on (registrationRejected [31]) [enablesEutra] ++ ends)
  ++ story 1800 "Refus2p0r4c0" (know [isUe, actsForAun3, registersOverWireline] ++ lack [forUpdate] ++ on (registrationRejected [10]) [aborts registrationProcedure, setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters deregistered] ++ ends)
  ++ story 1900 "Refus2p0r5c0" (know [isUe, snpnMode, iabNode, over .gpp] ++ lack [forUpdate] ++ on (registrationRejected [36]) [deletes equivalentSnpns] ++ ends)

def regRefused2Subject : Subject where
  title := "Congestion and redirection to EPC in a REGISTRATION REJECT"
  members := [⟨refusedByCongestion.watch⟩, ⟨congestionMaySearch.watch⟩, ⟨registersAfterCongestion.watch⟩, ⟨redirectsToEpc.watch⟩, ⟨noAun3Behind.watch⟩, ⟨iabForgetsSnpns.watch⟩]
  scenario := regRefused2Scenario
  together := Or.inr (by decide +kernel)

def regRefused3Scenario : List Event :=
  story 1000 "Refus3p0r0c0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [62]) [aborts registrationProcedure, entersAttemptingOrSearch] ++ ends)
  ++ story 1100 "Refus3p0r1c0" (know [isUe, integrityProtected, hasAllowedNssai, someRejectedInArea] ++ lack [forUpdate, someSliceNotRejected, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [stores currentTaiRoaming, memorizesTaiForSlice, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1200 "Refus3p0r1c1" (know [isUe, integrityProtected, hasConfiguredNssai, someRejectedInArea] ++ lack [forUpdate, someSliceNotRejected, snpnMode, carries 0x1d] ++ on (registrationRejected [62]) [stores currentTaiRoaming, memorizesTaiForSlice, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1300 "Refus3p0r1c2" (know [isUe, integrityProtected, hasAllowedNssai, someRejectedInArea, snpnMode] ++ lack [forUpdate, someSliceNotRejected] ++ on (registrationRejected [62]) [stores currentTaiRoamingSnpn, memorizesTaiForSlice, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1400 "Refus3p0r1c3" (know [isUe, integrityProtected, hasConfiguredNssai, someRejectedInArea, snpnMode] ++ lack [forUpdate, someSliceNotRejected] ++ on (registrationRejected [62]) [stores currentTaiRoamingSnpn, memorizesTaiForSlice, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1500 "Refus3p0r1c4" (know [isUe, integrityProtected, someRejectedInArea] ++ lack [forUpdate, hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected, snpnMode] ++ on (registrationRejected [62]) [stores currentTaiRoaming, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1600 "Refus3p0r1c5" (know [isUe, integrityProtected, someRejectedInArea, snpnMode] ++ lack [forUpdate, hasAllowedNssai, hasConfiguredNssai, someDefaultNotRejected] ++ on (registrationRejected [62]) [stores currentTaiRoamingSnpn, enters limitedService, performs cellSearch] ++ ends)
  ++ story 1700 "Refus3p0r2c0" (know [isUe, hasAllowedNssai] ++ lack [forUpdate, someSliceNotRejected, someRejectedInArea] ++ on (registrationRejected [62]) [performs plmnOrSnpnSelection] ++ ends)
  ++ story 1800 "Refus3p0r2c1" (know [isUe, hasConfiguredNssai] ++ lack [forUpdate, someSliceNotRejected, someRejectedInArea] ++ on (registrationRejected [62]) [performs plmnOrSnpnSelection] ++ ends)
  ++ story 1900 "Refus3p0r2c2" (know [isUe, hasConfiguredNssai, allRejectedForGood] ++ lack [forUpdate, someSliceNotRejected, someRejectedInArea, hasAllowedNssai] ++ on (registrationRejected [62]) [disablesN1ForPlmn] ++ ends)

def regRefused3Subject : Subject where
  title := "No network slices available in a REGISTRATION REJECT"
  members := [⟨noSlicesAborts.watch⟩, ⟨noSlicesInArea.watch⟩, ⟨refusedSlicesSelection.watch⟩]
  scenario := regRefused3Scenario
  together := Or.inr (by decide +kernel)

def regRefused4Scenario : List Event :=
  story 1000 "Refus4p0r0c0" (know [isUe] ++ on (registrationRejected [72]) [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, resets registrationCounter, enters deregistered, disablesN1 .non] ++ ends)
  ++ story 1100 "Refus4p0r0c1" (know [isUe] ++ lack [samePlmnOnBoth] ++ on (registrationRejected [72]) [deletes guti5g, deletes ngKsi] ++ ends)
  ++ story 1200 "Refus4p0r1c0" (know [isUe, samePlmnOnBoth] ++ on (registrationRejected [72]) [] [deletes guti5g, deletes ngKsi] ++ ends)
  ++ story 1300 "Refus4p0r2c0" (know [isUe] ++ on (registrationRejected [72]) [searchesAtOption] ++ ends)
  ++ story 1400 "Refus4p0r3c0" (know [isUe] ++ on (registrationRejected [73]) [resets registrationCounter] ++ ends)
  ++ story 1500 "Refus4p0r3c1" (know [isUe, over .gpp, singleRegistration] ++ on (registrationRejected [73]) [resets attachCounter] ++ ends)
  ++ story 1600 "Refus4p0r3c2" (know [isUe, over .non] ++ on (registrationRejected [73]) [performs networkSelection] ++ ends)
  ++ story 1700 "Refus4p0r4c0" (know [isUe, over .gpp, snpnCell] ++ lack [registeringForOnboarding] ++ on (registrationRejected [74]) [enters plmnSearch, performs snpnSelection] ++ ends)
  ++ story 1800 "Refus4p0r4c1" (know [isUe, over .non, snpnCell] ++ lack [registeringForOnboarding] ++ on (registrationRejected [74]) [enters limitedService, performs networkSelection] ++ ends)
  ++ story 1900 "Refus4p0r4c2" (know [isUe, registeringForOnboarding, snpnCell] ++ on (registrationRejected [74]) [enters plmnSearch] ++ ends)
  ++ story 2000 "Refus4p0r4c3" (know [isUe, integrityProtected, supportsOtherAccessToSameSnpn, snpnCell] ++ on (registrationRejected [74]) [performs otherAccessLikewise] ++ ends)

def regRefused4Subject : Subject where
  title := "An access or a network not authorized in a REGISTRATION REJECT"
  members := [⟨refusedNon3gppStatus.watch⟩, ⟨noNon3gppKeepsIds.watch⟩, ⟨noNon3gppMaySearch.watch⟩, ⟨unauthorizedResets.watch⟩, ⟨snpnSearches.watch⟩]
  scenario := regRefused4Scenario
  together := Or.inr (by decide +kernel)

def regRefused5Scenario : List Event :=
  story 1000 "Refus5p0r0c0" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [79]) [aborts registrationProcedure] ++ ends)
  ++ story 1100 "Refus5p0r0c1" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [79]) [entersAttemptingOrSearch] ++ ends)
  ++ story 1200 "Refus5p0r0c2" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [81]) [entersAttemptingOrSearch] ++ ends)
  ++ story 1300 "Refus5p0r0c3" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [82]) [entersAttemptingOrSearch] ++ ends)
  ++ story 1400 "Refus5p0r0c4" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [80]) [setsUpdateStatus notUpdated, resets registrationCounter] ++ ends)
  ++ story 1500 "Refus5p0r0c5" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [81]) [setsUpdateStatus notUpdated, resets registrationCounter] ++ ends)
  ++ story 1600 "Refus5p0r0c6" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [82]) [setsUpdateStatus notUpdated, resets registrationCounter] ++ ends)
  ++ story 1700 "Refus5p0r0c7" (know [isUe] ++ lack [forUpdate] ++ on (registrationRejected [80]) [selectsPlmnFor80, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi] ++ ends)
  ++ story 1800 "Refus5p0r0c8" (know [isUe, integrityProtected, countsForDisaster] ++ lack [forUpdate] ++ on (registrationRejected [80]) [maximizesDisasterCounter] ++ ends)
  ++ story 1900 "Refus5p0r0c9" (know [isUe, disasterTaiRemoved] ++ lack [forUpdate] ++ on (registrationRejected [80]) [putsTaiBack] ++ ends)
  ++ story 2000 "Refus5p0r0c10" (know [isUe, over .gpp, singleRegistration] ++ lack [forUpdate] ++ on (registrationRejected [80]) [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] ++ ends)
  ++ story 2100 "Refus5p0r0c11" (know [isUe, n3iwfGiven] ++ lack [forUpdate, selectsBySliceN3iwf] ++ on (registrationRejected [81]) [ignoresGivenN3iwf] ++ ends)
  ++ story 2200 "Refus5p0r0c12" (know [isUe, tnanGiven] ++ lack [forUpdate, selectsBySliceTngf] ++ on (registrationRejected [82]) [ignoresGivenTnan] ++ ends)
  ++ story 2300 "Refus5p0r1c0" (know [isUe, n3iwfGiven, selectsBySliceN3iwf] ++ lack [forUpdate] ++ on (registrationRejected [81]) [usesGivenN3iwf] ++ ends)
  ++ story 2400 "Refus5p0r1c1" (know [isUe, tnanGiven, selectsBySliceTngf] ++ lack [forUpdate] ++ on (registrationRejected [82]) [usesGivenTnan] ++ ends)
  ++ story 2500 "Refus5p0r2c0" (know [isUe, picksNewGateway] ++ on afterGatewayReject [forgetsAllForNew] ++ ends)
  ++ story 2600 "Refus5p0r3c0" (know [isUe] ++ lack [uasEnabledAgain] ++ on afterUasReject [] [includesUavIdAgain] ++ ends)
  ++ story 2700 "Refus5p0r4c0" (know [isUe, disasterSamePlmn, within12To24Hours] ++ on afterDisasterReject [] [registersForDisasterHere] ++ ends)
  ++ story 2800 "Refus5p0r4c1" (know [isUe, within3To10Minutes] ++ on afterDisasterReject [] [registersForDisasterHere] ++ ends)

def regRefused5Subject : Subject where
  title := "UAS services, disaster roaming and the gateway in a REGISTRATION REJECT"
  members := [⟨servicesAbort.watch⟩, ⟨mayUseGivenGateway.watch⟩, ⟨forgetsForNewGateway.watch⟩, ⟨withoutUavIdAgain.watch⟩, ⟨waitsAfterDisasterReject.watch⟩]
  scenario := regRefused5Scenario
  together := Or.inr (by decide +kernel)

def regRefused6Scenario : List Event :=
  story 1000 "Refus6p0r0c0" (know [isUe, causeIs 5] ++ on emergencyRefused [entersNoSupiFor5] ++ ends)
  ++ story 1100 "Refus6p0r0c1" (know [isUe, causeIs 5, over .gpp, supportsOtherAccess] ++ on emergencyRefused [handlesOtherAccessFor5] ++ ends)
  ++ story 1200 "Refus6p0r0c2" (know [isUe, causeIs 5, over .non, withIntegrity, supportsOtherAccess] ++ on emergencyRefused [handlesOtherAccessFor5] ++ ends)
  ++ story 1300 "Refus6p0r1c0" (know [isUe] ++ lack [causeIs 5] ++ on emergencyRefused [actsAsOrdinaryReject] ++ ends)
  ++ story 1400 "Refus6p0r1c1" (know [isUe] ++ lack [causeIs 5, sharedNetwork] ++ on emergencyRefused [tellsUpperFailure] ++ ends)
  ++ story 1500 "Refus6p0r1c2" (know [isUe, sharedNetwork, sharedByTelling] ++ lack [causeIs 5] ++ on emergencyRefused [tellsUpperFailure] ++ ends)
  ++ story 1600 "Refus6p0r1c3" (know [isUe, sharedNetwork] ++ lack [causeIs 5, sharedByTelling] ++ on emergencyRefused [selectsInShared] ++ ends)
  ++ story 1700 "Refus6p0r2c0" (know [isUe] ++ on emergencyFailedOddly [actsAsAbnormalCase] ++ ends)
  ++ story 1800 "Refus6p0r2c1" (know [isUe] ++ lack [sharedNetwork] ++ on emergencyFailedOddly [tellsUpperEitherFailure] ++ ends)
  ++ story 1900 "Refus6p0r2c2" (know [isUe, sharedNetwork, sharedByTelling] ++ on emergencyFailedOddly [tellsUpperFailure] ++ ends)
  ++ story 2000 "Refus6p0r2c3" (know [isUe, sharedNetwork] ++ lack [sharedByTelling] ++ on emergencyFailedOddly [selectsInShared] ++ ends)
  ++ story 2100 "Refus6p0r3c0" (know [isUe, sharedNotTried] ++ lack [movesEmergencyPdu] ++ on emergencyNetworkPicked [registersForEmergencyHere] ++ ends)
  ++ story 2200 "Refus6p0r3c1" (know [isUe, sharedNotTried, movesEmergencyPdu, pickedEquivalent] ++ on emergencyNetworkPicked [registersForEmergencyHere] ++ ends)
  ++ story 2300 "Refus6p0r3c2" (know [isUe, sharedNotTried, movesEmergencyPdu] ++ lack [pickedEquivalent] ++ on emergencyNetworkPicked [selectsOnceMore, registersForEmergencyHere] ++ ends)
  ++ story 2400 "Refus6p0r4c0" (know [isUe] ++ lack [sharedNotTried] ++ on emergencyNetworkPicked [] [registersForEmergencyHere] ++ ends)
  ++ story 2500 "Refus6p0r5c0" (know [isUe, failsByReject] ++ on emergencySessionRefused [actsAsOrdinaryReject] ++ ends)
  ++ story 2600 "Refus6p0r5c1" (know [isUe, failsByAuthReject] ++ on emergencySessionRefused [actsAsAuthReject] ++ ends)
  ++ story 2700 "Refus6p0r5c2" (know [isUe, failsByBarring] ++ on emergencySessionRefused [actsAsAbnormalCase, tellsUpperNoAccess] ++ ends)
  ++ story 2800 "Refus6p0r5c3" (know [isUe, failsAbnormally] ++ on emergencySessionRefused [actsAsAbnormalCase] ++ ends)
  ++ story 2900 "Refus6p0r5c4" (know [isUe, failsByReject, stillSameNetwork] ++ lack [fromHandoverPdn] ++ on emergencySessionRefused [tellsOrRegistersForEmergency] ++ ends)
  ++ story 3000 "Refus6p0r5c5" (know [isUe, failsByAuthReject, stillSameNetwork] ++ lack [fromHandoverPdn] ++ on emergencySessionRefused [tellsOrRegistersForEmergency] ++ ends)
  ++ story 3100 "Refus6p0r5c6" (know [isUe, failsAbnormally, stillSameNetwork] ++ lack [fromHandoverPdn] ++ on emergencySessionRefused [tellsOrRegistersForEmergency] ++ ends)
  ++ story 3200 "Refus6p0r5c7" (know [isUe, failsByReject, stillEquivalentNetwork, fromHandoverPdn] ++ on emergencySessionRefused [registersForEmergencyHere] ++ ends)
  ++ story 3300 "Refus6p0r5c8" (know [isUe, failsAbnormally, stillEquivalentNetwork, fromHandoverPdn] ++ on emergencySessionRefused [registersForEmergencyHere] ++ ends)

def regRefused6Subject : Subject where
  title := "Emergency services refused in an initial registration"
  members := [⟨takesPeiRefused.watch⟩, ⟨tellsEmergencyRefused.watch⟩, ⟨tellsEmergencyFailed.watch⟩, ⟨triesPickedNetwork.watch⟩, ⟨notTwiceForEmergency.watch⟩, ⟨settlesEmergencySession.watch⟩]
  scenario := regRefused6Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
