import FiveG.Nas.Session.EstablishmentRejected
import FiveG.Nas.Story

/-! The subjects of EstablishmentRejected.lean: 5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT (24.501 6.4.1.4.1, 6.4.1.4.3). -/
namespace FiveG.Nas

def establishmentRejected1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe] ++ lack [] ++ on getsEstablishmentReject [stops t3580, releasesPtiValue, considersNotEstablished] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isUe, emergencyRequest] ++ lack [] ++ on getsEstablishmentReject [tellsUpper "failure of the procedure"] ++ ends)
  ++ story 1200 "Est1r1x1" (know [isUe, emergencyRequest] ++ lack [] ++ on getsEstablishmentReject [reRegistersForEmergency] ++ ends)
  ++ story 1300 "Est1r2x0" (know [isUe, smCauseIs 39, asksEpsTransfer, estRequestTypeIs existingSession] ++ lack [] ++ on getsEstablishmentReject [reestablishesTransferred] ++ ends)
  ++ story 1400 "Est1r3x0" (know [isUe, buildsEstablishment, forUasServices, refusedWithoutUavId] ++ lack [] ++ on buildsSmRequest [estIncludes "service-level device ID set to the CAA-level UAV ID"] ++ ends)
  ++ story 1500 "Est1r4x0" (know [isUe, smCauseIs 26, backOffInMessage] ++ lack [] ++ on getsEstablishmentReject [ignores "5GSM congestion re-attempt indicator IE", ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1600 "Est1r4x1" (know [isUe, smCauseIs 67, backOffInMessage] ++ lack [] ++ on getsEstablishmentReject [ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1700 "Est1r4x2" (know [isUe, smCauseIs 69, backOffInMessage] ++ lack [] ++ on getsEstablishmentReject [ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1800 "Est1r4x3" (know [isUe, smCauseIs 28, typeGiven] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1900 "Est1r4x4" (know [isUe, smCauseIs 39] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2000 "Est1r4x5" (know [isUe, smCauseIs 46] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2100 "Est1r4x6" (know [isUe, smCauseIs 54] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2200 "Est1r4x7" (know [isUe, smCauseIs 68] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2300 "Est1r4x8" (know [isUe, smCauseIs 86] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2400 "Est1r4x9" (know [isUe, smCauseIs 33, askedMa] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 2500 "Est1r4x10" (know [isUe, smCauseIs 50] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"] ++ ends)
  ++ story 2600 "Est1r4x11" (know [isUe, smCauseIs 51] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"] ++ ends)
  ++ story 2700 "Est1r4x12" (know [isUe, smCauseIs 57] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"] ++ ends)
  ++ story 2800 "Est1r4x13" (know [isUe, smCauseIs 58] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"] ++ ends)
  ++ story 2900 "Est1r4x14" (know [isUe, smCauseIs 61] ++ lack [] ++ on getsEstablishmentReject [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"] ++ ends)
  ++ story 3000 "Est1r4x15" (know [isUe] ++ lack [backOffInMessage, smCauseIs 50, smCauseIs 51, smCauseIs 57, smCauseIs 58, smCauseIs 61] ++ on getsEstablishmentReject [ignores "Re-attempt indicator IE"] ++ ends)

def establishmentRejected1Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT, part 1"
  members := [⟨endsOnReject.watch⟩, ⟨mayActOnEmergencyReject.watch⟩, ⟨shouldReactivateTransferred.watch⟩, ⟨givesUavIdAfterRefusal.watch⟩, ⟨ignoresTimersForSomeCauses.watch⟩]
  scenario := establishmentRejected1Scenario
  together := Or.inr (by decide +kernel)

def establishmentRejected2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", askedMa] ++ lack [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", smCauseIs 27] ++ lack [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"] ++ ends)
  ++ story 1300 "Est2r0x3" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", smCauseIs 27, askedMa] ++ lack [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"] ++ ends)
  ++ story 1400 "Est2r0x4" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode] ++ lack [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 1500 "Est2r0x5" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, askedMa] ++ lack [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 1600 "Est2r0x6" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, smCauseIs 27] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"] ++ ends)
  ++ story 1700 "Est2r0x7" (know [isUe, backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, smCauseIs 27, askedMa] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"] ++ ends)
  ++ story 1800 "Est2r0x8" (know [isUe, backOffInMessage, backOffValueIs "deactivated"] ++ lack [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 1900 "Est2r0x9" (know [isUe, backOffInMessage, backOffValueIs "deactivated", askedMa] ++ lack [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 2000 "Est2r0x10" (know [isUe, backOffInMessage, backOffValueIs "deactivated", smCauseIs 27] ++ lack [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"] ++ ends)
  ++ story 2100 "Est2r0x11" (know [isUe, backOffInMessage, backOffValueIs "deactivated", smCauseIs 27, askedMa] ++ lack [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"] ++ ends)
  ++ story 2200 "Est2r0x12" (know [isUe, backOffInMessage, backOffValueIs "deactivated", snpnMode] ++ lack [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 2300 "Est2r0x13" (know [isUe, backOffInMessage, backOffValueIs "deactivated", snpnMode, askedMa] ++ lack [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"] ++ ends)
  ++ story 2400 "Est2r0x14" (know [isUe, backOffInMessage, backOffValueIs "deactivated", snpnMode, smCauseIs 27] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"] ++ ends)
  ++ story 2500 "Est2r0x15" (know [isUe, backOffInMessage, backOffValueIs "deactivated", snpnMode, smCauseIs 27, askedMa] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"] ++ ends)
  ++ story 2600 "Est2r1x0" (know [isUe, smCauseIs 26] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 2700 "Est2r1x1" (know [isUe, smCauseIs 67] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 2800 "Est2r1x2" (know [isUe, smCauseIs 69] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 2900 "Est2r1x3" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "zero"] ++ lack [] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 3000 "Est2r1x4" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "zero"] ++ lack [] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 3100 "Est2r1x5" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "zero"] ++ lack [] ++ on getsEstablishmentReject [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 3200 "Est2r1x6" (know [isUe, backOffInMessage, backOffValueIs "zero"] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [initiates establishmentProc] ++ ends)
  ++ story 3300 "Est2r1x7" (know [isUe, backOffInMessage, backOffValueIs "zero", askedMa] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [initiates establishmentProc] ++ ends)

def establishmentRejected2Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT, part 2"
  members := [⟨startsRejectBackOff.watch⟩, ⟨mayAskAgainAfterReject.watch⟩]
  scenario := establishmentRejected2Scenario
  together := Or.inr (by decide +kernel)

def establishmentRejected3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isUe, smCauseIs 8, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, snpnMode] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isUe, smCauseIs 8] ++ lack [backOffInMessage, snpnMode, inHomePlmn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isUe, smCauseIs 8] ++ lack [backOffInMessage, snpnMode, smRetryConfigured] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 1300 "Est3r0x3" (know [isUe, smCauseIs 8, snpnMode, smRetryForSnpn] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 1400 "Est3r0x4" (know [isUe, smCauseIs 8, snpnMode] ++ lack [backOffInMessage, smRetryForSnpn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 1500 "Est3r0x5" (know [isUe, smCauseIs 32, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, snpnMode] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 1600 "Est3r0x6" (know [isUe, smCauseIs 32] ++ lack [backOffInMessage, snpnMode, inHomePlmn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 1700 "Est3r0x7" (know [isUe, smCauseIs 32] ++ lack [backOffInMessage, snpnMode, smRetryConfigured] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 1800 "Est3r0x8" (know [isUe, smCauseIs 32, snpnMode, smRetryForSnpn] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 1900 "Est3r0x9" (know [isUe, smCauseIs 32, snpnMode] ++ lack [backOffInMessage, smRetryForSnpn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2000 "Est3r0x10" (know [isUe, smCauseIs 70, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, snpnMode] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 2100 "Est3r0x11" (know [isUe, smCauseIs 70] ++ lack [backOffInMessage, snpnMode, inHomePlmn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2200 "Est3r0x12" (know [isUe, smCauseIs 70] ++ lack [backOffInMessage, snpnMode, smRetryConfigured] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2300 "Est3r0x13" (know [isUe, smCauseIs 70, snpnMode, smRetryForSnpn] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 2400 "Est3r0x14" (know [isUe, smCauseIs 70, snpnMode] ++ lack [backOffInMessage, smRetryForSnpn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2500 "Est3r0x15" (know [isUe, smCauseIs 27, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, snpnMode] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 2600 "Est3r0x16" (know [isUe, smCauseIs 27] ++ lack [backOffInMessage, snpnMode, inHomePlmn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2700 "Est3r0x17" (know [isUe, smCauseIs 27] ++ lack [backOffInMessage, snpnMode, smRetryConfigured] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 2800 "Est3r0x18" (know [isUe, smCauseIs 27, snpnMode, smRetryForSnpn] ++ lack [backOffInMessage] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 2900 "Est3r0x19" (know [isUe, smCauseIs 27, snpnMode] ++ lack [backOffInMessage, smRetryForSnpn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 3000 "Est3r0x20" (know [isUe, smCauseIs 33, inHomePlmn, smRetryConfigured] ++ lack [backOffInMessage, askedMa, snpnMode] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 3100 "Est3r0x21" (know [isUe, smCauseIs 33] ++ lack [backOffInMessage, askedMa, snpnMode, inHomePlmn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 3200 "Est3r0x22" (know [isUe, smCauseIs 33] ++ lack [backOffInMessage, askedMa, snpnMode, smRetryConfigured] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)
  ++ story 3300 "Est3r0x23" (know [isUe, smCauseIs 33, snpnMode, smRetryForSnpn] ++ lack [backOffInMessage, askedMa] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the configured SM Retry Timer value"] ++ ends)
  ++ story 3400 "Est3r0x24" (know [isUe, smCauseIs 33, snpnMode] ++ lack [backOffInMessage, askedMa, smRetryForSnpn] ++ on getsEstablishmentReject [startsEstablishmentBackOffWith "the default value of 12 minutes"] ++ ends)

def establishmentRejected3Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT, part 3"
  members := [⟨usesRetryTimerWithoutBackOff.watch⟩]
  scenario := establishmentRejected3Scenario
  together := Or.inr (by decide +kernel)

def establishmentRejected4Scenario : List Event :=
  story 1000 "Est4r0x0" (know [isUe, backOffInMessage, equivalentReattemptRefused, reattemptAllowed] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa, snpnMode] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only"] ++ ends)
  ++ story 1100 "Est4r0x1" (know [isUe, backOffInMessage, equivalentReattemptRefused, askedMa, reattemptAllowed] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33, snpnMode] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only"] ++ ends)
  ++ story 1200 "Est4r0x2" (know [isUe, backOffInMessage, equivalentReattemptRefused] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa, snpnMode, reattemptAllowed] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in S1 and N1 mode"] ++ ends)
  ++ story 1300 "Est4r0x3" (know [isUe, backOffInMessage, equivalentReattemptRefused, askedMa] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33, snpnMode, reattemptAllowed] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in S1 and N1 mode"] ++ ends)
  ++ story 1400 "Est4r0x4" (know [isUe, backOffInMessage, equivalentReattemptRefused, snpnMode, supportsEquivalentSnpns] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each SNPN of the equivalent SNPN list with the combination, in N1 mode"] ++ ends)
  ++ story 1500 "Est4r0x5" (know [isUe, backOffInMessage, equivalentReattemptRefused, askedMa, snpnMode, supportsEquivalentSnpns] ++ lack [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33] ++ on getsEstablishmentReject [timerScope rejectionBackOff "each SNPN of the equivalent SNPN list with the combination, in N1 mode"] ++ ends)
  ++ story 1600 "Est4r1x0" (know [isUe, smCauseIs 54, asksHandover] ++ lack [] ++ on getsEstablishmentReject [releasesLocally] ++ ends)
  ++ story 1700 "Est4r2x0" (know [isUe, smCauseIs 54] ++ lack [] ++ on getsEstablishmentReject [asksInitialAgain] ++ ends)
  ++ story 1800 "Est4r3x0" (know [isUe, smCauseIs 28, typeGiven] ++ lack [] ++ on getsEstablishmentReject [asksOtherType] ++ ends)
  ++ story 1900 "Est4r4x0" (know [isUe, smCauseIs 50] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2000 "Est4r4x1" (know [isUe, smCauseIs 51] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2100 "Est4r4x2" (know [isUe, smCauseIs 57] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2200 "Est4r4x3" (know [isUe, smCauseIs 58] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2300 "Est4r4x4" (know [isUe, smCauseIs 61] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2400 "Est4r4x5" (know [isUe, smCauseIs 68] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2500 "Est4r4x6" (know [isUe, smCauseIs 33, askedMa] ++ lack [] ++ on getsEstablishmentReject [evaluatesUrsp] ++ ends)
  ++ story 2600 "Est4r5x0" (know [isUe, smCauseIs 33, askedMa] ++ lack [] ++ on getsEstablishmentReject [initiates establishmentProc] ++ ends)
  ++ story 2700 "Est4r6x0" (know [isUe, blockedBy rejectionBackOff] ++ lack [emergencyRequest, highPriority] ++ on wantsSm [] [initiates establishmentProc] ++ ends)
  ++ story 2800 "Est4r6x1" (know [isUe, blockedBy dnnSliceBackOff] ++ lack [emergencyRequest] ++ on wantsSm [] [initiates establishmentProc] ++ ends)
  ++ story 2900 "Est4r6x2" (know [isUe, s1BackOffN1Barred] ++ lack [emergencyRequest] ++ on wantsSm [] [initiates establishmentProc] ++ ends)
  ++ story 3000 "Est4r7x0" (know [isUe, leftNetworkOnly t3584] ++ lack [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld] ++ on wantsSm [initiates establishmentProc] ++ ends)
  ++ story 3100 "Est4r7x1" (know [isUe, leftNetworkOnly t3585] ++ lack [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld] ++ on wantsSm [initiates establishmentProc] ++ ends)
  ++ story 3200 "Est4r7x2" (know [isUe, leftNetworkOnly rejectionBackOff] ++ lack [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld] ++ on wantsSm [initiates establishmentProc] ++ ends)
  ++ story 3300 "Est4r7x3" (know [isUe, s1BackOffN1Allowed] ++ lack [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld] ++ on wantsSm [initiates establishmentProc] ++ ends)

def establishmentRejected4Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT, part 4"
  members := [⟨scopesForEquivalents.watch⟩, ⟨releasesForMissingSession.watch⟩, ⟨mayAskInitialAfterMissingSession.watch⟩, ⟨mayAskOtherTypeAfter28.watch⟩, ⟨evaluatesUrspAfterRefusal.watch⟩, ⟨mayAskAfterUrspFor33.watch⟩, ⟨heldBackByEstablishmentBackOff.watch⟩, ⟨mayAskWhenTimerHoldsElsewhere.watch⟩]
  scenario := establishmentRejected4Scenario
  together := Or.inr (by decide +kernel)

def establishmentRejected5Scenario : List Event :=
  story 1000 "Est5r0x0" (know [isUe, hasMmContext, emergencyRequest, blockedBy t3585] ++ lack [] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++ story 1100 "Est5r1x0" (know [isUe, typeHeldByAccept] ++ lack [] ++ on wantsEstablishment [] [asksDisallowedType] ++ ends)
  ++ story 1200 "Est5r1x1" (know [isUe, typeHeldByReject] ++ lack [] ++ on wantsEstablishment [] [asksDisallowedType] ++ ends)
  ++ story 1300 "Est5r1x2" (know [isUe, sscHeld] ++ lack [] ++ on wantsEstablishment [] [asksDisallowedSsc] ++ ends)
  ++ story 1400 "Est5r2x0" (know [isUe, ladnHeld] ++ lack [dataOffChange] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1500 "Est5r3x0" (know [isUe, rejectedNoReattempt, newEquivalentNetwork] ++ lack [] ++ on changesNetwork [withholdsAutomaticRequest] ++ ends)
  ++ story 1600 "Est5r4x0" (know [isUe, holdsTimer rejectionBackOff] ++ lack [] ++ on changesNetwork [] [stops rejectionBackOff] ++ ends)
  ++ story 1700 "Est5r5x0" (know [isUe, inHomePlmn, retryAtRatConfigured] ++ lack [reattemptIndicated] ++ on wantsPdnInS1 [appliesRetryAtRat] ++ ends)
  ++ story 1800 "Est5r6x0" (know [isUe, notForwardedFor dnnRefusal] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 1900 "Est5r6x1" (know [isUe, notForwardedFor dnnRefusal, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"] ++ lack [] ++ on establishmentNotForwarded [startsAsReceived dnnSliceBackOff] ++ ends)
  ++ story 2000 "Est5r6x2" (know [isUe, notForwardedFor dnnRefusal, backOffFrom5gmm, backOffValueIs "deactivated"] ++ lack [] ++ on establishmentNotForwarded [deactivates dnnSliceBackOff] ++ ends)
  ++ story 2100 "Est5r6x3" (know [isUe, notForwardedFor dnnRefusal] ++ lack [backOffFrom5gmm] ++ on establishmentNotForwarded [deactivates dnnSliceBackOff] ++ ends)
  ++ story 2200 "Est5r7x0" (know [isUe, notForwardedFor dnnRefusal, backOffFrom5gmm, backOffValueIs "zero"] ++ lack [] ++ on establishmentNotForwarded [initiates establishmentProc] ++ ends)

def establishmentRejected5Subject : Subject where
  title := "5GSM: what the UE does with the PDU SESSION ESTABLISHMENT REJECT, part 5"
  members := [⟨emergencyDespiteT3585.watch⟩, ⟨noTypeOrSscAgainstRefusal.watch⟩, ⟨noLadnRequestAfter46.watch⟩, ⟨mayWithholdInEquivalent.watch⟩, ⟨appliesRetryAtRatChangeForPdn.watch⟩, ⟨abortsWhenDnnNotInSlice.watch⟩, ⟨mayAskAgainAfterDnnRefusal.watch⟩]
  scenario := establishmentRejected5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
