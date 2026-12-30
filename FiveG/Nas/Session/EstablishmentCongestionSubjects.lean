import FiveG.Nas.Session.EstablishmentCongestion
import FiveG.Nas.Story

/-! The subjects of EstablishmentCongestion.lean: 5GSM: congestion back-off after a rejected or not forwarded PDU session establishment (24.501 6.4.1.4.2). -/
namespace FiveG.Nas

def establishmentCongestion1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396] ++ lack [] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ lack [] ++ on getsEstablishmentReject [startsAsReceived t3396] ++ ends)
  ++ story 1200 "Est1r0x2" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 1300 "Est1r0x3" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [startsAsReceived t3396] ++ ends)
  ++ story 1400 "Est1r0x4" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3396] ++ lack [] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 1500 "Est1r0x5" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided] ++ lack [] ++ on getsEstablishmentReject [deactivates t3396] ++ ends)
  ++ story 1600 "Est1r0x6" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 1700 "Est1r0x7" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [deactivates t3396] ++ ends)
  ++ story 1800 "Est1r0x8" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3396] ++ lack [] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 1900 "Est1r0x9" (know [isUe, smCauseIs 26, backOffInMessage, backOffValueIs "zero", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [stops t3396] ++ ends)
  ++ story 2000 "Est1r0x10" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584] ++ lack [] ++ on getsEstablishmentReject [stops t3584] ++ ends)
  ++ story 2100 "Est1r0x11" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3584] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [stops t3584] ++ ends)
  ++ story 2200 "Est1r0x12" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ lack [] ++ on getsEstablishmentReject [startsAsReceived t3584] ++ ends)
  ++ story 2300 "Est1r0x13" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [startsAsReceived t3584] ++ ends)
  ++ story 2400 "Est1r0x14" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", runsForSession t3584] ++ lack [] ++ on getsEstablishmentReject [stops t3584] ++ ends)
  ++ story 2500 "Est1r0x15" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided] ++ lack [] ++ on getsEstablishmentReject [deactivates t3584] ++ ends)
  ++ story 2600 "Est1r0x16" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on getsEstablishmentReject [deactivates t3584] ++ ends)
  ++ story 2700 "Est1r0x17" (know [isUe, smCauseIs 67, backOffInMessage, backOffValueIs "zero", runsForSession t3584] ++ lack [] ++ on getsEstablishmentReject [stops t3584] ++ ends)
  ++ story 2800 "Est1r0x18" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3585] ++ lack [emergencyRequest] ++ on getsEstablishmentReject [stops t3585] ++ ends)
  ++ story 2900 "Est1r0x19" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated"] ++ lack [emergencyRequest] ++ on getsEstablishmentReject [startsAsReceived t3585] ++ ends)
  ++ story 3000 "Est1r0x20" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", runsForSession t3585] ++ lack [emergencyRequest] ++ on getsEstablishmentReject [stops t3585] ++ ends)
  ++ story 3100 "Est1r0x21" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated"] ++ lack [emergencyRequest] ++ on getsEstablishmentReject [deactivates t3585] ++ ends)
  ++ story 3200 "Est1r0x22" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "zero", sliceProvided, runsForSession t3585] ++ lack [] ++ on getsEstablishmentReject [stops t3585] ++ ends)
  ++ story 3300 "Est1r0x23" (know [isUe, smCauseIs 69, backOffInMessage, backOffValueIs "zero", runsForSession t3585] ++ lack [sliceProvided, emergencyRequest] ++ on getsEstablishmentReject [stops t3585] ++ ends)

def establishmentCongestion1Subject : Subject where
  title := "5GSM: congestion back-off after a rejected or not forwarded PDU session establishment, part 1"
  members := [⟨takesCongestionBackOffAtReject.watch⟩]
  scenario := establishmentCongestion1Scenario
  together := Or.inr (by decide +kernel)

def establishmentCongestion2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396] ++ lack [] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ lack [] ++ on establishmentNotForwarded [startsAsReceived t3396] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 1300 "Est2r0x3" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [startsAsReceived t3396] ++ ends)
  ++ story 1400 "Est2r0x4" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3396] ++ lack [] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 1500 "Est2r0x5" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided] ++ lack [] ++ on establishmentNotForwarded [deactivates t3396] ++ ends)
  ++ story 1600 "Est2r0x6" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 1700 "Est2r0x7" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [deactivates t3396] ++ ends)
  ++ story 1800 "Est2r0x8" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3396] ++ lack [] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 1900 "Est2r0x9" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3396] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [stops t3396] ++ ends)
  ++ story 2000 "Est2r0x10" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584] ++ lack [] ++ on establishmentNotForwarded [stops t3584] ++ ends)
  ++ story 2100 "Est2r0x11" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3584] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [stops t3584] ++ ends)
  ++ story 2200 "Est2r0x12" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ lack [] ++ on establishmentNotForwarded [startsAsReceived t3584] ++ ends)
  ++ story 2300 "Est2r0x13" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [startsAsReceived t3584] ++ ends)
  ++ story 2400 "Est2r0x14" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3584] ++ lack [] ++ on establishmentNotForwarded [stops t3584] ++ ends)
  ++ story 2500 "Est2r0x15" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided] ++ lack [] ++ on establishmentNotForwarded [deactivates t3584] ++ ends)
  ++ story 2600 "Est2r0x16" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated"] ++ lack [dnnProvided, emergencyRequest] ++ on establishmentNotForwarded [deactivates t3584] ++ ends)
  ++ story 2700 "Est2r0x17" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3584] ++ lack [] ++ on establishmentNotForwarded [stops t3584] ++ ends)
  ++ story 2800 "Est2r0x18" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3585] ++ lack [emergencyRequest] ++ on establishmentNotForwarded [stops t3585] ++ ends)
  ++ story 2900 "Est2r0x19" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"] ++ lack [emergencyRequest] ++ on establishmentNotForwarded [startsAsReceived t3585] ++ ends)
  ++ story 3000 "Est2r0x20" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3585] ++ lack [emergencyRequest] ++ on establishmentNotForwarded [stops t3585] ++ ends)
  ++ story 3100 "Est2r0x21" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated"] ++ lack [emergencyRequest] ++ on establishmentNotForwarded [deactivates t3585] ++ ends)
  ++ story 3200 "Est2r0x22" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, runsForSession t3585] ++ lack [] ++ on establishmentNotForwarded [stops t3585] ++ ends)
  ++ story 3300 "Est2r0x23" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3585] ++ lack [sliceProvided, emergencyRequest] ++ on establishmentNotForwarded [stops t3585] ++ ends)

def establishmentCongestion2Subject : Subject where
  title := "5GSM: congestion back-off after a rejected or not forwarded PDU session establishment, part 2"
  members := [⟨takesCongestionBackOffNotForwarded.watch⟩]
  scenario := establishmentCongestion2Scenario
  together := Or.inr (by decide +kernel)

def establishmentCongestion3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm] ++ lack [] ++ on establishmentNotForwarded [ignores "5GSM congestion re-attempt indicator IE", ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm] ++ lack [] ++ on establishmentNotForwarded [ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm] ++ lack [] ++ on establishmentNotForwarded [ignores "Re-attempt indicator IE"] ++ ends)
  ++ story 1300 "Est3r1x0" (know [isUe, notForwardedFor dnnCongestion] ++ lack [backOffFrom5gmm] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1400 "Est3r1x1" (know [isUe, notForwardedFor sliceDnnCongestion] ++ lack [backOffFrom5gmm] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1500 "Est3r1x2" (know [isUe, notForwardedFor sliceCongestion] ++ lack [backOffFrom5gmm] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1600 "Est3r1x3" (know [isUe, notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero"] ++ lack [] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1700 "Est3r1x4" (know [isUe, notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero"] ++ lack [] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++ story 1800 "Est3r1x5" (know [isUe, notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero"] ++ lack [] ++ on establishmentNotForwarded [initiates establishmentProc, initiates ueModificationProc] ++ ends)

def establishmentCongestion3Subject : Subject where
  title := "5GSM: congestion back-off after a rejected or not forwarded PDU session establishment, part 3"
  members := [⟨ignoresReattemptNotForwarded.watch⟩, ⟨mayAskAgainNotForwarded.watch⟩]
  scenario := establishmentCongestion3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
