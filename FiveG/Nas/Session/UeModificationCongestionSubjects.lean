import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Story

/-! The subjects of the UE-requested PDU session modification refused for congestion: T3396, T3584 and T3585 (24.501 6.4.2.4.2). -/
namespace FiveG.Nas

def umc1Scenario : List Event :=
  story 1000 "Umcar0x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [ignores "Re-attempt indicator IE", ignores "5GSM congestion re-attempt indicator IE"] ++ ends)
  ++   story 1100 "Umcar0x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [ignores "Re-attempt indicator IE"] ++ ends)
  ++   story 2000 "Umcar1x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [stops t3396] ++ ends)
  ++   story 2100 "Umcar1x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [startsAsReceived t3396] ++ ends)
  ++   story 3000 "Umcar2x0" (know [isUe, notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396] ++ on getsSmNotForwarded [stops t3396] ++ ends)
  ++   story 3100 "Umcar2x1" (know [isUe, notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided] ++ on getsSmNotForwarded [startsAsReceived t3396] ++ ends)
  ++   story 4000 "Umcar3x0" (know [isUe, blockedBy t3585] ++ lack [highPriority] ++ on wantsSm [] [initiates ciotTransportProc] ++ ends)
  ++   story 4100 "Umcar3x1" (know [isUe, blockedBy t3396, snpnMode] ++ lack [highPriority] ++ on wantsSm [] [initiates ciotTransportProc] ++ ends)
  ++   story 5000 "Umcar4x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 5100 "Umcar4x1" (know [isUe, smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero"] ++ lack [dnnProvided, emergencySession, smMessageIs releaseRejectName] ++ on getsOwnAnswer [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)

def umc1Subject : Subject where
  title := "5GSM: the UE-requested modification refused for congestion, part 1"
  members := [⟨ignoresReattemptAtCongestion.watch⟩, ⟨takesCongestionBackOff.watch⟩, ⟨takesUnforwardedBackOff.watch⟩, ⟨noCiotWhileCongested.watch⟩, ⟨mayAskAgainAfterCongestion.watch⟩]
  scenario := umc1Scenario
  together := Or.inr (by decide +kernel)

def umc2Scenario : List Event :=
  story 1000 "Umcbr0x0" (know [isUe, notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", dnnProvided] ++ on getsSmNotForwarded [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 1100 "Umcbr0x1" (know [isUe, notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero"] ++ lack [dnnProvided, emergencySession] ++ on getsSmNotForwarded [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 2000 "Umcbr1x0" (know [isUe, emergencyRequest, blockedBy t3396] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++   story 2100 "Umcbr1x1" (know [isUe, emergencyRequest, blockedBy t3584] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++   story 3000 "Umcbr2x0" (know [isUe, expiredTimer t3396, singleRegistration, networkSupportsN26, establishedInS1, sentModificationAfterS1] ++ on backOffEnds [initiates ueModificationProc] ++ ends)
  ++   story 3100 "Umcbr2x1" (know [isUe, expiredTimer t3584, singleRegistration, networkSupportsN26, establishedInS1, sentModificationAfterS1] ++ lack [sliceProvided] ++ on backOffEnds [initiates ueModificationProc] ++ ends)
  ++   story 4000 "Umcbr3x0" (know [isUe, heldOnlyInOld t3584] ++ on changesNetwork [initiates establishmentProc] ++ ends)
  ++   story 4100 "Umcbr3x1" (know [isUe, heldOnlyInOld t3585] ++ on changesNetwork [initiates establishmentProc] ++ ends)

def umc2Subject : Subject where
  title := "5GSM: the UE-requested modification refused for congestion, part 2"
  members := [⟨mayAskAgainAfterUnforwarded.watch⟩, ⟨emergencyDespiteCongestion.watch⟩, ⟨retriesAfterCongestion.watch⟩, ⟨establishesInNewNetwork.watch⟩]
  scenario := umc2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
