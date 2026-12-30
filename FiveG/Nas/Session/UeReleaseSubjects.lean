import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Story

/-! The subjects of the UE-requested PDU session release: its start, its refusal, its abnormal cases (24.501 6.4.3). -/
namespace FiveG.Nas

def ure1Scenario : List Event :=
  story 1000 "Urear0x0" (know [isUe, runsT t3396] ++ on wantsSm [initiates ueReleaseProc] ++ ends)
  ++   story 1100 "Urear0x1" (know [isUe, runsT t3584] ++ on wantsSm [initiates ueReleaseProc] ++ ends)
  ++   story 2000 "Urear1x0" (know [isUe] ++ on (initiates ueReleaseProc) [smDeed "PDU SESSION RELEASE REQUEST created", smDeed "PTI value not in use allocated", relRequestHas "PTI" "the PTI allocated", transportsSm releaseRequestName, smDeed "PDU session ID transported with the request", starts t3582] ++ ends)
  ++   story 3000 "Urear2x0" (know [isUe] ++ on (initiates ueReleaseProc) [relRequestHas smCauseIe "the reason of the release"] ++ ends)
  ++   story 4000 "Urear3x0" (know [isUe, releasesForErrors] ++ on (initiates ueReleaseProc) [relRequestHas smCauseIe "a 5GSM cause as 6.3.2.4 and 6.4.1.3 say"] ++ ends)
  ++   story 5000 "Urear4x0" (know [isNetwork, smMessageIs releaseRequestName, refusesRelease] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [smDeed "PDU SESSION RELEASE REJECT created", sendsSmMessage releaseRejectName] ++ ends)

def ure1Subject : Subject where
  title := "5GSM: the UE-requested release, part 1"
  members := [⟨mayReleaseDespiteBackOff.watch⟩, ⟨createsReleaseRequest.watch⟩, ⟨mayGiveReleaseRequestCause.watch⟩, ⟨releaseCauseForErrors.watch⟩, ⟨rejectsUnacceptedRelease.watch⟩]
  scenario := ure1Scenario
  together := Or.inr (by decide +kernel)

def ure2Scenario : List Event :=
  story 1000 "Urebr0x0" (know [isNetwork] ++ on buildsReleaseReject [relRejectHas smCauseIe "the reason of the rejection"] ++ ends)
  ++   story 2000 "Urebr1x0" (know [isUe, smMessageIs releaseRejectName] ++ lack [smMessageIs modificationRejectName] ++ on getsOwnAnswer [stops t3582, releasesPtiValue, releasesLocally] ++ ends)
  ++   story 2100 "Urebr1x1" (know [isUe, smMessageIs releaseRejectName, mbsAssociated] ++ lack [smMessageIs modificationRejectName] ++ on getsOwnAnswer [leavesMulticast] ++ ends)
  ++   story 3000 "Urebr2x0" (know [isUe] ++ lack [fifthExpiry] ++ on t3582Expires [resendsSm releaseRequestName, smDeed "PDU session information of the first sending sent again", starts t3582] ++ ends)
  ++   story 3100 "Urebr2x1" (know [isUe, fifthExpiry] ++ on t3582Expires [aborts ueReleaseProc, releasesPtiValue, releasesLocally, registersOverAccesses] ++ ends)
  ++   story 4000 "Urebr3x0" (know [isUe, smMessageIs modificationCommandName, releasingIt] ++ lack [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [ignores theMessage, continues ueReleaseProc] ++ ends)
  ++   story 5000 "Urebr4x0" (know [isUe, smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession, withIe accessTypeIe, userPlaneOnBoth] ++ lack [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [continues ueReleaseProc, continues nwReleaseProc] ++ ends)
  ++   story 5100 "Urebr4x1" (know [isUe, smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession, withIe accessTypeIe, userPlaneOnOtherOnly] ++ lack [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [continues ueReleaseProc, continues nwReleaseProc] ++ ends)

def ure2Subject : Subject where
  title := "5GSM: the UE-requested release, part 2"
  members := [⟨givesReleaseRejectCause.watch⟩, ⟨endsAtReleaseReject.watch⟩, ⟨repeatsReleaseRequest.watch⟩, ⟨ignoresCommandDuringRelease.watch⟩, ⟨releaseCollisionAtUe.watch⟩]
  scenario := ure2Scenario
  together := Or.inr (by decide +kernel)

def ure3Scenario : List Event :=
  story 1000 "Urecr0x0" (know [isUe, notForwardedBecause routingFailure, withReleaseRequestSent] ++ on getsSmNotForwarded [stops t3582, aborts ueReleaseProc, releasesPtiValue, releasesLocally, registersOverAccesses] ++ ends)
  ++   story 1100 "Urecr0x1" (know [isUe, notForwardedBecause routingFailure, withReleaseRequestSent, mbsAssociated] ++ on getsSmNotForwarded [leavesMulticast] ++ ends)
  ++   story 2000 "Urecr1x0" (know [isUe] ++ on restrictedRelease [delaysRelease, releasesPtiValue, releasesLocally, statusInNextRegistration] ++ ends)
  ++   story 3000 "Urecr2x0" (know [isUe, releasedWhileRestricted, mbsAssociated] ++ on releasesLocally [leavesMulticast] ++ ends)
  ++   story 4000 "Urecr3x0" (know [isUe, releasingIt, requestOverExisting] ++ lack [lastRequestAfterExpiry] ++ on requestCut [resendsSm releaseRequestName, stops t3582, starts t3582] ++ ends)
  ++   story 5000 "Urecr4x0" (know [isNetwork, smMessageIs releaseRequestName, sessionState stateInactive] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [comesToAnswer releaseRejectName 43] ++ ends)

def ure3Subject : Subject where
  title := "5GSM: the UE-requested release, part 3"
  members := [⟨abortsUnforwardedRelease.watch⟩, ⟨restrictedReleaseOptions.watch⟩, ⟨leavesMbsAfterRestrictedRelease.watch⟩, ⟨mayResendReleaseAfterCut.watch⟩, ⟨answersInactiveRelease.watch⟩]
  scenario := ure3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
