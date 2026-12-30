import FiveG.NrRrc.Paging
import FiveG.NrRrc.Uac
import FiveG.NrRrc.Reject
import FiveG.NrRrc.Story

/-! Rules of 5.3.2, 5.3.14 and 5.3.15 that a UE and its network respect together, each subject with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (story letters starts stops expires)

/-- A network pages two UEs and the UEs of one MBS session at a paging occasion. -/
def pagingNetworkScenario : List Event :=
  story 1 "NW" (aNetwork ++ uponCause (meetsInRrc pagingOccasion) [submitsRrc { name := paging, fields := [(ueIdentity, "ue-a"), (ueIdentity, "ue-b"), (tmgiField, "t1")] }] ++ settling)

def pagingNetworkSubject : Subject where
  title := "Paging sent by the network"
  members := [⟨pagingAtOccasion.watch⟩, ⟨pagingSeveralUes.watch⟩, ⟨pagingWithTmgis.watch⟩]
  scenario := pagingNetworkScenario
  together := Or.inr (by decide +kernel)

/-- A UE paged by the core network in RRC_IDLE, with a cause and one joined session among two; in RRC_INACTIVE paged by the RAN, then by the core network, then for a multicast session only; then, as a relay, for one of its remote UEs. -/
def pagingUeScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [FiveG.NrIdle.rrcIdle, hasValue pagingUpperIdentity "tmsi-7", pagingCauseSupported, pagingJoined "t1"] ++
    uponCause (receivesRrc { name := paging, fields := [(ueIdentity, "tmsi-7"), ("accessType tmsi-7", "non3GPP"), ("pagingCause tmsi-7", "voice"), (tmgiField, "t1"), (tmgiField, "t2")] })
      [pagingForwardsIdentity, pagingForwardsAccessType, pagingForwardsCause, pagingTmgi "t1"] [pagingTmgi "t2"] ++
    ceasing [FiveG.NrIdle.rrcIdle] ++ knowing [FiveG.NrIdle.inactive, hasValue pagingFullIRnti "irnti-3", pagingAi2] ++
    uponCause (receivesRrc { name := paging, fields := [(ueIdentity, "irnti-3")] }) [initiates "5.3.13" "mcs-PriorityAccess"] [initiates "5.3.13" "mt-Access", goesToIdle causeOther, pagingForwardsIdentity] ++
    uponCause (receivesRrc { name := paging, fields := [(ueIdentity, "tmsi-7")] }) [pagingForwardsIdentity, goesToIdle causeOther] ++
    knowing [pagingInactiveReception "t1"] ++
    uponCause (receivesRrc { name := paging, fields := [(tmgiField, "t1")] }) [actsAs "5.3.13.1d"] [pagingMonitorsGRnti] ++
    knowing [relayUe, pagingRemoteIdentity "remote-9"] ++
    uponCause (receivesRrc { name := paging, fields := [(ueIdentity, "remote-9")] }) [actsAs "5.8.9.9"] ++ settling)

def pagingUeSubject : Subject where
  title := "Paging received by the UE"
  members := [⟨pagingForwardsRecord.watch⟩, ⟨pagingCauseOnlyIfSupported.watch⟩, ⟨pagingResumesWithCause.watch⟩, ⟨pagingIdleOnCorePaging.watch⟩, ⟨pagingForwardsTmgis.watch⟩,
    ⟨pagingMulticastInactive.watch⟩, ⟨pagingRelaysToRemote.watch⟩]
  scenario := pagingUeScenario
  together := Or.inr (by decide +kernel)

/-- Upper layers ask for a check of category 3, which the draw bars; while T390 runs for it, again; then for category 0. The RRC layer asks for category 4, which has no barring parameters. Last, an IAB-MT makes no check. -/
def uacCheckScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [uacPerPlmnListed, uacCommonInSib1, uacExplicitOrCommon, uacCatEntry 3, uacSetIndexed 3, uacBarringTime 3 1000] ++
    uponCause (uacUpperCheck 3) [uacFor uacSelectsPlmnEntry 3, uacFor uacUsesEntry 3, uacFor uacSelectsCatEntryKind 3, uacFor uacSelectsSetKind 3, uacCheck 3, uacBarred 3,
      uacFor (starts t390) 3, uacT390Duration 3 900, uacInformsBarredKind] [uacFor uacSelectsNpnEntry 3, uacFor uacUsesCommon 3, uacFor uacSelectsIndexKind 3] ++
    uponCause (uacUpperCheck 3) [uacBarred 3, uacInformsBarredKind] [uacCheck 3] ++
    uponCause (uacUpperCheck 0) [uacAllowed 0, uacInformsAllowedKind] [uacCheck 0] ++
    uponCause (uacRrcCheck 4) [uacAllowed 4] [uacInformsAllowedKind] ++
    knowing [iabMt] ++ uponCause (uacUpperCheck 5) [] [uacCheck 5] ++ settling)

def uacCheckSubject : Subject where
  title := "Access barring check"
  members := [⟨uacNotForThese.watch⟩, ⟨uacOutcome.watch⟩, ⟨uacRunsCheck.watch⟩, ⟨uacSelectsEntry.watch⟩, ⟨uacUsesParameters.watch⟩, ⟨uacSelectsSet.watch⟩,
    ⟨uacTellsUpper.watch⟩, ⟨uacStartsT390.watch⟩, ⟨uacT390Value.watch⟩]
  scenario := uacCheckScenario
  together := Or.inr (by decide +kernel)

/-- T390 of category 8 expires, upper layers having been told of its barring; then T302 expires, after a resumption for multicast was barred without telling them. -/
def uacAlleviationScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [uacFor (timerRuns t390) 8, uacToldBarred 8] ++
    uponCause (uacFor (expires t390) 8) [uacFor uacAlleviatedKind 8, uacFor uacInformsAlleviationKind 8, actsAs "5.3.13.8"] [actsAs "5.3.13.1d"] ++
    knowing [timerRuns t302, uacMulticastResume] ++
    uponCause (expires t302) [uacFor uacAlleviatedKind 0, actsAs "5.3.13.1d"] [uacFor uacInformsAlleviationKind 0, actsAs "5.3.13.8"] ++ settling)

def uacAlleviationSubject : Subject where
  title := "Barring alleviation"
  members := [⟨uacAlleviation.watch⟩, ⟨uacTellsAlleviation.watch⟩, ⟨uacMulticastResumes.watch⟩, ⟨uacAfterTwoOrEight.watch⟩]
  scenario := uacAlleviationScenario
  together := Or.inr (by decide +kernel)

/-- A relay UE asked by upper layers to connect sends RRCSetupRequest and gets RRCReject with waitTime; it then waits in RRC_INACTIVE while T302 runs. -/
def rejectSetupScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [rejectUpperRequest, relayUe] ++
    uponCause (askedByUpper establishmentRequest) [starts t300, submitsRrc { name := rrcSetupRequest }] ++
    uponCause (receivesRrc { name := rrcReject, fields := [(waitTime, "s10")] })
      [stops t300, macReset, rejectReleasesMacGroup, (starts t302).of (letters "s10"), barringExceptZeroAndTwo, rejectSetupFailure, rejectPc5Indication] [actsAs "5.8.9.10"] ++
    knowing [FiveG.NrIdle.inactive] ++ uponCause (meetsInRrc "cell reselection") [] [rejectStopsPaging] ++ settling)

def rejectSetupSubject : Subject where
  title := "Reject of a setup"
  members := [⟨rejectStopsTimers.watch⟩, ⟨rejectResetsMac.watch⟩, ⟨rejectStartsT302.watch⟩, ⟨rejectTellsBarring.watch⟩, ⟨rejectRelayTells.watch⟩, ⟨rejectKeepsPaging.watch⟩]
  scenario := rejectSetupScenario
  together := Or.inr (by decide +kernel)

/-- An RRC_INACTIVE UE resumes for SDT at the request of upper layers, after T380 expired, with SRB2 resumed and no DRB active, and gets RRCReject. -/
def rejectResumeScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [FiveG.NrIdle.inactive, rejectForSdt, rejectT380Expired, rejectUpperResume, rejectSrb2Resumed] ++
    uponCause (askedByUpper "resumption of the RRC connection") [starts t319a, submitsRrc { name := rrcResumeRequest }] ++
    uponCause (receivesRrc { name := rrcReject })
      ([stops t319a, sdtOver, rejectResumeFailure, rejectPendingRna] ++ rejectKeys ++ rejectSrbSteps ++ rejectSrb2Steps ++ [rejectSuspendsSrb1])
      ([rejectSetupFailure, rejectSuspendsSdtBearers] ++ rejectDrbSteps) ++ settling)

def rejectResumeSubject : Subject where
  title := "Reject of a resumption"
  members := [⟨rejectEndsSdt.watch⟩, ⟨rejectTellsFailure.watch⟩, ⟨rejectSetsPendingRna.watch⟩, ⟨rejectDiscardsKeys.watch⟩, ⟨rejectSdtSteps.watch⟩, ⟨rejectSuspendsBearers.watch⟩]
  scenario := rejectResumeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
