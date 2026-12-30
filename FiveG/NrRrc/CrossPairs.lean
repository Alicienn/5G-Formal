import FiveG.NrRrc.General
import FiveG.NrRrc.Release

/-! Pairs of rules of different slices of 5.3 about the same messages, settled here because neither file imports the other. -/
namespace FiveG.NrRrc

/-- After an RRC connection whose AS security activation failed, the network releases it and redirects the UE to another NR frequency. -/
def crossReleaseRedirect : RrcDeed [submission rrcRelease] :=
  gets { name := securityModeFailure } (submitsRrc (releaseMsg [(redirectedCarrierInfo, "nr")])) [inConnected]
def generalReleaseOnFailure_with_releaseMayRedirect : Agree generalReleaseOnFailure releaseMayRedirect := ⟨crossReleaseRedirect, by decide +kernel⟩

/-- The establishment of a further radio bearer fails while SRB2 and a DRB are up, and the network suspends the connection rather than releasing it fully. -/
def crossSuspendAfterBearerFailure : RrcDeed [submission rrcRelease] :=
  upon generalBearerSetupFailed (submitsRrc (releaseMsg [(suspendConfig, present)])) [inConnected, srb2Up, drbUp]
def generalReleaseOnFailure_with_releaseSuspendNeedsBearers : Agree generalReleaseOnFailure releaseSuspendNeedsBearers := ⟨crossSuspendAfterBearerFailure, by decide +kernel⟩

end FiveG.NrRrc
