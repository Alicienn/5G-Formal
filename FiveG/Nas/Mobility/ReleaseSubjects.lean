import FiveG.Nas.Mobility.Release
import FiveG.Nas.Story

/-! The subjects of the release of the N1 NAS signalling connection, and timer T3540 (24.501 5.3.1.3). -/
namespace FiveG.Nas

def mmRelease0Scenario : List Event :=
  story 1000 "L0r0c0u" (know [isUe] ++ on asReleased [entersIdle, considersReleased] ++ ends)
  ++ story 1100 "L0r1c0u" (know [isUe, eCallOnlyMode, connectionForEcall] ++ on asReleased [stops t3444, starts t3444] ++ ends)
  ++ story 1200 "L0r1c1u" (know [isUe, eCallOnlyMode, connectionForTestCall] ++ on asReleased [stops t3445, starts t3445] ++ ends)
  ++ story 1300 "L0r2c0u" (know [isUe, listACause] ++ on getsCauseValue [starts t3540] ++ ends)
  ++ story 1400 "L0r3c0u" (know [isUe, cause3or6] ++ on getsCauseValue [starts t3540] ++ ends)
  ++ story 1500 "L0r4c0u" (know [isUe] ++ on getsAuthenticationReject [starts t3540] ++ ends)
  ++ story 1600 "L0r5c0u" (know [isUe, caseIOf5617, startedFromIdle] ++ on getsServiceReject [starts t3540] ++ ends)
  ++ story 1700 "L0r5c2u" (know [isUe, cause28] ++ lack [emergencySessionEstablished] ++ on getsServiceReject [starts t3540] ++ ends)
  ++ story 1800 "L0r5c4u" (know [isUe, startedT3448, startedFromIdle] ++ on getsServiceReject [starts t3540] ++ ends)
  ++ story 1900 "L0r6c0u" (know [isUe, on3gpp, noPendingNssaiNorDeletion, setNoFollowOn, noUplinkToRestore, noAllowedToRestore, idleOrReleaseAsked, noUserPlaneSetUp, noPc5Need] ++ on getsRegistrationAccept [starts t3540] ++ ends)
  ++ story 2000 "L0r6c1u" (know [isUe, on3gpp, noPendingNssaiNorDeletion, setNoFollowOn, noUplinkToRestore, noAllowedToRestore, idleOrReleaseAsked, releaseAskedAndSupported, noPc5Need] ++ on getsRegistrationAccept [starts t3540] ++ ends)
  ++ story 2100 "L0r6c2u" (know [isUe, startedT3448] ++ on getsRegistrationAccept [starts t3540] ++ ends)
  ++ story 2200 "L0r7c0u" (know [isUe, gaveUnavailabilityNoStart] ++ on completesRegistration [starts t3540] ++ ends)

def mmRelease0Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, release, part 1"
  members := [⟨idleWhenAsReleased.watch⟩, ⟨restartsEcallTimers.watch⟩, ⟨t3540AfterCause.watch⟩, ⟨t3540MayAfterCause3or6.watch⟩, ⟨t3540MayAfterAuthenticationReject.watch⟩, ⟨t3540AfterServiceReject.watch⟩, ⟨t3540AfterRegistrationAccept.watch⟩, ⟨t3540MayAfterUnavailability.watch⟩]
  scenario := mmRelease0Scenario
  together := Or.inr (by decide +kernel)

def mmRelease1Scenario : List Event :=
  story 1000 "L1r0c0u" (know [isUe, cause9or10] ++ on getsRegistrationReject [starts t3540] ++ ends)
  ++ story 1100 "L1r1c0u" (know [isUe, registrationRequestedForSlices, noUserPlaneSetUp] ++ on getsConfigurationCommand [starts t3540] ++ ends)
  ++ story 1200 "L1r2c0u" (know [isUe, on3gpp, serviceNeedsNoUserPlane, noAllowedToRestore, startedFromIdle, noUserPlaneSetUp, noPc5Need] ++ on getsServiceAccept [starts t3540] ++ ends)
  ++ story 1300 "L1r2c2u" (know [isUe, on3gpp, askedPagingRejectionWithCommand] ++ on getsServiceAccept [starts t3540] ++ ends)
  ++ story 1400 "L1r2c3u" (know [isUe, startedT3448, startedFromIdle] ++ on getsServiceAccept [starts t3540] ++ ends)
  ++ story 1500 "L1r3c0u" (know [isUe, usesControlPlane, noMoreDataAsked] ++ on getsServiceAccept [starts t3540] ++ ends)
  ++ story 1600 "L1r4c0u" (know [isUe, usesControlPlane] ++ on sendsCiotTransport [starts t3540] ++ ends)
  ++ story 1700 "L1r5c0u" (know [isUe, on3gpp, cagRefusesCell] ++ lack [emergencySessionEstablished] ++ on completesUpdateOrRegistration [starts t3540] ++ ends)
  ++ story 1800 "L1r6c0u" (know [isUe] ++ on getsCause22Elsewhere [starts t3540] ++ ends)
  ++ story 1900 "L1r7c0u" (know [isUe] ++ on getsDeregistrationAccept [starts t3540] ++ ends)

def mmRelease1Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, release, part 2"
  members := [⟨t3540AfterRegistrationReject.watch⟩, ⟨t3540AfterRegistrationAsked.watch⟩, ⟨t3540AfterServiceAccept.watch⟩, ⟨t3540MayAfterNoMoreData.watch⟩, ⟨t3540MayAfterLastData.watch⟩, ⟨t3540AfterCagRefusal.watch⟩, ⟨t3540AfterCause22.watch⟩, ⟨t3540AfterDeregistrationAccept.watch⟩]
  scenario := mmRelease1Scenario
  together := Or.inr (by decide +kernel)

def mmRelease2Scenario : List Event :=
  story 1000 "L2r0c0u" (know [isUe, reregistrationRequired] ++ on completesNetworkDeregistration [starts t3540] ++ ends)
  ++ story 1100 "L2r1c0u" (know [isUe, t3540Case "a"] ++ on (expires t3540) [performs n1Release] ++ ends)
  ++ story 1200 "L2r1c8u" (know [isUe, t3540Case "j"] ++ on (expires t3540) [performs n1Release] ++ ends)
  ++ story 1300 "L2r1c15u" (know [isUe, t3540Case "l"] ++ on (expires t3540) [performs n1Release, registrationAs55122] ++ ends)
  ++ story 1400 "L2r2c0u" (know [isUe, t3540Case "a"] ++ on emergencyAsked [stops t3540, performs n1Release, proceedsAs551] ++ ends)
  ++ story 1500 "L2r2c4u" (know [isUe, t3540Case "e"] ++ on emergencyAsked [stops t3540, performs n1Release, proceedsAs551] ++ ends)
  ++ story 1600 "L2r2c7u" (know [isUe, t3540Case "i", noUserPlaneSetUp] ++ on emergencyAsked [stops t3540, performs n1Release, proceedsAs561] ++ ends)
  ++ story 1700 "L2r3c0u" (know [isUe, t3540Case "a1"] ++ on emergencyAsked [stops t3540, performs n1Release, proceedsAs561] ++ ends)
  ++ story 1800 "L2r4c0u" (know [isUe, t3540Case "a1", notRejectedByReject] ++ on imsServiceAsked [stops t3540, performs n1Release, proceedsAs561] ++ ends)
  ++ story 1900 "L2r5c0u" (know [isUe, t3540Case "b"] ++ on userPlaneSetUp [stops t3540] ++ ends)
  ++ story 2000 "L2r5c3u" (know [isUe, t3540Case "m"] ++ on userPlaneSetUp [stops t3540] ++ ends)
  ++ story 2100 "L2r5c5u" (know [isUe, t3540Case "f", signallingForEmergency] ++ on userPlaneSetUp [stops t3540, sendsSignallingOnConnection] ++ ends)
  ++ story 2200 "L2r6c0u" (know [isUe, t3540Case "b"] ++ on userPlaneSetUp [sendsSignallingOnConnection, sendsDataOnUserPlane] ++ ends)
  ++ story 2300 "L2r6c1u" (know [isUe, t3540Case "f"] ++ on userPlaneSetUp [sendsSignallingOnConnection, sendsDataOnUserPlane] ++ ends)
  ++ story 2400 "L2r6c2u" (know [isUe, t3540Case "e"] ++ on userPlaneSetUp [sendsDataOnUserPlane] ++ ends)
  ++ story 2500 "L2r7c0u" (know [isUe, t3540Case "b"] ++ on getsNetworkDeregistration [stops t3540, respondsDeregistration] ++ ends)
  ++ story 2600 "L2r7c1u" (know [isUe, t3540Case "f"] ++ on getsNetworkDeregistration [stops t3540, respondsDeregistration] ++ ends)
  ++ story 2700 "L2r7c2u" (know [isUe, t3540Case "i"] ++ on getsNetworkDeregistration [stops t3540, respondsDeregistration] ++ ends)

def mmRelease2Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, release, part 3"
  members := [⟨t3540AfterReregistrationAsked.watch⟩, ⟨t3540Expiry.watch⟩, ⟨t3540StopsForEmergency.watch⟩, ⟨t3540MayStopAfterServiceReject.watch⟩, ⟨t3540MayStopForIms.watch⟩, ⟨t3540StopsWithUserPlane.watch⟩, ⟨t3540MaySendWithUserPlane.watch⟩, ⟨t3540StopsForDeregistration.watch⟩]
  scenario := mmRelease2Scenario
  together := Or.inr (by decide +kernel)

def mmRelease3Scenario : List Event :=
  story 1000 "L3r0c0u" (know [isUe, t3540Case "b"] ++ lack [commandWithoutAck, commonIsStatus] ++ on getsCommonMessage [stops t3540, respondsCommon] ++ ends)
  ++ story 1100 "L3r0c1u" (know [isUe, t3540Case "f"] ++ lack [commandWithoutAck, commonIsStatus] ++ on getsCommonMessage [stops t3540, respondsCommon] ++ ends)
  ++ story 1200 "L3r0c2u" (know [isUe, t3540Case "i"] ++ lack [commandWithoutAck, commonIsStatus] ++ on getsCommonMessage [stops t3540, respondsCommon] ++ ends)
  ++ story 1300 "L3r1c0u" (know [isUe, t3540Case "b", noUserPlaneSetUp] ++ on otherServiceAsked [] [initiatesNasSignalling] ++ ends)
  ++ story 1400 "L3r1c1u" (know [isUe, t3540Case "f", noUserPlaneSetUp] ++ on otherServiceAsked [] [initiatesNasSignalling] ++ ends)
  ++ story 1500 "L3r1c2u" (know [isUe, t3540Case "i", noUserPlaneSetUp] ++ on otherServiceAsked [] [initiatesNasSignalling] ++ ends)
  ++ story 1600 "L3r2c0u" (know [isUe, t3540Case "b"] ++ on getsDlTransport [stops t3540] ++ ends)
  ++ story 1700 "L3r2c1u" (know [isUe, t3540Case "f"] ++ on getsDlTransport [stops t3540] ++ ends)
  ++ story 1800 "L3r2c2u" (know [isUe, t3540Case "i"] ++ on getsDlTransport [stops t3540] ++ ends)
  ++ story 1900 "L3r3c0u" (know [isUe, t3540Case "b"] ++ on getsDlTransport [sendsSignallingOnConnection] ++ ends)
  ++ story 2000 "L3r3c1u" (know [isUe, t3540Case "f"] ++ on getsDlTransport [sendsSignallingOnConnection] ++ ends)
  ++ story 2100 "L3r3c2u" (know [isUe, t3540Case "i"] ++ on getsDlTransport [sendsSignallingOnConnection] ++ ends)
  ++ story 2200 "L3r4c0u" (know [isUe, t3540Case "b"] ++ on getsNotificationA [stops t3540, sendsSignallingOnConnection] ++ ends)
  ++ story 2300 "L3r4c1u" (know [isUe, t3540Case "f"] ++ on getsNotificationA [stops t3540, sendsSignallingOnConnection] ++ ends)
  ++ story 2400 "L3r4c2u" (know [isUe, t3540Case "i"] ++ on getsNotificationA [stops t3540, sendsSignallingOnConnection] ++ ends)
  ++ story 2500 "L3r5c0u" (know [isUe, t3540Case "b"] ++ on initiatesUpdateFor [stops t3540] ++ ends)
  ++ story 2600 "L3r5c1u" (know [isUe, t3540Case "f"] ++ on initiatesUpdateFor [stops t3540] ++ ends)
  ++ story 2700 "L3r5c2u" (know [isUe, t3540Case "i"] ++ on initiatesUpdateFor [stops t3540] ++ ends)
  ++ story 2800 "L3r6c0u" (know [isUe, t3540Case "c"] ++ on asReleased [stops t3540, registrationAs55135] ++ ends)
  ++ story 2900 "L3r6c1u" (know [isUe, t3540Case "d"] ++ on asReleased [stops t3540, registrationAs55135] ++ ends)
  ++ story 3000 "L3r6c2u" (know [isUe, t3540Case "e"] ++ on asReleased [stops t3540, registrationAs55132] ++ ends)
  ++ story 3100 "L3r7c0u" (know [isUe, t3540Case "m"] ++ on nasSignallingAsked [stops t3540] ++ ends)

def mmRelease3Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, release, part 4"
  members := [⟨t3540StopsForCommon.watch⟩, ⟨t3540WaitsForOtherServices.watch⟩, ⟨t3540StopsForDlTransport.watch⟩, ⟨t3540MaySignalAfterDlTransport.watch⟩, ⟨t3540StopsForNotification.watch⟩, ⟨t3540StopsForUpdate.watch⟩, ⟨t3540StopsWhenReleased.watch⟩, ⟨t3540StopsForSignalling.watch⟩]
  scenario := mmRelease3Scenario
  together := Or.inr (by decide +kernel)

def mmRelease4Scenario : List Event :=
  story 1000 "L4r0c0u" (know [isUe, t3540Case "m"] ++ on ciotDataToSend [] [sendsCiotControlPlane] ++ ends)
  ++ story 1100 "L4r1c0u" (know [isUe, t3540Case "b"] ++ on exceptionDataAsked [stops t3540, performs n1Release, proceedsAs56122] ++ ends)
  ++ story 1200 "L4r1c1u" (know [isUe, t3540Case "j"] ++ on exceptionDataAsked [stops t3540, performs n1Release, proceedsAs56122] ++ ends)
  ++ story 1300 "L4r1c2u" (know [isUe, t3540Case "m"] ++ on exceptionDataAsked [stops t3540, performs n1Release, proceedsAs56122] ++ ends)
  ++ story 1400 "L4r2c0u" (know [isUe, followOnUnusable] ++ on completesRegistration [releasesUponCompletion] ++ ends)
  ++ story 1500 "L4r3c0u" (know [isUe] ++ lack [runs t3540] ++ on entersPlmnSearchState [performs n1Release] ++ ends)
  ++ story 1600 "L4r4c0u" (know [isUe, gaveUnavailabilityInDeregistration] ++ lack [runs t3540] ++ on completesUeDeregistration [performs n1Release, enters deregisteredNoCell] ++ ends)
  ++ story 1700 "L4r5c0u" (know [isUe, gaveUnavailabilityInRegistration] ++ lack [runs t3540] ++ on completesRegistration [performs n1Release, enters noCellAvailable] ++ ends)

def mmRelease4Subject : Subject where
  title := "5GMM: N1 NAS signalling connection, release, part 5"
  members := [⟨t3540NoCiotData.watch⟩, ⟨t3540MayStopForException.watch⟩, ⟨mayReleaseWhenFollowOnUnusable.watch⟩, ⟨mayReleaseInPlmnSearch.watch⟩, ⟨releasesAfterUnavailableDeregistration.watch⟩, ⟨releasesAfterUnavailableRegistration.watch⟩]
  scenario := mmRelease4Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
