import FiveG.Nas.ConfigurationSubjects
import FiveG.Nas.ConfigurationContent
import FiveG.Nas.ConfigurationCompletion

/-! The subjects of the generic UE configuration update in the network (24.501 5.4.4.1, 5.4.4.2, 5.4.4.4, 5.4.4.6, 8.2.19): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- Networks that start the update, from 5GMM-IDLE mode too, and over non-3GPP access. -/
def configurationStartedScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, connected .gpp]
    ++ on (isToUpdate taiList) [sends .gpp (configurationCommand (ackIe ++ newTaiListIe)), starts t3555, manages allowedNssai perAccess]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, registered .gpp, forSessionSignalling, signallingTransported]
    ++ lack [connected .gpp]
    ++ on (isToUpdate guti5g) [pages]
    ++ on (receives .gpp (serviceRequest 2)) [sends .gpp serviceAccept]
    ++ know [connected .gpp]
    ++ on (isToUpdate guti5g) [sends .gpp (configurationCommand (ackIe ++ newGutiIe)), starts t3555]
    ++ on (receives .gpp configurationComplete) [stops t3555]
    ++ ends
    ++ on (n1Released) []
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, registered .non, connected .non]
    ++ on (isToUpdate allowedNssai) [sends .non (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555]
    ++ ends)

def configurationStartedSubject : Subject where
  title := "NAS: configuration update, how the network starts it"
  members := [⟨startsConfigurationUpdate.watch⟩, ⟨updatesWhenConnected.watch⟩, ⟨mayReachToUpdate.watch⟩, ⟨mayGiveGutiAfterSignalling.watch⟩, ⟨givesGutiAfterPaging.watch⟩,
    ⟨onlyOver3gpp.watch⟩, ⟨managesParameters.watch⟩, ⟨commandHasContent.watch⟩, ⟨asksForAcknowledgement.watch⟩, ⟨startsT3555IfAcknowledged.watch⟩,
    ⟨leavesOut.watch⟩, ⟨mayGive.watch⟩, ⟨configurationCommandDirection.watch⟩, ⟨configurationCommandMandatory.watch⟩, ⟨configurationCommandOptional.watch⟩]
  scenario := configurationStartedScenario
  together := Or.inr (by decide +kernel)

/-- Networks that request a registration. -/
def configurationRequestsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, connected .gpp]
    ++ on (isToUpdate undeterminedAllowed) [sends .gpp (configurationCommand (bothIe)), starts t3555]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, registered .gpp, connected .gpp, allowedUnknown]
    ++ on (isToUpdate sliceSubscription) [sends .gpp (configurationCommand (bothIe ++ [0x91])), starts t3555]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, registered .gpp, connected .gpp]
    ++ on (isToUpdate redirectionToEpc) [sends .gpp (configurationCommand (bothIe ++ [0xc1])), starts t3555]
    ++ ends)

def configurationRequestsSubject : Subject where
  title := "NAS: configuration update, the registration that the network requests"
  members := [⟨requestsRegistrationWith.watch⟩, ⟨fitsItsContent.watch⟩, ⟨noAllowedIfUnknown.watch⟩, ⟨givesUpdate.watch⟩, ⟨requestsRegistration.watch⟩]
  scenario := configurationRequestsScenario
  together := Or.inr (by decide +kernel)

/-- Networks that give a configured NSSAI, an emergency indication, a "CAG information list" and an MBSR authorization. -/
def configurationItemsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, connected .gpp]
    ++ lack [registeringForOnboarding, registeredForOnboarding]
    ++ on (isToUpdate configuredNssai) [sends .gpp (configurationCommand (ackIe ++ tlv 0x31 [1, 1])), starts t3555]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, registered .gpp, connected .gpp]
    ++ on (isToUpdate emergencyIndication) [sends .gpp (configurationCommand (ackIe ++ tlv 0x44 [0x21])), starts t3555]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, registered .gpp, connected .gpp, hasEmergency, onlyViaCag]
    ++ lack [cagCell]
    ++ know ([emergencySession, sessionOn .gpp].map (·.of (session 5)))
    ++ know ([sessionOn .gpp].map (·.of (session 6)))
    ++ lack ([emergencySession, maSession].map (·.of (session 6)))
    ++ on (isToUpdate cagInformation) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x75 [])), starts t3555, (asksSmfRelease).of (session 6)] [(asksSmfRelease).of (session 5)]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, registered .gpp, connected .gpp, operatesAsMbsr, allowedAsUe]
    ++ know ([oamSession, sessionOn .gpp].map (·.of (session 5)))
    ++ lack ([emergencySession].map (·.of (session 5)))
    ++ on (isToUpdate mbsrNoLonger) [sends .gpp (configurationCommand (ackIe ++ tlv 0x5c [1])), starts t3555, (asksSmfRelease).of (session 5)]
    ++ ends)

def configurationItemsSubject : Subject where
  title := "NAS: configuration update, what the network gives"
  members := [⟨tellsStatus.watch⟩, ⟨mayFreeForCag.watch⟩, ⟨neverFreesEmergency.watch⟩, ⟨mayFreeOamSession.watch⟩]
  scenario := configurationItemsScenario
  together := Or.inr (by decide +kernel)

/-- S-NSSAIs that succeed or fail NSSAA, reach their maximum, or are replaced; NSAC with EAC mode or not; two UEs informed together. -/
def configurationSlicesScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp]
    ++ on (((isToUpdate nssaaSucceeded).of [1]).over .gpp) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1]))]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp]
    ++ on ((isToUpdate nssaaRevoked).of [2]) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1] ++ tlv 0x11 [0x12, 2]))]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, connected .gpp, supportsExtendedRejectedNssai]
    ++ on ((isToUpdate maximumReached).of [2]) [sends .gpp (configurationCommand (ackIe ++ tlv 0x68 [0x10, 0x21, 0x13, 2]))]
    ++ on ((isToUpdate maximumReached).of [2]) [sends .gpp (configurationCommand (ackIe ++ tlv 0x68 [0x10, 0x22, 0x13, 2]))]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, connected .gpp]
    ++ lack [supportsExtendedRejectedNssai]
    ++ on ((isToUpdate maximumReached).of [2]) [sends .gpp (configurationCommand (ackIe ++ tlv 0x11 [0x11, 2])), (starts localSliceTimer).of [2]]
    ++ ends
    ++ on ((expires localSliceTimer).of [2]) [(removesRejected forArea).of [2], sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 2]))]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork, connected .gpp, subjectToNsac.of [1], eacMode.of [1], subjectToNsac.of [2]]
    ++ lack [eacMode.of [2]]
    ++ on (isToUpdate allowedNssai) [performsNsac.of [1], sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1, 1, 2])), performsNsac.of [2]]
    ++ ends)

def configurationSlicesSubject : Subject where
  title := "NAS: configuration update, the S-NSSAIs"
  members := [⟨listsSlices.watch⟩, ⟨mayTimeRejection.watch⟩, ⟨shouldRejectInArea.watch⟩, ⟨shouldNotAllow.watch⟩, ⟨mayStartSliceTimer.watch⟩,
    ⟨mayRestoreSlice.watch⟩, ⟨admitsBeforeOrAfter.watch⟩, ⟨spreadsBackOff.watch⟩]
  scenario := configurationSlicesScenario
  together := Or.inr (by decide +kernel)

/-- Updates that the UE completes, with an emergency PDU session and without. -/
def configurationCompletedScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp]
    ++ lack [hasEmergency]
    ++ know ([sessionOn .gpp, sliceNoLongerAllowed].map (·.of (session 5)))
    ++ on (isToUpdate allowedNssai) [sends .gpp (configurationCommand (bothIe ++ tlv 0x15 [1, 1] ++ tlv 0x6c [0x21] ++ [0x81])), starts t3555]
    ++ ends
    ++ on (receives .gpp configurationComplete) [stops t3555, considersNewValid allowedNssai, considersOldInvalid allowedNssai, considersNewValid t3447Value, considersNewValid lpWusStatus, stores wusDisabledStatus, usesNext t3447, (notifiesForRelease).of (session 5), performs connectionRelease]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp]
    ++ know ([emergencySession, sessionOn .gpp].map (·.of (session 5)))
    ++ on (isToUpdate configuredNssai) [sends .gpp (configurationCommand (bothIe ++ tlv 0x31 [1, 1])), starts t3555]
    ++ ends
    ++ on (receives .gpp configurationComplete) [stops t3555, considersNewValid configuredNssai, considersOldInvalid configuredNssai] [performs connectionRelease]
    ++ ends)

def configurationCompletedSubject : Subject where
  title := "NAS: configuration update, the completion in the network"
  members := [⟨stopsT3555.watch⟩, ⟨takesNewConfiguration.watch⟩, ⟨networkUsesT3447.watch⟩, ⟨endsSessionsOfSlices.watch⟩, ⟨releasesAfterUpdate.watch⟩,
    ⟨keepsEmergencyConnection.watch⟩]
  scenario := configurationCompletedScenario
  together := Or.inr (by decide +kernel)

/-- Updates that fail with a new 5G-GUTI; the paging with the old and the new one; a UE that answers with the old one. -/
def configurationUnsureScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate guti5g) [sends .gpp (configurationCommand (ackIe ++ newGutiIe ++ newTaiListIe)), starts t3555]
    ++ ends
    ++ on (lowerLayerFailure) [considersOldValid guti5g, considersNewValid guti5g, considersOldValid taiList, considersNewValid taiList]
    ++ on (isToReach pendingData) [pagesWith oldIdentity, pagesWith oldArea, pagesWith newArea, pages]
    ++ ends
    ++ on (expires t3513) [pagesWith newIdentity, pagesWith newArea, pages] [pagesWith oldArea]
    ++ ends
    ++ on (receives .gpp (serviceRequest 2)) [considersNewValid guti5g, considersOldInvalid guti5g, considersNewValid taiList]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp, inBothTaiLists]
    ++ on (isToUpdate guti5g) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x77 (gutiIdentity [0x00, 0xf1, 0x10] [1, 0, 0x40, 9, 9, 9, 9]))), starts t3555]
    ++ ends
    ++ on (lowerLayerFailure) [considersOldValid guti5g, considersNewValid guti5g]
    ++ on (isToReach pendingData) [pagesWith oldIdentity, pages]
    ++ ends
    ++ on (receives .gpp (serviceRequest 2)) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x77 (gutiIdentity [0x00, 0xf1, 0x10] [1, 0, 0x40, 9, 9, 9, 9])))]
    ++ ends)

def configurationUnsureSubject : Subject where
  title := "NAS: configuration update, the new 5G-GUTI after a failure"
  members := [⟨keepsBothValid.watch⟩, ⟨mayPageAsBefore.watch⟩, ⟨shouldPageInNewArea.watch⟩, ⟨mayPageAsNow.watch⟩, ⟨pagesInNewArea.watch⟩,
    ⟨mayUpdateAgain.watch⟩, ⟨updatesAgain.watch⟩]
  scenario := configurationUnsureScenario
  together := Or.inr (by decide +kernel)

/-- Updates that fail without a new 5G-GUTI; T3555 that expires five times. -/
def configurationRepeatedScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate ladnInformation) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x79 [1, 2])), starts t3555]
    ++ ends
    ++ on (lowerLayerFailure) [aborts configurationUpdate]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate allowedNssai) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555]
    ++ ends
    ++ on (lowerLayerFailure) []
    ++ on (expires t3555) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate allowedNssai) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555]
    ++ ends
    ++ on (expires t3555) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555] [aborts configurationUpdate]
    ++ ends
    ++ on (expires t3555) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555] [aborts configurationUpdate]
    ++ ends
    ++ on (expires t3555) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555] [aborts configurationUpdate]
    ++ ends
    ++ on (expires t3555) [sends .gpp (configurationCommand (ackIe ++ tlv 0x15 [1, 1])), starts t3555] [aborts configurationUpdate]
    ++ ends
    ++ on (expires t3555) [aborts configurationUpdate] [starts t3555]
    ++ ends)

def configurationRepeatedSubject : Subject where
  title := "NAS: configuration update, failures in the network"
  members := [⟨abortsAfterFailure.watch⟩, ⟨abortsOrSendsAgain.watch⟩, ⟨networkRepeats.watch⟩, ⟨networkDoesNotAbortYet.watch⟩, ⟨networkAbortsAtFifth.watch⟩,
    ⟨networkStopsRepeating.watch⟩]
  scenario := configurationRepeatedScenario
  together := Or.inr (by decide +kernel)

/-- A request of the UE that comes before the completion. -/
def configurationOvertakenScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate ladnInformation) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x79 [1, 2])), starts t3555]
    ++ ends
    ++ on (receives .gpp (ueRequest false [.gpp] 0 gutiExample)) [aborts configurationUpdate, continues ueDeregistration]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp]
    ++ on (isToUpdate ladnInformation) [sends .gpp (configurationCommand (ackIe ++ tlvE 0x79 [1, 2])), starts t3555]
    ++ ends
    ++ on (receives .gpp (serviceRequest 0)) [continues configurationUpdate, continues serviceProcedure] [aborts configurationUpdate]
    ++ ends)

def configurationOvertakenSubject : Subject where
  title := "NAS: configuration update, collisions in the network"
  members := [⟨updateIsOvertaken.watch⟩, ⟨updateGoesOnBeside.watch⟩, ⟨updateIsNotAborted.watch⟩]
  scenario := configurationOvertakenScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
