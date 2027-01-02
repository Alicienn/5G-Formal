import FiveG.Nas.Story
import FiveG.Nas.ServiceInitiation
import FiveG.Nas.ServiceRequestContent
import FiveG.Nas.ControlPlaneRequest
import FiveG.Nas.ServiceAccept
import FiveG.Nas.ServiceNetwork
import FiveG.Nas.ServiceSessions
import FiveG.Nas.ServiceEmergency
import FiveG.Nas.ServiceReject
import FiveG.Nas.ServiceFailure
import FiveG.Nas.ServiceNetworkReject

/-! The subjects of the service request procedure (24.501 5.6.1, 8.2.16 to 8.2.18): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- A UE in each of the situations that let it start the procedure or keep it from doing so. -/
def serviceStartScenario : List Event :=
  story 1000 "UE1" (know [isUe, updated, inTaiList]
    ++ lack [specificProcedure, nonAllowedArea, refusedElevated, refusedHighPriority, registeredForEmergency, recentEmergency, musimUe, signallingForDistantLadn, dataForDistantLadn, usesControlPlane, forEmergency, emergencyOnOther]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ lack [updated]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, updated, inTaiList, specificProcedure]
    ++ on (isToRequestService caseC) []
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, updated]
    ++ lack [inTaiList]
    ++ on (isToRequestService caseC) []
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0)] ++ ends
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, updated, inTaiList]
    ++ lack [connected .gpp]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0), starts t3517] ++ ends
    ++ on (isToRequestService caseH) [aborts serviceProcedure, stops t3517, sends .gpp (serviceRequest 4)]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, registeredForEmergency]
    ++ on (isToRequestService caseO) []
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, dataForDistantLadn]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 9000 "UE9" (know [isUe, usesControlPlane, wbN1, updated, inTaiList]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0)]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe, nonAllowedArea]
    ++ lack [highPriority, forEmergency]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 11000 "UE11" (know [isUe, updated, inTaiList, nonAllowedArea, dataOffChange]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 6)]
    ++ on (receives .gpp (serviceReject 28)) []
    ++ ends
    ++ on (isToRequestService caseC) []
    ++ ends)
  ++ story 12000 "UE12" (know [isUe, updated, inTaiList, nonAllowedArea, highPriority, highPriorityNotExempt]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 5)]
    ++ on (receives .gpp (serviceReject 28)) []
    ++ ends
    ++ on (isToRequestService caseC) []
    ++ ends)
  ++ story 13000 "UE13" (know [isUe, updated, inTaiList, nonAllowedArea, highPriority]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 5)]
    ++ on (receives .gpp (serviceReject 28)) [sends .gpp (serviceRequest 5)]
    ++ ends)

def serviceStartSubject : Subject where
  title := "NAS: service request, when the UE starts it"
  members := [⟨invokesService.watch⟩, ⟨invokesOnlyIfUpdated.watch⟩, ⟨invokesOnce.watch⟩, ⟨restartsForEmergency.watch⟩, ⟨noReleaseInEmergency.watch⟩, ⟨noServiceForDistantLadn.watch⟩,
    ⟨controlPlaneMessage.watch⟩, ⟨heldInNonAllowedArea.watch⟩, ⟨heldAfterElevated.watch⟩, ⟨heldAfterHighPriority.watch⟩, ⟨mayTryAgainWithHighPriority.watch⟩]
  scenario := serviceStartScenario
  together := Or.inr (by decide +kernel)

/-- T3525, T3346, T3447 and T3448 that run, and access that is barred, when the UE wants service. -/
def serviceHeldScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [highPriority, forEmergency, onNewPlmn, nbN1]
    ++ [(.deed, starts t3525)]
    ++ on (isToRequestService caseC) []
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ lack [highPriority, forEmergency, nbN1]
    ++ [(.deed, starts t3346)]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ lack [highPriority, forEmergency, reachedWhileConnected, nbN1]
    ++ [(.deed, starts t3447)]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, viaControlPlane]
    ++ lack [connected .gpp, highPriority, forEmergency, nbN1]
    ++ [(.deed, starts t3448)]
    ++ on (isToRequestService caseD) []
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [highPriority, forEmergency, reachedWhileConnected, nbN1]
    ++ [(.deed, starts t3447)]
    ++ on (isToRequestService caseD) [performs staysInCell, performs cellReselection]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, accessCategory 4]
    ++ lack [highPriority, forEmergency, nbN1]
    ++ [(.deed, starts t3346)]
    ++ on (isToRequestService caseD) [performs congestionNotice]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, updated, inTaiList, pagedForNon3gpp, normalOverNon3gpp]
    ++ [(.deed, starts t3346)]
    ++ on (isToRequestService caseA) [stops t3346, sends .non (serviceRequest 2 (tlv 0x25 [0, 0]))]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, updated, inTaiList]
    ++ on (isToRequestService caseC) [] ++ on accessBarred [performs staysInCell] ++ ends ++ know [serviceNeeded]
    ++ on barringAlleviated [sends .gpp (serviceRequest 0)]
    ++ ends)
  ++ story 9000 "UE9" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0), starts t3517, enters serviceInitiated]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe, rrcInactive, connected .non]
    ++ on (receives .non (otherMessage 0x65 [1])) [entersIdle.over .gpp, sends .gpp (serviceRequest 2)]
    ++ ends)

def serviceHeldSubject : Subject where
  title := "NAS: service request, the timers that hold it"
  members := [⟨heldByT3525.watch⟩, ⟨heldByT3346.watch⟩, ⟨heldByT3447.watch⟩, ⟨heldByT3448.watch⟩, ⟨heldStaysInCell.watch⟩, ⟨heldNotice.watch⟩,
    ⟨pagedForNon3gppDespiteT3346.watch⟩, ⟨startsOnceFree.watch⟩, ⟨startsProcedure.watch⟩, ⟨notifiedWhileInactive.watch⟩]
  scenario := serviceHeldScenario
  together := Or.inr (by decide +kernel)

/-- The counter is reset after a registration update, and when the UE moves to 5GMM-DEREGISTERED. -/
def serviceCounterScenario : List Event :=
  story 1000 "UE1" (know [isUe, byUpdate]
    ++ on (registrationSucceeds .gpp) [resets serviceCounter]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (receives .gpp (networkRequest false [.gpp] (causeIe 7))) [(enters noSupi).over .gpp, resets serviceCounter]
    ++ ends)

def serviceCounterSubject : Subject where
  title := "NAS: service request, the attempt counter"
  members := [⟨updateResetsCounter.watch⟩, ⟨deregistrationResetsCounter.watch⟩]
  scenario := serviceCounterScenario
  together := Or.inr (by decide +kernel)

/-- The request in each of its cases. -/
def serviceRequestContentScenario : List Event :=
  story 1000 "UE1" (know [isUe, needsNonCleartext]
    ++ lack [connected .gpp]
    ++ know ([sessionOn .gpp, alwaysOn].map (·.of (session 5)))
    ++ lack ([userPlaneOn, outsideNsAos, outsideSliceTas, outsideLadn].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 (tlvE 0x71 (serviceRequest 0 (tlv 0x40 [0x20, 0]))))]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (isToRequestService caseG) [sends .gpp (serviceRequest 2 ([]))]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, highPriority]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 5 ([]))]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ on (isToRequestService caseO) [sends .gpp (serviceRequest 0 (tlv 0x29 [1]))]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (isToRequestService caseL) [sends .gpp (serviceRequest 0 ([]))] ++ ends ++ on (receives .gpp serviceAccept) [] ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe]
    ++ lack [uplinkPending]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 3 ([]))]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, uplinkPending]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 9000 "UE9" (know [isUe]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([]))]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe, nonAllowedArea, dataOffChange]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 6 ([]))]
    ++ ends)
  ++ story 11000 "UE11" (know [isUe, emergencyOnOther]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 12000 "UE12" (know [isUe, gutiIs gutiExample]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)

def serviceRequestContentSubject : Subject where
  title := "NAS: service request, what the request contains"
  members := [⟨containerFromIdle.watch⟩, ⟨typeMobileTerminated.watch⟩, ⟨typeHighPriority.watch⟩, ⟨typeSignalling.watch⟩, ⟨typeEmergency.watch⟩, ⟨typeData.watch⟩,
    ⟨typeFallback.watch⟩, ⟨typeElevated.watch⟩, ⟨noEmergencyBesideOther.watch⟩, ⟨givesTmsi.watch⟩]
  scenario := serviceRequestContentScenario
  together := Or.inr (by decide +kernel)

/-- The IEs about PDU sessions and those of a MUSIM UE. -/
def serviceRequestStatusScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ on (isToRequestService caseJ) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (isToRequestService caseM) [sends .gpp (serviceRequest 0 (tlv 0x29 [1]))]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, pagedForNon3gpp]
    ++ know ([sessionOn .non, sliceAllowed, allowedOver3gpp].map (·.of (session 5)))
    ++ lack ([outsideNsAos, dataOff].map (·.of (session 5)))
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 (tlv 0x25 [0x20, 0]))]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (isToRequestService caseP) [sends .gpp (serviceRequest 2 (tlv 0x29 [2]))]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, wantsPagingRestriction]
    ++ on (isToRequestService caseO) [sends .gpp (serviceRequest 0 (tlv 0x29 [1] ++ tlv 0x28 [1]))]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, needsSessionStatus]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 (tlv 0x50 [0x20, 0]))]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, nonAllowedArea]
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 ([])), performs uplinkStatusRestrictions]
    ++ ends)
  ++ story 9000 "UE9" (know [isUe, nonAllowedArea]
    ++ on (isToRequestService caseB) [sends .gpp (serviceRequest 2 (tlv 0x25 [0, 0])), performs allowedStatusRestrictions, performs uplinkStatusRestrictions]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe, nbN1, uplinkPending, establishedUserPlanes 1, maximumUserPlanes 2]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)

def serviceRequestStatusSubject : Subject where
  title := "NAS: service request, the optional IEs of the request"
  members := [⟨includesUplinkStatus.watch⟩, ⟨noUplinkStatus.watch⟩, ⟨noUplinkStatusWithoutData.watch⟩, ⟨includesAllowedStatus.watch⟩, ⟨noAllowedStatus.watch⟩, ⟨asksRelease.watch⟩,
    ⟨rejectsPaging.watch⟩, ⟨mayAskReleaseToo.watch⟩, ⟨noOtherRequestTypeInM.watch⟩, ⟨includesPagingRestriction.watch⟩, ⟨noMusimIes.watch⟩, ⟨includesSessionStatus.watch⟩,
    ⟨mayIncludeSessionStatus.watch⟩, ⟨restrictsInNonAllowedArea.watch⟩, ⟨allowedStatusInNonAllowedArea.watch⟩, ⟨notTooManyInNb.watch⟩]
  scenario := serviceRequestStatusScenario
  together := Or.inr (by decide +kernel)

/-- PDU sessions with and without data, always-on, for LADN, outside the area of their slice, over non-3GPP access. -/
def serviceRequestSessionsScenario : List Event :=
  story 1000 "UE1" (know [isUe, uplinkPending]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ know ([sessionOn .gpp].map (·.of (session 6)))
    ++ lack ([dataPending, alwaysOn, inMulticast].map (·.of (session 6)))
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ know ([sessionOn .gpp, alwaysOn].map (·.of (session 5)))
    ++ lack ([userPlaneOn].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ know ([sessionOn .gpp, alwaysOn, outsideNsAos].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ know ([sessionOn .gpp, ladnSession, outsideLadn].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([]))]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, uplinkPending]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ know ([sessionOn .gpp].map (·.of (session 6)))
    ++ lack ([dataPending, alwaysOn, inMulticast].map (·.of (session 6)))
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, uplinkPending]
    ++ know ([sessionOn .gpp, dataPending, inMulticast].map (·.of (session 5)))
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe]
    ++ know ([sessionOn .non, sliceAllowed, allowedOver3gpp].map (·.of (session 5)))
    ++ lack ([outsideNsAos, dataOff].map (·.of (session 5)))
    ++ on (isToRequestService caseB) [sends .gpp (serviceRequest 2 (tlv 0x25 [0x20, 0]))]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe]
    ++ know ([sessionOn .non].map (·.of (session 5)))
    ++ lack ([sliceAllowed].map (·.of (session 5)))
    ++ on (isToRequestService caseB) [sends .gpp (serviceRequest 2 (tlv 0x25 [0, 0]))]
    ++ ends)
  ++ story 9000 "UE9" (know [isUe]
    ++ know ([sessionOn .non, sliceAllowed, dataOff].map (·.of (session 5)))
    ++ lack ([outsideNsAos, dataOffExempt].map (·.of (session 5)))
    ++ on (isToRequestService caseB) [sends .gpp (serviceRequest 2 (tlv 0x25 [0, 0]))]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ know ([sessionOn .non].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 (tlv 0x50 [0x20, 0]))]
    ++ ends)

def serviceRequestSessionsSubject : Subject where
  title := "NAS: service request, the PDU sessions in the request"
  members := [⟨asksForPendingData.watch⟩, ⟨asksForAlwaysOn.watch⟩, ⟨notOutsideTheSlice.watch⟩, ⟨notOutsideLadn.watch⟩, ⟨notWithoutData.watch⟩, ⟨mayAskForMulticast.watch⟩,
    ⟨allowsOver3gpp.watch⟩, ⟨allowsNoOther.watch⟩, ⟨dataOffNotAllowed.watch⟩, ⟨statusOfActiveSessions.watch⟩, ⟨statusOfOtherSessions.watch⟩]
  scenario := serviceRequestSessionsScenario
  together := Or.inr (by decide +kernel)

/-- The request of a UE that uses control plane CIoT 5GS optimization, with small and large data. -/
def controlPlaneRequestScenario : List Event :=
  story 1000 "UE1" (know [isUe, usesControlPlane]
    ++ on (isToRequestService caseA) [sends .gpp (controlPlaneRequest 1 ([]))]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, usesControlPlane]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 ([]))]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, usesControlPlane, uplinkPending]
    ++ on (isToRequestService caseK) [sends .gpp (controlPlaneRequest 0 (tlv 0x40 [0x20, 0]))]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, usesControlPlane, wbN1, forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 2 ([]))]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, usesControlPlane, wbN1]
    ++ lack [hasControlPlaneOnly]
    ++ on (isToRequestService caseH) [sends .gpp (controlPlaneRequest 3 ([]))]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, usesControlPlane, onlyToSend ciotUserData, fitsSmallContainer, viaControlPlane]
    ++ know ([sessionOn .gpp, dataPending].map (·.of (session 5)))
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [0x05, 1, 2, 3]))]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, usesControlPlane, onlyToSend smsData, fitsSmallContainer]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [0x20, 1, 2]))]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, usesControlPlane, onlyToSend ciotUserData, fitsSmallContainer, ddxAvailable 1, viaControlPlane]
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [0x0d, 1, 2, 3]))]
    ++ ends)
  ++ story 9000 "UE9" (know [isUe, usesControlPlane, onlyToSend locationData, fitsSmallContainer, hasRouting]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [0x40, 2, 7, 8, 1, 2]))]
    ++ ends)
  ++ story 10000 "UE10" (know [isUe, usesControlPlane, onlyToSend locationData, fitsSmallContainer]
    ++ lack [hasRouting]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [0x40, 0, 1, 2]))]
    ++ ends)
  ++ story 11000 "UE11" (know [isUe, usesControlPlane, onlyToSend ciotUserData, viaControlPlane]
    ++ lack [fitsSmallContainer]
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 ([0x88] ++ tlvE 0x7b [1, 2, 3] ++ [0x12, 5]))]
    ++ ends)
  ++ story 12000 "UE12" (know [isUe, usesControlPlane, onlyToSend smsData]
    ++ lack [fitsSmallContainer]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 ([0x82] ++ tlvE 0x7b [1, 2, 3]))]
    ++ ends)
  ++ story 13000 "UE13" (know [isUe, usesControlPlane]
    ++ lack [onlyToSend ciotUserData, onlyToSend smsData, onlyToSend locationData, hasOptionalIe]
    ++ on (isToRequestService caseI) [sends .gpp (controlPlaneRequest 0 ([]))]
    ++ ends)
  ++ story 14000 "UE14" (know [isUe, usesControlPlane, hasOptionalIe]
    ++ lack [onlyToSend ciotUserData, onlyToSend smsData, onlyToSend locationData]
    ++ on (isToRequestService caseI) [sends .gpp (controlPlaneRequest 0 (tlvE 0x71 (controlPlaneRequest 0 (tlv 0x50 [0, 0]))))]
    ++ ends)

def controlPlaneRequestSubject : Subject where
  title := "NAS: service request, CONTROL PLANE SERVICE REQUEST"
  members := [⟨controlTypeTerminating.watch⟩, ⟨controlTypeOriginating.watch⟩, ⟨controlTypeEmergency.watch⟩, ⟨controlTypeFallback.watch⟩, ⟨smallContainerUsed.watch⟩, ⟨smallContainerType.watch⟩,
    ⟨smallContainerDdx.watch⟩, ⟨smallContainerRouting.watch⟩, ⟨smallContainerNoRouting.watch⟩, ⟨payloadContainerUsed.watch⟩, ⟨payloadContainerType.watch⟩, ⟨oneContainerOnly.watch⟩,
    ⟨pendingOtherMessage.watch⟩, ⟨pendingWithOptionalIe.watch⟩]
  scenario := controlPlaneRequestScenario
  together := Or.inr (by decide +kernel)

/-- A UE whose request is accepted, in the cases of 5.6.1.1 and with each kind of T3448 value. -/
def serviceAcceptedUeScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp serviceAccept) [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, usesControlPlane]
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (rrcReleased) [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, singleRegistration]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (changesToS1) [stops t3517, completes serviceProcedure, disablesN1 .gpp]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ lack [gotConfigurationUpdate]
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp serviceAccept) [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [gotConfigurationUpdate]
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp serviceAccept) [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure, starts t3540]
    ++ ends ++ on n1Released [stops t3540, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)

def serviceAcceptedUeSubject : Subject where
  title := "NAS: service request accepted, the UE"
  members := [⟨acceptCompletesService.watch⟩, ⟨releaseCompletesService.watch⟩, ⟨changeCompletesFallback.watch⟩, ⟨changeDisablesN1.watch⟩, ⟨acceptMayRegister.watch⟩, ⟨releaseMayRegister.watch⟩]
  scenario := serviceAcceptedUeScenario
  together := Or.inr (by decide +kernel)

/-- A UE whose CONTROL PLANE SERVICE REQUEST is accepted with and without a T3448 value. -/
def serviceAcceptedT3448Scenario : List Event :=
  story 1000 "UE1" (know [isUe, usesControlPlane]
    ++ [(.deed, starts t3448)]
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x6b [0x21]))) [stops t3448, considersTransport successful, starts t3448, startsAsReceived t3448]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, usesControlPlane]
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x6b [0]))) [ignores t3448Ie] [starts t3448]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, usesControlPlane]
    ++ lack [connected .gpp]
    ++ [(.deed, starts t3448)]
    ++ on (isToRequestService caseA) [sends .gpp (controlPlaneRequest 1 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp serviceAccept) [stops t3448]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, servingPlmn [0, 0xf1, 0x10]]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1]))) [(stores taiForRoaming).of [0, 0xf1, 0x10, 0, 0, 1], (deletes taiInTaiList).of [0, 0xf1, 0x10, 0, 0, 1]]
    ++ ends)

def serviceAcceptedT3448Subject : Subject where
  title := "NAS: service request accepted, T3448"
  members := [⟨acceptStartsT3448.watch⟩, ⟨acceptIgnoresT3448.watch⟩, ⟨acceptStartsNoT3448.watch⟩, ⟨acceptStopsT3448.watch⟩, ⟨storedTaiLeavesList.watch⟩]
  scenario := serviceAcceptedT3448Scenario
  together := Or.inr (by decide +kernel)

/-- PDU sessions of each kind that the answer says to be inactive, and one that it does not. -/
def serviceAnsweredSessionsScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ lack ([activePending, maSession].map (·.of (session 5)))
    ++ know ([sessionOn .gpp, activePending].map (·.of (session 6)))
    ++ lack ([maSession].map (·.of (session 6)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x50 [0x40, 0]))) [(releases).of (session 5)] [(releases).of (session 6)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ know ([sessionOn .gpp, sessionOn .non, maSession, inMulticast].map (·.of (session 5)))
    ++ lack ([activePending].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x50 [0, 0]))) [(releasesUserPlane .gpp).of (session 5), (leavesMulticast).of (session 5)] [(releases).of (session 5)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 5)))
    ++ lack ([activePending, maSession].map (·.of (session 5)))
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x50 [0x40, 0]))) [(releases).of (session 5), (leavesMulticast).of (session 5)]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, usesControlPlane]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ lack ([activePending, maSession].map (·.of (session 5)))
    ++ on (isToRequestService caseD) [sends .gpp (controlPlaneRequest 0 (tlv 0x6f [5, 1, 2, 3])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x50 [0, 0]))) [(releases).of (session 5), (considersUnsent).of (session 5)]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ know ([sessionOn .non].map (·.of (session 5)))
    ++ know ([sessionOn .non].map (·.of (session 6)))
    ++ on (isToRequestService caseB) [sends .gpp (serviceRequest 2 (tlv 0x25 [0x60, 0])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x26 [0x40, 0]))) [(associates .gpp).of (session 5), (associates .non).of (session 6)]
    ++ ends)

def serviceAnsweredSessionsSubject : Subject where
  title := "NAS: service request, the PDU sessions in the UE after the answer"
  members := [⟨answerReleasesSessions.watch⟩, ⟨answerFreesUserPlane.watch⟩, ⟨answerKeepsSessions.watch⟩, ⟨answerLeavesMulticast.watch⟩, ⟨acceptTellsUnsent.watch⟩, ⟨acceptMovesSession.watch⟩,
    ⟨acceptLeavesSession.watch⟩]
  scenario := serviceAnsweredSessionsScenario
  together := Or.inr (by decide +kernel)

/-- Requests of each kind that the network accepts. -/
def serviceNetworkAcceptsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 (tlvE 0x71 (serviceRequest 0)))) [performs containerProcessing, performs commonInitiation, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 4 ([]))) [performs emergencyFallback] [performs cagCheck]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, serviceFor caseA, toBeProvided ladnInformation, toBeProvided locationValidity]
    ++ on (receives .gpp (serviceRequest 2 ([]))) [updatesConfiguration ladnInformation, updatesConfiguration locationValidity, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, musimUe, serviceFor caseM]
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x29 [1]))) [deletes pagingRestriction, performs restrictionStop, sends .gpp (serviceAccept), performs connectionRelease]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork, musimUe, restrictionAccepted, serviceFor caseO]
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x29 [1] ++ tlv 0x28 [1]))) [stores pagingRestriction, performs restrictionEnforcement, sends .gpp (serviceAccept (tlv 0x34 [1])), performs connectionRelease]
    ++ ends)
  ++ story 6000 "NW6" (know [isNetwork, musimUe, serviceFor caseP]
    ++ lack [restrictionAccepted]
    ++ on (receives .gpp (serviceRequest 2 (tlv 0x29 [2] ++ tlv 0x28 [1]))) [performs restrictionDiscard, deletes pagingRestriction, performs restrictionStop, sends .gpp (serviceAccept (tlv 0x34 [2]))] [performs connectionRelease]
    ++ ends ++ on (receives .gpp (otherMessage 0x55)) [performs connectionRelease]
    ++ ends)

def serviceNetworkAcceptsSubject : Subject where
  title := "NAS: service request, the network goes on with it"
  members := [⟨processesContainer.watch⟩, ⟨mayStartCommon.watch⟩, ⟨noCagCheckForFallback.watch⟩, ⟨triggersFallback.watch⟩, ⟨providesFirst.watch⟩, ⟨forgetsPagingRestriction.watch⟩,
    ⟨storesPagingRestriction.watch⟩, ⟨refusesPagingRestriction.watch⟩, ⟨decidesAccepted.watch⟩, ⟨decidesRejected.watch⟩, ⟨releasesAfterService.watch⟩, ⟨waitsForConfiguration.watch⟩,
    ⟨releasesAfterConfiguration.watch⟩]
  scenario := serviceNetworkAcceptsScenario
  together := Or.inr (by decide +kernel)

/-- Uplink data of each type, with and without further data expected, and congestion control for transport of user data via the control plane. -/
def serviceControlPlaneNetworkScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, serviceFor caseC, forwardsData]
    ++ lack [cannotAccept]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x20, 1, 2]))) [deciphers smallContainer, forwardsTo smsf, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, serviceFor caseD, forwardsData]
    ++ lack [cannotAccept, dataCongestion, dataForInactiveSession, downlinkPending]
    ++ know ([sessionOn .gpp, ladnSession].map (·.of (session 5)))
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x0d, 1, 2]))) [deciphers smallContainer, forwardsTo smf, performs connectionRelease, (forwardsLadnPresence).of (session 5)]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, serviceFor caseD, forwardsData, dataCongestion, supportsControlPlane]
    ++ lack [cannotAccept, downlinkPending]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x0d, 1, 2]))) [deciphers smallContainer, forwardsTo smf, sends .gpp (serviceAccept (tlv 0x6b [0x21])), performs connectionRelease]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, serviceFor caseA, endsDataCongestion]
    ++ lack [cannotAccept, dataCongestion]
    ++ on (receives .gpp (controlPlaneRequest 1 ([]))) [deletes controlPlaneBackOff, sends .gpp (serviceAccept)]
    ++ ends)

def serviceControlPlaneNetworkSubject : Subject where
  title := "NAS: service request, CONTROL PLANE SERVICE REQUEST in the network"
  members := [⟨acceptsControlPlane.watch⟩, ⟨noAcceptAfterLastData.watch⟩, ⟨acceptsUnderDataCongestion.watch⟩, ⟨givesT3448InAccept.watch⟩, ⟨mayGiveT3448.watch⟩, ⟨onlyGiveT3448.watch⟩,
    ⟨endsControlPlaneBackOff.watch⟩, ⟨noT3448AfterCongestion.watch⟩]
  scenario := serviceControlPlaneNetworkScenario
  together := Or.inr (by decide +kernel)

/-- Uplink data of each type and in each container, and the release that follows the last data. -/
def serviceUplinkDataScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, serviceFor caseC, forwardsData]
    ++ lack [cannotAccept]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlvE 0x71 (controlPlaneRequest 0 ([0x87] ++ tlvE 0x7b [1] ++ tlv 0x24 [1]))))) [deciphers nasContainer, forwardsTo lmf, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, serviceFor caseC, forwardsData]
    ++ lack [cannotAccept]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x40, 0, 1]))) [deciphers smallContainer, forwardsTo locationApplication, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, serviceFor caseD, forwardsData]
    ++ lack [cannotAccept, downlinkPending]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x0d, 1, 2]))) [deciphers smallContainer, forwardsTo smf, performs connectionRelease]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, serviceFor caseD, forwardsData, ddxAvailable 2]
    ++ lack [cannotAccept, downlinkPending]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x15, 1, 2]))) [deciphers smallContainer, forwardsTo smf, sends .gpp (serviceAccept)]
    ++ ends ++ on downlinkDelivered [performs connectionRelease]
    ++ ends)

def serviceUplinkDataSubject : Subject where
  title := "NAS: service request, uplink data in the network"
  members := [⟨deciphersRequest.watch⟩, ⟨forwardsUplinkData.watch⟩, ⟨releasesAfterLastData.watch⟩, ⟨releasesAfterDownlink.watch⟩]
  scenario := serviceUplinkDataScenario
  together := Or.inr (by decide +kernel)

/-- PDU sessions that the UE indicates as inactive, or not. -/
def serviceNetworkReleasesScenario : List Event :=
  story 1000 "NW1" (know [isNetwork]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 5)))
    ++ lack ([maSession].map (·.of (session 5)))
    ++ know ([sessionOn .gpp].map (·.of (session 6)))
    ++ lack ([maSession].map (·.of (session 6)))
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x50 [0x40, 0]))) [(releases).of (session 5), (asksSmfRelease).of (session 5), (leavesMulticast).of (session 5), sends .gpp (serviceAccept (tlv 0x50 [0x40, 0]))] [(releases).of (session 6)]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork]
    ++ know ([sessionOn .gpp, sessionOn .non, maSession, inMulticast].map (·.of (session 5)))
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x50 [0, 0]))) [(releasesUserPlane .gpp).of (session 5), (asksSmfUserPlaneRelease .gpp).of (session 5), (leavesMulticast).of (session 5), sends .gpp (serviceAccept (tlv 0x50 [0, 0]))]
    ++ ends)

def serviceNetworkReleasesSubject : Subject where
  title := "NAS: service request, the PDU sessions that the network releases"
  members := [⟨requestReleasesSessions.watch⟩, ⟨requestFreesUserPlane.watch⟩, ⟨requestKeepsSessions.watch⟩, ⟨smfRemovesFromMulticast.watch⟩, ⟨answerGivesStatus.watch⟩, ⟨answerStatusActive.watch⟩,
    ⟨answerStatusInactive.watch⟩]
  scenario := serviceNetworkReleasesScenario
  together := Or.inr (by decide +kernel)

/-- User-plane resources that the UE requests, re-established or not, for each cause. -/
def serviceReactivationScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, someResourcesNotBack]
    ++ know ([sessionOn .gpp, ladnSession, userPlaneFailed, failsBecause outOfLadnArea].map (·.of (session 5)))
    ++ know ([sessionOn .gpp, userPlaneRestored].map (·.of (session 6)))
    ++ on (receives .gpp (serviceRequest 1 (tlv 0x40 [0x60, 0]))) [(asksSmfUserPlane).of (session 5), (asksSmfUserPlane).of (session 6), (forwardsLadnPresence).of (session 5), sends .gpp (serviceAccept (tlv 0x26 [0x20, 0] ++ tlvE 0x72 [5, 43]))]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, someResourcesNotBack, serviceFor caseK, nbN1, exceedsMaximum]
    ++ know ([sessionOn .gpp, userPlaneFailed, failsBecause tooManyInNb].map (·.of (session 5)))
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x40 [0x20, 0]))) [sends .gpp (serviceAccept (tlv 0x26 [0x20, 0] ++ tlvE 0x72 [5, 92]))] [(asksSmfUserPlane).of (session 5)]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, someRestorable, serviceFor caseB]
    ++ know ([sessionOn .non, downlinkData, userPlaneRestored].map (·.of (session 5)))
    ++ on (receives .gpp (serviceRequest 2 (tlv 0x25 [0x20, 0]))) [(notifiesSmf possible).of (session 5), sends .gpp (serviceAccept (tlv 0x26 [0, 0])), (associates .gpp).of (session 5)]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, someResourcesNotBack]
    ++ know ([sessionOn .gpp, userPlaneFailed, failsBecause outsideAos].map (·.of (session 5)))
    ++ on (receives .gpp (serviceRequest 1 (tlv 0x40 [0x20, 0]))) [(asksSmfUserPlane).of (session 5), sends .gpp (serviceAccept (tlv 0x26 [0x20, 0] ++ tlvE 0x72 [5, 69]))]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceAccept)]
    ++ ends)

def serviceReactivationSubject : Subject where
  title := "NAS: service request, user-plane resources in the network"
  members := [⟨restoresUserPlanes.watch⟩, ⟨tooManyUserPlanes.watch⟩, ⟨tellsLadnPresence.watch⟩, ⟨givesReactivation.watch⟩, ⟨tellsFailure.watch⟩, ⟨tellsSuccess.watch⟩,
    ⟨tellsWhyFailed.watch⟩, ⟨mayTellOutsideArea.watch⟩, ⟨mayTellCause.watch⟩, ⟨noCauseWithoutResult.watch⟩]
  scenario := serviceReactivationScenario
  together := Or.inr (by decide +kernel)

/-- PDU sessions over non-3GPP access with downlink signalling, downlink data or both, allowed by the UE or not. -/
def serviceAllowedSessionsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, serviceFor caseB, someRestorable]
    ++ know ([sessionOn .non, downlinkData, downlinkSignalling, userPlaneRestored].map (·.of (session 5)))
    ++ know ([sessionOn .non, downlinkData].map (·.of (session 6)))
    ++ lack ([downlinkSignalling].map (·.of (session 6)))
    ++ know ([sessionOn .non, downlinkSignalling].map (·.of (session 7)))
    ++ lack ([downlinkData].map (·.of (session 7)))
    ++ on (receives .gpp (serviceRequest 2 (tlv 0x25 [0x20, 0]))) [(notifiesSmf possible).of (session 5), (discards5gsm).of (session 5), (notifiesSmf impossible).of (session 6), (forwards5gsm).of (session 7), sends .gpp (serviceAccept (tlv 0x26 [0x40, 0])), (associates .gpp).of (session 5)] [(notifiesSmf possible).of (session 6)]
    ++ ends)

def serviceAllowedSessionsSubject : Subject where
  title := "NAS: service request, PDU sessions allowed over 3GPP access"
  members := [⟨forwardsSignalling.watch⟩, ⟨reactivationPossible.watch⟩, ⟨reactivationImpossible.watch⟩, ⟨reactivationNotPossible.watch⟩, ⟨discardsSignalling.watch⟩, ⟨networkMovesSession.watch⟩]
  scenario := serviceAllowedSessionsScenario
  together := Or.inr (by decide +kernel)

/-- A UE with an emergency PDU session in a TA or a cell where it is not allowed. -/
def serviceEmergencyNetworkScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, cellNotAllowed, emergencyOver3gpp]
    ++ lack [taNotAllowed, cannotAccept]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ lack ([emergencySession].map (·.of (session 5)))
    ++ know ([sessionOn .gpp, emergencySession].map (·.of (session 6)))
    ++ know ([sessionOn .non].map (·.of (session 7)))
    ++ lack ([emergencySession, sessionOn .gpp].map (·.of (session 7)))
    ++ on (receives .gpp (serviceRequest 0 ([]))) [(asksSmfRelease).of (session 5), (releases).of (session 5), sends .gpp (serviceAccept (tlv 0x50 [0x40, 0])), performs emergencyTreatment] [(releases).of (session 6), (asksSmfRelease).of (session 6), (releases).of (session 7), (asksSmfRelease).of (session 7)]
    ++ ends)

def serviceEmergencyNetworkSubject : Subject where
  title := "NAS: service request, a UE restricted to its emergency PDU session"
  members := [⟨mayAcceptInEmergency.watch⟩, ⟨acceptsInEmergency.watch⟩, ⟨dropsOtherSessions.watch⟩, ⟨keepsEmergencySession.watch⟩, ⟨keepsNon3gppSessions.watch⟩, ⟨treatsAsEmergency.watch⟩,
    ⟨informsOfDropped.watch⟩, ⟨droppedInactive.watch⟩]
  scenario := serviceEmergencyNetworkScenario
  together := Or.inr (by decide +kernel)

/-- Answers via a satellite NG-RAN with forbidden TAIs, some or all, and answers that convey an EAP-failure message. -/
def serviceForbiddenTaisScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, satelliteAccess, roamingTaisForbidden]
    ++ lack [allTaisForbidden, conveysEapFailure]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceAccept (tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1]))]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, satelliteAccess, regionalTaisForbidden, allTaisForbidden, cannotAccept, conveysEapFailure]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 12 (tlvE 0x78 [4, 1, 0, 4] ++ tlv 0x1e [0, 0, 0xf1, 0x10, 0, 0, 1]))]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, registeredForEmergency, conveysEapFailure]
    ++ lack [satelliteAccess]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceAccept (tlvE 0x78 [4, 1, 0, 4]))]
    ++ ends)

def serviceForbiddenTaisSubject : Subject where
  title := "NAS: service request, forbidden TAIs and EAP message in the answer"
  members := [⟨givesForbiddenTais.watch⟩, ⟨forbiddenTaisViaSatellite.watch⟩, ⟨conveysEap.watch⟩, ⟨noOtherEap.watch⟩]
  scenario := serviceForbiddenTaisScenario
  together := Or.inr (by decide +kernel)

/-- SERVICE REJECT with and without integrity protection, and the EPS parameters for each cause. -/
def serviceRejectScenario : List Event :=
  story 1000 "UE1" (know [isUe, satelliteAccess]
    ++ lack [integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 78 ([]))) [ignores theMessage]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, singleRegistration]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 9 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi, sends .gpp (registrationRequest 1 gutiExample)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, singleRegistration, indicatedCiot, eutraDisabled]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 31 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, enablesEutra, disablesN1 .gpp, asServiceReject emmState, asServiceReject epsStatus]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, singleRegistration, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 27 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, setsToMaximum n1Counter, setsToMaximum n1CounterNon3gpp, disablesN1 .gpp, disablesN1 .non, setsEpsStatus epsRoamingNotAllowed, entersEmm emmRegistered]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [singleRegistration, forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 9 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, sends .gpp (registrationRequest 1 gutiExample)] [asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi]
    ++ ends)

def serviceRejectSubject : Subject where
  title := "NAS: service request rejected, whatever the cause"
  members := [⟨discardsUnprotected.watch⟩, ⟨rejectResetsCounter.watch⟩, ⟨resetsCounterByCause.watch⟩, ⟨rejectHandlesEmm.watch⟩, ⟨rejectHandlesEmmState.watch⟩, ⟨rejectKeepsEmmRegistered.watch⟩,
    ⟨rejectLeavesEmm.watch⟩]
  scenario := serviceRejectScenario
  together := Or.inr (by decide +kernel)

/-- Integrity protected SERVICE REJECT messages with the 5GMM causes that set a counter to its maximum, and an unprotected one. -/
def serviceRejectCountersScenario : List Event :=
  story 1000 "UE1" (know [isUe, integrityProtected, maintainsCounters, singleRegistration]
    ++ lack [snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 3 ([]))) [resets serviceCounter, stops t3517, setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp, setsToMaximum nonGprsCounter, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, integrityProtected, snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 7 ([]))) [resets serviceCounter, stops t3517, setsToMaximum snpnCounterAny, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 73 ([]))) [resets serviceCounter, stops t3517, setsToMaximum plmnCounter, setsToMaximum plmnCounterNon3gpp, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 27 ([]))) [resets serviceCounter, stops t3517, setsToMaximum n1Counter, setsToMaximum n1CounterNon3gpp, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 72 ([]))) [resets serviceCounter, stops t3517, setsToMaximum n1CounterNon3gpp, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, integrityProtected, iabNode, maintainsCounters]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 36 ([]))) [resets serviceCounter, stops t3517, setsToMaximum plmnCounter, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, integrityProtected, snpnCell, snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 74 ([]))) [resets serviceCounter, stops t3517, setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp, setsUpdateStatus roamingNotAllowed, storesUpdateStatus]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe]
    ++ lack [integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 27 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus] [setsToMaximum n1Counter]
    ++ ends)

def serviceRejectCountersSubject : Subject where
  title := "NAS: service request rejected, the counters"
  members := [⟨invalidCounters.watch⟩, ⟨nonEpsCounter.watch⟩, ⟨onboardingCounter.watch⟩, ⟨plmnCounters.watch⟩, ⟨n1Counters.watch⟩, ⟨n1CounterNon3gppOnly.watch⟩,
    ⟨iabCounter.watch⟩, ⟨snpnCounters.watch⟩, ⟨noCounterUnprotected.watch⟩]
  scenario := serviceRejectCountersScenario
  together := Or.inr (by decide +kernel)

/-- A UE that the network no longer knows, one sent to EPC, and one whose serving network is not authorized. -/
def serviceRejectIdentityScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 9 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, sends .gpp (registrationRequest 1 gutiExample)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, attemptsEutra]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 10 ([]))) [resets serviceCounter, stops t3517, enters normalService, deletes mappedContext, deletes partialContext, performs eutraCellSelection]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, indicatedCiot, eutraDisabled]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 31 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, enablesEutra, disablesN1 .gpp]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, singleRegistration]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 73 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden, enters plmnSearch, performs plmnSelection, setsEpsStatus epsRoamingNotAllowed, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 73 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden, enters limitedService, performs networkSelection]
    ++ ends)

def serviceRejectIdentitySubject : Subject where
  title := "NAS: service request rejected, #9, #10, #31 and #73"
  members := [⟨unknownStatus.watch⟩, ⟨implicitlyDeregistered.watch⟩, ⟨registersAnew.watch⟩, ⟨selectsEutra.watch⟩, ⟨redirectedStatus.watch⟩, ⟨unauthorizedStatus.watch⟩,
    ⟨unauthorizedSearch.watch⟩, ⟨unauthorizedSearchNon3gpp.watch⟩, ⟨unauthorizedEps.watch⟩]
  scenario := serviceRejectIdentityScenario
  together := Or.inr (by decide +kernel)

/-- A UE rejected for the place where it is. -/
def serviceRejectAreaScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [snpnMode, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 13 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredPlmnSearch, performs plmnOrSnpnSelection, stores currentTaiRoaming, deletes currentTaiInTaiList, memorizes currentTaiRoaming]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ lack [snpnMode, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 15 (tlv 0x63 [0, 8]))) [resets serviceCounter, stops t3517, enters registeredLimited, performs cellSearch, stores currentTaiRoaming, deletes currentTaiInTaiList, memorizes currentTaiRoaming, ignores utilizationIe] [stores utilizationWithPlmn]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, snpnMode]
    ++ lack [integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 12 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, stores currentTaiRegionalSnpn, enters limitedService, memorizes currentTaiRegionalSnpn]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 12 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, stores currentTaiRegional, enters limitedService] [memorizes currentTaiRegional]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (isToRequestService caseD) [sends .gpp (serviceRequest 1 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 28 ([]))) [resets serviceCounter, stops t3517, enters registeredNonAllowed, performs connectionReleaseWait, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)

def serviceRejectAreaSubject : Subject where
  title := "NAS: service request rejected, #12, #13, #15, #27 and #28"
  members := [⟨rejectedRoamingState.watch⟩, ⟨rejectedCellState.watch⟩, ⟨searchesOtherArea.watch⟩, ⟨rejectRemovesTai.watch⟩, ⟨memorizesTai.watch⟩, ⟨memorizesNoProtected.watch⟩,
    ⟨ignoresUtilization.watch⟩, ⟨storesNoUnprotectedUtilization.watch⟩, ⟨restrictedArea.watch⟩]
  scenario := serviceRejectAreaScenario
  together := Or.inr (by decide +kernel)

/-- SERVICE REJECT with #22, protected or not, with T3346 and T3448 values. -/
def serviceRejectCongestionScenario : List Event :=
  story 1000 "UE1" (know [isUe, integrityProtected, accessCategory 4]
    ++ lack [forEmergency]
    ++ [(.deed, starts t3346)]
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 22 (tlv 0x5f [0x21]))) [resets serviceCounter, stops t3517, aborts serviceProcedure, enters registeredState, stops t3346, startsAsReceived t3346, performs staysInCell, performs cellReselection, performs congestionNotice]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, usesControlPlane]
    ++ lack [integrityProtected, forEmergency]
    ++ [(.deed, starts t3448)]
    ++ on (isToRequestService caseA) [sends .gpp (controlPlaneRequest 1 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 22 (tlv 0x5f [0x21] ++ tlv 0x6b [0x21]))) [resets serviceCounter, stops t3517, aborts serviceProcedure, enters registeredState, startsRandom t3346, startsRandom t3448, performs staysInCell, performs cellReselection, considersTransport unsuccessful, stops t3448] [startsAsReceived t3346]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, usesControlPlane, integrityProtected]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 22 (tlv 0x5f [0x21] ++ tlv 0x6b [0x21]))) [resets serviceCounter, stops t3517, aborts serviceProcedure, enters registeredState, startsAsReceived t3346, startsAsReceived t3448, performs staysInCell, performs cellReselection, considersTransport unsuccessful]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, usesControlPlane, integrityProtected]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (controlPlaneRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 22 (tlv 0x5f [0x21] ++ tlv 0x6b [0]))) [resets serviceCounter, stops t3517, aborts serviceProcedure, enters registeredState, startsAsReceived t3346, ignores t3448Ie, performs staysInCell, performs cellReselection, considersTransport unsuccessful] [startsAsReceived t3448]
    ++ ends)

def serviceRejectCongestionSubject : Subject where
  title := "NAS: service request rejected, #22"
  members := [⟨congestionAborts.watch⟩, ⟨congestionStartsReceived.watch⟩, ⟨congestionStartsRandom.watch⟩, ⟨noUnprotectedValue.watch⟩, ⟨congestionStays.watch⟩, ⟨congestionNotifies.watch⟩,
    ⟨congestionT3448.watch⟩, ⟨congestionStartsT3448.watch⟩, ⟨congestionIgnoresT3448.watch⟩, ⟨congestionNoT3448.watch⟩]
  scenario := serviceRejectCongestionScenario
  together := Or.inr (by decide +kernel)

/-- SERVICE REJECT where the UE does the same as after a DEREGISTRATION REQUEST: a PLMN, an SNPN, onboarding. -/
def serviceRejectIllegalScenario : List Event :=
  story 1000 "UE1" (know [isUe, singleRegistration, supportsOtherAccess, integrityProtected]
    ++ lack [snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 3 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, deletes equivalentPlmns, enters noSupi, invalidates usimForNonEps, performs otherAccessLikewise]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, snpnMode, akaInSnpn]
    ++ lack [registeredForOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns, singleRegistration, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 6 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, deletes equivalentSnpns, enters noSupi]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, snpnMode, supportsCredentialsHolder]
    ++ lack [registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 3 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, deletes equivalentSnpns, enters noSupi]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 6 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny]
    ++ ends)

def serviceRejectIllegalSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #3, #6 and #7"
  members := [⟨illegalStatus.watch⟩, ⟨illegalUsim.watch⟩, ⟨illegalEntry.watch⟩, ⟨illegalEntryFor3gpp.watch⟩, ⟨illegalUsimInSnpn.watch⟩, ⟨illegalPlmns.watch⟩,
    ⟨illegalSnpns.watch⟩, ⟨illegalNoSupi.watch⟩, ⟨illegalNonEps.watch⟩, ⟨illegalOnboarding.watch⟩, ⟨illegalOtherAccess.watch⟩]
  scenario := serviceRejectIllegalScenario
  together := Or.inr (by decide +kernel)

/-- The same for a UE whose services, or whose N1 mode, are not allowed. -/
def serviceRejectServicesScenario : List Event :=
  story 1000 "UE1" (know [isUe, supportsOtherAccess, integrityProtected]
    ++ lack [snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 7 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates usimFor5gs, enters noSupi, performs otherAccessLikewise]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, snpnMode, akaInSnpn]
    ++ lack [registeredForOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 7 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntry, invalidates usimForSnpn, enters noSupi]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, snpnMode, supportsEquivalentSnpns]
    ++ lack [registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 7 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, invalidates subscriberEntryFor3gpp, enters noSupi]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 7 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, singleRegistration, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 27 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, disablesN1 .gpp, disablesN1 .non, setsEpsStatus epsRoamingNotAllowed, entersEmm emmRegistered]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe]
    ++ lack [singleRegistration, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 27 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, disablesN1 .gpp]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, registered .non, samePlmnOnBoth]
    ++ lack [registered .gpp]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 72 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, (enters deregistered).over .non, disablesN1 .non, (enters plmnSearch).over .gpp, performs plmnSelection]
    ++ ends)
  ++ story 8000 "UE8" (know [isUe, registered .non, registered .gpp]
    ++ lack [samePlmnOnBoth]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 72 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, (enters deregistered).over .non, disablesN1 .non]
    ++ ends)

def serviceRejectServicesSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #7, #27 and #72"
  members := [⟨noServicesStatus.watch⟩, ⟨noServicesUsim.watch⟩, ⟨noServicesEntry.watch⟩, ⟨noServicesEntryFor3gpp.watch⟩, ⟨noServicesUsimInSnpn.watch⟩, ⟨noServicesNoSupi.watch⟩,
    ⟨noServicesOnboarding.watch⟩, ⟨noServicesOtherAccess.watch⟩, ⟨noN1Status.watch⟩, ⟨noN1Disables.watch⟩, ⟨noN1Eps.watch⟩, ⟨noNon3gppStatus.watch⟩,
    ⟨noNon3gppDisables.watch⟩, ⟨noNon3gppSearch.watch⟩]
  scenario := serviceRejectServicesScenario
  together := Or.inr (by decide +kernel)

/-- The same for a UE that is refused in its PLMN or tracking area. -/
def serviceRejectPlaceScenario : List Event :=
  story 1000 "UE1" (know [isUe, usesT3245, supportsOtherAccessToSamePlmn, supportsMint, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 11 (tlv 0x2c [1, 2]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden, enters plmnSearch, performs plmnSelection, starts t3245, performs t3245Handling, performs otherAccessLikewise, deletes waitRange, stores waitRange]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ lack [snpnMode, usesT3245, supportsMint]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 11 (tlv 0x2c [1, 2]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden, enters limitedService, performs networkSelection] [starts t3245, stores waitRange]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ lack [snpnMode, samePlmnOnBoth]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 12 (tlv 0x1e [0, 0, 0xf1, 0x10, 0, 0, 1]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters limitedService, stores currentTaiRegional]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, snpnMode, samePlmnOnBoth]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 12 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, enters limitedService, stores currentTaiRegionalSnpn] [stores currentTaiRegional, deletes guti5g, deletes ngKsi]
    ++ ends)

def serviceRejectPlaceSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #11, #12, #13 and #15"
  members := [⟨noPlmnStatus.watch⟩, ⟨noPlmnSearch.watch⟩, ⟨noPlmnSearchNon3gpp.watch⟩, ⟨noPlmnForbids.watch⟩, ⟨noPlmnT3245.watch⟩, ⟨noPlmnNoT3245.watch⟩,
    ⟨noPlmnOtherAccess.watch⟩, ⟨noPlmnWaitRange.watch⟩, ⟨noPlmnNoWaitRange.watch⟩, ⟨noAreaStatus.watch⟩, ⟨noAreaForgetsArea.watch⟩, ⟨noAreaForgetsIds.watch⟩,
    ⟨noAreaKeepsIds.watch⟩, ⟨noAreaLimited.watch⟩, ⟨noAreaStoresTai.watch⟩, ⟨noAreaLeavesTai.watch⟩, ⟨noAreaStoresTaiOfSnpn.watch⟩]
  scenario := serviceRejectPlaceScenario
  together := Or.inr (by decide +kernel)

/-- The same for a UE that has to look elsewhere, or later. -/
def serviceRejectRoamingScenario : List Event :=
  story 1000 "UE1" (know [isUe, supportsMint, forbiddenPlmn]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 13 (tlv 0x2c [1, 2]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredPlmnSearch, performs plmnOrSnpnSelection, stores currentTaiRoaming, deletes waitRange, stores waitRange]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, snpnMode]
    ++ lack [supportsMint]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 13 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, performs networkSelection, stores currentTaiRoamingSnpn] [stores currentTaiRoaming, stores waitRange]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ lack [snpnMode, integrityProtected]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 15 (tlv 0x63 [0, 8]))) [resets serviceCounter, stops t3517, enters registeredLimited, performs cellSearch, stores currentTaiRoaming]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, integrityProtected]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 15 (tlv 0x63 [0, 8]))) [resets serviceCounter, stops t3517, enters registeredLimited, performs cellSearch, stores utilizationWithPlmn] [stores currentTaiRoaming]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 15 ([]))) [resets serviceCounter, stops t3517, enters registeredLimited, performs cellSearch, stores currentTaiRoamingSnpn] [stores currentTaiRoaming]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, integrityProtected]
    ++ [(.deed, starts t3346)]
    ++ on (isToRequestService caseA) [sends .gpp (serviceRequest 2 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 22 (tlv 0x5f [0x21]))) [resets serviceCounter, stops t3517, stops t3346, startsAsReceived t3346]
    ++ ends)

def serviceRejectRoamingSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #13, #15 and #22"
  members := [⟨noRoamingStatus.watch⟩, ⟨noRoamingSearch.watch⟩, ⟨noRoamingSearchNon3gpp.watch⟩, ⟨noRoamingStoresTai.watch⟩, ⟨noRoamingLeavesTai.watch⟩, ⟨noRoamingStoresTaiOfSnpn.watch⟩,
    ⟨noRoamingWaitRange.watch⟩, ⟨noRoamingNoWaitRange.watch⟩, ⟨noCellStoresTai.watch⟩, ⟨noCellLeavesTai.watch⟩, ⟨noCellStoresTaiOfSnpn.watch⟩, ⟨noCellUtilization.watch⟩,
    ⟨congestionStops.watch⟩]
  scenario := serviceRejectRoamingScenario
  together := Or.inr (by decide +kernel)

/-- The same for an IAB-node, for a UE that is not authorized for an SNPN, and for a 5G-RG. -/
def serviceRejectSnpnScenario : List Event :=
  story 1000 "UE1" (know [isUe, iabNode, usesT3245]
    ++ lack [snpnMode]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 36 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden, starts t3245, performs t3245Handling, enters plmnSearch, performs plmnSelection]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, iabNode, snpnMode, supportsCredentialsHolder]
    ++ lack [localizedSnpn, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 36 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, stores snpnTemporarilyEntry, enters plmnSearch, performs snpnSelection]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, snpnCell, snpnMode]
    ++ lack [registeredForOnboarding, localizedSnpn]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 74 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, stores snpnTemporarilyEntry, enters plmnSearch, performs snpnSelection]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, snpnCell, snpnMode, registeredForOnboarding]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 74 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, stores snpnTemporarilyOnboarding, enters plmnSearch, performs snpnSelectionAny]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, snpnCell, snpnMode, globallyUniqueSnpn]
    ++ lack [registeredForOnboarding, localizedSnpn]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 75 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, stores snpnPermanently, enters plmnSearch, performs snpnSelection]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, wirelineAccess]
    ++ lack [actsForFnBrg]
    ++ on (isToRequestService caseF) [sends .non (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .non (serviceReject 77 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered, performs wirelineHandling]
    ++ ends)

def serviceRejectSnpnSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #36, #74, #75 and #77"
  members := [⟨noIabStatus.watch⟩, ⟨noIabSearch.watch⟩, ⟨noIabForbids.watch⟩, ⟨noIabT3245.watch⟩, ⟨noIabSearchSnpn.watch⟩, ⟨noIabList.watch⟩,
    ⟨snpnForNowStatus.watch⟩, ⟨snpnForNowList.watch⟩, ⟨snpnForNowSearch.watch⟩, ⟨snpnForNowSelection.watch⟩, ⟨snpnForNowSelectionAny.watch⟩, ⟨snpnForGoodStatus.watch⟩,
    ⟨snpnForGoodList.watch⟩, ⟨snpnForGoodSearch.watch⟩, ⟨snpnForGoodSelection.watch⟩, ⟨noWirelineStatus.watch⟩]
  scenario := serviceRejectSnpnScenario
  together := Or.inr (by decide +kernel)

/-- The same for a UE that is not authorized for a CAG cell, or for CAG cells only. -/
def serviceRejectCagScenario : List Event :=
  story 1000 "UE1" (know [isUe, integrityProtected, singleRegistration, cagCell, inHomePlmn, hasUpdatedCagEntry, someCagAuthorized]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 76 (tlvE 0x75 []))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, updatesCag wholeList, enters registeredLimited, performs cellSearchCag, setsEpsStatus epsRoamingNotAllowed, resets serviceCounter, entersEmm emmRegistered] [updatesCag cellIdsDeleted, updatesCag indicationStored]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, integrityProtected, cagCell, onlyViaCag, hasUpdatedCagEntry, cellCagAuthorized]
    ++ lack [someCagAuthorized, singleRegistration]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 76 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, updatesCag cellIdsDeleted, enters registeredPlmnSearch, performs plmnSelectionCag]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, integrityProtected, someCagAuthorized]
    ++ lack [cagCell, hasCagEntry, singleRegistration]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 76 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, updatesCag indicationStored, updatesCag entryAdded, enters registeredLimited, performs cellSearchCag]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, integrityProtected, hasCagEntry]
    ++ lack [cagCell, someCagAuthorized, singleRegistration]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 76 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, updatesCag indicationStored, enters registeredPlmnSearch, performs plmnSelectionCag]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, integrityProtected, singleRegistration, cagCell, inHomePlmn, hasUpdatedCagEntry, someCagAuthorized]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 76 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, performs cellSearchCag, setsEpsStatus epsRoamingNotAllowed, resets serviceCounter, entersEmm emmRegistered]
    ++ ends)

def serviceRejectCagSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #76"
  members := [⟨noCagStatus.watch⟩, ⟨noCagReplaces.watch⟩, ⟨noCagForgetsCell.watch⟩, ⟨noCagStoresIndication.watch⟩, ⟨noCagAddsEntry.watch⟩, ⟨noCagOnlyReplaces.watch⟩,
    ⟨noCagCell.watch⟩, ⟨noCagCellPlmn.watch⟩, ⟨noCagNonCag.watch⟩, ⟨noCagNonCagPlmn.watch⟩, ⟨noCagEps.watch⟩]
  scenario := serviceRejectCagScenario
  together := Or.inr (by decide +kernel)

/-- The same for a UE where its PLMN is not allowed to operate, and the TAIs that the answers forbid. -/
def serviceRejectLocationScenario : List Event :=
  story 1000 "UE1" (know [isUe, integrityProtected, satelliteAccess]
    ++ lack [samePlmnOnBoth]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 78 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnAtLocation, starts locationTimer, enters plmnSearch, performs plmnSelection]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, integrityProtected, satelliteFeatures, samePlmnOnBoth]
    ++ lack [satelliteAccess]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 78 ([]))) [resets serviceCounter, stops t3517, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, stores lspPlmnAtLocation, starts locationTimer, enters plmnSearch, performs plmnSelection] [deletes guti5g, deletes ngKsi, deletes equivalentPlmns]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, servingPlmn [0, 0xf1, 0x10]]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceAccept (tlv 0x1d [0x41, 0, 0xf1, 0x10, 0, 0, 1, 0, 0xf2, 0x10, 0, 0, 1]))) [(stores taiForRoaming).of [0, 0xf1, 0x10, 0, 0, 1], (ignores theTai).of [0, 0xf2, 0x10, 0, 0, 1]] [(stores taiForRoaming).of [0, 0xf2, 0x10, 0, 0, 1]]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, satelliteAccess, servingPlmn [0, 0xf1, 0x10]]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 12 (tlv 0x1e [0x41, 0, 0xf1, 0x10, 0, 0, 1, 0, 0xf2, 0x10, 0, 0, 1]))) [(stores taiForRegional).of [0, 0xf1, 0x10, 0, 0, 1], (ignores theTai).of [0, 0xf2, 0x10, 0, 0, 1]] [(stores taiForRegional).of [0, 0xf2, 0x10, 0, 0, 1]]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, satelliteAccess, servingPlmn [0, 0xf1, 0x10]]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 15 (tlv 0x1d [0, 0, 0xf1, 0x10, 0, 0, 1] ++ tlv 0x63 [0, 0x20]))) [resets serviceCounter] [(stores taiForRoaming).of [0, 0xf1, 0x10, 0, 0, 1]]
    ++ ends)

def serviceRejectLocationSubject : Subject where
  title := "NAS: service request rejected as a de-registration, #78, and forbidden TAIs"
  members := [⟨notHereStatus.watch⟩, ⟨notHereForgetsArea.watch⟩, ⟨notHereForgetsIds.watch⟩, ⟨notHereKeepsIds.watch⟩, ⟨notHereForgetsPlmns.watch⟩, ⟨notHereKeepsPlmns.watch⟩,
    ⟨notHereSatellite.watch⟩, ⟨notHereTerrestrial.watch⟩, ⟨notHereSearch.watch⟩, ⟨storesRoaming.watch⟩, ⟨ignoresOtherRoaming.watch⟩, ⟨storesRegional.watch⟩,
    ⟨ignoresOtherRegional.watch⟩, ⟨ignoresForeignTais.watch⟩, ⟨utilizationInstead.watch⟩]
  scenario := serviceRejectLocationScenario
  together := Or.inr (by decide +kernel)

/-- Requests for an emergency PDU session and for emergency services fallback that fail in each way. -/
def serviceEmergencyFailsScenario : List Event :=
  story 1000 "UE1" (know [isUe, forEmergency, samePlmnAsAttempt]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 3 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (otherMessage 0x58)) [performs authenticationRejectHandling, performs failureNoticeOrEmergencyRegistration]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, forEmergency]
    ++ on (isToRequestService caseC) [] ++ on accessBarred [performs staysInCell, performs cellReselection, performs failureNotice]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, campedOn5gcn, samePlmnAsAttempt]
    ++ lack [attemptsEutra]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (otherMessage 0x58)) [performs authenticationRejectHandling, performs failureNotice]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ lack [connected .gpp]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (expires t3517) [performs failureNotice, enters registeredState, aborts serviceProcedure, performs resourceRelease]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, attemptsEutra, foundEutra]
    ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (lowerLayerFailure) [aborts serviceProcedure, performs eutraCellSelection, performs eutraProcedures, enters registeredState, stops t3517, performs resourceRelease]
    ++ ends)

def serviceEmergencyFailsSubject : Subject where
  title := "NAS: service request, emergency services that fail"
  members := [⟨failureHandlesAuthentication.watch⟩, ⟨emergencyFailureNotice.watch⟩, ⟨emergencyBarredNotice.watch⟩, ⟨fallbackFailureNotice.watch⟩, ⟨fallbackExpiryNotice.watch⟩, ⟨fallbackMaySelectEutra.watch⟩,
    ⟨proceedsInEutra.watch⟩]
  scenario := serviceEmergencyFailsScenario
  together := Or.inr (by decide +kernel)

/-- T3517 expires in 5GMM-IDLE and 5GMM-CONNECTED mode, once and for the fifth time. -/
def serviceExpiryScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [connected .gpp]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (expires t3517) [enters registeredState, aborts serviceProcedure, performs resourceRelease, increments serviceCounter] [starts t3525]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, connected .gpp]
    ++ on (isToRequestService caseE) [sends .gpp (serviceRequest 1 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (expires t3517) [enters registeredState, aborts serviceProcedure, staysConnected] [increments serviceCounter]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, accessCategory 4]
    ++ lack [connected .gpp]
    ++ [(.deed, increments serviceCounter), (.deed, increments serviceCounter), (.deed, increments serviceCounter), (.deed, increments serviceCounter)]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (expires t3517) [enters registeredState, aborts serviceProcedure, performs resourceRelease, increments serviceCounter, starts t3525, performs t3525Notice]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ lack [connected .gpp, accessCategory 4, accessCategory 5, accessCategory 9]
    ++ [(.deed, increments serviceCounter), (.deed, increments serviceCounter), (.deed, increments serviceCounter), (.deed, increments serviceCounter)]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (expires t3517) [enters registeredState, aborts serviceProcedure, performs resourceRelease, increments serviceCounter, starts t3525, performs otherRatSelection]
    ++ ends)

def serviceExpirySubject : Subject where
  title := "NAS: service request, expiry of T3517"
  members := [⟨expiryAborts.watch⟩, ⟨expiryReleases.watch⟩, ⟨expiryStaysConnected.watch⟩, ⟨expiryCounts.watch⟩, ⟨expiryCountsNot.watch⟩, ⟨expiryStartsT3525.watch⟩,
    ⟨expiryStartsNoT3525.watch⟩, ⟨expiryNotice.watch⟩, ⟨expiryMayLeave.watch⟩]
  scenario := serviceExpiryScenario
  together := Or.inr (by decide +kernel)

/-- Access barred before and after the request is sent, its transmission that fails, the connection that is lost. -/
def serviceBarredScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (isToRequestService caseC) [] ++ on accessBarred [performs staysInCell, performs cellReselection] [performs coreNetworkChange]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, accessCategory 3]
    ++ lack [accessCategory 0, accessCategory 2]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (allBarredBut0) [performs staysInCell, performs cellReselection, aborts serviceProcedure, stops t3517]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ lack [inTaiList]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (serviceNotTransmitted) [aborts serviceProcedure, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, inTaiList]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (serviceNotTransmitted) [sends .gpp (serviceRequest 0)]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, inTaiList]
    ++ on (isToRequestService caseO) [sends .gpp (serviceRequest 0 (tlv 0x29 [1])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (serviceNotTransmitted) [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease, performs n1Release] [sends .gpp (serviceRequest 0)]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe]
    ++ on (isToRequestService caseM) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (n1Released) [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease, sends .gpp (serviceRequest 0)]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe, noRetryLeft]
    ++ on (isToRequestService caseM) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (n1Released) [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease]
    ++ ends)

def serviceBarredSubject : Subject where
  title := "NAS: service request, access barring and loss of the connection"
  members := [⟨barredNoService.watch⟩, ⟨barredServiceStays.watch⟩, ⟨barredServiceCore.watch⟩, ⟨barredOnceSent.watch⟩, ⟨failureElsewhereRegisters.watch⟩, ⟨failureRestarts.watch⟩,
    ⟨failureEndsRelease.watch⟩, ⟨failureNoRestart.watch⟩, ⟨lossAborts.watch⟩, ⟨lossMayRetry.watch⟩, ⟨lossRetriesFive.watch⟩]
  scenario := serviceBarredScenario
  together := Or.inr (by decide +kernel)

/-- Other procedures that start while a service request is under way, and a rejection that is an abnormal case. -/
def serviceCollisionsScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (updateTriggered) [aborts serviceProcedure, stops t3517, sends .gpp (registrationRequest 2 gutiExample), performs followOnHandling]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (isToDeregister switchOff) [sends .gpp (ueRequest true [.gpp] 0 gutiExample)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (networkRequest true [.gpp])) [aborts serviceProcedure, continues networkDeregistration]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (networkRequest true [.non])) [continues serviceProcedure, continues networkDeregistration]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (receives .gpp (serviceReject 111 ([]))) [resets serviceCounter, stops t3517, aborts serviceProcedure, enters registeredState, performs resourceRelease]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, localizedSnpn]
    ++ lack [forEmergency]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 ([])), starts t3517, enters serviceInitiated] ++ ends
    ++ on (localizedServicesOver) [resets serviceCounter, stops t3517, aborts serviceProcedure, performs n1Release, performs snpnSelection, enters registeredPlmnSearch]
    ++ ends)

def serviceCollisionsSubject : Subject where
  title := "NAS: service request, collisions in the UE"
  members := [⟨updateOvertakes.watch⟩, ⟨switchOffDuringService.watch⟩, ⟨deregistrationProgressed.watch⟩, ⟨deregistrationOvertakes.watch⟩, ⟨deregistrationElsewhere.watch⟩, ⟨otherRejection.watch⟩,
    ⟨localizedServicesEnd.watch⟩, ⟨localizedServicesState.watch⟩]
  scenario := serviceCollisionsScenario
  together := Or.inr (by decide +kernel)

/-- A rejection for each reason, with its 5GMM cause and its back-off timers. -/
def serviceNetworkRejectsScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, cannotAccept, rejectedBecause generalCongestion, forOriginated, congestionControl]
    ++ lack [dataCongestion]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 22 (tlv 0x5f [0x21]))]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, cannotAccept, rejectedBecause disasterOver, supportsMint, hasNewWaitRange]
    ++ lack [forbiddenPlmn, congestionControl]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 13 (tlv 0x2c [1, 2]))]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, cannotAccept, rejectedBecause controlPlaneCongestion, dataCongestion, supportsControlPlane, congestionControl]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [0x05, 1]))) [sends .gpp (serviceReject 22 (tlv 0x5f [0x21] ++ tlv 0x6b [0x21]))]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, cannotAccept, rejectedBecause localizedCongestion, congestionControl]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 13 ([]))]
    ++ ends)

def serviceNetworkRejectsSubject : Subject where
  title := "NAS: service request rejected by the network"
  members := [⟨networkRejects.watch⟩, ⟨rejectionCause.watch⟩, ⟨disasterCause.watch⟩, ⟨assignsT3346.watch⟩, ⟨mayAssignT3346.watch⟩, ⟨noOtherT3346.watch⟩,
    ⟨assignsT3448.watch⟩, ⟨localizedOtherCause.watch⟩, ⟨localizedNoT3346.watch⟩]
  scenario := serviceNetworkRejectsScenario
  together := Or.inr (by decide +kernel)

/-- Rejections with the IEs that go with them. -/
def serviceNetworkRejectIesScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, cannotAccept, rejectedBecause cagRestrictions, supportsCag, hasNewCagList]
    ++ lack [supportsExtendedCagList]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 76 (tlvE 0x75 []))]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, cannotAccept, rejectedBecause cagRestrictions]
    ++ lack [supportsCag]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 7 ([]))]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, cannotAccept, rejectedBecause disasterOver, supportsMint, forbiddenPlmn]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 11 (tlv 0x2c [1, 2]))]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork, cannotAccept, rejectedBecause locationNotAllowed, satelliteAccess]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 78 (tlv 0x3a [0x21]))]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork, cannotAccept, rejectedBecause utilizationUpdate, supportsUtilizationControl, secureExchange]
    ++ lack [satelliteAccess]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [performs integrityProtection, sends .gpp (serviceReject 15 (tlv 0x63 [0, 8]))]
    ++ ends)
  ++ story 6000 "NW6" (know [isNetwork, cannotAccept, rejectedBecause areaRestriction, nonAllowedArea]
    ++ on (receives .gpp (serviceRequest 1 ([]))) [sends .gpp (serviceReject 28 ([]))]
    ++ ends)
  ++ story 7000 "NW7" (know [isNetwork, nonAllowedArea]
    ++ on (receives .gpp (serviceRequest 6 ([]))) [continues serviceProcedure, sends .gpp (serviceAccept)]
    ++ ends)

def serviceNetworkRejectIesSubject : Subject where
  title := "NAS: service request rejected by the network, CAG, area and access technology"
  members := [⟨shouldGiveCagList.watch⟩, ⟨noExtendedCagList.watch⟩, ⟨mayGiveCagListToo.watch⟩, ⟨no76ToOthers.watch⟩, ⟨mayGiveWaitRangeToo.watch⟩, ⟨mayGiveLowerBoundToo.watch⟩,
    ⟨noOtherLowerBound.watch⟩, ⟨givesUtilization.watch⟩, ⟨rejectsInArea.watch⟩, ⟨continuesInArea.watch⟩, ⟨no28InArea.watch⟩]
  scenario := serviceNetworkRejectIesScenario
  together := Or.inr (by decide +kernel)

/-- Protocol errors, repeated requests, registrations and uplink data without a way out. -/
def serviceNetworkAbnormalScenario : List Event :=
  story 1000 "NW1" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [performs commonInitiation]
    ++ on lowerLayerFailure [entersIdle]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, malformed]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [sends .gpp (serviceReject 96 ([]))] [entersIdle]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [performs commonInitiation]
    ++ on (receives .gpp (serviceRequest 1)) [aborts previousServiceRequest, continues newServiceRequest, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [performs commonInitiation]
    ++ on (receives .gpp (serviceRequest 0)) [continues previousServiceRequest, sends .gpp (serviceAccept)] [continues newServiceRequest]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 ([]))) [performs commonInitiation]
    ++ on (receives .gpp (registrationRequest 1 gutiExample)) [performs commonInitiation, aborts serviceProcedure, deletes mmContext, continues registrationProcedure]
    ++ ends)
  ++ story 6000 "NW6" (know [isNetwork, pagingUnderWay]
    ++ on (receives .gpp (controlPlaneRequest 0 ([]))) [performs pagingResponse, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 7000 "NW7" (know [isNetwork, noRoute]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [5, 1]))) [returnsData, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 8000 "NW8" (know [isNetwork, noSmsf]
    ++ on (receives .gpp (controlPlaneRequest 0 ([0x82] ++ tlvE 0x7b [1]))) [discardsData, sends .gpp (serviceAccept)]
    ++ ends)
  ++ story 9000 "NW9" (know [isNetwork, dataForInactiveSession]
    ++ on (receives .gpp (controlPlaneRequest 0 (tlv 0x6f [5, 1]))) [discardsData, sends .gpp (serviceAccept (tlv 0x50 [0, 0]))]
    ++ ends)

def serviceNetworkAbnormalSubject : Subject where
  title := "NAS: service request, abnormal cases in the network"
  members := [⟨networkLosesUe.watch⟩, ⟨rejectsMalformed.watch⟩, ⟨malformedStays.watch⟩, ⟨malformedCause.watch⟩, ⟨newRequestReplaces.watch⟩, ⟨sameRequestContinues.watch⟩,
    ⟨sameRequestIgnored.watch⟩, ⟨registrationMayOvertakeService.watch⟩, ⟨answersThePaging.watch⟩, ⟨mayReturnData.watch⟩, ⟨mayDiscardData.watch⟩, ⟨inactiveSessionData.watch⟩,
    ⟨inactiveSessionStatus.watch⟩, ⟨inactiveSessionShown.watch⟩]
  scenario := serviceNetworkAbnormalScenario
  together := Or.inr (by decide +kernel)

/-- SERVICE REQUEST, SERVICE ACCEPT and SERVICE REJECT, with and without optional IEs. -/
def serviceMessagesScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0 (tlv 0x50 [0x20, 0]))] ++ ends ++ on (receives .gpp serviceAccept) [] ++ on (isToRequestService caseH) [sends .gpp (serviceRequest 4)]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork]
    ++ on (receives .gpp (serviceRequest 0 (tlv 0x50 [0x20, 0]))) [sends .gpp (serviceAccept (tlv 0x50 [0x20, 0]))] ++ ends ++ on (receives .gpp (serviceRequest 1)) [sends .gpp (serviceReject 22 (tlv 0x5f [0x21]))]
    ++ ends)

def serviceMessagesSubject : Subject where
  title := "NAS: the messages of the service request procedure"
  members := [⟨serviceRequestDirection.watch⟩, ⟨serviceRequestMandatory.watch⟩, ⟨serviceRequestOptional.watch⟩, ⟨serviceAcceptDirection.watch⟩, ⟨serviceAcceptMandatory.watch⟩, ⟨serviceAcceptOptional.watch⟩,
    ⟨serviceRejectDirection.watch⟩, ⟨serviceRejectMandatory.watch⟩, ⟨serviceRejectOptional.watch⟩]
  scenario := serviceMessagesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
