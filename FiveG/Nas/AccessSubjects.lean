import FiveG.Nas.Subjects
import FiveG.Nas.AccessIdentities
import FiveG.Nas.AccessCategories
import FiveG.Nas.AccessChecking
import FiveG.Nas.EstablishmentCause

/-! The subjects of unified access control (24.501 4.5): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- UEs that check access attempts and determine their access identities. -/
def accessChecksScenario : List Event :=
  story 1000 "UE1" (know [isUe] ++ lack [connected .gpp, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455]
    ++ on needsAccess [performsAccessCheck] ++ ends)
  ++ story 2000 "UE2" (know [isUe, iabNode]
    ++ on needsAccess [] [performsAccessCheck] ++ ends)
  ++ story 3000 "UE3" (know [isUe] ++ lack [snpnMode]
    ++ on needsAccess [handlesAsIn "4.5.2"] ++ ends)
  ++ story 4000 "UE4" (know [isUe] ++ lack [snpnMode]
    ++ on needsAccess [handlesAsIn "23.122 4.4.3.1.1"] ++ ends)
  ++ story 5000 "UE5" (know [isUe] ++ lack [(givenIdentity 1).over .gpp, configuredFor 1]
    ++ on needsAccess [] [considersIdentity 1] ++ ends)

def accessChecksSubject : Subject where
  title := "NAS: access control checks and access identities"
  members := [⟨checksAccess.watch⟩, ⟨skipsCheck.watch⟩, ⟨mapsAttempt.watch⟩, ⟨identityApplies.watch⟩, ⟨identityDoesNotApply.watch⟩]
  scenario := accessChecksScenario
  together := Or.inr (by decide +kernel)

/-- UEs that determine the access category of an attempt and keep operator-defined definitions. -/
def accessCategoriesScenario : List Event :=
  story 1000 "UE1" (know [isUe, forMtAccess] ++ lack [mappedBy455]
    ++ on needsAccess [selectsCategory 0] ++ ends)
  ++ story 2000 "UE2" (know [isUe, specificFromIdle]
    ++ on needsAccess [] [selectsOperatorCategory] ++ ends)
  ++ story 3000 "UE3" (know [isUe, delayTolerant, voiceAttempt] ++ lack [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch]
    ++ on needsAccess [selectsSecondCategory 4] ++ ends)
  ++ story 4000 "UE4" (know [isUe, lowPriorityInS1] ++ lack [snpnMode]
    ++ on needsAccess [ignoresLowPriority] ++ ends)
  ++ story 5000 "UE5" (know [isUe, emergencyServiceOn, mmOrEmergencyPacket]
    ++ on needsAccess [selectsCategory 2] ++ ends)
  ++ story 6000 "UE6" (know [isUe]
    ++ on isOff [keeps accessCategories] ++ ends)
  ++ story 7000 "UE7" (know [isUe]
    ++ on selectsOtherPlmn [stopsUsing accessCategories] ++ ends)
  ++ story 8000 "UE8" (know [isUe]
    ++ on selectsOtherPlmn [keeps accessCategories] ++ ends)

def accessCategoriesSubject : Subject where
  title := "NAS: access categories"
  members := [⟨categoryByTable.watch⟩, ⟨standardizedForSpecific.watch⟩, ⟨secondCategory.watch⟩, ⟨lowPriorityIgnored.watch⟩, ⟨mapsDuringService.watch⟩, ⟨keepsDefinitionsWhenOff.watch⟩, ⟨stopsOldDefinitions.watch⟩, ⟨shouldKeepOldDefinitions.watch⟩]
  scenario := accessCategoriesScenario
  together := Or.inr (by decide +kernel)

/-- UEs that act on the answer of the barring check, and on attempts that need no check. -/
def barringAnswersScenario : List Event :=
  story 1000 "UE1" (know [isUe] ++ lack [connected .gpp, exceptedBy455]
    ++ on needsAccess [givesIdentitiesAndCategory] ++ ends)
  ++ story 2000 "UE2" (know [isUe] ++ lack [connected .gpp, exceptedBy455]
    ++ on needsAccess [givesRrcCause] ++ ends)
  ++ story 3000 "UE3" (know [isUe, pendingForSessions, messageIs registrationRequestName]
    ++ on buildsAccessRequest [indicatesPendingSessions] ++ ends)
  ++ story 4000 "UE4" (know [isUe] ++ lack [connected .gpp]
    ++ on attemptAllowed [sendsInitialFor] ++ ends)
  ++ story 5000 "UE5" (know [isUe] ++ lack [connected .gpp]
    ++ on accessBarred [] [sendsInitialFor] ++ ends)
  ++ story 6000 "UE6" (know [isUe, dualRegistration, voiceOrVideoStarted]
    ++ on accessBarred [performs s1ForIms] ++ ends)
  ++ story 7000 "UE7" (know [isUe, voiceOrVideoStarted] ++ lack [connected .gpp, singleRegistration, dualRegistration]
    ++ on accessBarred [tellsUpper barredNotice] ++ ends)
  ++ story 8000 "UE8" (know [isUe, voiceOrVideoStarted] ++ lack [connected .gpp, singleRegistration, dualRegistration]
    ++ on barringAlleviated [tellsUpper alleviatedNotice] ++ ends)
  ++ story 9000 "UE9" (know [isUe, voiceOrVideoStarted, attemptStillNeeded] ++ lack [connected .gpp, singleRegistration, dualRegistration]
    ++ on barringAlleviated [sendsInitialFor] ++ ends)
  ++ story 10000 "UE10" (know [isUe, iabNode] ++ lack [connected .gpp]
    ++ on needsAccess [handlesAsIn "4.5.6"] ++ ends)
  ++ story 11000 "UE11" (know [isUe, voiceOngoing, singleRegistration, voiceCentric]
    ++ on mostBarred [performs eutraForIms] ++ ends)

def barringAnswersSubject : Subject where
  title := "NAS: answers of the barring check"
  members := [⟨givesForBarring.watch⟩, ⟨mayGiveRrcCause.watch⟩, ⟨indicatesPending.watch⟩, ⟨allowedGoesOn.watch⟩, ⟨barredHolds.watch⟩, ⟨barredMayMove.watch⟩, ⟨barredTold.watch⟩, ⟨alleviationTold.watch⟩, ⟨alleviationMayRetry.watch⟩, ⟨proceedsUnchecked.watch⟩, ⟨broadBarringMayMove.watch⟩]
  scenario := barringAnswersScenario
  together := Or.inr (by decide +kernel)

/-- UEs that choose the RRC establishment cause. -/
def establishmentCauseScenario : List Event :=
  story 1000 "UE1" (know [isUe, withIdentity 1] ++ lack [viaEutra]
    ++ on requestsSignalling [setsRrcCause "mps-PriorityAccess"] ++ ends)
  ++ story 2000 "UE2" (know [isUe] ++ lack [operatorCategoryUsed, accessCategory 1]
    ++ on requestsSignalling [usesDeterminedCategory] ++ ends)

def establishmentCauseSubject : Subject where
  title := "NAS: RRC establishment cause"
  members := [⟨causeByTable.watch⟩, ⟨categoryForCause.watch⟩]
  scenario := establishmentCauseScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
