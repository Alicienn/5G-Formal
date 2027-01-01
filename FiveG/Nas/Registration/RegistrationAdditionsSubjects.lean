import FiveG.Nas.Registration.RegistrationAdditions
import FiveG.Nas.Story

/-! The subjects of: more demands on failed registrations and on the request of an update (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.7, 5.5.1.3.2) -/
namespace FiveG.Nas

def registrationRegistrationAdditions0Scenario : List Event :=
  story 1000 "registrationRegistrationAdditions0r0c0" (know [isUe] ++ lack [causeTreatedThere] ++ on initialRejectedSo [takesAsAbnormal] ++ ends)
  ++ story 1100 "registrationRegistrationAdditions0r1c0" (know [isUe, causeIs 5, sharedNetwork] ++ on emergencyRefused [actsAsOrdinaryReject] ++ ends)
  ++ story 1200 "registrationRegistrationAdditions0r2c0" (know [isUe, failedByD1] ++ on initialFailed [] [countsAttempt] ++ ends)
  ++ story 1300 "registrationRegistrationAdditions0r2c1" (know [isUe, initialIsEmergency] ++ on initialFailed [] [countsAttempt] ++ ends)
  ++ story 1400 "registrationRegistrationAdditions0r2c2" (know [isUe, initialForEmergencySession] ++ on initialFailed [] [countsAttempt] ++ ends)
  ++ story 1500 "registrationRegistrationAdditions0r3c0" (know [isUe, initialIsEmergency] ++ lack [attemptsAtFive] ++ on initialFailed [] [countsAttempt, startsT3511Now, enters attemptingRegistration] ++ ends)

def registrationRegistrationAdditions0Subject : Subject where
  title := "More demands on failed registrations and on the request of an update (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.7, 5.5.1.3.2), part 1"
  members := [⟨otherCausesAbnormal.watch⟩, ⟨peiRefusedInShared.watch⟩, ⟨doesNotCountThen.watch⟩, ⟨emergencyDoesNotWait.watch⟩]
  scenario := registrationRegistrationAdditions0Scenario
  together := Or.inr (by decide +kernel)

def registrationRegistrationAdditions1Scenario : List Event :=
  story 1000 "registrationRegistrationAdditions1r0c0" (know [isNetwork, tookShortWay] ++ on amfReadsUpdate [processesContained] ++ ends)
  ++ story 1100 "registrationRegistrationAdditions1r1c0" (know [isUe, cameFromS1Idle] ++ lack [hadValidContext] ++ on completesSecurityInUpdate [containsWholeUpdate] ++ ends)

def registrationRegistrationAdditions1Subject : Subject where
  title := "More demands on failed registrations and on the request of an update (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.7, 5.5.1.3.2), part 2"
  members := [⟨processesContainedRequest.watch⟩, ⟨completesWithWholeUpdate.watch⟩]
  scenario := registrationRegistrationAdditions1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
