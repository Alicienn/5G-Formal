import FiveG.Nas.Session.EstablishmentAbnormalNetwork
import FiveG.Nas.Story

/-! The subjects of EstablishmentAbnormalNetwork.lean: 5GSM: abnormal cases of the PDU session establishment on the network side (24.501 6.4.1.7). -/
namespace FiveG.Nas

def establishmentAbnormalNetwork1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isNetwork, estRequestTypeIs initialEmergency, hasEmergencySession] ++ lack [] ++ on getsEstablishmentRequest [releasesExistingLocally, goesOnWithRequest] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isNetwork, estRequestTypeIs initialRequest, sameIdExists] ++ lack [] ++ on getsEstablishmentRequest [releasesExistingLocally, goesOnWithRequest] ++ ends)
  ++ story 1200 "Est1r1x0" (know [isNetwork, dnAuthBySubscription, dnContainerIncluded] ++ lack [emergencySession, estRequestTypeIs existingSession, dnContainerCompliant] ++ on getsEstablishmentRequest [rejectsWithCause 29] ++ ends)
  ++ story 1300 "Est1r2x0" (know [isNetwork, estRequestTypeIs existingSession] ++ lack [knowsSession] ++ on getsEstablishmentRequest [rejectsWithCause 54] ++ ends)
  ++ story 1400 "Est1r2x1" (know [isNetwork, estRequestTypeIs existingEmergency] ++ lack [knowsSession] ++ on getsEstablishmentRequest [rejectsWithCause 54] ++ ends)
  ++ story 1500 "Est1r3x0" (know [isNetwork, maRequested, noSteeringCapability] ++ lack [] ++ on getsEstablishmentRequest [rejectsWithCause 95] ++ ends)
  ++ story 1600 "Est1r4x0" (know [isNetwork] ++ lack [] ++ on acceptNotForwarded [rejectsWithCause 26] ++ ends)

def establishmentAbnormalNetwork1Subject : Subject where
  title := "5GSM: abnormal cases of the PDU session establishment on the network side, part 1"
  members := [⟨replacesEmergencySession.watch⟩, ⟨rejectsNonCompliantContainer.watch⟩, ⟨rejectsUnknownExisting.watch⟩, ⟨rejectsNewMaWithoutSteering.watch⟩, ⟨rejectsWhenAcceptLost.watch⟩]
  scenario := establishmentAbnormalNetwork1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
