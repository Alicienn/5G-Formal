import FiveG.Nas.Mobility.IdentityAdditions
import FiveG.Nas.Story

/-! The subjects of: more demands on the update status, the identities and the authorizations of the UE (24.501 5.1.3.2.2, 5.3.2, 5.3.3, 5.3.5.1) -/
namespace FiveG.Nas

def mobilityIdentityAdditions0Scenario : List Event :=
  story 1000 "mobilityIdentityAdditions0r0c0" (know [isUe] ++ lack [statusByProcedure, statusByGutiDeletion, statusByTaiChange] ++ on statusAtStake [] [changesUpdateStatus] ++ ends)
  ++ story 1100 "mobilityIdentityAdditions0r1c0" (know [isUe, inIdentityResponse, suciWasAsked] ++ on fillsIdentityOf [putsSuciThere] ++ ends)
  ++ story 1200 "mobilityIdentityAdditions0r1c1" (know [isUe, inDeregistrationRequest] ++ lack [hasValidGuti] ++ on fillsIdentityOf [putsSuciThere] ++ ends)
  ++ story 1300 "mobilityIdentityAdditions0r2c0" (know [isUe, inDeregistrationRequest, hasValidGuti] ++ on fillsIdentityOf [putsGutiThere] ++ ends)
  ++ story 1400 "mobilityIdentityAdditions0r2c1" (know [isUe, byServiceRequest] ++ on fillsIdentityOf [putsSTmsiThere] ++ ends)
  ++ story 1500 "mobilityIdentityAdditions0r3c0" (know [isNetwork, servicedAfterPaging] ++ on reachedByPaging [newGutiBeforeRelease] ++ ends)
  ++ story 1600 "mobilityIdentityAdditions0r3c1" (know [isNetwork, resumedAfterPaging] ++ on reachedByPaging [newGutiBeforeRelease] ++ ends)

def mobilityIdentityAdditions0Subject : Subject where
  title := "More demands on the update status, the identities and the authorizations of the UE (24.501 5.1.3.2.2, 5.3.2, 5.3.3, 5.3.5.1), part 1"
  members := [⟨statusChangesOnlySo.watch⟩, ⟨suciInOtherMessages.watch⟩, ⟨gutiInOtherMessages.watch⟩, ⟨newGutiAfterPaging.watch⟩]
  scenario := mobilityIdentityAdditions0Scenario
  together := Or.inr (by decide +kernel)

def mobilityIdentityAdditions1Scenario : List Event :=
  story 1000 "mobilityIdentityAdditions1r0c0" (know [isNetwork] ++ lack [saidHpaep] ++ on fillsAuthorizations [] [conveysHpasePolicy] ++ ends)

def mobilityIdentityAdditions1Subject : Subject where
  title := "More demands on the update status, the identities and the authorizations of the UE (24.501 5.1.3.2.2, 5.3.2, 5.3.3, 5.3.5.1), part 2"
  members := [⟨hpaseOnlyIfSupported.watch⟩]
  scenario := mobilityIdentityAdditions1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
