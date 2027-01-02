import FiveG.Nas.General.GeneralRepairs
import FiveG.Nas.Story
import FiveG.Nas.ConfigurationPairs

/-! The subjects of: More demands of the general clauses (24.501 4.4.2.1.1, 4.6.2.2, 4.26, 5.1.3.2.2, 5.5.4.4) -/
namespace FiveG.Nas

def generalRepairs0Scenario : List Event :=
  story 1000 "generalRepairs0r0c0" (know [isUe, ksiOfNative] ++ on namesContextKsi [ksiFromAmfKey, ksiSaysNative] ++ ends)
  ++ story 1100 "generalRepairs0r0c1" (know [isUe, ksiOfMapped] ++ on namesContextKsi [ksiFromAsmeKey, ksiSaysMapped] ++ ends)
  ++ story 1200 "generalRepairs0r1c0" (know [isNetwork] ++ on protectsModeCommand [commandNamesItsContext] ++ ends)
  ++ story 1300 "generalRepairs0r2c0" (know [isUe] ++ on emptyPartialComes [deletesPartialOnly] ++ ends)
  ++ story 1400 "generalRepairs0r3c0" (know [isUe] ++ on emptyPartialComes [] [deletesRaRejectedToo] ++ ends)
  ++ story 1500 "generalRepairs0r4c0" (know [isNetwork] ++ on delayBudgetComes [weighsDelayBudget] ++ ends)
  ++ story 1600 "generalRepairs0r5c0" (know [isUe, statusFileOnUsim] ++ lack [snpnMode, storesNothingLasting] ++ on hasStatusToStore [statusOnUsim] ++ ends)
  ++ story 1700 "generalRepairs0r5c1" (know [isUe] ++ lack [snpnMode, statusFileOnUsim, storesNothingLasting] ++ on hasStatusToStore [statusInMe] ++ ends)
  ++ story 1800 "generalRepairs0r5c2" (know [isUe, snpnMode] ++ lack [storesNothingLasting] ++ on hasStatusToStore [statusPerSnpn] ++ ends)
  ++ story 1900 "generalRepairs0r6c0" (know [isNetwork] ++ on relayKeyRequestComes [processesRelayRequest, asksAusfOfRelayed] ++ ends)

def generalRepairs0Subject : Subject where
  title := "More demands of the general clauses (24.501 4.4.2.1.1, 4.6.2.2, 4.26, 5.1.3.2.2, 5.5.4.4)"
  members := [⟨ksiFollowsContext.watch⟩, ⟨commandGivesKsiOfItsContext.watch⟩, ⟨emptyPartialEndsPartial.watch⟩, ⟨emptyPartialSparesRejected.watch⟩, ⟨networkWeighsDelayBudget.watch⟩, ⟨updateStatusHasItsPlace.watch⟩, ⟨amfHandlesRelayKeyRequest.watch⟩]
  scenario := generalRepairs0Scenario
  together := Or.inr (by decide +kernel)

theorem emptyPartialEndsPartial_or_emptyPartialSparesRejected : Apart emptyPartialEndsPartial emptyPartialSparesRejected := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
