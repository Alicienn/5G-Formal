import FiveG.Nas.Objections
import FiveG.Nas.Story

/-! The subjects of: what the permissions of these clauses leave out (24.501 4.6.2.8, 4.15.4, 5.3.27.3, 5.4.5.3.3, 5.5.1.3.5) -/
namespace FiveG.Nas

def objections0Scenario : List Event :=
  story 1000 "objections0r0c0" (know [isNetwork] ++ lack [saidTimeValidity] ++ on nwGivesConfiguredNssai [] [addsTimeValidity] ++ ends)
  ++ story 1100 "objections0r1c0" (know [isUe] ++ lack [saidPmicSupported] ++ on portDataToSend [] [sendsPmicByUe, sendsPmicByNetwork] ++ ends)
  ++ story 1200 "objections0r2c0" (know [isNetwork] ++ lack [saidPmicSupported] ++ on portDataToSend [] [sendsPmicByUe, sendsPmicByNetwork] ++ ends)
  ++ story 1300 "objections0r3c0" (know [isUe] ++ lack [saysLpWuspsSupported] ++ on lpWuspsRequest [] [putsPagingProbability] ++ ends)

def objections0Subject : Subject where
  title := "What the permissions of these clauses leave out (24.501 4.6.2.8, 4.15.4, 5.3.27.3, 5.4.5.3.3, 5.5.1.3.5), part 1"
  members := [⟨noTimeValidityWithoutSupport.watch⟩, ⟨noPmicWithoutSupport.watch⟩, ⟨smfSendsNoPmicWithoutSupport.watch⟩, ⟨noPagingProbabilityWithoutSupport.watch⟩]
  scenario := objections0Scenario
  together := Or.inr (by decide +kernel)

def objections1Scenario : List Event :=
  story 1000 "objections1r0c0" (know [isUe, snpnMode] ++ on sorAckSent [] [saysSnpnSiSupportedByMe] ++ ends)
  ++ story 1100 "objections1r0c1" (know [isUe] ++ lack [supportsCredentialsHolder] ++ on sorAckSent [] [saysSnpnSiSupportedByMe] ++ ends)
  ++ story 1200 "objections1r0c2" (know [isUe] ++ lack [canLocalizedSnpn] ++ on sorAckSent [] [saysSnpnSiLsSupported] ++ ends)
  ++ story 1300 "objections1r1c0" (know [isNetwork, forUpdate] ++ lack [disasterEndedHere] ++ on refusesInitial [] [givesReturnRangeInReject] ++ ends)

def objections1Subject : Subject where
  title := "What the permissions of these clauses leave out (24.501 4.6.2.8, 4.15.4, 5.3.27.3, 5.4.5.3.3, 5.5.1.3.5), part 2"
  members := [⟨noSnpnSiOtherwise.watch⟩, ⟨noReturnRangeOtherwise.watch⟩]
  scenario := objections1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
