import FiveG.Nas.CommonAdditions
import FiveG.Nas.Story

/-! The subjects of: more demands of the common procedures (24.501 5.4.1.2.5.2, 5.4.4.2, 5.4.4.5, 5.4.5.2.3, 5.4.5.3.3) -/
namespace FiveG.Nas

def commonAdditions0Scenario : List Event :=
  story 1000 "commonAdditions0r0c0" (know [isNetwork] ++ on rejectsInEap [rejectHasSelectedKsi] ++ ends)
  ++ story 1100 "commonAdditions0r1c0" (know [isNetwork, nssrgInSubscription, pendingInNetwork] ++ on updatesAllowedSlices [pendingSharesValue] ++ ends)
  ++ story 1200 "commonAdditions0r2c0" (know [isUe, sameAccessAsCommand] ++ on commandAfterDeregistration [ignoresThisCommand, goesOnDeregistering] ++ ends)
  ++ story 1300 "commonAdditions0r2c1" (know [isUe] ++ lack [sameAccessAsCommand] ++ on commandAfterDeregistration [followsThisCommand, goesOnDeregistering] ++ ends)
  ++ story 1400 "commonAdditions0r3c0" (know [isNetwork, onlyOneDownlink] ++ lack [moreDownlinkWaits] ++ on dataAfterCiotUplink [releasesN1AfterData] ++ ends)

def commonAdditions0Subject : Subject where
  title := "More demands of the common procedures (24.501 5.4.1.2.5.2, 5.4.4.2, 5.4.4.5, 5.4.5.2.3, 5.4.5.3.3), part 1"
  members := [⟨rejectGivesKsi.watch⟩, ⟨pendingAndAllowedShareNssrg.watch⟩, ⟨commandMeetsDeregistration.watch⟩, ⟨releasesAfterSingleDownlink.watch⟩]
  scenario := commonAdditions0Scenario
  together := Or.inr (by decide +kernel)

def commonAdditions1Scenario : List Event :=
  story 1000 "commonAdditions1r0c0" (know [isUe] ++ on sorAckSent [saysCmciSupportedByMe] ++ ends)
  ++ story 1100 "commonAdditions1r0c1" (know [isUe, canLocalizedSnpn] ++ on sorAckSent [saysCmciSupportedByMe, saysSnpnSiLsSupported] ++ ends)
  ++ story 1200 "commonAdditions1r1c0" (know [isUe, supportsCredentialsHolder] ++ lack [snpnMode] ++ on sorAckSent [saysCmciSupportedByMe, saysSnpnSiSupportedByMe] ++ ends)

def commonAdditions1Subject : Subject where
  title := "More demands of the common procedures (24.501 5.4.1.2.5.2, 5.4.4.2, 5.4.4.5, 5.4.5.2.3, 5.4.5.3.3), part 2"
  members := [⟨sorAckIndicators.watch⟩, ⟨mayIndicateSnpnSi.watch⟩]
  scenario := commonAdditions1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
