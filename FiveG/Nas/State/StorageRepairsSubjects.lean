import FiveG.Nas.State.StorageRepairs
import FiveG.Nas.Story

/-! The subjects of: More demands on identities and storage (24.501 3.1, C.1, C.2, D.2.1.2) -/
namespace FiveG.Nas

def storageRepairs0Scenario : List Event :=
  story 1000 "storageRepairs0r0c0" (know [isPcf] ++ on pcfProcedureEnds [pcfFreesPti] ++ ends)
  ++ story 1100 "storageRepairs0r1c0" (know [isPcf] ++ on pcfProcedureEnds [] [pcfFreesPtiAtOnce] ++ ends)
  ++ story 1200 "storageRepairs0r2c0" (know [isUe, emergencyOrECall, supportsCag] ++ on keepsListsForNow [(storesForNow "CAG information list")] ++ ends)
  ++ story 1300 "storageRepairs0r2c1" (know [isUe, emergencyOrECall, supportsMintKinds] ++ on keepsListsForNow [(storesForNow "lists of PLMNs to be used in disaster condition"), (storesForNow "disaster roaming wait range"), (storesForNow "disaster return wait range")] ++ ends)
  ++ story 1400 "storageRepairs0r2c2" (know [isUe, emergencyOrECall] ++ on keepsListsForNow [(storesForNow "whether disaster roaming is enabled"), (storesForNow "whether disaster roaming in EPS is enabled"), (storesForNow "whether the disaster condition lists of a VPLMN apply")] ++ ends)
  ++ story 1500 "storageRepairs0r3c0" (know [isUe, emergencyOrECall] ++ on keepsListsForNow [] [(storesInMe "CAG information list"), (storesInMe "lists of PLMNs to be used in disaster condition"), (storesInMe "disaster roaming wait range"), (storesInMe "disaster return wait range"), (storesInMe "whether disaster roaming is enabled"), (storesInMe "whether disaster roaming in EPS is enabled"), (storesInMe "whether the disaster condition lists of a VPLMN apply")] ++ ends)
  ++ story 1600 "storageRepairs0r4c0" (know [isUe, emergencyEnds] ++ on listsNoLongerNeeded [(dropsParameter "CAG information list"), (dropsParameter "lists of PLMNs to be used in disaster condition"), (dropsParameter "disaster roaming wait range"), (dropsParameter "disaster return wait range"), (dropsParameter "whether disaster roaming is enabled"), (dropsParameter "whether disaster roaming in EPS is enabled"), (dropsParameter "whether the disaster condition lists of a VPLMN apply")] ++ ends)
  ++ story 1700 "storageRepairs0r4c1" (know [isUe, eCallStorageEnds] ++ on listsNoLongerNeeded [(dropsParameter "CAG information list"), (dropsParameter "lists of PLMNs to be used in disaster condition"), (dropsParameter "disaster roaming wait range"), (dropsParameter "disaster return wait range"), (dropsParameter "whether disaster roaming is enabled"), (dropsParameter "whether disaster roaming in EPS is enabled"), (dropsParameter "whether the disaster condition lists of a VPLMN apply")] ++ ends)
  ++ story 1800 "storageRepairs0r5c0" (know [isUe, nssaiIsOfSnpn] ++ on storesConfiguredInSnpnMode [tiesNssaiToSnpn] ++ ends)
  ++ story 1900 "storageRepairs0r6c0" (know [isUe, tuplesGiven] ++ on fullVpsListApplied [storesVps] ++ ends)

def storageRepairs0Subject : Subject where
  title := "More demands on identities and storage (24.501 3.1, C.1, C.2, D.2.1.2)"
  members := [⟨pcfReleasesItsPti.watch⟩, ⟨pcfWaitsToReleasePti.watch⟩, ⟨listsKeptForNow.watch⟩, ⟨listsNotKeptForGood.watch⟩, ⟨listsDroppedAfterwards.watch⟩, ⟨configuredNssaiHasItsSnpn.watch⟩, ⟨fullVpsListIsStored.watch⟩]
  scenario := storageRepairs0Scenario
  together := Or.inr (by decide +kernel)

theorem listsKeptForNow_or_listsNotKeptForGood : Apart listsKeptForNow listsNotKeptForGood := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfReleasesItsPti_or_pcfWaitsToReleasePti : Apart pcfReleasesItsPti pcfWaitsToReleasePti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
