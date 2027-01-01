import FiveG.Nas.General.SliceAdditions
import FiveG.Nas.Story

/-! The subjects of: more demands on security contexts, slices and the redirection to EPC (24.501 4.4.2.5, 4.6.2, 4.8.4A.2) -/
namespace FiveG.Nas

def generalSliceAdditions0Scenario : List Event :=
  story 1000 "generalSliceAdditions0r0c0" (know [isUe] ++ on ueProvidesForSecurity [storesSeveralRecords] ++ ends)
  ++ story 1100 "generalSliceAdditions0r1c0" (know [isUe, supportsNssaaItself] ++ on ueFillsCapabilities [saysItSupportsNssaa] ++ ends)
  ++ story 1200 "generalSliceAdditions0r1c1" (know [isUe] ++ lack [supportsNssaaItself] ++ on ueFillsCapabilities [saysItLacksNssaa] ++ ends)
  ++ story 1300 "generalSliceAdditions0r2c0" (know [isUe] ++ on nodeFeatures [supportsNssaaByChoice] ++ ends)
  ++ story 1400 "generalSliceAdditions0r3c0" (know [isNetwork] ++ on nodeFeatures [supportsNssaaByChoice] ++ ends)

def generalSliceAdditions0Subject : Subject where
  title := "More demands on security contexts, slices and the redirection to EPC (24.501 4.4.2.5, 4.6.2, 4.8.4A.2), part 1"
  members := [⟨mayStoreSeveralContexts.watch⟩, ⟨saysNssaaSupport.watch⟩, ⟨ueMaySupportNssaa.watch⟩, ⟨networkMaySupportNssaa.watch⟩]
  scenario := generalSliceAdditions0Scenario
  together := Or.inr (by decide +kernel)

def generalSliceAdditions1Scenario : List Event :=
  story 1000 "generalSliceAdditions1r0c0" (know [isNetwork] ++ on nwGivesNsags [givesNsagId, givesNsagSlices, givesNsagPriority] ++ ends)
  ++ story 1100 "generalSliceAdditions1r1c0" (know [isNetwork, saidTimeValidity] ++ on nwGivesConfiguredNssai [addsTimeValidity] ++ ends)
  ++ story 1200 "generalSliceAdditions1r2c0" (know [isUe] ++ on ueFormsRequestedNssai [requestsOnDemandSlice] ++ ends)
  ++ story 1300 "generalSliceAdditions1r3c0" (know [isUe, supportsLocationValidity] ++ on ueSaysSliceFeatures [saysLocationValidity] ++ ends)

def generalSliceAdditions1Subject : Subject where
  title := "More demands on security contexts, slices and the redirection to EPC (24.501 4.4.2.5, 4.6.2, 4.8.4A.2), part 2"
  members := [⟨nsagHasItsParts.watch⟩, ⟨mayGiveTimeValidity.watch⟩, ⟨asksForOnDemandSlice.watch⟩, ⟨saysLocationValiditySupport.watch⟩]
  scenario := generalSliceAdditions1Scenario
  together := Or.inr (by decide +kernel)

def generalSliceAdditions2Scenario : List Event :=
  story 1000 "generalSliceAdditions2r0c0" (know [isNetwork, slicesForNon3gpp] ++ on nwSendsPartialLists [] [sendsPartlyAllowed, sendsPartlyRejected] ++ ends)
  ++ story 1100 "generalSliceAdditions2r1c0" (know [isNetwork] ++ on nwRedirectsRequester [rejectsWithCause31] ++ ends)

def generalSliceAdditions2Subject : Subject where
  title := "More demands on security contexts, slices and the redirection to EPC (24.501 4.4.2.5, 4.6.2, 4.8.4A.2), part 3"
  members := [⟨partialSlicesOnlyFor3gpp.watch⟩, ⟨redirectsWithCause31.watch⟩]
  scenario := generalSliceAdditions2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
