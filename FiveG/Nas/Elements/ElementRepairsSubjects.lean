import FiveG.Nas.Elements.ElementRepairs
import FiveG.Nas.Story

/-! The subjects of: More demands on the coding of elements (24.501 9.11.3.51, 9.11.3.54, 9.11.3.86, D.6.8) -/
namespace FiveG.Nas

def elementRepairs0Scenario : List Event :=
  story 1000 "elementRepairs0r0c0" (know [isNetwork] ++ on writesDnnCriterion [dnnWithoutIei] ++ ends)
  ++ story 1100 "elementRepairs0r1c0" (know [isNetwork, lateOctetsCame] ++ on sendsCapabilityToUe [givesLateOctetsBack] ++ ends)
  ++ story 1200 "elementRepairs0r2c0" (know [isUe, capabilityWithoutEutra] ++ on readsCapability [] [readsFromOctet5] ++ ends)
  ++ story 1300 "elementRepairs0r2c1" (know [isUe, capabilityWithEutra] ++ on readsCapability [] [readsFromOctet7] ++ ends)
  ++ story 1400 "elementRepairs0r3c0" (know [isNetwork, entryWithoutCagId] ++ on writesCagEntry [entryLengthFour] ++ ends)
  ++ story 1500 "elementRepairs0r3c1" (know [isNetwork, entryWithPlainCagId] ++ on writesCagEntry [cagIdAsIn23003] ++ ends)
  ++ story 1600 "elementRepairs0r4c0" (know [isPcf] ++ on writesMccPair [mccDigitsInBcd] ++ ends)

def elementRepairs0Subject : Subject where
  title := "More demands on the coding of elements (24.501 9.11.3.51, 9.11.3.54, 9.11.3.86, D.6.8)"
  members := [⟨dnnCriterionCoding.watch⟩, ⟨lateOctetsGoBack.watch⟩, ⟨spareCapabilityIgnored.watch⟩, ⟨cagEntryCoding.watch⟩, ⟨mccPairCoding.watch⟩]
  scenario := elementRepairs0Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
