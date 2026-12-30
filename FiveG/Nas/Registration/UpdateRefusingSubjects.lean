import FiveG.Nas.Registration.UpdateRefusing
import FiveG.Nas.Story

/-! The subjects of: How the network rejects a registration for mobility and periodic registration update (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def updRefusing0Scenario : List Event :=
  story 1000 "updRe0r0c0" (know [isNetwork, forUpdate, afterS1Change, mmeIntegrityFailed, contextFound] ++ on amfGetsUpdate [handlesAsAccepted] ++ ends)
  ++ story 1100 "updRe0r0c1" (know [isNetwork, forUpdate, mmeIntegrityFailed, mustRejectUpdate] ++ on amfGetsUpdate [rejectsWith 9] ++ ends)
  ++ story 1200 "updRe0r1c0" (know [isNetwork, forUpdate, afterS1Change, mmeIntegrityFailed] ++ lack [contextFound] ++ on amfGetsUpdate [asksIdentityForUpdate] ++ ends)
  ++ story 1300 "updRe0r2c0" (know [isNetwork, forUpdate, disasterEndedHere, plmnForbiddenForUe] ++ on refusesInitial [rejectsWith 11] ++ ends)
  ++ story 1400 "updRe0r2c1" (know [isNetwork, forUpdate, disasterEndedHere] ++ lack [plmnForbiddenForUe] ++ on refusesInitial [rejectsWith 13] ++ ends)

def updRefusing0Subject : Subject where
  title := "How the network rejects a registration for mobility and periodic registration update (24.501 5.5.1.3.5), part 1"
  members := [⟨handlesMmeIntegrityFailure.watch⟩, ⟨mayIdentifyAfterMmeFailure.watch⟩, ⟨rejectsWhenDisasterEnds.watch⟩]
  scenario := updRefusing0Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
