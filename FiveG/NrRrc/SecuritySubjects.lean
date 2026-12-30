import FiveG.NrRrc.Security
import FiveG.NrRrc.Story

/-! Rules of 5.3.4 and 5.3.6 that a UE and its network respect together, each subject with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (story)

/-- A UE whose first SecurityModeCommand passes the check, then a second one that fails it, then a counter check. The network sends the command while only SRB1 is up. -/
def securityScenario : List Event :=
  story 1 "NW" (aNetwork ++ knowing [inConnected] ++ uponCause (receivesRrc { name := rrcSetupComplete }) [submitsRrc { name := securityModeCommand }]) ++
  story 10 "UE" (aUe ++ knowing [checkPasses] ++ uponCause (receivesRrc { name := securityModeCommand }) [derives kgnb, derives kRrcInt, verifiesCommand, derives kRrcEnc, derives kUpEnc, derives kUpInt,
    integrityAtOnce, cipheringAfter, securityActivated, submitsRrc { name := securityModeComplete }] ++ ceasing [checkPasses] ++
    uponCause (receivesRrc { name := securityModeCommand }) [keepsPriorConfiguration, submitsRrc { name := securityModeFailure }] [integrityAtOnce] ++
    knowing [drbWithCounts "1" (some 5) none] ++
    uponCause (receivesRrc { name := counterCheck }) [submitsRrc { name := counterCheckResponse, fields := [(drbIdentity, "1")], numbers := [(countUp "1", 4), (countDown "1", 0)] }] ++ settling)

def securitySubject : Subject where
  title := "Initial AS security activation and counter check"
  members := [⟨securityCommandFirstSteps.watch⟩, ⟨securityCommandPasses.watch⟩, ⟨securityCommandFails.watch⟩, ⟨noSecurityOnFailedCheck.watch⟩, ⟨noFailureOnPassedCheck.watch⟩,
    ⟨commandOnlyOverSrb1.watch⟩, ⟨answersCounterCheck.watch⟩]
  scenario := securityScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
