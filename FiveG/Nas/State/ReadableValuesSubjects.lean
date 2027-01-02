import FiveG.Nas.State.ReadableValues

/-! The subjects of the values that can be read: timers, serving network name, policy delivery messages, UE security capability. -/
namespace FiveG.Nas

def timerValuesScenario : List Event :=
  story 1000 "Phone" (know [isUe] ++ lack [nbN1, inWbCe, inHighSatellite, fallbackRequest] ++ know [musimRelease] ++ on (setsUeTimer) [runsFor "T3510" 15000, runsFor "T3517" 300, runsFor "T3580" 16000] ++ ends)
  ++ story 1100 "High" (know [isUe, highPriority, musimRelease] ++ lack [nbN1, wbN1] ++ on (setsUeTimer) [runsFor "T3540" 2000] ++ ends)
  ++ story 1200 "Amf" (know [isNetwork, inHighSatellite] ++ lack [nbN1, inWbCe] ++ on (setsNetworkTimer) [runsFor "T3560" 11000, runsFor "T3592" 22000] ++ ends)
def timerValues : Subject where
  title := "How long the NAS timers run"
  members := [⟨mmTimersHaveTheirValue.watch⟩, ⟨smTimersHaveTheirValue.watch⟩, ⟨timersMayBeShorter.watch⟩]
  scenario := timerValuesScenario
  together := Or.inr (by decide +kernel)

def mmTimersHaveTheirValue_with_timersMayBeShorter : Agree mmTimersHaveTheirValue timersMayBeShorter := ⟨⟨[(highPriority, true), (musimRelease, true), (nbN1, false), (wbN1, false)], "T3540", 2000⟩, by decide +kernel⟩

def servingNameScenario : List Event :=
  story 1000 "Phone" (know [isUe, servedByCodes [50, 51, 52, 49, 53]] ++ on (setsUeTimer) [usesServingName [53, 71, 58, 109, 110, 99, 48, 49, 53, 46, 109, 99, 99, 50, 51, 52, 46, 51, 103, 112, 112, 110, 101, 116, 119, 111, 114, 107, 46, 111, 114, 103]] ++ ends)
  ++ story 1100 "Amf" (know [isNetwork, servedByCodes [51, 49, 48, 52, 49, 48], servedByNid [49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69]] ++ on (setsNetworkTimer) [usesServingName [53, 71, 58, 109, 110, 99, 52, 49, 48, 46, 109, 99, 99, 51, 49, 48, 46, 51, 103, 112, 112, 110, 101, 116, 119, 111, 114, 107, 46, 111, 114, 103, 58, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69]] ++ ends)
def servingNameSubject : Subject where
  title := "The serving network name"
  members := [⟨servingNameWritten.watch⟩]
  scenario := servingNameScenario
  together := Or.inr (by decide +kernel)

def policyMessagesScenario : List Event :=
  story 1000 "Phone" (know [isUe] ++ on (setsUeTimer) [sends .gpp (ulTransportOf 5 [0x80, 0x02]), sends .gpp (ulTransportOf 5 [0x01, 0x04, 0x00, 0x00, 0x01, 0x00])] ++ ends)
  ++ story 1100 "Amf" (know [isNetwork] ++ on (setsNetworkTimer) [sends .gpp (dlTransportOf 5 ([0x80, 0x01, 0x00, 0x09, 0x00, 0x07, 0x00, 0xf1, 0x10, 0x00, 0x02, 0x00, 0x01] ++ [0x42, 0x01, 0x00]))] ++ ends)
def policyMessages : Subject where
  title := "The messages of the UE policy delivery protocol"
  members := [⟨policyMessagesFollowTheirTable.watch⟩, ⟨policyPtiInRange.watch⟩]
  scenario := policyMessagesScenario
  together := Or.inr (by decide +kernel)

def capabilityScenario : List Event :=
  story 1000 "Phone" (know [isUe, noEutraAlgorithm] ++ on (setsUeTimer) [sends .gpp (registrationRequest 1 suciExample [0x2e, 0x02, 0xe0, 0xe0])] ++ ends)
def capabilityOctets : Subject where
  title := "The octets of the UE security capability"
  members := [⟨capabilityOctetsPaired.watch⟩]
  scenario := capabilityScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
