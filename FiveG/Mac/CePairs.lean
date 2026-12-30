import FiveG.Mac.CeSubjects

/-! Pairs of rules on the MAC CEs that no example brings together: here is a situation where both are respected. -/
namespace FiveG.Mac

def subConfigurationsMay_with_predictionMay : Agree subConfigurationsMay predictionMay :=
  ⟨answer "ceCsiPucch" (ceFor spCsiPucchCe [0] "PCell") [indicates lower spCsiPucchCe "PCell" [0]] { facts := [withSubConfigs "PCell", withPrediction "PCell"] }, by decide +kernel⟩
def enhancedLtmCommand_with_networkMayCommandLtm : Agree enhancedLtmCommand networkMayCommandLtm :=
  ⟨answer "ceLtm" (receivesCe ltmSwitch [20]) [] { facts := [configured "ltm-Config", known noSecurityChange 1, known servingNoSecurityChange 1] }, by decide +kernel⟩

/-- A transmission with both kinds of bit rate queries. -/
def bothQueries : Answer "ceRateTx" := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100)
  [addsQuery "QoS flow 3" 40, includesFor recommendedQueryItem "LCH1 uplink", starts bitRateProhibitTimer "LCH1 uplink", cancelsReport bitRateQuery "LCH1 uplink", includesFor ulRateItem "" [3, 40], starts ulRateProhibitTimer "QoS flow 3", cancelsReport ulRateQuery "QoS flow 3"]
  { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem, pendingRate bitRateQuery "LCH1 uplink" 40, configured bitRateProhibitTimer [1000] "LCH1 uplink", fitsFor recommendedQueryItem "LCH1 uplink"] }
def bitRateQuerySent_with_ulRateListing : Agree bitRateQuerySent ulRateListing := ⟨bothQueries, by decide +kernel⟩
def bitRateQuerySent_with_ulRateControlSent : Agree bitRateQuerySent ulRateControlSent := ⟨bothQueries, by decide +kernel⟩
def bitRateQuerySent_with_ulRateQueryDone : Agree bitRateQuerySent ulRateQueryDone := ⟨bothQueries, by decide +kernel⟩

end FiveG.Mac
