import FiveG.UserPlane.UpSelection

/-! The rules of `UpSelection.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def upSelectionCourse1 : List Event := [
  annexSays 1 "mme" .selectsAsWithoutSplit [.selectingGatewayC] true,
  annexSays 2 "mme" .canSelectForNr [.selectingGatewayC] true,
  annexSays 3 "mme" .selectsSecondSgwC [.userHasSgwC] false,
  annexSays 4 "sgw-c" .alignsServiceAreas [] true,
  annexSays 5 "sgw-c" .meshesWithRadio [] true,
  annexSays 6 "sgw-c" .declaresDedicated [.cpIsDedicated] true,
  annexSays 7 "sgw-c" .declaresDedicated [.allItsUpAreDedicated] true,
  annexSays 8 "sgw-c" .provisionsCommonUsageTypes [.cpIsDedicated] true,
  annexSays 9 "sgw-c" .provisionsCommonUsageTypes [.allItsUpAreDedicated] true,
  annexSays 10 "sgw-c" .loadCountsBothPlanes [.reportingGatewayLoad] true,
  annexSays 11 "sgw-c" .combinesNrGateways [] true,
  annexSays 12 "sgw-c" .takesOtherSgwUForOtherPdn [.selectingSgwU] true,
  annexSays 13 "sgw-c" .supportsDnsSelection [] true,
  annexSays 14 "sgw-c" .capacityInDns [] true,
  annexSays 15 "sgw-c" .usesCanonicalNodeId [] true,
  annexSays 16 "sgw-c" .selectsItsUpFunction [.selectingUp] true,
  annexSays 17 "sgw-c" .canWeighSgwU [] true,
  annexSays 18 "sgw-c" .canWeighPgwU [] true,
  annexSays 19 "sgw-c" .canSelectTdfU [] true,
  annexSays 20 "sgw-c" .listsSgwUByLocation [.selectingSgwU, .locationRequired] true,
  annexSays 21 "sgw-c" .keepsThePgwU [.selectingPgwU, .pgwUForTheApn] true,
  annexSays 22 "sgw-c" .selectsPgwUForAddress [.selectingPgwU, .addressRequested] true,
  annexSays 23 "sgw-c" .listsPgwUByApn [.selectingPgwU, .noAddressRequested] true,
  annexSays 24 "sgw-c" .selectsCapableUpFunction [.selectingSgwU] true,
  annexSays 25 "sgw-c" .selectsCapableUpFunction [.selectingPgwU] true,
  annexSays 26 "sgw-c" .selectsIncapableUpFunction [.candidateLacksCapability] false,
  annexSays 27 "sgw-c/pgw-c" .canSelectCombinedUp [.combinedCp] true,
  annexSays 28 "sgw-c/pgw-c" .selectsBestCouple [.combinedCp, .selectingUp] true,
  annexSays 29 "sgw-c/pgw-c" .selectsPartsAlone [.combinedCp, .selectingUp] false,
  annexSays 30 "sgw-c" .fetchesSgwUFromDns [.dnsUsed, .selectingSgwU] true,
  annexSays 31 "sgw-c" .triesCollocatedSgwU [.dnsUsed, .selectingSgwU, .notRoamingOrLbo, .pgwUSelectedBefore, .nearNodePreferred] true,
  annexSays 32 "sgw-c" .fetchesPgwUFromDns [.dnsUsed, .selectingPgwU] true,
  annexSays 33 "sgw-c" .prefersCollocation [.dnsUsed, .selectingPgwU, .notRoamingOrLbo, .nearNodePreferred] true,
  annexSays 34 "sgw-c" .givesSgwUNodeId [.dnsUsed, .notRoamingOrLbo, .nearNodePreferred] true
]

def upSelectionSubject1 : Subject where
  title := "29.244 B: selection of CP and UP functions"
  members := [⟨cpFunctionsAreSelected.watch⟩, ⟨oneSgwCPerUser.watch⟩, ⟨cpAndUpFitTogether.watch⟩, ⟨loadShouldCountBothPlanes.watch⟩, ⟨selectionOptions.watch⟩, ⟨cpSelectsItsUpFunction.watch⟩, ⟨candidatesAreChosen.watch⟩, ⟨incapableCandidatesAreLeftOut.watch⟩, ⟨combinedFunctionSelectsACouple.watch⟩, ⟨coupleIsNotSelectedByParts.watch⟩, ⟨dnsGivesTheCandidates.watch⟩]
  scenario := upSelectionCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
