import FiveG.UserPlane.AnnexEvents

/-! The rules of annex B of 29.244: the selection of the CP and UP functions of EPC. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def cpFunctionsAreSelected.table : List (Line AnnexDeed AnnexCase) := [(.selectsAsWithoutSplit, [.selectingGatewayC], []), (.canSelectForNr, [.selectingGatewayC], [])]
/-- The SGW-C and the PGW-C are selected by the principles of 29.303 for the gateways without the split; the MME and the SGSN are able to select those optimized for NR. -/
abbrev cpFunctionsAreSelected : Rule (Conduct AnnexDeed AnnexCase [.selectsAsWithoutSplit, .canSelectForNr]) where
  sources := [⟨"29.244", "B.1.1"⟩]
  strength := .must
  actors := ["MME", "SGSN", "TWAN", "ePDG"]
  applies x := x.called cpFunctionsAreSelected.table = true
  demands x := x.done = true
  respected := ⟨.selectsAsWithoutSplit, [.selectingGatewayC], true⟩
  broken := ⟨.selectsAsWithoutSplit, [.selectingGatewayC], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpFunctionsAreSelected.watch : Watch cpFunctionsAreSelected where read := annexConducts [.selectsAsWithoutSplit, .canSelectForNr]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def oneSgwCPerUser.table : List (Line AnnexDeed AnnexCase) := [(.selectsSecondSgwC, [.userHasSgwC], [])]
/-- A user has at most one SGW-C at any time. -/
abbrev oneSgwCPerUser : Rule (Conduct AnnexDeed AnnexCase [.selectsSecondSgwC]) where
  sources := [⟨"29.244", "B.1.1"⟩]
  strength := .must
  actors := ["MME", "SGSN"]
  applies x := x.called oneSgwCPerUser.table = true
  demands x := x.done = false
  respected := ⟨.selectsSecondSgwC, [.userHasSgwC], false⟩
  broken := ⟨.selectsSecondSgwC, [.userHasSgwC], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSgwCPerUser.watch : Watch oneSgwCPerUser where read := annexConducts [.selectsSecondSgwC]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def cpAndUpFitTogether.table : List (Line AnnexDeed AnnexCase) := [(.alignsServiceAreas, [], []), (.meshesWithRadio, [], []), (.declaresDedicated, [.cpIsDedicated], []), (.declaresDedicated, [.allItsUpAreDedicated], []), (.provisionsCommonUsageTypes, [.cpIsDedicated], []), (.provisionsCommonUsageTypes, [.allItsUpAreDedicated], [])]
/-- The service area of an SGW-C is that of its SGW-Us, which are connected with all the radio nodes of this area. A CP function that is dedicated to mapped UE usage types, or whose UP functions all are, is declared so in the DNS, with all the usage types that it and its UP functions support. -/
abbrev cpAndUpFitTogether : Rule (Conduct AnnexDeed AnnexCase [.alignsServiceAreas, .meshesWithRadio, .declaresDedicated, .provisionsCommonUsageTypes]) where
  sources := [⟨"29.244", "B.1.1"⟩]
  strength := .must
  actors := ["SGW-C", "PGW-C"]
  applies x := x.called cpAndUpFitTogether.table = true
  demands x := x.done = true
  respected := ⟨.alignsServiceAreas, [], true⟩
  broken := ⟨.alignsServiceAreas, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpAndUpFitTogether.watch : Watch cpAndUpFitTogether where read := annexConducts [.alignsServiceAreas, .meshesWithRadio, .declaresDedicated, .provisionsCommonUsageTypes]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def loadShouldCountBothPlanes.table : List (Line AnnexDeed AnnexCase) := [(.loadCountsBothPlanes, [.reportingGatewayLoad], [])]
/-- The dynamic load reported for the SGW and the PGW takes into account the resources of the CP function and of its UP functions. -/
abbrev loadShouldCountBothPlanes : Rule (Conduct AnnexDeed AnnexCase [.loadCountsBothPlanes]) where
  sources := [⟨"29.244", "B.1.1"⟩]
  strength := .should
  actors := ["SGW-C", "PGW-C"]
  applies x := x.called loadShouldCountBothPlanes.table = true
  demands x := x.done = true
  respected := ⟨.loadCountsBothPlanes, [.reportingGatewayLoad], true⟩
  broken := ⟨.loadCountsBothPlanes, [.reportingGatewayLoad], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadShouldCountBothPlanes.watch : Watch loadShouldCountBothPlanes where read := annexConducts [.loadCountsBothPlanes]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def selectionOptions.table : List (Line AnnexDeed AnnexCase) := [(.combinesNrGateways, [], []), (.takesOtherSgwUForOtherPdn, [.selectingSgwU], []), (.supportsDnsSelection, [], []), (.capacityInDns, [], []), (.usesCanonicalNodeId, [], [])]
/-- The SGW-C and PGW-C optimized for NR may be combined. An SGW-C may select different SGW-Us for different PDN connections of a user. The selection may use the DNS, which may have the relative static capacities; the Node ID of an SGW-U or PGW-U may be a canonical node name. -/
abbrev selectionOptions : Rule (Conduct AnnexDeed AnnexCase [.combinesNrGateways, .takesOtherSgwUForOtherPdn, .supportsDnsSelection, .capacityInDns, .usesCanonicalNodeId]) where
  sources := [⟨"29.244", "B.1.1"⟩, ⟨"29.244", "B.2.1"⟩, ⟨"29.244", "B.2.6.1"⟩]
  strength := .may
  actors := ["SGW-C", "PGW-C", "SGW-U", "PGW-U"]
  applies x := x.called selectionOptions.table = true
  demands x := x.done = true
  respected := ⟨.combinesNrGateways, [], true⟩
  broken := ⟨.combinesNrGateways, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionOptions.watch : Watch selectionOptions where read := annexConducts [.combinesNrGateways, .takesOtherSgwUForOtherPdn, .supportsDnsSelection, .capacityInDns, .usesCanonicalNodeId]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def cpSelectsItsUpFunction.table : List (Line AnnexDeed AnnexCase) := [(.selectsItsUpFunction, [.selectingUp], []), (.canWeighSgwU, [], []), (.canWeighPgwU, [], []), (.canSelectTdfU, [], [])]
/-- The SGW-C, the PGW-C and the TDF-C select their UP functions, and are able to consider for this the parameters listed for each. -/
abbrev cpSelectsItsUpFunction : Rule (Conduct AnnexDeed AnnexCase [.selectsItsUpFunction, .canWeighSgwU, .canWeighPgwU, .canSelectTdfU]) where
  sources := [⟨"29.244", "B.2.1"⟩, ⟨"29.244", "B.2.2"⟩, ⟨"29.244", "B.2.3"⟩, ⟨"29.244", "B.2.5"⟩]
  strength := .must
  actors := ["SGW-C", "PGW-C", "TDF-C"]
  applies x := x.called cpSelectsItsUpFunction.table = true
  demands x := x.done = true
  respected := ⟨.selectsItsUpFunction, [.selectingUp], true⟩
  broken := ⟨.selectsItsUpFunction, [.selectingUp], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpSelectsItsUpFunction.watch : Watch cpSelectsItsUpFunction where read := annexConducts [.selectsItsUpFunction, .canWeighSgwU, .canWeighPgwU, .canSelectTdfU]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def candidatesAreChosen.table : List (Line AnnexDeed AnnexCase) := [(.listsSgwUByLocation, [.selectingSgwU, .locationRequired], []), (.keepsThePgwU, [.selectingPgwU, .pgwUForTheApn], []), (.selectsPgwUForAddress, [.selectingPgwU, .addressRequested], []), (.listsPgwUByApn, [.selectingPgwU, .noAddressRequested], [.addressRequested, .pgwUForTheApn]), (.selectsCapableUpFunction, [.selectingSgwU], []), (.selectsCapableUpFunction, [.selectingPgwU], [])]
/-- The SGW-C lists the candidate SGW-Us by the location of the user if its policy requires it. The PGW-C keeps the PGW-U that the UE has for the same APN; takes one that supports the address or prefix requested; or else lists candidates by the APN. Among the candidates, the CP function takes one with all the capabilities required. -/
abbrev candidatesAreChosen : Rule (Conduct AnnexDeed AnnexCase [.listsSgwUByLocation, .keepsThePgwU, .selectsPgwUForAddress, .listsPgwUByApn, .selectsCapableUpFunction]) where
  sources := [⟨"29.244", "B.2.2"⟩, ⟨"29.244", "B.2.3"⟩]
  strength := .must
  actors := ["SGW-C", "PGW-C"]
  applies x := x.called candidatesAreChosen.table = true
  demands x := x.done = true
  respected := ⟨.listsSgwUByLocation, [.selectingSgwU, .locationRequired], true⟩
  broken := ⟨.listsSgwUByLocation, [.selectingSgwU, .locationRequired], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidatesAreChosen.watch : Watch candidatesAreChosen where read := annexConducts [.listsSgwUByLocation, .keepsThePgwU, .selectsPgwUForAddress, .listsPgwUByApn, .selectsCapableUpFunction]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def incapableCandidatesAreLeftOut.table : List (Line AnnexDeed AnnexCase) := [(.selectsIncapableUpFunction, [.candidateLacksCapability], [])]
/-- A candidate that lacks a capability required for the session is not selected. -/
abbrev incapableCandidatesAreLeftOut : Rule (Conduct AnnexDeed AnnexCase [.selectsIncapableUpFunction]) where
  sources := [⟨"29.244", "B.2.2"⟩, ⟨"29.244", "B.2.3"⟩]
  strength := .must
  actors := ["SGW-C", "PGW-C"]
  applies x := x.called incapableCandidatesAreLeftOut.table = true
  demands x := x.done = false
  respected := ⟨.selectsIncapableUpFunction, [.candidateLacksCapability], false⟩
  broken := ⟨.selectsIncapableUpFunction, [.candidateLacksCapability], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incapableCandidatesAreLeftOut.watch : Watch incapableCandidatesAreLeftOut where read := annexConducts [.selectsIncapableUpFunction]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def combinedFunctionSelectsACouple.table : List (Line AnnexDeed AnnexCase) := [(.canSelectCombinedUp, [.combinedCp], []), (.selectsBestCouple, [.combinedCp, .selectingUp], [])]
/-- A combined SGW-C/PGW-C is able to select a combined SGW-U/PGW-U for all the PDN connections of the UE, and selects the best couple among all the couples of candidates, also with the DNS. -/
abbrev combinedFunctionSelectsACouple : Rule (Conduct AnnexDeed AnnexCase [.canSelectCombinedUp, .selectsBestCouple]) where
  sources := [⟨"29.244", "B.2.4"⟩, ⟨"29.244", "B.2.6.4"⟩]
  strength := .must
  actors := ["SGW-C/PGW-C"]
  applies x := x.called combinedFunctionSelectsACouple.table = true
  demands x := x.done = true
  respected := ⟨.canSelectCombinedUp, [.combinedCp], true⟩
  broken := ⟨.canSelectCombinedUp, [.combinedCp], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def combinedFunctionSelectsACouple.watch : Watch combinedFunctionSelectsACouple where read := annexConducts [.canSelectCombinedUp, .selectsBestCouple]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def coupleIsNotSelectedByParts.table : List (Line AnnexDeed AnnexCase) := [(.selectsPartsAlone, [.combinedCp, .selectingUp], [])]
/-- It does not select the two independently of each other. -/
abbrev coupleIsNotSelectedByParts : Rule (Conduct AnnexDeed AnnexCase [.selectsPartsAlone]) where
  sources := [⟨"29.244", "B.2.4"⟩]
  strength := .must
  actors := ["SGW-C/PGW-C"]
  applies x := x.called coupleIsNotSelectedByParts.table = true
  demands x := x.done = false
  respected := ⟨.selectsPartsAlone, [.combinedCp, .selectingUp], false⟩
  broken := ⟨.selectsPartsAlone, [.combinedCp, .selectingUp], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coupleIsNotSelectedByParts.watch : Watch coupleIsNotSelectedByParts where read := annexConducts [.selectsPartsAlone]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dnsGivesTheCandidates.table : List (Line AnnexDeed AnnexCase) := [(.fetchesSgwUFromDns, [.dnsUsed, .selectingSgwU], []), (.triesCollocatedSgwU, [.dnsUsed, .selectingSgwU, .notRoamingOrLbo, .pgwUSelectedBefore, .nearNodePreferred], []), (.fetchesPgwUFromDns, [.dnsUsed, .selectingPgwU], []), (.prefersCollocation, [.dnsUsed, .selectingPgwU, .notRoamingOrLbo, .nearNodePreferred], []), (.givesSgwUNodeId, [.dnsUsed, .notRoamingOrLbo, .nearNodePreferred], [])]
/-- With the DNS procedures, the SGW-C retrieves the candidates by the location of the user, and the PGW-C by the APN. Without roaming or with local breakout, when a near node is preferred, the SGW-C tries an SGW-U collocated with the PGW-U already selected; the PGW-C prefers collocation and then topological closeness, for which the SGW-C gives it the Node ID of the SGW-U. -/
abbrev dnsGivesTheCandidates : Rule (Conduct AnnexDeed AnnexCase [.fetchesSgwUFromDns, .triesCollocatedSgwU, .fetchesPgwUFromDns, .prefersCollocation, .givesSgwUNodeId]) where
  sources := [⟨"29.244", "B.2.6.2"⟩, ⟨"29.244", "B.2.6.3"⟩]
  strength := .must
  actors := ["SGW-C", "PGW-C"]
  applies x := x.called dnsGivesTheCandidates.table = true
  demands x := x.done = true
  respected := ⟨.fetchesSgwUFromDns, [.dnsUsed, .selectingSgwU], true⟩
  broken := ⟨.fetchesSgwUFromDns, [.dnsUsed, .selectingSgwU], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsGivesTheCandidates.watch : Watch dnsGivesTheCandidates where read := annexConducts [.fetchesSgwUFromDns, .triesCollocatedSgwU, .fetchesPgwUFromDns, .prefersCollocation, .givesSgwUNodeId]

end FiveG.UserPlane
