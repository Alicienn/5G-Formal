import FiveG.Security.Packets

/-! How the algorithms of NAS and of the access stratum are chosen and told to the UE (33.501 6.7.1 and 6.7.3).
"The capabilities" are the UE 5G security capabilities. "The algorithms of the source" are the ciphering and integrity algorithms that the UE used in its source cell.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## lists of algorithms (33.501 6.7.1.1 and 6.7.3.0) -/

def algorithmListsAreConfiguredCases : List SecurityCase :=
  [{ who := ["AMF", "NG-RAN"], deeds := ["has one list of allowed integrity algorithms", "has one list of allowed ciphering algorithms", "has both lists ordered by the priority that the operator decided"] }]

/-- Network management gives each AMF, and each gNB and ng-eNB, one list of integrity algorithms and one of ciphering algorithms that it may use, for NAS or for the access stratum, in the order of priority that the operator decides. -/
abbrev algorithmListsAreConfigured : Rule (SecurityStep "is configured with the algorithms that it may use") where
  sources := [⟨"33.501", "6.7.1.1"⟩, ⟨"33.501", "6.7.3.0"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase algorithmListsAreConfiguredCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "has one list of allowed integrity algorithms", done := true }
  broken := { roles := ["AMF"], deed := "has one list of allowed integrity algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmListsAreConfigured.watch : Watch algorithmListsAreConfigured where read := onProtectedOccasion "is configured with the algorithms that it may use" algorithmListsAreConfiguredCases

def amfChoosesNasAlgorithmsCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["chooses one NAS ciphering algorithm and one NAS integrity algorithm", "initiates a NAS SMC procedure", "includes the chosen algorithms and the UE security capabilities in the command"] }]

/-- The AMF chooses one ciphering and one integrity algorithm for NAS. It then starts a NAS security mode command procedure, whose command holds these algorithms and the capabilities of the UE, so that the UE sees whether somebody altered them. -/
abbrev amfChoosesNasAlgorithms : Rule (SecurityStep "establishes a NAS security context with a UE") where
  sources := [⟨"33.501", "6.7.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfChoosesNasAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "chooses one NAS ciphering algorithm and one NAS integrity algorithm", done := true }
  broken := { roles := ["AMF"], deed := "chooses one NAS ciphering algorithm and one NAS integrity algorithm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChoosesNasAlgorithms.watch : Watch amfChoosesNasAlgorithms where read := onProtectedOccasion "establishes a NAS security context with a UE" amfChoosesNasAlgorithmsCases

def amfChoosesByPriorityCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE is let in without authentication for emergency services"], deeds := ["chooses the algorithms of highest priority in its lists that are in the capabilities"] }]

/-- Its choice is the algorithm of highest priority in its list, among those that the UE has in its capabilities, except for a UE that it lets in without authentication. -/
abbrev amfChoosesByPriority : Rule (SecurityStep "establishes a NAS security context with a UE") where
  sources := [⟨"33.501", "6.7.1.1"⟩, ⟨"33.501", "6.7.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfChoosesByPriorityCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is let in without authentication for emergency services", false)], deed := "chooses the algorithms of highest priority in its lists that are in the capabilities", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is let in without authentication for emergency services", false)], deed := "chooses the algorithms of highest priority in its lists that are in the capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChoosesByPriority.watch : Watch amfChoosesByPriority where read := onProtectedOccasion "establishes a NAS security context with a UE" amfChoosesByPriorityCases

def newAmfTellsTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is an N2 handover", "the NAS algorithms change"], deeds := ["gives the UE the parameters in the NAS Container"] },
   { who := ["AMF"], so := ["it is an N2 handover", "KAMF has changed"], deeds := ["gives the UE the parameters in the NAS Container"] },
   { who := ["AMF"], so := ["it is a mobility registration update", "the NAS algorithms change"], deeds := ["gives the UE the parameters by a NAS SMC procedure"] },
   { who := ["AMF"], so := ["it is a mobility registration update", "KAMF has changed"], deeds := ["gives the UE the parameters by a NAS SMC procedure"] }]

/-- When the NAS algorithms or KAMF change with the AMF, the target AMF tells the UE what it needs: in a NAS container for an N2 handover, by a NAS security mode command procedure for a mobility registration update. -/
abbrev newAmfTellsTheUe : Rule (SecurityStep "takes over a UE from another AMF") where
  sources := [⟨"33.501", "6.7.1.2"⟩, ⟨"33.501", "6.9.2.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newAmfTellsTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is an N2 handover", true), ("the NAS algorithms change", true)], deed := "gives the UE the parameters in the NAS Container", done := true }
  broken := { roles := ["AMF"], facts := [("it is an N2 handover", true), ("the NAS algorithms change", true)], deed := "gives the UE the parameters in the NAS Container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfTellsTheUe.watch : Watch newAmfTellsTheUe where read := onProtectedOccasion "takes over a UE from another AMF" newAmfTellsTheUeCases

def newAmfDerivesNasKeysCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the NAS algorithms change"], no := ["KAMF has changed"], deeds := ["derives the NAS keys from the same KAMF with the new algorithm identities"] },
   { who := ["AMF"], so := ["KAMF has changed"], deeds := ["derives the NAS keys from the new KAMF with the algorithm identities"] }]

/-- The target AMF derives the NAS keys again when its algorithms differ from those of the source AMF, from the same KAMF if this one did not change; and from the new KAMF, whatever the algorithms, if it did. The identities and the types of the algorithms are inputs of the derivation. -/
abbrev newAmfDerivesNasKeys : Rule (SecurityStep "takes over a UE from another AMF") where
  sources := [⟨"33.501", "6.9.2.1.2"⟩, ⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newAmfDerivesNasKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the NAS algorithms change", true), ("KAMF has changed", false)], deed := "derives the NAS keys from the same KAMF with the new algorithm identities", done := true }
  broken := { roles := ["AMF"], facts := [("the NAS algorithms change", true), ("KAMF has changed", false)], deed := "derives the NAS keys from the same KAMF with the new algorithm identities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAmfDerivesNasKeys.watch : Watch newAmfDerivesNasKeys where read := onProtectedOccasion "takes over a UE from another AMF" newAmfDerivesNasKeysCases

/-! ## algorithms of the access stratum (33.501 6.7.3.0 to 6.7.3.3) -/

def amfGivesTheCapabilitiesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the UE 5G security capabilities to the node"] }]

/-- The AMF sends the node the capabilities of the UE. -/
abbrev amfGivesTheCapabilities : Rule (SecurityStep "has an AS security context established for a UE in an NG-RAN node") where
  sources := [⟨"33.501", "6.7.3.0"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesTheCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the UE 5G security capabilities to the node", done := true }
  broken := { roles := ["AMF"], deed := "sends the UE 5G security capabilities to the node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesTheCapabilities.watch : Watch amfGivesTheCapabilities where read := onProtectedOccasion "has an AS security context established for a UE in an NG-RAN node" amfGivesTheCapabilitiesCases

def ranChoosesByPriorityCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["chooses the ciphering algorithm of highest priority in its list that is in the capabilities", "chooses the integrity algorithm of highest priority in its list that is in the capabilities"] }]

/-- The gNB or the ng-eNB chooses, for ciphering and for integrity, the algorithm of highest priority in its own list among those of the capabilities. The target node of a handover over Xn or N2 does so too, with the capabilities that it receives. -/
abbrev ranChoosesByPriority : Rule (SecurityStep "chooses the AS algorithms for a UE") where
  sources := [⟨"33.501", "6.7.3.0"⟩, ⟨"33.501", "6.7.3.1"⟩, ⟨"33.501", "6.7.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranChoosesByPriorityCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "chooses the ciphering algorithm of highest priority in its list that is in the capabilities", done := true }
  broken := { roles := ["NG-RAN"], deed := "chooses the ciphering algorithm of highest priority in its list that is in the capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranChoosesByPriority.watch : Watch ranChoosesByPriority where read := onProtectedOccasion "chooses the AS algorithms for a UE" ranChoosesByPriorityCases

def ranTellsTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it is the initial AS security context"], deeds := ["indicates the chosen algorithms in the AS SECURITY MODE COMMAND"] },
   { who := ["NG-RAN"], so := ["it is an Xn handover", "the chosen algorithms differ from those of the source"], deeds := ["indicates the chosen algorithms in the HANDOVER COMMAND"] },
   { who := ["NG-RAN"], so := ["it is an N2 handover", "the chosen algorithms differ from those of the source"], deeds := ["indicates the chosen algorithms in the HANDOVER COMMAND"] },
   { who := ["NG-RAN"], so := ["it is an Xn handover", "the handover is between a gNB and an ng-eNB"], deeds := ["indicates the chosen algorithms in the HANDOVER COMMAND"] }]

/-- The UE is told the algorithms in the AS security mode command when its AS security is first set up. In a handover it is told them in the HANDOVER COMMAND if they differ from those of the source, and always in an Xn handover between a gNB and an ng-eNB. -/
abbrev ranTellsTheAlgorithms : Rule (SecurityStep "chooses the AS algorithms for a UE") where
  sources := [⟨"33.501", "6.7.3.0"⟩, ⟨"33.501", "6.7.3.1"⟩, ⟨"33.501", "6.7.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranTellsTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it is the initial AS security context", true)], deed := "indicates the chosen algorithms in the AS SECURITY MODE COMMAND", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it is the initial AS security context", true)], deed := "indicates the chosen algorithms in the AS SECURITY MODE COMMAND", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranTellsTheAlgorithms.watch : Watch ranTellsTheAlgorithms where read := onProtectedOccasion "chooses the AS algorithms for a UE" ranTellsTheAlgorithmsCases

def chosenAlgorithmsServeBothCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["it ciphers the traffic"], deeds := ["uses the chosen ciphering algorithm"] },
   { who := ["UE", "NG-RAN"], so := ["it protects the integrity of the traffic"], deeds := ["uses the chosen integrity algorithm"] }]

/-- The chosen ciphering algorithm ciphers both user data and RRC, when ciphering is activated; the chosen integrity algorithm protects both, when integrity protection is activated. -/
abbrev chosenAlgorithmsServeBoth : Rule (SecurityStep "protects RRC or user plane traffic with activated protection") where
  sources := [⟨"33.501", "6.7.3.0"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase chosenAlgorithmsServeBothCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it ciphers the traffic", true)], deed := "uses the chosen ciphering algorithm", done := true }
  broken := { roles := ["UE"], facts := [("it ciphers the traffic", true)], deed := "uses the chosen ciphering algorithm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chosenAlgorithmsServeBoth.watch : Watch chosenAlgorithmsServeBoth where read := onProtectedOccasion "protects RRC or user plane traffic with activated protection" chosenAlgorithmsServeBothCases

def protectionIsActivatedByItsClauseCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["it is for RRC"], deeds := ["does so by the AS SMC procedure of 6.7.4"] },
   { who := ["NG-RAN"], so := ["it is for user data"], deeds := ["does so by 6.6.2 from the UP security policy of the SMF"] },
   { who := ["UE"], so := ["it is for user data"], deeds := ["does so by 6.6.2"] }]

/-- For RRC this is done by the AS security mode command procedure, for user data by the procedure of 6.6.2, from the UP security policy of the SMF. -/
abbrev protectionIsActivatedByItsClause : Rule (SecurityStep "activates ciphering or integrity protection of the access stratum") where
  sources := [⟨"33.501", "6.7.3.0"⟩, ⟨"33.501", "6.7.4"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase protectionIsActivatedByItsClauseCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for RRC", true)], deed := "does so by the AS SMC procedure of 6.7.4", done := true }
  broken := { roles := ["UE"], facts := [("it is for RRC", true)], deed := "does so by the AS SMC procedure of 6.7.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionIsActivatedByItsClause.watch : Watch protectionIsActivatedByItsClause where read := onProtectedOccasion "activates ciphering or integrity protection of the access stratum" protectionIsActivatedByItsClauseCases

def sourceGivesItsSecurityCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["includes the UE 5G security capabilities", "includes the ciphering and integrity algorithms used in the source cell", "includes the UP security policy of the UE"] }]

/-- The source node gives the target the capabilities of the UE, the ciphering and integrity algorithms of the source cell and the UP security policy. -/
abbrev sourceGivesItsSecurity : Rule (SecurityStep "sends an Xn HANDOVER REQUEST") where
  sources := [⟨"33.501", "6.7.3.1"⟩, ⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceGivesItsSecurityCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "includes the UE 5G security capabilities", done := true }
  broken := { roles := ["NG-RAN"], deed := "includes the UE 5G security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceGivesItsSecurity.watch : Watch sourceGivesItsSecurity where read := onProtectedOccasion "sends an Xn HANDOVER REQUEST" sourceGivesItsSecurityCases

def sourceGivesItsAlgorithmsOverN2Cases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["includes the ciphering and integrity algorithms used in the source cell in the source to target transparent container"] }]

/-- The source node puts the algorithms of the source cell in the transparent container for the target node. -/
abbrev sourceGivesItsAlgorithmsOverN2 : Rule (SecurityStep "prepares an N2 handover as the source node") where
  sources := [⟨"33.501", "6.7.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceGivesItsAlgorithmsOverN2Cases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "includes the ciphering and integrity algorithms used in the source cell in the source to target transparent container", done := true }
  broken := { roles := ["NG-RAN"], deed := "includes the ciphering and integrity algorithms used in the source cell in the source to target transparent container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceGivesItsAlgorithmsOverN2.watch : Watch sourceGivesItsAlgorithmsOverN2 where read := onProtectedOccasion "prepares an N2 handover as the source node" sourceGivesItsAlgorithmsOverN2Cases

def targetAmfGivesTheCapabilitiesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives the UE 5G security capabilities"] }]

/-- The target AMF gives the target node the capabilities of the UE in the HANDOVER REQUEST. -/
abbrev targetAmfGivesTheCapabilities : Rule (SecurityStep "sends a NGAP HANDOVER REQUEST") where
  sources := [⟨"33.501", "6.7.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase targetAmfGivesTheCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives the UE 5G security capabilities", done := true }
  broken := { roles := ["AMF"], deed := "gives the UE 5G security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfGivesTheCapabilities.watch : Watch targetAmfGivesTheCapabilities where read := onProtectedOccasion "sends a NGAP HANDOVER REQUEST" targetAmfGivesTheCapabilitiesCases

def ueKeepsItsAlgorithmsCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it receives a selection of AS algorithms"], deeds := ["continues to use the algorithms of before the handover"] }]

/-- A UE that is told no new algorithms in a handover goes on with those that it had, be it over Xn, over N2, or within a gNB-CU or an ng-eNB. -/
abbrev ueKeepsItsAlgorithms : Rule (SecurityStep "goes through a handover") where
  sources := [⟨"33.501", "6.7.3.1"⟩, ⟨"33.501", "6.7.3.2"⟩, ⟨"33.501", "6.7.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueKeepsItsAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it receives a selection of AS algorithms", false)], deed := "continues to use the algorithms of before the handover", done := true }
  broken := { roles := ["UE"], facts := [("it receives a selection of AS algorithms", false)], deed := "continues to use the algorithms of before the handover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueKeepsItsAlgorithms.watch : Watch ueKeepsItsAlgorithms where read := onProtectedOccasion "goes through a handover" ueKeepsItsAlgorithmsCases

def algorithmsMayStayWithinANodeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["keeps the AS security algorithms"] }]

/-- Within a gNB-CU or an ng-eNB, the algorithms need not change. -/
abbrev algorithmsMayStayWithinANode : Rule (SecurityStep "runs an intra-gNB-CU or intra-ng-eNB handover") where
  sources := [⟨"33.501", "6.7.3.3"⟩]
  strength := .may
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase algorithmsMayStayWithinANodeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "keeps the AS security algorithms", done := true }
  broken := { roles := ["NG-RAN"], deed := "keeps the AS security algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmsMayStayWithinANode.watch : Watch algorithmsMayStayWithinANode where read := onProtectedOccasion "runs an intra-gNB-CU or intra-ng-eNB handover" algorithmsMayStayWithinANodeCases

def targetReturnsTheCapabilitiesCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["gives the UE 5G security capabilities", "gives the UE 5G security capabilities as received from the source node"] }]

/-- After an Xn handover, the target node sends the AMF the capabilities that it received from the source node. -/
abbrev targetReturnsTheCapabilities : Rule (SecurityStep "sends a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.7.3.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetReturnsTheCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "gives the UE 5G security capabilities", done := true }
  broken := { roles := ["NG-RAN"], deed := "gives the UE 5G security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetReturnsTheCapabilities.watch : Watch targetReturnsTheCapabilities where read := onProtectedOccasion "sends a NGAP PATH SWITCH REQUEST" targetReturnsTheCapabilitiesCases

def amfChecksTheCapabilitiesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["verifies that they are the same as those that it has stored"] },
   { who := ["AMF"], so := ["they differ from those that the AMF has stored"], deeds := ["sends its stored UE 5G security capabilities in the Path-Switch Acknowledge message", "supports logging the event"] }]

/-- The AMF compares them with those that it has stored. If they differ, it sends its own to the target node in the acknowledgement, and is able to log the event. -/
abbrev amfChecksTheCapabilities : Rule (SecurityStep "receives the UE 5G security capabilities in a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.7.3.1"⟩, ⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfChecksTheCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "verifies that they are the same as those that it has stored", done := true }
  broken := { roles := ["AMF"], deed := "verifies that they are the same as those that it has stored", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChecksTheCapabilities.watch : Watch amfChecksTheCapabilities where read := onProtectedOccasion "receives the UE 5G security capabilities in a NGAP PATH SWITCH REQUEST" amfChecksTheCapabilitiesCases

def amfMayRaiseAnAlarmCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["they differ from those that the AMF has stored"], deeds := ["takes additional measures such as an alarm"] }]

/-- It may do more about such a difference, for instance raise an alarm. -/
abbrev amfMayRaiseAnAlarm : Rule (SecurityStep "receives the UE 5G security capabilities in a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.7.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayRaiseAnAlarmCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("they differ from those that the AMF has stored", true)], deed := "takes additional measures such as an alarm", done := true }
  broken := { roles := ["AMF"], facts := [("they differ from those that the AMF has stored", true)], deed := "takes additional measures such as an alarm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayRaiseAnAlarm.watch : Watch amfMayRaiseAnAlarm where read := onProtectedOccasion "receives the UE 5G security capabilities in a NGAP PATH SWITCH REQUEST" amfMayRaiseAnAlarmCases

def targetTakesTheStoredCapabilitiesCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["updates the AS security context of the UE with them", "selects the algorithms of highest priority in its lists from them"] },
   { who := ["NG-RAN"], so := ["the selected algorithms differ from those of the source"], deeds := ["initiates an intra-cell handover with an RRC reconfiguration that indicates the selected algorithms and an NCC"] }]

/-- The target node puts them in the AS security context of the UE and chooses again the algorithms of highest priority in its lists among them. If these are not the algorithms of the source node, it starts an intra-cell handover, whose RRC reconfiguration gives the UE the algorithms and an NCC. -/
abbrev targetTakesTheStoredCapabilities : Rule (SecurityStep "receives UE 5G security capabilities in the Path-Switch Acknowledge message") where
  sources := [⟨"33.501", "6.7.3.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetTakesTheStoredCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "updates the AS security context of the UE with them", done := true }
  broken := { roles := ["NG-RAN"], deed := "updates the AS security context of the UE with them", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetTakesTheStoredCapabilities.watch : Watch targetTakesTheStoredCapabilities where read := onProtectedOccasion "receives UE 5G security capabilities in the Path-Switch Acknowledge message" targetTakesTheStoredCapabilitiesCases

def contextHoldsTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["includes the UE 5G security capabilities", "includes the ciphering and integrity algorithms that the UE used with the source cell"] }]

/-- The source node that gives the context of a UE that resumes, or that updates its notification area, includes the capabilities of the UE and the algorithms of the source cell. -/
abbrev contextHoldsTheAlgorithms : Rule (SecurityStep "answers a RETRIEVE UE CONTEXT REQUEST with the context of a UE") where
  sources := [⟨"33.501", "6.7.3.4"⟩, ⟨"33.501", "6.7.3.5"⟩, ⟨"33.501", "6.8.2.1.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase contextHoldsTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "includes the UE 5G security capabilities", done := true }
  broken := { roles := ["NG-RAN"], deed := "includes the UE 5G security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHoldsTheAlgorithms.watch : Watch contextHoldsTheAlgorithms where read := onProtectedOccasion "answers a RETRIEVE UE CONTEXT REQUEST with the context of a UE" contextHoldsTheAlgorithmsCases

def newNodeChecksTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["checks whether it supports the ciphering and integrity algorithms of the source"] },
   { who := ["NG-RAN"], so := ["it supports the algorithms of the source"], deeds := ["checks the algorithms of the source against its configured lists"] }]

/-- The new node looks whether it supports the algorithms of the source. If it does, it holds them against its own list. -/
abbrev newNodeChecksTheAlgorithms : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.7.3.4"⟩, ⟨"33.501", "6.7.3.5"⟩, ⟨"33.501", "6.8.2.1.3"⟩, ⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeChecksTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "checks whether it supports the ciphering and integrity algorithms of the source", done := true }
  broken := { roles := ["NG-RAN"], deed := "checks whether it supports the ciphering and integrity algorithms of the source", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeChecksTheAlgorithms.watch : Watch newNodeChecksTheAlgorithms where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeChecksTheAlgorithmsCases

def newNodeFallsBackCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["it supports the algorithms of the source"], deeds := ["sends an RRCSetup message on SRB0"] },
   { who := ["NG-RAN"], so := ["it supports the algorithms of the source"], no := ["it chooses the algorithms of the source"], deeds := ["sends an RRCSetup message on SRB0"] }]

/-- If the new node does not support the algorithms of the source, or prefers others, it sends the UE an RRCSetup on SRB0, and the connection is established as for an idle UE. -/
abbrev newNodeFallsBack : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.7.3.4"⟩, ⟨"33.501", "6.7.3.5"⟩, ⟨"33.501", "6.8.2.1.3"⟩, ⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeFallsBackCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", false)], deed := "sends an RRCSetup message on SRB0", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", false)], deed := "sends an RRCSetup message on SRB0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeFallsBack.watch : Watch newNodeFallsBack where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeFallsBackCases

def newNodeDoesNotResumeThenCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["it supports the algorithms of the source"], deeds := ["sends an RRCResume message"] },
   { who := ["NG-RAN"], so := ["it supports the algorithms of the source"], no := ["it chooses the algorithms of the source"], deeds := ["sends an RRCResume message"] }]

/-- In neither case does it answer with an RRCResume. -/
abbrev newNodeDoesNotResumeThen : Rule (SecurityStep "has the context of a UE that resumes or updates its notification area, as the new node") where
  sources := [⟨"33.501", "6.7.3.4"⟩, ⟨"33.501", "6.7.3.5"⟩, ⟨"33.501", "6.8.2.1.3"⟩, ⟨"33.501", "6.8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newNodeDoesNotResumeThenCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", false)], deed := "sends an RRCResume message", done := false }
  broken := { roles := ["NG-RAN"], facts := [("it supports the algorithms of the source", false)], deed := "sends an RRCResume message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNodeDoesNotResumeThen.watch : Watch newNodeDoesNotResumeThen where read := onProtectedOccasion "has the context of a UE that resumes or updates its notification area, as the new node" newNodeDoesNotResumeThenCases

def ueNegotiatesAfterAFallbackCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["performs a NAS based RRC recovery", "negotiates the algorithms by the AS SMC procedure"] }]

/-- The UE then recovers its RRC connection with the help of NAS, and agrees on the algorithms with the new node by the AS security mode command procedure. -/
abbrev ueNegotiatesAfterAFallback : Rule (SecurityStep "receives an RRCSetup in answer to its RRCResumeRequest") where
  sources := [⟨"33.501", "6.7.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNegotiatesAfterAFallbackCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "performs a NAS based RRC recovery", done := true }
  broken := { roles := ["UE"], deed := "performs a NAS based RRC recovery", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNegotiatesAfterAFallback.watch : Watch ueNegotiatesAfterAFallback where read := onProtectedOccasion "receives an RRCSetup in answer to its RRCResumeRequest" ueNegotiatesAfterAFallbackCases

/-! ## UEs without authentication in limited service mode (33.501 6.7.3.6) -/

def emergencyWithoutAuthenticationIsConfigurableCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["can be configured to allow or refuse emergency bearers to unauthenticated UEs in limited service mode"] }]

/-- It can be configured whether the AMF lets UEs in limited service mode establish bearers for an emergency session without authentication. -/
abbrev emergencyWithoutAuthenticationIsConfigurable : Rule (SecurityStep "is put into service") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyWithoutAuthenticationIsConfigurableCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "can be configured to allow or refuse emergency bearers to unauthenticated UEs in limited service mode", done := true }
  broken := { roles := ["AMF"], deed := "can be configured to allow or refuse emergency bearers to unauthenticated UEs in limited service mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyWithoutAuthenticationIsConfigurable.watch : Watch emergencyWithoutAuthenticationIsConfigurable where read := onProtectedOccasion "is put into service" emergencyWithoutAuthenticationIsConfigurableCases

def unauthenticatedUeMayBeLetInCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is configured to allow unauthenticated UEs in limited service mode"], deeds := ["lets the UE establish bearers for an emergency session"] }]

/-- An AMF configured so may let such a UE establish an emergency session. -/
abbrev unauthenticatedUeMayBeLetIn : Rule (SecurityStep "receives an emergency registration from a UE in limited service mode that cannot be authenticated") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase unauthenticatedUeMayBeLetInCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is configured to allow unauthenticated UEs in limited service mode", true)], deed := "lets the UE establish bearers for an emergency session", done := true }
  broken := { roles := ["AMF"], facts := [("it is configured to allow unauthenticated UEs in limited service mode", true)], deed := "lets the UE establish bearers for an emergency session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedUeMayBeLetIn.watch : Watch unauthenticatedUeMayBeLetIn where read := onProtectedOccasion "receives an emergency registration from a UE in limited service mode that cannot be authenticated" unauthenticatedUeMayBeLetInCases

def unauthenticatedUeIsKeptOutCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it is configured to allow unauthenticated UEs in limited service mode"], deeds := ["lets the UE establish bearers for an emergency session"] }]

/-- An AMF that is not configured so does not. -/
abbrev unauthenticatedUeIsKeptOut : Rule (SecurityStep "receives an emergency registration from a UE in limited service mode that cannot be authenticated") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unauthenticatedUeIsKeptOutCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it is configured to allow unauthenticated UEs in limited service mode", false)], deed := "lets the UE establish bearers for an emergency session", done := false }
  broken := { roles := ["AMF"], facts := [("it is configured to allow unauthenticated UEs in limited service mode", false)], deed := "lets the UE establish bearers for an emergency session", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedUeIsKeptOut.watch : Watch unauthenticatedUeIsKeptOut where read := onProtectedOccasion "receives an emergency registration from a UE in limited service mode that cannot be authenticated" unauthenticatedUeIsKeptOutCases

def nullAlgorithmsAreSelectedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it lets the UE establish bearers for an emergency session"], deeds := ["selects NIA0 and NEA0 for NAS whatever the UE supports", "signals NIA0 and NEA0 in the NAS SMC procedure"] }]

/-- When the AMF lets the UE in, it selects NIA0 and NEA0 for NAS, whatever algorithms the UE has announced, and tells it so by the NAS security mode command procedure that activates the NAS security context. -/
abbrev nullAlgorithmsAreSelected : Rule (SecurityStep "receives an emergency registration from a UE in limited service mode that cannot be authenticated") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullAlgorithmsAreSelectedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it lets the UE establish bearers for an emergency session", true)], deed := "selects NIA0 and NEA0 for NAS whatever the UE supports", done := true }
  broken := { roles := ["AMF"], facts := [("it lets the UE establish bearers for an emergency session", true)], deed := "selects NIA0 and NEA0 for NAS whatever the UE supports", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullAlgorithmsAreSelected.watch : Watch nullAlgorithmsAreSelected where read := onProtectedOccasion "receives an emergency registration from a UE in limited service mode that cannot be authenticated" nullAlgorithmsAreSelectedCases

def nullCapabilitiesAreSentCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message is an INITIAL CONTEXT SETUP REQUEST"], deeds := ["sets the capabilities to only EIA0, EEA0, NIA0 and NEA0"] },
   { who := ["AMF"], so := ["the message is a UE CONTEXT MODIFICATION REQUEST"], deeds := ["sets the capabilities to only EIA0, EEA0, NIA0 and NEA0"] },
   { who := ["AMF"], so := ["the message is a HANDOVER REQUEST"], deeds := ["sets the capabilities to only EIA0, EEA0, NIA0 and NEA0"] }]

/-- These capabilities hold EIA0, EEA0, NIA0 and NEA0 only, in the three NGAP messages that carry them: INITIAL CONTEXT SETUP REQUEST, UE CONTEXT MODIFICATION REQUEST and HANDOVER REQUEST. -/
abbrev nullCapabilitiesAreSent : Rule (SecurityStep "sends an NG-RAN node the capabilities of a UE that it let in without authentication") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullCapabilitiesAreSentCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message is an INITIAL CONTEXT SETUP REQUEST", true)], deed := "sets the capabilities to only EIA0, EEA0, NIA0 and NEA0", done := true }
  broken := { roles := ["AMF"], facts := [("the message is an INITIAL CONTEXT SETUP REQUEST", true)], deed := "sets the capabilities to only EIA0, EEA0, NIA0 and NEA0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCapabilitiesAreSent.watch : Watch nullCapabilitiesAreSent where read := onProtectedOccasion "sends an NG-RAN node the capabilities of a UE that it let in without authentication" nullCapabilitiesAreSentCases

def sessionWithNullIntegrityIsRejectedCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["NIA0 is disabled for regulatory requirements"], deeds := ["rejects the session"] }]

/-- A gNB where the regulation has NIA0 disabled refuses the session. -/
abbrev sessionWithNullIntegrityIsRejected : Rule (SecurityStep "receives UE 5G security capabilities whose only integrity algorithm is NIA0") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase sessionWithNullIntegrityIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("NIA0 is disabled for regulatory requirements", true)], deed := "rejects the session", done := true }
  broken := { roles := ["gNB"], facts := [("NIA0 is disabled for regulatory requirements", true)], deed := "rejects the session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionWithNullIntegrityIsRejected.watch : Watch sessionWithNullIntegrityIsRejected where read := onProtectedOccasion "receives UE 5G security capabilities whose only integrity algorithm is NIA0" sessionWithNullIntegrityIsRejectedCases

def nullNasIntegrityFollowsClause10Cases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["selects NIA0 by the rules of clause 10"] },
   { who := ["UE"], deeds := ["accepts a NAS SECURITY MODE COMMAND with NIA0 by the rules of clause 10"] }]

/-- The rules of clause 10 tell when the AMF selects NIA0 for NAS and when the UE accepts a command that selects it: it must be certain that no NAS security context can be established. -/
abbrev nullNasIntegrityFollowsClause10 : Rule (SecurityStep "has to do with NIA0 as the NAS integrity algorithm") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase nullNasIntegrityFollowsClause10Cases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "selects NIA0 by the rules of clause 10", done := true }
  broken := { roles := ["AMF"], deed := "selects NIA0 by the rules of clause 10", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullNasIntegrityFollowsClause10.watch : Watch nullNasIntegrityFollowsClause10 where read := onProtectedOccasion "has to do with NIA0 as the NAS integrity algorithm" nullNasIntegrityFollowsClause10Cases

def nullAsIntegrityIsAcceptedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the AMF selected NIA0 as the NAS integrity algorithm"], deeds := ["accepts the selection"] }]

/-- The UE accepts a null integrity algorithm for the access stratum if the AMF selected NIA0 for NAS. -/
abbrev nullAsIntegrityIsAccepted : Rule (SecurityStep "is told by an AS SECURITY MODE COMMAND or a HANDOVER COMMAND to use NIA0 or EIA0") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullAsIntegrityIsAcceptedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the AMF selected NIA0 as the NAS integrity algorithm", true)], deed := "accepts the selection", done := true }
  broken := { roles := ["UE"], facts := [("the AMF selected NIA0 as the NAS integrity algorithm", true)], deed := "accepts the selection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullAsIntegrityIsAccepted.watch : Watch nullAsIntegrityIsAccepted where read := onProtectedOccasion "is told by an AS SECURITY MODE COMMAND or a HANDOVER COMMAND to use NIA0 or EIA0" nullAsIntegrityIsAcceptedCases

def nullAsIntegrityIsRefusedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the AMF selected NIA0 as the NAS integrity algorithm"], deeds := ["accepts the selection"] }]

/-- In no other case does it accept one. -/
abbrev nullAsIntegrityIsRefused : Rule (SecurityStep "is told by an AS SECURITY MODE COMMAND or a HANDOVER COMMAND to use NIA0 or EIA0") where
  sources := [⟨"33.501", "6.7.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullAsIntegrityIsRefusedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the AMF selected NIA0 as the NAS integrity algorithm", false)], deed := "accepts the selection", done := false }
  broken := { roles := ["UE"], facts := [("the AMF selected NIA0 as the NAS integrity algorithm", false)], deed := "accepts the selection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullAsIntegrityIsRefused.watch : Watch nullAsIntegrityIsRefused where read := onProtectedOccasion "is told by an AS SECURITY MODE COMMAND or a HANDOVER COMMAND to use NIA0 or EIA0" nullAsIntegrityIsRefusedCases

end FiveG.Security
