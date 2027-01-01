import FiveG.Security.Packets

/-! The NAS Container of an N2 handover, the target of this handover, and what the UE does with a handover command (33.501 6.9.2.3.3 and 6.9.2.3.4).
"The flag" is K_AMF_change_flag, "the NASC" the NAS Container, which 24.501 calls the intra N1 mode NAS transparent container. `KgNB` stands for KeNB too where the node is an ng-eNB. 2^32-1 is a NAS COUNT that no message has.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the target AMF and the target node (33.501 6.9.2.3.3) -/

def derivedKeyIsTakenOverCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the request has keyAmfHDerivationInd"], deeds := ["derives the NAS keys from the received KAMF as in A.8", "sets the NAS COUNTs to zero", "creates a NASC", "sets the K_AMF_change_flag to one"] }]

/-- Told of a horizontal derivation, the target AMF derives the NAS keys from the KAMF received, as A.8 says, and sets the NAS COUNTs to zero. It makes a NASC with the flag at one. -/
abbrev derivedKeyIsTakenOver : Rule (SecurityStep "receives a Namf_Communication_CreateUEContext Request as the target AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase derivedKeyIsTakenOverCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the request has keyAmfHDerivationInd", true)], deed := "derives the NAS keys from the received KAMF as in A.8", done := true }
  broken := { roles := ["AMF"], facts := [("the request has keyAmfHDerivationInd", true)], deed := "derives the NAS keys from the received KAMF as in A.8", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivedKeyIsTakenOver.watch : Watch derivedKeyIsTakenOver where read := onProtectedOccasion "receives a Namf_Communication_CreateUEContext Request as the target AMF" derivedKeyIsTakenOverCases

def changedAlgorithmsNeedAContainerCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it wants to change the NAS algorithms"], no := ["the request has keyAmfHDerivationInd"], deeds := ["creates a NASC", "sets the K_AMF_change_flag to zero"] }]

/-- Without this indication, if the target AMF wants other NAS algorithms, it makes a NASC with them, in the same way, with the flag at zero. -/
abbrev changedAlgorithmsNeedAContainer : Rule (SecurityStep "receives a Namf_Communication_CreateUEContext Request as the target AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase changedAlgorithmsNeedAContainerCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it wants to change the NAS algorithms", true), ("the request has keyAmfHDerivationInd", false)], deed := "creates a NASC", done := true }
  broken := { roles := ["AMF"], facts := [("it wants to change the NAS algorithms", true), ("the request has keyAmfHDerivationInd", false)], deed := "creates a NASC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAlgorithmsNeedAContainer.watch : Watch changedAlgorithmsNeedAContainer where read := onProtectedOccasion "receives a Namf_Communication_CreateUEContext Request as the target AMF" changedAlgorithmsNeedAContainerCases

def flagAndCountsFollowTheIndicationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the request has keyAmfHDerivationInd"], deeds := ["sets the K_AMF_change_flag to one", "sets the NAS COUNTs to zero"] }]

/-- The flag is not one without this indication, and the NAS COUNTs are not set to zero. -/
abbrev flagAndCountsFollowTheIndication : Rule (SecurityStep "receives a Namf_Communication_CreateUEContext Request as the target AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase flagAndCountsFollowTheIndicationCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the request has keyAmfHDerivationInd", false)], deed := "sets the K_AMF_change_flag to one", done := false }
  broken := { roles := ["AMF"], facts := [("the request has keyAmfHDerivationInd", false)], deed := "sets the K_AMF_change_flag to one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagAndCountsFollowTheIndication.watch : Watch flagAndCountsFollowTheIndication where read := onProtectedOccasion "receives a Namf_Communication_CreateUEContext Request as the target AMF" flagAndCountsFollowTheIndicationCases

def containerIsCompleteCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["includes the K_AMF_change_flag", "includes the received downlink NAS COUNT", "includes the ngKSI", "includes the selected NAS security algorithms", "includes the NAS MAC", "increments the downlink NAS COUNT by one after it", "includes the NASC in the NGAP HANDOVER REQUEST"] }]

/-- A NASC holds the flag, the downlink NAS COUNT received, the ngKSI, the NAS algorithms selected and the NAS MAC. The AMF then adds one to the downlink NAS COUNT, and puts the NASC in the HANDOVER REQUEST to the target node. -/
abbrev containerIsComplete : Rule (SecurityStep "creates a NASC") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase containerIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "includes the K_AMF_change_flag", done := true }
  broken := { roles := ["AMF"], deed := "includes the K_AMF_change_flag", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerIsComplete.watch : Watch containerIsComplete where read := onProtectedOccasion "creates a NASC" containerIsCompleteCases

def containerMacHasItsInputsCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["takes the 32-bit output of the selected NIA", "sets KEY to KNASint", "sets COUNT to 2^32-1", "sets MESSAGE to the content of the NAS Container", "sets DIRECTION to 1", "sets BEARER to the NAS connection identifier for 3GPP access"] }]

/-- The NAS MAC covers the content of the NASC. It is the 32 bits that the integrity algorithm selected gives with KNASint as KEY, 2^32-1 as COUNT, the content of the container as MESSAGE, 1 as DIRECTION, and the identifier of the NAS connection of 3GPP access as BEARER. The UE uses the same inputs to check it. -/
abbrev containerMacHasItsInputs : Rule (SecurityStep "calculates the NAS MAC of a NASC") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase containerMacHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the 32-bit output of the selected NIA", done := true }
  broken := { roles := ["UE"], deed := "takes the 32-bit output of the selected NIA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerMacHasItsInputs.watch : Watch containerMacHasItsInputs where read := onProtectedOccasion "calculates the NAS MAC of a NASC" containerMacHasItsInputsCases

def containerMacDoesNotCountCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["sets its NAS COUNT to 2^32-1"] }]

/-- This COUNT serves for this calculation alone: the NAS COUNT does not become 2^32-1. -/
abbrev containerMacDoesNotCount : Rule (SecurityStep "calculates the NAS MAC of a NASC") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase containerMacDoesNotCountCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "sets its NAS COUNT to 2^32-1", done := false }
  broken := { roles := ["UE"], deed := "sets its NAS COUNT to 2^32-1", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerMacDoesNotCount.watch : Watch containerMacDoesNotCount where read := onProtectedOccasion "calculates the NAS MAC of a NASC" containerMacDoesNotCountCases

def targetAmfGivesThePairCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the received {NH, NCC} pair in the NGAP HANDOVER REQUEST"] },
   { who := ["AMF"], so := ["the request has keyAmfChangeInd"], deeds := ["sends the NSCI in the NGAP HANDOVER REQUEST", "sets the NCC to one", "computes an NH as in A.10", "stores the {NCC=1, NH} pair"] },
   { who := ["AMF"], no := ["the request has keyAmfChangeInd"], deeds := ["stores KAMF and the received {NH, NCC} pair"] }]

/-- The target AMF gives the target node, in the HANDOVER REQUEST, the pair of NH and NCC that it received. With keyAmfChangeInd it adds the NSCI, sets its own NCC to one, computes the NH of this NCC as A.10 says and stores the two. Without it, it stores KAMF and the pair received. -/
abbrev targetAmfGivesThePair : Rule (SecurityStep "receives a Namf_Communication_CreateUEContext Request as the target AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase targetAmfGivesThePairCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the received {NH, NCC} pair in the NGAP HANDOVER REQUEST", done := true }
  broken := { roles := ["AMF"], deed := "sends the received {NH, NCC} pair in the NGAP HANDOVER REQUEST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAmfGivesThePair.watch : Watch targetAmfGivesThePair where read := onProtectedOccasion "receives a Namf_Communication_CreateUEContext Request as the target AMF" targetAmfGivesThePairCases

def indicatorFollowsTheSourceCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the request has keyAmfChangeInd"], deeds := ["sends the NSCI in the NGAP HANDOVER REQUEST"] }]

/-- Without keyAmfChangeInd it sends no NSCI. -/
abbrev indicatorFollowsTheSource : Rule (SecurityStep "receives a Namf_Communication_CreateUEContext Request as the target AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase indicatorFollowsTheSourceCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the request has keyAmfChangeInd", false)], deed := "sends the NSCI in the NGAP HANDOVER REQUEST", done := false }
  broken := { roles := ["AMF"], facts := [("the request has keyAmfChangeInd", false)], deed := "sends the NSCI in the NGAP HANDOVER REQUEST", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatorFollowsTheSource.watch : Watch indicatorFollowsTheSource where read := onProtectedOccasion "receives a Namf_Communication_CreateUEContext Request as the target AMF" indicatorFollowsTheSourceCases

def targetNodeDerivesItsKeyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["computes KNG-RAN* from the received {NH, NCC} pair, the target PCI and its frequency", "associates the received NCC with the KgNB or KeNB"] },
   { who := ["gNB"], deeds := ["uses the KNG-RAN* of the selected cell as KgNB"] },
   { who := ["ng-eNB"], deeds := ["uses the KNG-RAN* of the selected cell as KeNB"] }]

/-- The target node derives KNG-RAN*, as A.11 and A.12 say, from the pair received and the PCI and the frequency of the target. That of the cell selected is the KgNB of a gNB, the KeNB of an ng-eNB, and goes with the NCC received. -/
abbrev targetNodeDerivesItsKey : Rule (SecurityStep "receives a NGAP HANDOVER REQUEST as the target node") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetNodeDerivesItsKeyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "computes KNG-RAN* from the received {NH, NCC} pair, the target PCI and its frequency", done := true }
  broken := { roles := ["NG-RAN"], deed := "computes KNG-RAN* from the received {NH, NCC} pair, the target PCI and its frequency", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetNodeDerivesItsKey.watch : Watch targetNodeDerivesItsKey where read := onProtectedOccasion "receives a NGAP HANDOVER REQUEST as the target node" targetNodeDerivesItsKeyCases

def targetNodeTellsTheUeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["includes the received NCC in the HO Command", "removes the existing unused {NH, NCC} pairs"] },
   { who := ["NG-RAN"], so := ["the message has a NASC"], deeds := ["includes the NASC in the HO Command"] },
   { who := ["NG-RAN"], so := ["the message has the NSCI"], deeds := ["sets keySetChangeIndicator to true in the HO Command"] }]

/-- It puts in the HO Command the NCC received, the NASC if there was one, and keySetChangeIndicator at true if there was an NSCI. It removes the unused pairs that it still has. -/
abbrev targetNodeTellsTheUe : Rule (SecurityStep "receives a NGAP HANDOVER REQUEST as the target node") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetNodeTellsTheUeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "includes the received NCC in the HO Command", done := true }
  broken := { roles := ["NG-RAN"], deed := "includes the received NCC in the HO Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetNodeTellsTheUe.watch : Watch targetNodeTellsTheUe where read := onProtectedOccasion "receives a NGAP HANDOVER REQUEST as the target node" targetNodeTellsTheUeCases

def changeIndicatorNeedsItsReasonCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the message has the NSCI"], deeds := ["sets keySetChangeIndicator to true in the HO Command"] }]

/-- Without an NSCI, keySetChangeIndicator is not true. -/
abbrev changeIndicatorNeedsItsReason : Rule (SecurityStep "receives a NGAP HANDOVER REQUEST as the target node") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase changeIndicatorNeedsItsReasonCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the message has the NSCI", false)], deed := "sets keySetChangeIndicator to true in the HO Command", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the message has the NSCI", false)], deed := "sets keySetChangeIndicator to true in the HO Command", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeIndicatorNeedsItsReason.watch : Watch changeIndicatorNeedsItsReason where read := onProtectedOccasion "receives a NGAP HANDOVER REQUEST as the target node" changeIndicatorNeedsItsReasonCases

/-! ## the UE (33.501 6.9.2.3.4) -/

def ueVerifiesTheContainerCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["verifies the freshness of the downlink NAS COUNT", "verifies the NAS MAC"] }]

/-- The UE checks that the downlink NAS COUNT of the NASC is fresh, and checks the NAS MAC. -/
abbrev ueVerifiesTheContainer : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheContainerCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "verifies the freshness of the downlink NAS COUNT", done := true }
  broken := { roles := ["UE"], deed := "verifies the freshness of the downlink NAS COUNT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheContainer.watch : Watch ueVerifiesTheContainer where read := onProtectedOccasion "receives a HO Command with a NASC" ueVerifiesTheContainerCases

def containerIsAcceptedOnceCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the downlink NAS COUNT of the NASC was accepted before with the same KAMF"], deeds := ["accepts the NASC"] }]

/-- The same downlink NAS COUNT is not accepted twice, until a new KAMF is in use and the NAS COUNT is back at zero. -/
abbrev containerIsAcceptedOnce : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase containerIsAcceptedOnceCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the downlink NAS COUNT of the NASC was accepted before with the same KAMF", true)], deed := "accepts the NASC", done := false }
  broken := { roles := ["UE"], facts := [("the downlink NAS COUNT of the NASC was accepted before with the same KAMF", true)], deed := "accepts the NASC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerIsAcceptedOnce.watch : Watch containerIsAcceptedOnce where read := onProtectedOccasion "receives a HO Command with a NASC" containerIsAcceptedOnceCases

def flagInTheContainerBringsANewKeyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the K_AMF_change_flag is one"], deeds := ["computes the horizontally derived KAMF from the KAMF of the ngKSI and the downlink NAS COUNT of the NASC", "gives the new KAMF the ngKSI of the NASC", "configures NAS security with the new KAMF and the algorithms of the NASC"] },
   { who := ["UE"], so := ["the K_AMF_change_flag is one", "the verification of the NASC is successful"], deeds := ["sets the NAS COUNTs to zero"] }]

/-- With the flag at one, the UE derives a new KAMF as A.13 says, from the KAMF that the ngKSI of the NASC names and the downlink NAS COUNT of the NASC. The new KAMF takes this ngKSI, and NAS security is set up with it and the algorithms of the NASC. After a successful check, the NAS COUNTs go to zero. -/
abbrev flagInTheContainerBringsANewKey : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase flagInTheContainerBringsANewKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the K_AMF_change_flag is one", true)], deed := "computes the horizontally derived KAMF from the KAMF of the ngKSI and the downlink NAS COUNT of the NASC", done := true }
  broken := { roles := ["UE"], facts := [("the K_AMF_change_flag is one", true)], deed := "computes the horizontally derived KAMF from the KAMF of the ngKSI and the downlink NAS COUNT of the NASC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagInTheContainerBringsANewKey.watch : Watch flagInTheContainerBringsANewKey where read := onProtectedOccasion "receives a HO Command with a NASC" flagInTheContainerBringsANewKeyCases

def containerWithoutFlagKeepsTheKeyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the verification of the NASC is successful"], no := ["the K_AMF_change_flag is one"], deeds := ["configures NAS security with the parameters of the NASC", "sets the downlink NAS COUNT to the received value"] }]

/-- With the flag at zero, after a successful check, the UE sets up NAS security with the parameters of the NASC, and its downlink NAS COUNT takes the value received. -/
abbrev containerWithoutFlagKeepsTheKey : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase containerWithoutFlagKeepsTheKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the NASC is successful", true), ("the K_AMF_change_flag is one", false)], deed := "configures NAS security with the parameters of the NASC", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the NASC is successful", true), ("the K_AMF_change_flag is one", false)], deed := "configures NAS security with the parameters of the NASC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerWithoutFlagKeepsTheKey.watch : Watch containerWithoutFlagKeepsTheKey where read := onProtectedOccasion "receives a HO Command with a NASC" containerWithoutFlagKeepsTheKeyCases

def countsAreKeptWithoutTheFlagCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the K_AMF_change_flag is one"], deeds := ["sets the NAS COUNTs to zero"] },
   { who := ["UE"], no := ["the verification of the NASC is successful"], deeds := ["sets the NAS COUNTs to zero"] }]

/-- The NAS COUNTs do not go to zero then, nor after a check that failed. -/
abbrev countsAreKeptWithoutTheFlag : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsAreKeptWithoutTheFlagCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the K_AMF_change_flag is one", false)], deed := "sets the NAS COUNTs to zero", done := false }
  broken := { roles := ["UE"], facts := [("the K_AMF_change_flag is one", false)], deed := "sets the NAS COUNTs to zero", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsAreKeptWithoutTheFlag.watch : Watch countsAreKeptWithoutTheFlag where read := onProtectedOccasion "receives a HO Command with a NASC" countsAreKeptWithoutTheFlagCases

def failedContainerStopsTheHandoverCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the verification of the NASC is successful"], deeds := ["aborts the handover procedure", "continues to use the existing NAS and AS security contexts"] },
   { who := ["UE"], so := ["it derived a new NAS security context"], no := ["the verification of the NASC is successful"], deeds := ["discards the new NAS security context"] }]

/-- If the check fails, the UE gives up the handover, throws away a new NAS security context if it has derived one, and goes on with the contexts of NAS and of the access stratum that it had. -/
abbrev failedContainerStopsTheHandover : Rule (SecurityStep "receives a HO Command with a NASC") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase failedContainerStopsTheHandoverCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the verification of the NASC is successful", false)], deed := "aborts the handover procedure", done := true }
  broken := { roles := ["UE"], facts := [("the verification of the NASC is successful", false)], deed := "aborts the handover procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedContainerStopsTheHandover.watch : Watch failedContainerStopsTheHandover where read := onProtectedOccasion "receives a HO Command with a NASC" failedContainerStopsTheHandoverCases

def ueFollowsTheChangeIndicatorCases : List SecurityCase :=
  [{ who := ["UE"], so := ["keySetChangeIndicator is true", "the HO Command has a NASC with the K_AMF_change_flag set to one"], deeds := ["derives the temporary KgNB from the horizontally derived KAMF and the NAS COUNT 2^32-1", "processes the temporary KgNB as in 6.9.4.4"] },
   { who := ["UE"], so := ["keySetChangeIndicator is true"], no := ["the HO Command has a NASC with the K_AMF_change_flag set to one"], deeds := ["derives its keys as in 6.9.4.4"] }]

/-- With keySetChangeIndicator at true, the UE first derives a temporary KgNB and goes on with it as 6.9.4.4 says. With a NASC whose flag is one, it takes for this the KAMF derived horizontally and the NAS COUNT 2^32-1; in any other case all of it is done as 6.9.4.4 says. -/
abbrev ueFollowsTheChangeIndicator : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueFollowsTheChangeIndicatorCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("keySetChangeIndicator is true", true), ("the HO Command has a NASC with the K_AMF_change_flag set to one", true)], deed := "derives the temporary KgNB from the horizontally derived KAMF and the NAS COUNT 2^32-1", done := true }
  broken := { roles := ["UE"], facts := [("keySetChangeIndicator is true", true), ("the HO Command has a NASC with the K_AMF_change_flag set to one", true)], deed := "derives the temporary KgNB from the horizontally derived KAMF and the NAS COUNT 2^32-1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFollowsTheChangeIndicator.watch : Watch ueFollowsTheChangeIndicator where read := onProtectedOccasion "derives its keys for a handover" ueFollowsTheChangeIndicatorCases

def ueFollowsTheNccCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the received NCC is that of the currently active KgNB"], no := ["keySetChangeIndicator is true"], deeds := ["derives KNG-RAN* from the currently active KgNB"] },
   { who := ["UE"], no := ["keySetChangeIndicator is true", "the received NCC is that of the currently active KgNB"], deeds := ["computes NH as in A.10 until its NCC matches the received one", "derives KNG-RAN* from the synchronized NH"] }]

/-- With keySetChangeIndicator not at true, the NCC received decides. If it is that of the present KgNB, the UE derives KNG-RAN* from this KgNB. If not, the UE first brings its NH up to this NCC, by as many derivations of A.10 as it takes, and derives KNG-RAN* from it. -/
abbrev ueFollowsTheNcc : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩, ⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueFollowsTheNccCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the received NCC is that of the currently active KgNB", true), ("keySetChangeIndicator is true", false)], deed := "derives KNG-RAN* from the currently active KgNB", done := true }
  broken := { roles := ["UE"], facts := [("the received NCC is that of the currently active KgNB", true), ("keySetChangeIndicator is true", false)], deed := "derives KNG-RAN* from the currently active KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFollowsTheNcc.watch : Watch ueFollowsTheNcc where read := onProtectedOccasion "derives its keys for a handover" ueFollowsTheNccCases

def ueDoesNotTakeTheOtherKeyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["keySetChangeIndicator is true", "the received NCC is that of the currently active KgNB"], deeds := ["derives KNG-RAN* from the currently active KgNB"] }]

/-- It does not derive from the present KgNB when the NCC is another one. -/
abbrev ueDoesNotTakeTheOtherKey : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDoesNotTakeTheOtherKeyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("keySetChangeIndicator is true", false), ("the received NCC is that of the currently active KgNB", false)], deed := "derives KNG-RAN* from the currently active KgNB", done := false }
  broken := { roles := ["UE"], facts := [("keySetChangeIndicator is true", false), ("the received NCC is that of the currently active KgNB", false)], deed := "derives KNG-RAN* from the currently active KgNB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDoesNotTakeTheOtherKey.watch : Watch ueDoesNotTakeTheOtherKey where read := onProtectedOccasion "derives its keys for a handover" ueDoesNotTakeTheOtherKeyCases

def ueBindsTheKeyToTheCellCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the gNB indicates that the current KgNB is retained"], deeds := ["uses the target PCI and its frequency in the derivation of KNG-RAN*", "uses KNG-RAN* as the KgNB or KeNB with the target node"] },
   { who := ["UE"], so := ["it is a conditional handover"], deeds := ["uses the parameters of the selected target cell in the derivation of KNG-RAN*"] }]

/-- The PCI and the frequency of the target go into the derivation of KNG-RAN*, as A.11 and A.12 say; in a conditional handover, they are those of the cell selected. The result is the KgNB with a target gNB and the KeNB with a target ng-eNB. This holds for every handover, but for an intra-gNB-CU one in which the gNB lets the UE keep its key. -/
abbrev ueBindsTheKeyToTheCell : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩, ⟨"33.501", "6.9.2.3.1"⟩, ⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueBindsTheKeyToTheCellCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the gNB indicates that the current KgNB is retained", false)], deed := "uses the target PCI and its frequency in the derivation of KNG-RAN*", done := true }
  broken := { roles := ["UE"], facts := [("the gNB indicates that the current KgNB is retained", false)], deed := "uses the target PCI and its frequency in the derivation of KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueBindsTheKeyToTheCell.watch : Watch ueBindsTheKeyToTheCell where read := onProtectedOccasion "derives its keys for a handover" ueBindsTheKeyToTheCellCases

def ueMayRetainItsKeyCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is an intra-gNB-CU handover", "the gNB indicates that the current KgNB is retained"], deeds := ["retains the same key"] }]

/-- In an intra-gNB-CU handover, the UE may keep its key when the gNB tells it so. -/
abbrev ueMayRetainItsKey : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayRetainItsKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is an intra-gNB-CU handover", true), ("the gNB indicates that the current KgNB is retained", true)], deed := "retains the same key", done := true }
  broken := { roles := ["UE"], facts := [("it is an intra-gNB-CU handover", true), ("the gNB indicates that the current KgNB is retained", true)], deed := "retains the same key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayRetainItsKey.watch : Watch ueMayRetainItsKey where read := onProtectedOccasion "derives its keys for a handover" ueMayRetainItsKeyCases

def ueRetainsNoKeyByItselfCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the gNB indicates that the current KgNB is retained"], deeds := ["retains the same key"] },
   { who := ["UE"], no := ["it is an intra-gNB-CU handover"], deeds := ["retains the same key"] }]

/-- Without this indication, or in another handover, it does not keep it. -/
abbrev ueRetainsNoKeyByItself : Rule (SecurityStep "derives its keys for a handover") where
  sources := [⟨"33.501", "6.9.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRetainsNoKeyByItselfCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the gNB indicates that the current KgNB is retained", false)], deed := "retains the same key", done := false }
  broken := { roles := ["UE"], facts := [("the gNB indicates that the current KgNB is retained", false)], deed := "retains the same key", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRetainsNoKeyByItself.watch : Watch ueRetainsNoKeyByItself where read := onProtectedOccasion "derives its keys for a handover" ueRetainsNoKeyByItselfCases

end FiveG.Security
