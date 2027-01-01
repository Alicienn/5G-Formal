import FiveG.Security.Packets

/-! The keys in a handover (33.501 6.9.2).
A `vertical` derivation takes NH, a `horizontal` one the present KgNB; both bind the key to the PCI and the frequency of the target cell. `KgNB` stands for KeNB too where the node is an ng-eNB. "The pending context" is a 5G NAS security context with a new KAMF, which the AMF has activated with the UE but not yet carried to the access stratum by a UE context modification. "The flag" is K_AMF_change_flag, "the NASC" the NAS Container of a handover. 2^32-1 is a NAS COUNT that no message has.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the chain of keys (33.501 6.9.2.1 and 6.9.2.2) -/

def chainStartsFromKamfCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["derives KgNB and NH from KAMF", "associates KgNB with the NCC value 0", "associates the derived NH with the NCC value 1"] },
   { who := ["NG-RAN"], deeds := ["initializes the NCC to 0 after the INITIAL CONTEXT SETUP REQUEST"] }]

/-- The AMF and the UE derive KgNB and NH from KAMF. This KgNB goes with an NCC of zero, this NH with an NCC of one. The node sets its NCC to zero when it receives the INITIAL CONTEXT SETUP REQUEST. -/
abbrev chainStartsFromKamf : Rule (SecurityStep "has an initial AS security context established between a UE and an NG-RAN node") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase chainStartsFromKamfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KgNB and NH from KAMF", done := true }
  broken := { roles := ["UE"], deed := "derives KgNB and NH from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chainStartsFromKamf.watch : Watch chainStartsFromKamf where read := onProtectedOccasion "has an initial AS security context established between a UE and an NG-RAN node" chainStartsFromKamfCases

def nhIsNotGivenAtSetupCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the NH value to the node"] }]

/-- The AMF does not give this NH to the node. -/
abbrev nhIsNotGivenAtSetup : Rule (SecurityStep "has an initial AS security context established between a UE and an NG-RAN node") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nhIsNotGivenAtSetupCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "sends the NH value to the node", done := false }
  broken := { roles := ["AMF"], deed := "sends the NH value to the node", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nhIsNotGivenAtSetup.watch : Watch nhIsNotGivenAtSetup where read := onProtectedOccasion "has an initial AS security context established between a UE and an NG-RAN node" nhIsNotGivenAtSetupCases

def kgnbHasTheNccOfItsNhCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["associates the KgNB with the NCC of the NH"] }]

/-- This KgNB goes with the NCC of this NH. -/
abbrev kgnbHasTheNccOfItsNh : Rule (SecurityStep "derives a KgNB from an NH") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase kgnbHasTheNccOfItsNhCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "associates the KgNB with the NCC of the NH", done := true }
  broken := { roles := ["UE"], deed := "associates the KgNB with the NCC of the NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kgnbHasTheNccOfItsNh.watch : Watch kgnbHasTheNccOfItsNh where read := onProtectedOccasion "derives a KgNB from an NH" kgnbHasTheNccOfItsNhCases

def freshKgnbReachesTheNodeCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["computes it as in A.9", "associates it with the NCC value 0"] },
   { who := ["AMF"], so := ["it is not within a handover"], deeds := ["transfers it to the serving node in a message that modifies the security context"] }]

/-- The AMF and the UE calculate it as A.9 says, and it goes with an NCC of zero. The AMF gives it to the serving node in a message that modifies the security context there. -/
abbrev freshKgnbReachesTheNode : Rule (SecurityStep "calculates a fresh KgNB from KAMF for a UE whose AS security is established") where
  sources := [⟨"33.501", "6.9.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase freshKgnbReachesTheNodeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes it as in A.9", done := true }
  broken := { roles := ["UE"], deed := "computes it as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshKgnbReachesTheNode.watch : Watch freshKgnbReachesTheNode where read := onProtectedOccasion "calculates a fresh KgNB from KAMF for a UE whose AS security is established" freshKgnbReachesTheNodeCases

def freshKgnbIsBoundToTheCellCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["computes KNG-RAN* from the fresh KgNB as in A.11 and A.12", "uses KNG-RAN* as the KgNB or KeNB"] }]

/-- The node and the UE calculate KNG-RAN* from it, as A.11 and A.12 say, and use this as KgNB. -/
abbrev freshKgnbIsBoundToTheCell : Rule (SecurityStep "takes a fresh KgNB from the AMF into use by a UE context modification") where
  sources := [⟨"33.501", "6.9.2.2"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase freshKgnbIsBoundToTheCellCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes KNG-RAN* from the fresh KgNB as in A.11 and A.12", done := true }
  broken := { roles := ["UE"], deed := "computes KNG-RAN* from the fresh KgNB as in A.11 and A.12", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshKgnbIsBoundToTheCell.watch : Watch freshKgnbIsBoundToTheCell where read := onProtectedOccasion "takes a fresh KgNB from the AMF into use by a UE context modification" freshKgnbIsBoundToTheCellCases

/-! ## handovers decided in the NG-RAN (33.501 6.9.2.3.1 and 6.9.2.3.2) -/

def gnbHasAPolicyForItsKeyCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["decides by its policy whether KgNB is retained", "indicates in the HO Command whether to change or retain the current KgNB"] }]

/-- The gNB has a policy that tells at which of these handovers KgNB can stay and at which a new one is derived. It tells the UE in the HO Command which of the two it is. -/
abbrev gnbHasAPolicyForItsKey : Rule (SecurityStep "runs an intra-gNB-CU handover") where
  sources := [⟨"33.501", "6.9.2.3.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbHasAPolicyForItsKeyCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "decides by its policy whether KgNB is retained", done := true }
  broken := { roles := ["gNB"], deed := "decides by its policy whether KgNB is retained", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbHasAPolicyForItsKey.watch : Watch gnbHasAPolicyForItsKey where read := onProtectedOccasion "runs an intra-gNB-CU handover" gnbHasAPolicyForItsKeyCases

def keyIsRetainedWithinTheCuOnlyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["it is an intra-gNB-CU handover"], deeds := ["retains the current KgNB"] }]

/-- KgNB stays in an intra-gNB-CU handover only. -/
abbrev keyIsRetainedWithinTheCuOnly : Rule (SecurityStep "runs a handover") where
  sources := [⟨"33.501", "6.9.2.3.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase keyIsRetainedWithinTheCuOnlyCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("it is an intra-gNB-CU handover", false)], deed := "retains the current KgNB", done := false }
  broken := { roles := ["NG-RAN"], facts := [("it is an intra-gNB-CU handover", false)], deed := "retains the current KgNB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyIsRetainedWithinTheCuOnly.watch : Watch keyIsRetainedWithinTheCuOnly where read := onProtectedOccasion "runs a handover" keyIsRetainedWithinTheCuOnlyCases

def keyAfterAnInternalHandoverCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["the current KgNB is changed"], deeds := ["derives KNG-RAN* with the target PCI and frequency", "uses KNG-RAN* as the KgNB after the handover"] },
   { who := ["NG-RAN"], so := ["the current KgNB is changed"], deeds := ["sends the NCC used for the derivation in the HO Command"] },
   { who := ["UE", "gNB"], so := ["the current KgNB is retained"], no := ["the current KgNB is changed"], deeds := ["continues to use the current KgNB"] }]

/-- If KgNB changes, both sides derive KNG-RAN* for the target cell as A.11 or A.12 says and use it as KgNB after the handover; the node sends the UE the NCC of this derivation in the HO Command. If KgNB stays, the UE and the gNB go on with it. -/
abbrev keyAfterAnInternalHandover : Rule (SecurityStep "goes through an intra-gNB-CU or intra-ng-eNB handover") where
  sources := [⟨"33.501", "6.9.2.3.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase keyAfterAnInternalHandoverCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the current KgNB is changed", true)], deed := "derives KNG-RAN* with the target PCI and frequency", done := true }
  broken := { roles := ["UE"], facts := [("the current KgNB is changed", true)], deed := "derives KNG-RAN* with the target PCI and frequency", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyAfterAnInternalHandover.watch : Watch keyAfterAnInternalHandover where read := onProtectedOccasion "goes through an intra-gNB-CU or intra-ng-eNB handover" keyAfterAnInternalHandoverCases

def unusedPairIsDerivedFromCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it has an unused {NH, NCC} pair"], deeds := ["derives it from NH"] },
   { who := ["NG-RAN"], no := ["it has an unused {NH, NCC} pair"], deeds := ["derives it from the currently active KgNB"] },
   { who := ["NG-RAN"], deeds := ["uses the target PCI and its frequency ARFCN-DL or EARFCN-DL as in A.11 or A.12"] }]

/-- The node that decides a handover, within itself or over Xn, derives the key vertically, from NH, if it has an unused pair of NH and NCC, and horizontally, from the present KgNB, if it has none. Either is bound to the PCI of the target and its frequency, as A.11 and A.12 say. -/
abbrev unusedPairIsDerivedFrom : Rule (SecurityStep "derives KNG-RAN* for the target cell of a handover that it decided") where
  sources := [⟨"33.501", "6.9.2.1.1"⟩, ⟨"33.501", "6.9.2.3.1"⟩, ⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase unusedPairIsDerivedFromCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it has an unused {NH, NCC} pair", true)], deed := "derives it from NH", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it has an unused {NH, NCC} pair", true)], deed := "derives it from NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedPairIsDerivedFrom.watch : Watch unusedPairIsDerivedFrom where read := onProtectedOccasion "derives KNG-RAN* for the target cell of a handover that it decided" unusedPairIsDerivedFromCases

def unusedPairIsNotPassedOverCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it has an unused {NH, NCC} pair"], deeds := ["derives it from the currently active KgNB"] }]

/-- With an unused pair, it does not derive the key from the present KgNB. -/
abbrev unusedPairIsNotPassedOver : Rule (SecurityStep "derives KNG-RAN* for the target cell of a handover that it decided") where
  sources := [⟨"33.501", "6.9.2.3.1"⟩, ⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase unusedPairIsNotPassedOverCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("it has an unused {NH, NCC} pair", true)], deed := "derives it from the currently active KgNB", done := false }
  broken := { roles := ["NG-RAN"], facts := [("it has an unused {NH, NCC} pair", true)], deed := "derives it from the currently active KgNB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedPairIsNotPassedOver.watch : Watch unusedPairIsNotPassedOver where read := onProtectedOccasion "derives KNG-RAN* for the target cell of a handover that it decided" unusedPairIsNotPassedOverCases

def sourceForwardsTheKeyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["computes KNG-RAN* before it forwards it", "forwards the {KNG-RAN*, NCC} pair to the target node", "forwards the HO Command of the target node to the UE"] }]

/-- The source node first derives KNG-RAN*, then gives the target this key and its NCC. It also passes on to the UE the HO Command that the target has prepared. -/
abbrev sourceForwardsTheKey : Rule (SecurityStep "runs an Xn handover as the source node") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase sourceForwardsTheKeyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "computes KNG-RAN* before it forwards it", done := true }
  broken := { roles := ["NG-RAN"], deed := "computes KNG-RAN* before it forwards it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceForwardsTheKey.watch : Watch sourceForwardsTheKey where read := onProtectedOccasion "runs an Xn handover as the source node" sourceForwardsTheKeyCases

def targetUsesTheKeyAsItCameCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["uses the received KNG-RAN* directly as KgNB", "associates the received NCC with the KgNB", "includes the received NCC in the HO Command sent to the source node in a transparent container"] },
   { who := ["NG-RAN"], so := ["the handover signalling with the UE is completed"], deeds := ["sends a NGAP PATH SWITCH REQUEST to the AMF"] }]

/-- The target node uses the KNG-RAN* received as KgNB, without another derivation, and ties to it the NCC received. It puts this NCC in the HO Command, which it returns to the source in a transparent container. Once the handover is completed with the UE, it sends the AMF a PATH SWITCH REQUEST. -/
abbrev targetUsesTheKeyAsItCame : Rule (SecurityStep "runs an Xn handover as the target node") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetUsesTheKeyAsItCameCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "uses the received KNG-RAN* directly as KgNB", done := true }
  broken := { roles := ["NG-RAN"], deed := "uses the received KNG-RAN* directly as KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetUsesTheKeyAsItCame.watch : Watch targetUsesTheKeyAsItCame where read := onProtectedOccasion "runs an Xn handover as the target node" targetUsesTheKeyAsItCameCases

def pathSwitchBringsAFreshNhCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it has a pending context with a new KAMF"], deeds := ["increases its NCC by one", "computes a fresh NH as in A.10 with the KAMF of the currently active 5G NAS security context"] },
   { who := ["AMF"], deeds := ["gives a {NH, NCC} pair in the acknowledgement"] }]

/-- The AMF adds one to its NCC, computes a fresh NH with the function of A.10 and the KAMF of the current NAS security context, and gives the target node the new pair in the PATH SWITCH REQUEST ACKNOWLEDGE. -/
abbrev pathSwitchBringsAFreshNh : Rule (SecurityStep "answers a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pathSwitchBringsAFreshNhCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", false)], deed := "increases its NCC by one", done := true }
  broken := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", false)], deed := "increases its NCC by one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchBringsAFreshNh.watch : Watch pathSwitchBringsAFreshNh where read := onProtectedOccasion "answers a NGAP PATH SWITCH REQUEST" pathSwitchBringsAFreshNhCases

def pathSwitchCarriesTheNewContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it has a pending context with a new KAMF"], deeds := ["includes the NSCI in the acknowledgement", "derives a new initial KgNB from the new KAMF and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", "gives the new initial KgNB and the NCC value 0 as the {NH, NCC} pair"] }]

/-- With a pending context, the AMF adds the NSCI. It derives a new initial KgNB, as A.9 says, from the new KAMF and the uplink NAS COUNT of the latest NAS SECURITY MODE COMPLETE. The pair that it sends is this KgNB, with an NCC of zero. -/
abbrev pathSwitchCarriesTheNewContext : Rule (SecurityStep "answers a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pathSwitchCarriesTheNewContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", true)], deed := "includes the NSCI in the acknowledgement", done := true }
  broken := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", true)], deed := "includes the NSCI in the acknowledgement", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchCarriesTheNewContext.watch : Watch pathSwitchCarriesTheNewContext where read := onProtectedOccasion "answers a NGAP PATH SWITCH REQUEST" pathSwitchCarriesTheNewContextCases

def newContextIndicatorNeedsOneCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it has a pending context with a new KAMF"], deeds := ["includes the NSCI in the acknowledgement"] }]

/-- Without a pending context there is no NSCI. -/
abbrev newContextIndicatorNeedsOne : Rule (SecurityStep "answers a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newContextIndicatorNeedsOneCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", false)], deed := "includes the NSCI in the acknowledgement", done := false }
  broken := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", false)], deed := "includes the NSCI in the acknowledgement", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextIndicatorNeedsOne.watch : Watch newContextIndicatorNeedsOne where read := onProtectedOccasion "answers a NGAP PATH SWITCH REQUEST" newContextIndicatorNeedsOneCases

def targetKeepsTheLatestPairCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["stores the received {NH, NCC} pair", "removes the other unused {NH, NCC} pairs"] },
   { who := ["NG-RAN"], so := ["the message has the NSCI"], deeds := ["sets keySetChangeIndicator to true in further handovers"] }]

/-- The target node stores the pair received for later handovers and removes any other unused pair. With the NSCI, it sets keySetChangeIndicator to true in the handovers that follow. -/
abbrev targetKeepsTheLatestPair : Rule (SecurityStep "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetKeepsTheLatestPairCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "stores the received {NH, NCC} pair", done := true }
  broken := { roles := ["NG-RAN"], deed := "stores the received {NH, NCC} pair", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetKeepsTheLatestPair.watch : Watch targetKeepsTheLatestPair where read := onProtectedOccasion "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE" targetKeepsTheLatestPairCases

def newContextIsUsedAtOnceCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["the message has the NSCI"], deeds := ["performs an intra-gNB-CU or intra-ng-eNB handover immediately"] }]

/-- With the NSCI, it should hand the UE over within itself immediately. -/
abbrev newContextIsUsedAtOnce : Rule (SecurityStep "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE") where
  sources := [⟨"33.501", "6.9.2.3.2"⟩]
  strength := .should
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newContextIsUsedAtOnceCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("the message has the NSCI", true)], deed := "performs an intra-gNB-CU or intra-ng-eNB handover immediately", done := true }
  broken := { roles := ["NG-RAN"], facts := [("the message has the NSCI", true)], deed := "performs an intra-gNB-CU or intra-ng-eNB handover immediately", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextIsUsedAtOnce.watch : Watch newContextIsUsedAtOnce where read := onProtectedOccasion "receives a NGAP PATH SWITCH REQUEST ACKNOWLEDGE" newContextIsUsedAtOnceCases

def sourceAmfAsksItsPolicyCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["determines by its local policy whether to derive KAMF horizontally"] }]

/-- The local policy of the source AMF decides whether it derives a new KAMF horizontally from the active one. -/
abbrev sourceAmfAsksItsPolicy : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfAsksItsPolicyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "determines by its local policy whether to derive KAMF horizontally", done := true }
  broken := { roles := ["AMF"], deed := "determines by its local policy whether to derive KAMF horizontally", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfAsksItsPolicy.watch : Watch sourceAmfAsksItsPolicy where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfAsksItsPolicyCases

def sourceAmfMakesAFreshPairCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it derives KAMF horizontally", "it has a pending context with a new KAMF"], deeds := ["increments its NCC by one", "computes a fresh NH as in A.10 with the KAMF of the currently active NAS security context", "gives the fresh {NH, NCC} pair in the CreateUEContext Request"] }]

/-- If KAMF stays and the access stratum needs no re-keying, the source AMF adds one to its NCC and computes a fresh NH as A.10 says, with the KAMF of the active NAS security context. It gives the target AMF this pair, in the Namf_Communication_CreateUEContext Request. -/
abbrev sourceAmfMakesAFreshPair : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfMakesAFreshPairCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false), ("it has a pending context with a new KAMF", false)], deed := "increments its NCC by one", done := true }
  broken := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false), ("it has a pending context with a new KAMF", false)], deed := "increments its NCC by one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfMakesAFreshPair.watch : Watch sourceAmfMakesAFreshPair where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfMakesAFreshPairCases

def sourceAmfGivesItsContextCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it derives KAMF horizontally"], deeds := ["gives KAMF with its ngKSI and its uplink and downlink NAS COUNTs in the CreateUEContext Request"] }]

/-- This request also holds KAMF, its ngKSI and the uplink and downlink NAS COUNTs. -/
abbrev sourceAmfGivesItsContext : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfGivesItsContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false)], deed := "gives KAMF with its ngKSI and its uplink and downlink NAS COUNTs in the CreateUEContext Request", done := true }
  broken := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false)], deed := "gives KAMF with its ngKSI and its uplink and downlink NAS COUNTs in the CreateUEContext Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfGivesItsContext.watch : Watch sourceAmfGivesItsContext where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfGivesItsContextCases

def sourceAmfTellsAPendingContextCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it has a pending context with a new KAMF"], no := ["it derives KAMF horizontally"], deeds := ["gives keyAmfChangeInd in the CreateUEContext Request", "derives a new KgNB from the new KAMF and the uplink NAS COUNT of the last successful NAS SMC procedure", "gives the new KgNB as NH with the NCC value 0"] }]

/-- With a pending context, the request also has keyAmfChangeInd: the KAMF sent is not the one behind the present KgNB, and the access stratum needs new keys. The AMF derives a new KgNB from the new KAMF and the uplink NAS COUNT of the last successful NAS security mode command procedure, and gives it as NH with an NCC of zero. -/
abbrev sourceAmfTellsAPendingContext : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfTellsAPendingContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", true), ("it derives KAMF horizontally", false)], deed := "gives keyAmfChangeInd in the CreateUEContext Request", done := true }
  broken := { roles := ["AMF"], facts := [("it has a pending context with a new KAMF", true), ("it derives KAMF horizontally", false)], deed := "gives keyAmfChangeInd in the CreateUEContext Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfTellsAPendingContext.watch : Watch sourceAmfTellsAPendingContext where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfTellsAPendingContextCases

def sourceAmfTellsADerivedKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it derives KAMF horizontally"], deeds := ["gives keyAmfHDerivationInd in the CreateUEContext Request", "gives keyAmfChangeInd in the CreateUEContext Request", "gives the downlink NAS COUNT used in the horizontal derivation", "gives the new KAMF an ngKSI of the same value and type", "gives the ngKSI of the new KAMF", "derives a new KgNB from the new KAMF and the uplink NAS COUNT 2^32-1", "gives the new KgNB as NH with the NCC value 0"] }]

/-- After a horizontal derivation, the request has keyAmfHDerivationInd and keyAmfChangeInd, and the downlink NAS COUNT that the derivation used. The ngKSI of the new KAMF has the value and the type of the old one, and is in the request. The AMF derives a new KgNB from the new KAMF and the uplink NAS COUNT 2^32-1, as A.9 says, and gives it as NH with an NCC of zero. -/
abbrev sourceAmfTellsADerivedKey : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfTellsADerivedKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it derives KAMF horizontally", true)], deed := "gives keyAmfHDerivationInd in the CreateUEContext Request", done := true }
  broken := { roles := ["AMF"], facts := [("it derives KAMF horizontally", true)], deed := "gives keyAmfHDerivationInd in the CreateUEContext Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfTellsADerivedKey.watch : Watch sourceAmfTellsADerivedKey where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfTellsADerivedKeyCases

def indicatorsNeedTheirReasonCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it derives KAMF horizontally"], deeds := ["gives keyAmfHDerivationInd in the CreateUEContext Request"] },
   { who := ["AMF"], no := ["it derives KAMF horizontally", "it has a pending context with a new KAMF"], deeds := ["gives keyAmfChangeInd in the CreateUEContext Request"] }]

/-- Without a horizontal derivation there is no keyAmfHDerivationInd, and with neither this nor a pending context no keyAmfChangeInd. -/
abbrev indicatorsNeedTheirReason : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase indicatorsNeedTheirReasonCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false)], deed := "gives keyAmfHDerivationInd in the CreateUEContext Request", done := false }
  broken := { roles := ["AMF"], facts := [("it derives KAMF horizontally", false)], deed := "gives keyAmfHDerivationInd in the CreateUEContext Request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatorsNeedTheirReason.watch : Watch indicatorsNeedTheirReason where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" indicatorsNeedTheirReasonCases

def sourceAmfCountsTheRequestCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["increments the downlink NAS COUNT by one after the CreateUEContext Request"] }]

/-- After it has sent this request, the source AMF adds one to the downlink NAS COUNT, in every case. -/
abbrev sourceAmfCountsTheRequest : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sourceAmfCountsTheRequestCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "increments the downlink NAS COUNT by one after the CreateUEContext Request", done := true }
  broken := { roles := ["AMF"], deed := "increments the downlink NAS COUNT by one after the CreateUEContext Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceAmfCountsTheRequest.watch : Watch sourceAmfCountsTheRequest where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" sourceAmfCountsTheRequestCases

def oldContextIsNotForwardedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives data or meta-data of an old 5G security context in the CreateUEContext Request"] }]

/-- The request holds nothing of an old 5G security context. -/
abbrev oldContextIsNotForwarded : Rule (SecurityStep "receives a NGAP HANDOVER REQUIRED as the source AMF") where
  sources := [⟨"33.501", "6.9.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldContextIsNotForwardedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "gives data or meta-data of an old 5G security context in the CreateUEContext Request", done := false }
  broken := { roles := ["AMF"], deed := "gives data or meta-data of an old 5G security context in the CreateUEContext Request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldContextIsNotForwarded.watch : Watch oldContextIsNotForwarded where read := onProtectedOccasion "receives a NGAP HANDOVER REQUIRED as the source AMF" oldContextIsNotForwardedCases

end FiveG.Security
