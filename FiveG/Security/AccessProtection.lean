import FiveG.Security.Packets

/-! The protection of RRC (33.501 6.5) and of user data (6.6): who decides it, how it is switched on, and how it is done in PDCP.
"The policy" is the UP security policy of the PDU session: for confidentiality and for integrity, it says that protection is required, preferred or not needed. Each rule is about one of the two at a time where its circumstances say so.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## RRC (33.501 6.5) -/

def rrcProtectionIsInPdcpCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it protects their integrity"], deeds := ["does so in the PDCP layer"] },
   { who := ["UE", "gNB"], so := ["it ciphers them"], deeds := ["does so in the PDCP layer"] }]

/-- Both the integrity protection and the ciphering of RRC are done by the PDCP layer, between the UE and the gNB. -/
abbrev rrcProtectionIsInPdcp : Rule (SecurityStep "protects RRC messages") where
  sources := [⟨"33.501", "6.5.1"⟩, ⟨"33.501", "6.5.2"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase rrcProtectionIsInPdcpCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it protects their integrity", true)], deed := "does so in the PDCP layer", done := true }
  broken := { roles := ["UE"], facts := [("it protects their integrity", true)], deed := "does so in the PDCP layer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcProtectionIsInPdcp.watch : Watch rrcProtectionIsInPdcp where read := onProtectedOccasion "protects RRC messages" rrcProtectionIsInPdcpCases

def nothingBelowPdcpHasIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], deeds := ["protects the integrity of a layer below PDCP"] }]

/-- No layer under PDCP gets integrity protection. -/
abbrev nothingBelowPdcpHasIntegrity : Rule (SecurityStep "protects RRC messages") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase nothingBelowPdcpHasIntegrityCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "protects the integrity of a layer below PDCP", done := false }
  broken := { roles := ["UE"], deed := "protects the integrity of a layer below PDCP", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingBelowPdcpHasIntegrity.watch : Watch nothingBelowPdcpHasIntegrity where read := onProtectedOccasion "protects RRC messages" nothingBelowPdcpHasIntegrityCases

def rrcReplayProtectionComesWithIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], no := ["the integrity algorithm is NIA0"], deeds := ["activates replay protection"] }]

/-- Replay protection is activated with it, unless the algorithm selected is NIA0. -/
abbrev rrcReplayProtectionComesWithIntegrity : Rule (SecurityStep "activates the integrity protection of RRC") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase rrcReplayProtectionComesWithIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the integrity algorithm is NIA0", false)], deed := "activates replay protection", done := true }
  broken := { roles := ["UE"], facts := [("the integrity algorithm is NIA0", false)], deed := "activates replay protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcReplayProtectionComesWithIntegrity.watch : Watch rrcReplayProtectionComesWithIntegrity where read := onProtectedOccasion "activates the integrity protection of RRC" rrcReplayProtectionComesWithIntegrityCases

def rrcCountIsAcceptedOnceCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["replay protection is activated"], deeds := ["accepts the message"] }]

/-- With replay protection, a given PDCP COUNT is accepted once for each AS security context. -/
abbrev rrcCountIsAcceptedOnce : Rule (SecurityStep "receives an RRC message whose PDCP COUNT it accepted before with the same AS security context") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase rrcCountIsAcceptedOnceCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("replay protection is activated", true)], deed := "accepts the message", done := false }
  broken := { roles := ["UE"], facts := [("replay protection is activated", true)], deed := "accepts the message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcCountIsAcceptedOnce.watch : Watch rrcCountIsAcceptedOnce where read := onProtectedOccasion "receives an RRC message whose PDCP COUNT it accepted before with the same AS security context" rrcCountIsAcceptedOnceCases

def rrcAlgorithmInputsAreSetCases : List SecurityCase :=
  [{ who := ["UE", "gNB"], so := ["it is for integrity"], deeds := ["sets KEY to KRRCint", "sets MESSAGE to the RRC message"] },
   { who := ["UE", "gNB"], so := ["it is for ciphering"], deeds := ["sets KEY to KRRCenc", "sets LENGTH to the length of the key stream required"] },
   { who := ["UE", "gNB"], deeds := ["sets BEARER to the 5-bit bearer identity", "sets DIRECTION to the direction of the transmission", "sets COUNT to the 32-bit PDCP COUNT of this bearer and direction", "runs the algorithm as Annex D specifies"] }]

/-- The inputs of the 128-bit algorithms of RRC: the key of 128 bits is KRRCint for integrity and KRRCenc for ciphering; BEARER is the identity of the bearer, on five bits; DIRECTION the direction, on one bit; COUNT the PDCP COUNT, on 32 bits, of this bearer and this direction. Integrity takes the RRC message as MESSAGE, ciphering the LENGTH of the key stream. Annex D says how they are run. -/
abbrev rrcAlgorithmInputsAreSet : Rule (SecurityStep "runs an integrity or ciphering algorithm on an RRC message") where
  sources := [⟨"33.501", "6.5.1"⟩, ⟨"33.501", "6.5.2"⟩]
  strength := .must
  actors := ["UE", "gNB"]
  applies x := x.inCase rrcAlgorithmInputsAreSetCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for integrity", true)], deed := "sets KEY to KRRCint", done := true }
  broken := { roles := ["UE"], facts := [("it is for integrity", true)], deed := "sets KEY to KRRCint", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcAlgorithmInputsAreSet.watch : Watch rrcAlgorithmInputsAreSet where read := onProtectedOccasion "runs an integrity or ciphering algorithm on an RRC message" rrcAlgorithmInputsAreSetCases

def rrcIntegrityIsCheckedCases : List SecurityCase :=
  [{ who := ["ME", "gNB"], deeds := ["checks the integrity of the message"] }]

/-- The ME and the gNB both check the integrity of RRC messages. -/
abbrev rrcIntegrityIsChecked : Rule (SecurityStep "receives an RRC message after the start of integrity protection") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .must
  actors := ["ME", "UE", "gNB"]
  applies x := x.inCase rrcIntegrityIsCheckedCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "checks the integrity of the message", done := true }
  broken := { roles := ["ME"], deed := "checks the integrity of the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcIntegrityIsChecked.watch : Watch rrcIntegrityIsChecked where read := onProtectedOccasion "receives an RRC message after the start of integrity protection" rrcIntegrityIsCheckedCases

def failedRrcMessageIsDiscardedCases : List SecurityCase :=
  [{ who := ["ME", "gNB"], so := ["integrity protection has started"], deeds := ["discards the message"] }]

/-- After the start of integrity protection, the ME and the gNB discard an RRC message whose MAC-I is wrong or absent. -/
abbrev failedRrcMessageIsDiscarded : Rule (SecurityStep "finds the MAC-I of a received RRC message faulty or missing") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .must
  actors := ["ME", "UE", "gNB"]
  applies x := x.inCase failedRrcMessageIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("integrity protection has started", true)], deed := "discards the message", done := true }
  broken := { roles := ["ME"], facts := [("integrity protection has started", true)], deed := "discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRrcMessageIsDiscarded.watch : Watch failedRrcMessageIsDiscarded where read := onProtectedOccasion "finds the MAC-I of a received RRC message faulty or missing" failedRrcMessageIsDiscardedCases

def ueMayRecoverFromAFailureCases : List SecurityCase :=
  [{ who := ["UE"], so := ["integrity protection has started"], deeds := ["triggers a recovery procedure of 38.331"] }]

/-- The UE may then start a recovery procedure of 38.331. -/
abbrev ueMayRecoverFromAFailure : Rule (SecurityStep "finds the MAC-I of a received RRC message faulty or missing") where
  sources := [⟨"33.501", "6.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayRecoverFromAFailureCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("integrity protection has started", true)], deed := "triggers a recovery procedure of 38.331", done := true }
  broken := { roles := ["UE"], facts := [("integrity protection has started", true)], deed := "triggers a recovery procedure of 38.331", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayRecoverFromAFailure.watch : Watch ueMayRecoverFromAFailure where read := onProtectedOccasion "finds the MAC-I of a received RRC message faulty or missing" ueMayRecoverFromAFailureCases

def capabilityTransferWaitsForSecurityCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["has activated AS security before by a successful AS SMC procedure"] }]

/-- The network should have activated the security of the access stratum, by a successful AS security mode command procedure, before it asks for the radio capabilities of the UE. -/
abbrev capabilityTransferWaitsForSecurity : Rule (SecurityStep "runs the RRC UE capability transfer procedure") where
  sources := [⟨"33.501", "6.5.3"⟩]
  strength := .should
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase capabilityTransferWaitsForSecurityCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "has activated AS security before by a successful AS SMC procedure", done := true }
  broken := { roles := ["NG-RAN"], deed := "has activated AS security before by a successful AS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityTransferWaitsForSecurity.watch : Watch capabilityTransferWaitsForSecurity where read := onProtectedOccasion "runs the RRC UE capability transfer procedure" capabilityTransferWaitsForSecurityCases

def earlyCapabilitiesAreNotKeptCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["the UE makes an unauthenticated emergency call", "the UE uses Control Plane CIoT optimisation"], deeds := ["stores the capabilities locally for later use", "sends the capabilities to another network entity"] }]

/-- Capabilities obtained before this activation are neither stored for later nor sent to another network entity, but for an emergency call without authentication and for a UE with Control Plane CIoT optimisation. -/
abbrev earlyCapabilitiesAreNotKept : Rule (SecurityStep "obtained the UE capabilities by RRC before AS security was activated") where
  sources := [⟨"33.501", "6.5.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase earlyCapabilitiesAreNotKeptCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the UE makes an unauthenticated emergency call", false), ("the UE uses Control Plane CIoT optimisation", false)], deed := "stores the capabilities locally for later use", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the UE makes an unauthenticated emergency call", false), ("the UE uses Control Plane CIoT optimisation", false)], deed := "stores the capabilities locally for later use", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyCapabilitiesAreNotKept.watch : Watch earlyCapabilitiesAreNotKept where read := onProtectedOccasion "obtained the UE capabilities by RRC before AS security was activated" earlyCapabilitiesAreNotKeptCases

def earlyCapabilitiesAreAskedAgainCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["the AS SMC procedure is successful"], no := ["the UE makes an unauthenticated emergency call", "the UE uses Control Plane CIoT optimisation"], deeds := ["runs the RRC UE capability transfer procedure again"] }]

/-- With the same two exceptions, the network runs the transfer again once an AS security mode command procedure has succeeded. -/
abbrev earlyCapabilitiesAreAskedAgain : Rule (SecurityStep "obtained the UE capabilities by RRC before AS security was activated") where
  sources := [⟨"33.501", "6.5.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase earlyCapabilitiesAreAskedAgainCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("the AS SMC procedure is successful", true), ("the UE makes an unauthenticated emergency call", false), ("the UE uses Control Plane CIoT optimisation", false)], deed := "runs the RRC UE capability transfer procedure again", done := true }
  broken := { roles := ["NG-RAN"], facts := [("the AS SMC procedure is successful", true), ("the UE makes an unauthenticated emergency call", false), ("the UE uses Control Plane CIoT optimisation", false)], deed := "runs the RRC UE capability transfer procedure again", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyCapabilitiesAreAskedAgain.watch : Watch earlyCapabilitiesAreAskedAgain where read := onProtectedOccasion "obtained the UE capabilities by RRC before AS security was activated" earlyCapabilitiesAreAskedAgainCases

/-! ## the UP security policy (33.501 6.6.1) -/

def smfGivesThePolicyCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["the PDU session is being established"], deeds := ["gives the UP security policy of the PDU session to the serving node"] },
   { who := ["SMF"], so := ["it is an N2 handover"], deeds := ["sends the UP security policy to the target node through the target AMF"] },
   { who := ["SMF"], so := ["it is a handover from EPS"], deeds := ["sends the UP security policy to the target node through the target AMF"] }]

/-- The SMF gives the ng-eNB or the gNB the UP security policy when the PDU session is established; in an N2 handover and in a handover from EPS, it sends it to the target node through the target AMF. -/
abbrev smfGivesThePolicy : Rule (SecurityStep "takes part in giving the user plane of a PDU session to an NG-RAN node") where
  sources := [⟨"33.501", "6.6.1"⟩, ⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfGivesThePolicyCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the PDU session is being established", true)], deed := "gives the UP security policy of the PDU session to the serving node", done := true }
  broken := { roles := ["SMF"], facts := [("the PDU session is being established", true)], deed := "gives the UP security policy of the PDU session to the serving node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfGivesThePolicy.watch : Watch smfGivesThePolicy where read := onProtectedOccasion "takes part in giving the user plane of a PDU session to an NG-RAN node" smfGivesThePolicyCases

def policySaysBothProtectionsCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["says whether UP confidentiality protection is activated for all the DRBs of the PDU session", "says whether UP integrity protection is activated for all the DRBs of the PDU session"] }]

/-- The policy says, for all the DRBs of the PDU session at once, whether confidentiality protection is to be activated and whether integrity protection is. -/
abbrev policySaysBothProtections : Rule (SecurityStep "writes the UP security policy of a PDU session") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase policySaysBothProtectionsCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "says whether UP confidentiality protection is activated for all the DRBs of the PDU session", done := true }
  broken := { roles := ["SMF"], deed := "says whether UP confidentiality protection is activated for all the DRBs of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policySaysBothProtections.watch : Watch policySaysBothProtections where read := onProtectedOccasion "writes the UP security policy of a PDU session" policySaysBothProtectionsCases

def ranFollowsThePolicyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it can activate the protection"], deeds := ["activates the protection of each DRB according to the policy", "uses RRC signalling for it"] },
   { who := ["NG-RAN"], so := ["the policy is Required"], no := ["it can activate the protection"], deeds := ["rejects the establishment of the UP resources of the PDU session", "indicates the reject cause to the SMF"] },
   { who := ["NG-RAN"], so := ["the policy is Not needed"], no := ["the policy is Required"], deeds := ["lets the establishment of the PDU session proceed"] }]

/-- The ng-eNB or the gNB activates the protection on each DRB as the policy says, by RRC signalling. If protection is required and it cannot activate it, it refuses the user plane resources of the PDU session and tells the SMF the cause. If protection is not needed, the establishment goes on. -/
abbrev ranFollowsThePolicy : Rule (SecurityStep "receives the UP security policy of a PDU session to set up") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranFollowsThePolicyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it can activate the protection", true)], deed := "activates the protection of each DRB according to the policy", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it can activate the protection", true)], deed := "activates the protection of each DRB according to the policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranFollowsThePolicy.watch : Watch ranFollowsThePolicy where read := onProtectedOccasion "receives the UP security policy of a PDU session to set up" ranFollowsThePolicyCases

def ranDoesNotOverruleThePolicyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["the policy is Required"], deeds := ["overrules the policy"] },
   { who := ["NG-RAN"], so := ["the policy is Not needed"], deeds := ["overrules the policy"] }]

/-- A policy that says required or not needed is not overruled by the node. -/
abbrev ranDoesNotOverruleThePolicy : Rule (SecurityStep "receives the UP security policy of a PDU session to set up") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranDoesNotOverruleThePolicyCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("the policy is Required", true)], deed := "overrules the policy", done := false }
  broken := { roles := ["NG-RAN"], facts := [("the policy is Required", true)], deed := "overrules the policy", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranDoesNotOverruleThePolicy.watch : Watch ranDoesNotOverruleThePolicy where read := onProtectedOccasion "receives the UP security policy of a PDU session to set up" ranDoesNotOverruleThePolicyCases

def ngEnbMayProtectIntegrityCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["the UE indicates that it supports integrity protection with an ng-eNB"], deeds := ["activates UP integrity protection"] }]

/-- An ng-eNB, the one that serves the UE or the target of a handover over Xn, over N2 or from EPS, can activate the integrity protection of user data with a UE that says that it supports it. -/
abbrev ngEnbMayProtectIntegrity : Rule (SecurityStep "decides on UP integrity protection with a UE that it serves or is to serve after a handover") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .may
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbMayProtectIntegrityCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("the UE indicates that it supports integrity protection with an ng-eNB", true)], deed := "activates UP integrity protection", done := true }
  broken := { roles := ["ng-eNB"], facts := [("the UE indicates that it supports integrity protection with an ng-eNB", true)], deed := "activates UP integrity protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbMayProtectIntegrity.watch : Watch ngEnbMayProtectIntegrity where read := onProtectedOccasion "decides on UP integrity protection with a UE that it serves or is to serve after a handover" ngEnbMayProtectIntegrityCases

def ngEnbNeedsTheIndicationCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["the UE indicates that it supports integrity protection with an ng-eNB"], deeds := ["activates UP integrity protection"] }]

/-- With any other UE it does not activate it. -/
abbrev ngEnbNeedsTheIndication : Rule (SecurityStep "decides on UP integrity protection with a UE that it serves or is to serve after a handover") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbNeedsTheIndicationCases
  demands x := x.done = false
  respected := { roles := ["ng-eNB"], facts := [("the UE indicates that it supports integrity protection with an ng-eNB", false)], deed := "activates UP integrity protection", done := false }
  broken := { roles := ["ng-eNB"], facts := [("the UE indicates that it supports integrity protection with an ng-eNB", false)], deed := "activates UP integrity protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbNeedsTheIndication.watch : Watch ngEnbNeedsTheIndication where read := onProtectedOccasion "decides on UP integrity protection with a UE that it serves or is to serve after a handover" ngEnbNeedsTheIndicationCases

def targetRejectsWhatItCannotProtectCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it is an Xn handover", "the policy is Required"], no := ["it can comply with the policy"], deeds := ["rejects the PDU session", "indicates the reject cause to the SMF"] },
   { who := ["NG-RAN"], so := ["it is an N2 handover"], no := ["it can comply with the policy"], deeds := ["rejects the PDU session", "indicates the reject cause to the SMF through the target AMF"] },
   { who := ["NG-RAN"], so := ["it is a handover from EPS"], no := ["it can comply with the integrity part of the policy"], deeds := ["rejects the DRBs", "indicates the reject cause to the source MME through the target AMF"] }]

/-- The target node refuses each PDU session whose policy it cannot comply with, and says why: over Xn when the policy is required, to the SMF; over N2, to the SMF through the target AMF. In a handover from EPS it refuses the DRBs whose integrity policy it cannot comply with, and the cause goes to the source MME through the target AMF. -/
abbrev targetRejectsWhatItCannotProtect : Rule (SecurityStep "is the target of a handover and has the UP security policy of a PDU session") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetRejectsWhatItCannotProtectCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it is an Xn handover", true), ("the policy is Required", true), ("it can comply with the policy", false)], deed := "rejects the PDU session", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it is an Xn handover", true), ("the policy is Required", true), ("it can comply with the policy", false)], deed := "rejects the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetRejectsWhatItCannotProtect.watch : Watch targetRejectsWhatItCannotProtect where read := onProtectedOccasion "is the target of a handover and has the UP security policy of a PDU session" targetRejectsWhatItCannotProtectCases

def targetFollowsThePolicyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["it is an Xn handover", "the PDU session is accepted"], deeds := ["activates UP confidentiality and integrity protection for each DRB according to the policy", "indicates the activation to the UE in the HANDOVER COMMAND sent by the source node"] },
   { who := ["NG-RAN"], so := ["it is an N2 handover", "the PDU session is accepted"], deeds := ["activates UP confidentiality and integrity protection for each DRB according to the policy"] },
   { who := ["NG-RAN"], so := ["it is a handover from EPS", "the DRBs are accepted"], deeds := ["activates UP integrity protection for each DRB according to the policy"] }]

/-- For what it accepts, the target node activates the protection on each DRB as the policy says; over Xn it also tells the UE so, in the HANDOVER COMMAND that the source node sends. In a handover from EPS this is stated for the integrity protection. -/
abbrev targetFollowsThePolicy : Rule (SecurityStep "is the target of a handover and has the UP security policy of a PDU session") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetFollowsThePolicyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("it is an Xn handover", true), ("the PDU session is accepted", true)], deed := "activates UP confidentiality and integrity protection for each DRB according to the policy", done := true }
  broken := { roles := ["NG-RAN"], facts := [("it is an Xn handover", true), ("the PDU session is accepted", true)], deed := "activates UP confidentiality and integrity protection for each DRB according to the policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetFollowsThePolicy.watch : Watch targetFollowsThePolicy where read := onProtectedOccasion "is the target of a handover and has the UP security policy of a PDU session" targetFollowsThePolicyCases

def ngEnbReadsTheEpsCapabilitiesCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it is a handover from EPS"], deeds := ["determines from the policy and from the bit EIA7 of the UE EPS security capabilities whether to activate UP integrity protection"] }]

/-- In a handover from EPS, the target ng-eNB decides on the integrity protection of user data from two things: the policy, and the bit EIA7 of the UE EPS security capabilities, which tells that the UE supports it. -/
abbrev ngEnbReadsTheEpsCapabilities : Rule (SecurityStep "is the target of a handover and has the UP security policy of a PDU session") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbReadsTheEpsCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it is a handover from EPS", true)], deed := "determines from the policy and from the bit EIA7 of the UE EPS security capabilities whether to activate UP integrity protection", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it is a handover from EPS", true)], deed := "determines from the policy and from the bit EIA7 of the UE EPS security capabilities whether to activate UP integrity protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbReadsTheEpsCapabilities.watch : Watch ngEnbReadsTheEpsCapabilities where read := onProtectedOccasion "is the target of a handover and has the UP security policy of a PDU session" ngEnbReadsTheEpsCapabilitiesCases

def ueActivatesWhatTheCommandEnablesCases : List SecurityCase :=
  [{ who := ["UE"], so := ["UP integrity protection is enabled"], deeds := ["generates or updates the UP integrity key", "activates UP integrity protection for the PDU session"] },
   { who := ["UE"], so := ["UP encryption is enabled"], deeds := ["generates or updates the UP encryption key", "activates UP encryption for the PDU session"] }]

/-- The UE makes or renews the key of each protection that the HANDOVER COMMAND enables for a PDU session at the target node, and activates this protection for that PDU session. -/
abbrev ueActivatesWhatTheCommandEnables : Rule (SecurityStep "receives a HANDOVER COMMAND that tells the protection of a PDU session at the target") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueActivatesWhatTheCommandEnablesCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("UP integrity protection is enabled", true)], deed := "generates or updates the UP integrity key", done := true }
  broken := { roles := ["UE"], facts := [("UP integrity protection is enabled", true)], deed := "generates or updates the UP integrity key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueActivatesWhatTheCommandEnables.watch : Watch ueActivatesWhatTheCommandEnables where read := onProtectedOccasion "receives a HANDOVER COMMAND that tells the protection of a PDU session at the target" ueActivatesWhatTheCommandEnablesCases

def targetReturnsThePolicyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["gives the SMF the UP security policy received from the source node", "gives the SMF the PDU session ID that goes with the policy"] }]

/-- In the path switch, the target node sends the SMF the policy that it got from the source node, with the identity of the PDU session. -/
abbrev targetReturnsThePolicy : Rule (SecurityStep "sends a NGAP PATH SWITCH REQUEST") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetReturnsThePolicyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "gives the SMF the UP security policy received from the source node", done := true }
  broken := { roles := ["NG-RAN"], deed := "gives the SMF the UP security policy received from the source node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetReturnsThePolicy.watch : Watch targetReturnsThePolicy where read := onProtectedOccasion "sends a NGAP PATH SWITCH REQUEST" targetReturnsThePolicyCases

def smfChecksThePolicyCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["verifies that it is the same as the policy that it has stored"] },
   { who := ["SMF"], so := ["it differs from the policy that the SMF has stored"], deeds := ["sends its stored policy of the PDU session to the target node in the Path-Switch Acknowledge message", "supports logging the event"] }]

/-- The SMF compares this policy with the one that it has stored. If they differ, it sends its own to the target node, in the acknowledgement of the path switch, and is able to log the event. -/
abbrev smfChecksThePolicy : Rule (SecurityStep "receives the UP security policy of a UE from the target node of an Xn handover") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfChecksThePolicyCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "verifies that it is the same as the policy that it has stored", done := true }
  broken := { roles := ["SMF"], deed := "verifies that it is the same as the policy that it has stored", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfChecksThePolicy.watch : Watch smfChecksThePolicy where read := onProtectedOccasion "receives the UP security policy of a UE from the target node of an Xn handover" smfChecksThePolicyCases

def smfMayRaiseAnAlarmCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["it differs from the policy that the SMF has stored"], deeds := ["takes additional measures such as an alarm"] }]

/-- It may do more about such a difference, for instance raise an alarm. -/
abbrev smfMayRaiseAnAlarm : Rule (SecurityStep "receives the UP security policy of a UE from the target node of an Xn handover") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfMayRaiseAnAlarmCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("it differs from the policy that the SMF has stored", true)], deed := "takes additional measures such as an alarm", done := true }
  broken := { roles := ["SMF"], facts := [("it differs from the policy that the SMF has stored", true)], deed := "takes additional measures such as an alarm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayRaiseAnAlarm.watch : Watch smfMayRaiseAnAlarm where read := onProtectedOccasion "receives the UP security policy of a UE from the target node of an Xn handover" smfMayRaiseAnAlarmCases

def targetTakesTheStoredPolicyCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["updates the UP security policy of the UE with the received one"] },
   { who := ["NG-RAN"], so := ["the UP protection in force differs from the received policy"], deeds := ["initiates an intra-cell handover with an RRC reconfiguration that activates or deactivates the UP protection as the policy says"] },
   { who := ["NG-RAN"], so := ["it also receives UE security capabilities"], deeds := ["initiates an intra-cell handover that gives the UE the selected algorithms and an NCC"] }]

/-- The target node replaces the policy of the UE by the one that it is sent. If the protection in force is not what this policy says, it starts an intra-cell handover, with an RRC reconfiguration of the DRBs that activates or deactivates the protection. If it was sent UE security capabilities as well, this handover gives the UE the algorithms selected and an NCC. -/
abbrev targetTakesTheStoredPolicy : Rule (SecurityStep "receives a UP security policy in the Path-Switch Acknowledge message") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetTakesTheStoredPolicyCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "updates the UP security policy of the UE with the received one", done := true }
  broken := { roles := ["NG-RAN"], deed := "updates the UP security policy of the UE with the received one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetTakesTheStoredPolicy.watch : Watch targetTakesTheStoredPolicy where read := onProtectedOccasion "receives a UP security policy in the Path-Switch Acknowledge message" targetTakesTheStoredPolicyCases

def newUserKeysAreUsedCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["derives new UP keys", "uses the new UP keys"] }]

/-- Both sides then derive new keys for user data and use them. -/
abbrev newUserKeysAreUsed : Rule (SecurityStep "goes through the intra-cell handover that follows a path switch with a policy and UE security capabilities") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase newUserKeysAreUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives new UP keys", done := true }
  broken := { roles := ["UE"], deed := "derives new UP keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newUserKeysAreUsed.watch : Watch newUserKeysAreUsed where read := onProtectedOccasion "goes through the intra-cell handover that follows a path switch with a policy and UE security capabilities" newUserKeysAreUsedCases

def amfCorrectsTheEpsCapabilitiesCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE EPS security capabilities of the source MME and of the UE differ", "the target ng-eNB may lack the sign that the UE supports UP integrity protection"], deeds := ["sends the ng-eNB the correct UE EPS security capabilities in an N2 CONTEXT MODIFICATION REQUEST"] }]

/-- If the UE EPS security capabilities of the source MME are not those that the UE gives in its registration, and the target ng-eNB may not know that the UE supports the integrity protection of user data, the AMF sends this ng-eNB the right ones in a UE CONTEXT MODIFICATION REQUEST. -/
abbrev amfCorrectsTheEpsCapabilities : Rule (SecurityStep "registers a UE after a handover from EPS") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfCorrectsTheEpsCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE EPS security capabilities of the source MME and of the UE differ", true), ("the target ng-eNB may lack the sign that the UE supports UP integrity protection", true)], deed := "sends the ng-eNB the correct UE EPS security capabilities in an N2 CONTEXT MODIFICATION REQUEST", done := true }
  broken := { roles := ["AMF"], facts := [("the UE EPS security capabilities of the source MME and of the UE differ", true), ("the target ng-eNB may lack the sign that the UE supports UP integrity protection", true)], deed := "sends the ng-eNB the correct UE EPS security capabilities in an N2 CONTEXT MODIFICATION REQUEST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfCorrectsTheEpsCapabilities.watch : Watch amfCorrectsTheEpsCapabilities where read := onProtectedOccasion "registers a UE after a handover from EPS" amfCorrectsTheEpsCapabilitiesCases

def ngEnbTakesTheCorrectionCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["takes the new UE EPS security capabilities into account"] }]

/-- The ng-eNB takes them into account. -/
abbrev ngEnbTakesTheCorrection : Rule (SecurityStep "receives corrected UE EPS security capabilities from the AMF") where
  sources := [⟨"33.501", "6.6.1"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbTakesTheCorrectionCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "takes the new UE EPS security capabilities into account", done := true }
  broken := { roles := ["ng-eNB"], deed := "takes the new UE EPS security capabilities into account", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbTakesTheCorrection.watch : Watch ngEnbTakesTheCorrection where read := onProtectedOccasion "receives corrected UE EPS security capabilities from the AMF" ngEnbTakesTheCorrectionCases

/-! ## switching on the protection of user data (33.501 6.6.2) -/

def protectionStartsWithTheBearersCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["activates UP protection as part of the DRB addition", "indicates for each DRB the activation of UP integrity protection and of ciphering according to the policy"] }]

/-- The protection of user data is activated when the DRBs are added, by the RRC reconfiguration that adds them: this message tells, for each DRB, whether integrity protection and ciphering are activated, as the policy says. -/
abbrev protectionStartsWithTheBearers : Rule (SecurityStep "adds DRBs for a UE by an RRC reconfiguration") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase protectionStartsWithTheBearersCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "activates UP protection as part of the DRB addition", done := true }
  broken := { roles := ["NG-RAN"], deed := "activates UP protection as part of the DRB addition", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionStartsWithTheBearers.watch : Watch protectionStartsWithTheBearers where read := onProtectedOccasion "adds DRBs for a UE by an RRC reconfiguration" protectionStartsWithTheBearersCases

def bearersWaitForRrcSecurityCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["RRC security has been activated by the AS SMC procedure"], deeds := ["sends the RRC reconfiguration that adds the DRBs"] }]

/-- No DRB is added before an AS security mode command procedure has activated the security of RRC. -/
abbrev bearersWaitForRrcSecurity : Rule (SecurityStep "adds DRBs for a UE by an RRC reconfiguration") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase bearersWaitForRrcSecurityCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("RRC security has been activated by the AS SMC procedure", false)], deed := "sends the RRC reconfiguration that adds the DRBs", done := false }
  broken := { roles := ["NG-RAN"], facts := [("RRC security has been activated by the AS SMC procedure", false)], deed := "sends the RRC reconfiguration that adds the DRBs", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersWaitForRrcSecurity.watch : Watch bearersWaitForRrcSecurity where read := onProtectedOccasion "adds DRBs for a UE by an RRC reconfiguration" bearersWaitForRrcSecurityCases

def ranStartsTheProtectionCases : List SecurityCase :=
  [{ who := ["NG-RAN"], so := ["UP integrity protection is activated for the DRBs"], no := ["it has KUPint"], deeds := ["generates KUPint"] },
   { who := ["NG-RAN"], so := ["UP integrity protection is activated for the DRBs"], deeds := ["starts UP integrity protection for these DRBs"] },
   { who := ["NG-RAN"], so := ["UP ciphering is activated for the DRBs"], no := ["it has KUPenc"], deeds := ["generates KUPenc"] },
   { who := ["NG-RAN"], so := ["UP ciphering is activated for the DRBs"], deeds := ["starts UP ciphering for these DRBs"] }]

/-- The ng-eNB or the gNB generates KUPint, if it has none, and starts integrity protection on the DRBs for which the message activates it; KUPenc and ciphering likewise. -/
abbrev ranStartsTheProtection : Rule (SecurityStep "has DRBs for which an RRC reconfiguration tells the protection") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranStartsTheProtectionCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], facts := [("UP integrity protection is activated for the DRBs", true), ("it has KUPint", false)], deed := "generates KUPint", done := true }
  broken := { roles := ["NG-RAN"], facts := [("UP integrity protection is activated for the DRBs", true), ("it has KUPint", false)], deed := "generates KUPint", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranStartsTheProtection.watch : Watch ranStartsTheProtection where read := onProtectedOccasion "has DRBs for which an RRC reconfiguration tells the protection" ranStartsTheProtectionCases

def ueStartsTheProtectionCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["verifies the RRC reconfiguration"] },
   { who := ["UE"], so := ["it verified the RRC reconfiguration successfully", "UP integrity protection is activated for the DRBs"], no := ["it has KUPint"], deeds := ["generates KUPint"] },
   { who := ["UE"], so := ["it verified the RRC reconfiguration successfully", "UP integrity protection is activated for the DRBs"], deeds := ["starts UP integrity protection for these DRBs"] },
   { who := ["UE"], so := ["it verified the RRC reconfiguration successfully", "UP ciphering is activated for the DRBs"], no := ["it has KUPenc"], deeds := ["generates KUPenc"] },
   { who := ["UE"], so := ["it verified the RRC reconfiguration successfully", "UP ciphering is activated for the DRBs"], deeds := ["starts UP ciphering for these DRBs"] },
   { who := ["UE"], so := ["it verified the RRC reconfiguration successfully"], deeds := ["sends the RRC Connection Reconfiguration Complete message"] }]

/-- The UE checks the message. If it is right, the UE does the same as the node, and answers with an RRC Connection Reconfiguration Complete. -/
abbrev ueStartsTheProtection : Rule (SecurityStep "has DRBs for which an RRC reconfiguration tells the protection") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsTheProtectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "verifies the RRC reconfiguration", done := true }
  broken := { roles := ["UE"], deed := "verifies the RRC reconfiguration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsTheProtection.watch : Watch ueStartsTheProtection where read := onProtectedOccasion "has DRBs for which an RRC reconfiguration tells the protection" ueStartsTheProtectionCases

def ueStartsNothingUnverifiedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it verified the RRC reconfiguration successfully"], deeds := ["starts UP integrity protection for these DRBs", "starts UP ciphering for these DRBs", "sends the RRC Connection Reconfiguration Complete message"] }]

/-- If the check fails, the UE neither starts a protection nor sends this answer. -/
abbrev ueStartsNothingUnverified : Rule (SecurityStep "has DRBs for which an RRC reconfiguration tells the protection") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsNothingUnverifiedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it verified the RRC reconfiguration successfully", false)], deed := "starts UP integrity protection for these DRBs", done := false }
  broken := { roles := ["UE"], facts := [("it verified the RRC reconfiguration successfully", false)], deed := "starts UP integrity protection for these DRBs", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsNothingUnverified.watch : Watch ueStartsNothingUnverified where read := onProtectedOccasion "has DRBs for which an RRC reconfiguration tells the protection" ueStartsNothingUnverifiedCases

def unprotectedBearersStayPlainCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], no := ["UP integrity protection is activated for the DRB"], deeds := ["protects the integrity of the traffic", "puts a MAC-I in the PDCP packet"] },
   { who := ["UE", "NG-RAN"], no := ["UP ciphering is activated for the DRB"], deeds := ["ciphers the traffic"] }]

/-- On a DRB without integrity protection activated, neither side protects the integrity of the traffic, nor puts a MAC-I in the PDCP packets. On a DRB without ciphering activated, neither side ciphers. -/
abbrev unprotectedBearersStayPlain : Rule (SecurityStep "sends user data on a DRB") where
  sources := [⟨"33.501", "6.6.2"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase unprotectedBearersStayPlainCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("UP integrity protection is activated for the DRB", false)], deed := "protects the integrity of the traffic", done := false }
  broken := { roles := ["UE"], facts := [("UP integrity protection is activated for the DRB", false)], deed := "protects the integrity of the traffic", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedBearersStayPlain.watch : Watch unprotectedBearersStayPlain where read := onProtectedOccasion "sends user data on a DRB" unprotectedBearersStayPlainCases

/-! ## how user data is protected (33.501 6.6.3 and 6.6.4) -/

def userDataIsProtectedInPdcpCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["it is confidentiality protection"], deeds := ["does so in the PDCP protocol"] },
   { who := ["UE", "NG-RAN"], so := ["it is integrity protection"], deeds := ["does so in the PDCP protocol"] }]

/-- PDCP does both the confidentiality protection and the integrity protection of user data. -/
abbrev userDataIsProtectedInPdcp : Rule (SecurityStep "protects user data between the UE and the NG-RAN") where
  sources := [⟨"33.501", "6.6.3"⟩, ⟨"33.501", "6.6.4.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase userDataIsProtectedInPdcpCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is confidentiality protection", true)], deed := "does so in the PDCP protocol", done := true }
  broken := { roles := ["UE"], facts := [("it is confidentiality protection", true)], deed := "does so in the PDCP protocol", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userDataIsProtectedInPdcp.watch : Watch userDataIsProtectedInPdcp where read := onProtectedOccasion "protects user data between the UE and the NG-RAN" userDataIsProtectedInPdcpCases

def userDataAlgorithmInputsAreSetCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["it is for ciphering"], deeds := ["sets KEY to KUPenc", "sets LENGTH to the length of the key stream required"] },
   { who := ["UE", "NG-RAN"], so := ["it is for integrity"], deeds := ["sets KEY to KUPint"] },
   { who := ["UE", "NG-RAN"], deeds := ["takes the message packet as input", "sets BEARER to the 5-bit identity assigned by 38.323", "sets DIRECTION to the direction of the transmission", "sets COUNT to the 32-bit PDCP COUNT of this bearer and direction"] }]

/-- The inputs of the 128-bit algorithms for user data: the packet; the key of 128 bits, KUPenc for ciphering and KUPint for integrity; BEARER the identity of 38.323, on five bits; DIRECTION, on one bit; COUNT the PDCP COUNT, on 32 bits, of this bearer and this direction; and for ciphering the LENGTH of the key stream. -/
abbrev userDataAlgorithmInputsAreSet : Rule (SecurityStep "runs an integrity or ciphering algorithm on user data") where
  sources := [⟨"33.501", "6.6.3"⟩, ⟨"33.501", "6.6.4.2"⟩, ⟨"33.501", "6.6.4.3"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase userDataAlgorithmInputsAreSetCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for ciphering", true)], deed := "sets KEY to KUPenc", done := true }
  broken := { roles := ["UE"], facts := [("it is for ciphering", true)], deed := "sets KEY to KUPenc", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userDataAlgorithmInputsAreSet.watch : Watch userDataAlgorithmInputsAreSet where read := onProtectedOccasion "runs an integrity or ciphering algorithm on user data" userDataAlgorithmInputsAreSetCases

def algorithmHasItsAnnexCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["it is for ciphering with a 128-NEA algorithm"], deeds := ["runs the algorithm as Annex D specifies"] },
   { who := ["UE", "NG-RAN"], so := ["it is for integrity"], no := ["the ng-eNB signalled a 128-EIA algorithm"], deeds := ["runs the algorithm as Annex D specifies"] },
   { who := ["UE", "ng-eNB"], so := ["it is for integrity", "the ng-eNB signalled a 128-EIA algorithm"], deeds := ["runs the algorithm as Annex B of 33.401 specifies"] }]

/-- Annex D says how the NEA and NIA algorithms are run. When the ng-eNB tells the UE a 128-EIA algorithm, it is Annex B of 33.401 for integrity. -/
abbrev algorithmHasItsAnnex : Rule (SecurityStep "runs an integrity or ciphering algorithm on user data") where
  sources := [⟨"33.501", "6.6.3"⟩, ⟨"33.501", "6.6.4.2"⟩, ⟨"33.501", "6.6.4.3"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase algorithmHasItsAnnexCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for ciphering with a 128-NEA algorithm", true)], deed := "runs the algorithm as Annex D specifies", done := true }
  broken := { roles := ["UE"], facts := [("it is for ciphering with a 128-NEA algorithm", true)], deed := "runs the algorithm as Annex D specifies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmHasItsAnnex.watch : Watch algorithmHasItsAnnex where read := onProtectedOccasion "runs an integrity or ciphering algorithm on user data" algorithmHasItsAnnexCases

def failedUserPacketIsDiscardedCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], so := ["integrity protection has started"], deeds := ["discards the PDU"] }]

/-- After the start of integrity protection, the UE, the gNB and the ng-eNB discard such a PDU. -/
abbrev failedUserPacketIsDiscarded : Rule (SecurityStep "receives a PDCP PDU of user data whose MAC-I is faulty or missing") where
  sources := [⟨"33.501", "6.6.4.2"⟩, ⟨"33.501", "6.6.4.3"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase failedUserPacketIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("integrity protection has started", true)], deed := "discards the PDU", done := true }
  broken := { roles := ["UE"], facts := [("integrity protection has started", true)], deed := "discards the PDU", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedUserPacketIsDiscarded.watch : Watch failedUserPacketIsDiscarded where read := onProtectedOccasion "receives a PDCP PDU of user data whose MAC-I is faulty or missing" failedUserPacketIsDiscardedCases

def ueSetsEia7Cases : List SecurityCase :=
  [{ who := ["UE"], so := ["it supports E-UTRA connected to the 5GC"], deeds := ["sets the bit EIA7 of the 5G UE Security Capability IE"] }]

/-- A UE that supports E-UTRA connected to the 5GC sets the bit EIA7 in its 5G UE security capability: it says so that it supports the integrity protection of user data with an ng-eNB. -/
abbrev ueSetsEia7 : Rule (SecurityStep "tells the network its security capabilities") where
  sources := [⟨"33.501", "6.6.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSetsEia7Cases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "sets the bit EIA7 of the 5G UE Security Capability IE", done := true }
  broken := { roles := ["UE"], facts := [("it supports E-UTRA connected to the 5GC", true)], deed := "sets the bit EIA7 of the 5G UE Security Capability IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSetsEia7.watch : Watch ueSetsEia7 where read := onProtectedOccasion "tells the network its security capabilities" ueSetsEia7Cases

def ngEnbUserKeyComesFromKgnbCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], deeds := ["derives the key as in A.7 of 33.401 with KeNB set to KgNB"] }]

/-- The UE and the ng-eNB, also as a master node, derive this key as A.7 of 33.401 says, with KgNB in the place of KeNB. -/
abbrev ngEnbUserKeyComesFromKgnb : Rule (SecurityStep "derives the UP integrity key between a UE and an ng-eNB") where
  sources := [⟨"33.501", "6.6.4.3"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase ngEnbUserKeyComesFromKgnbCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives the key as in A.7 of 33.401 with KeNB set to KgNB", done := true }
  broken := { roles := ["UE"], deed := "derives the key as in A.7 of 33.401 with KeNB set to KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbUserKeyComesFromKgnb.watch : Watch ngEnbUserKeyComesFromKgnb where read := onProtectedOccasion "derives the UP integrity key between a UE and an ng-eNB" ngEnbUserKeyComesFromKgnbCases

end FiveG.Security
