import FiveG.Security.Events

/-! Security of a handover between the 5G system and EPS over N26 (33.501 8.3 and 8.4). `KASME'` and `KAMF'` are the keys of a mapped context. The eNB is the radio node of EPS; the NG-RAN node is a gNB or an ng-eNB connected to the 5GC.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## handover from the 5G system to EPS: the network (33.501 8.3.2) -/

def ranAsksForTheHandoverCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["sends the AMF a Handover Required", "includes the identity of the UE in it"] }]

/-- The handover starts with a Handover Required, which names the UE. -/
abbrev ranAsksForTheHandover : Rule (SecurityStep "needs a handover of a UE to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranAsksForTheHandoverCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "sends the AMF a Handover Required", done := true }
  broken := { roles := ["NG-RAN"], deed := "sends the AMF a Handover Required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranAsksForTheHandover.watch : Watch ranAsksForTheHandover where read := onOccasion "needs a handover of a UE to EPS" ranAsksForTheHandoverCases

def amfPreparesAMappedContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["checks the access rights and the security capabilities of the UE first", "prepares a UE context with a mapped EPS security context for the target MME", "derives KASME' from KAMF and the current downlink 5G NAS COUNT as in 8.6.1", "increments its stored downlink 5G NAS COUNT by one after the derivation", "sets the EPS NAS COUNTs as in 8.6.1", "defines the eKSI of KASME' as in 8.6.1", "selects the stored EPS NAS algorithm identifiers for the target MME"] }]

/-- After a look at the access rights and the security capabilities of the UE, the AMF prepares a context with a mapped EPS part. Its KASME' comes from KAMF and the downlink NAS COUNT, which then goes up by one. -/
abbrev amfPreparesAMappedContext : Rule (SecurityStep "performs a handover to EPS as the source AMF") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPreparesAMappedContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "checks the access rights and the security capabilities of the UE first", done := true }
  broken := { roles := ["AMF"], deed := "checks the access rights and the security capabilities of the UE first", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPreparesAMappedContext.watch : Watch amfPreparesAMappedContext where read := onOccasion "performs a handover to EPS as the source AMF" amfPreparesAMappedContextCases

def amfPreparesTheRadioKeysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", "derives NH two times as in A.4 of 33.401", "gives the target MME the {NH, NCC=2} pair in the Forward Relocation Request"] }]

/-- The AMF derives the initial KeNB with the uplink NAS COUNT 2^32-1, which no message can have, and then NH twice, so that the pair that it gives the MME has the NCC 2. -/
abbrev amfPreparesTheRadioKeys : Rule (SecurityStep "performs a handover to EPS as the source AMF") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPreparesTheRadioKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", done := true }
  broken := { roles := ["AMF"], deed := "derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPreparesTheRadioKeys.watch : Watch amfPreparesTheRadioKeys where read := onOccasion "performs a handover to EPS as the source AMF" amfPreparesTheRadioKeysCases

def amfTransfersTheMappedContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["transfers KASME' and its eKSI in the Forward Relocation Request", "transfers the uplink and downlink EPS NAS COUNTs in the Forward Relocation Request", "transfers the UE EPS security capabilities in the Forward Relocation Request", "transfers the selected EPS NAS algorithm identifiers in the Forward Relocation Request"] }]

/-- The Forward Relocation Request carries the mapped context to the MME. -/
abbrev amfTransfersTheMappedContext : Rule (SecurityStep "performs a handover to EPS as the source AMF") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTransfersTheMappedContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "transfers KASME' and its eKSI in the Forward Relocation Request", done := true }
  broken := { roles := ["AMF"], deed := "transfers KASME' and its eKSI in the Forward Relocation Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTransfersTheMappedContext.watch : Watch amfTransfersTheMappedContext where read := onOccasion "performs a handover to EPS as the source AMF" amfTransfersTheMappedContextCases

def nrCapabilitiesMayGoAlongCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["transfers the UE NR security capabilities in the Forward Relocation Request"] }]

/-- It may carry the NR security capabilities too. -/
abbrev nrCapabilitiesMayGoAlong : Rule (SecurityStep "performs a handover to EPS as the source AMF") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase nrCapabilitiesMayGoAlongCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "transfers the UE NR security capabilities in the Forward Relocation Request", done := true }
  broken := { roles := ["AMF"], deed := "transfers the UE NR security capabilities in the Forward Relocation Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrCapabilitiesMayGoAlong.watch : Watch nrCapabilitiesMayGoAlong where read := onOccasion "performs a handover to EPS as the source AMF" nrCapabilitiesMayGoAlongCases

def mmeTakesTheMappedContextCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["derives KNASenc and KNASint from KASME' with the received EPS NAS algorithm identifiers as in A.7 of 33.401", "includes the {NH, NCC=2} pair in the S1 HANDOVER REQUEST", "includes the UE security capabilities with the received UE EPS security capabilities in the S1 HANDOVER REQUEST"] }]

/-- The MME derives its NAS keys from KASME' with the algorithms received, and gives the eNB the pair and the capabilities, those for EPS as the AMF sent them. -/
abbrev mmeTakesTheMappedContext : Rule (SecurityStep "receives a Forward Relocation Request from a source AMF") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeTakesTheMappedContextCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "derives KNASenc and KNASint from KASME' with the received EPS NAS algorithm identifiers as in A.7 of 33.401", done := true }
  broken := { roles := ["MME"], deed := "derives KNASenc and KNASint from KASME' with the received EPS NAS algorithm identifiers as in A.7 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeTakesTheMappedContext.watch : Watch mmeTakesTheMappedContext where read := onOccasion "receives a Forward Relocation Request from a source AMF" mmeTakesTheMappedContextCases

def enbSelectsForTheUeCases : List SecurityCase :=
  [{ who := ["eNB"], deeds := ["selects the AS security algorithms from the UE EPS security capabilities as in 33.401", "computes the KeNB to be used with the UE as in 33.401", "sends the selected AS security algorithms in the target to source transparent container of the S1 Handover Request Ack"] }]

/-- The eNB selects the AS algorithms from the EPS capabilities of the UE, computes KeNB, and returns the algorithms in the container for the source. -/
abbrev enbSelectsForTheUe : Rule (SecurityStep "receives an S1 HANDOVER REQUEST for a UE that comes from 5GS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["eNB"]
  applies x := x.inCase enbSelectsForTheUeCases
  demands x := x.done = true
  respected := { roles := ["eNB"], deed := "selects the AS security algorithms from the UE EPS security capabilities as in 33.401", done := true }
  broken := { roles := ["eNB"], deed := "selects the AS security algorithms from the UE EPS security capabilities as in 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enbSelectsForTheUe.watch : Watch enbSelectsForTheUe where read := onOccasion "receives an S1 HANDOVER REQUEST for a UE that comes from 5GS" enbSelectsForTheUeCases

def mmeReturnsTheContainerCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["includes the target to source transparent container in the Forward Relocation Response to the source AMF"] }]

/-- The MME passes the container on to the AMF. -/
abbrev mmeReturnsTheContainer : Rule (SecurityStep "has the answer of the target eNB for a UE that comes from 5GS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeReturnsTheContainerCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "includes the target to source transparent container in the Forward Relocation Response to the source AMF", done := true }
  broken := { roles := ["MME"], deed := "includes the target to source transparent container in the Forward Relocation Response to the source AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeReturnsTheContainer.watch : Watch mmeReturnsTheContainer where read := onOccasion "has the answer of the target eNB for a UE that comes from 5GS" mmeReturnsTheContainerCases

def commandTellsTheDownlinkCountCases : List SecurityCase :=
  [{ who := ["AMF", "NG-RAN"], deeds := ["includes the target to source transparent container in the Handover Command", "includes the 8 least significant bits of the downlink NAS COUNT used for KASME' in the Handover Command"] }]

/-- The command takes the container to the UE, by the AMF and the NG-RAN node, with the eight last bits of the downlink NAS COUNT behind KASME'. -/
abbrev commandTellsTheDownlinkCount : Rule (SecurityStep "commands a UE to hand over to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase commandTellsTheDownlinkCountCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "includes the target to source transparent container in the Handover Command", done := true }
  broken := { roles := ["AMF"], deed := "includes the target to source transparent container in the Handover Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandTellsTheDownlinkCount.watch : Watch commandTellsTheDownlinkCount where read := onOccasion "commands a UE to hand over to EPS" commandTellsTheDownlinkCountCases

/-! ## handover from the 5G system to EPS: the UE (33.501 8.3.2) -/

def ueEstimatesTheCountCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["estimates the downlink NAS COUNT from the received 8 bits and its stored downlink NAS COUNT", "ensures that the estimated downlink NAS COUNT is greater than the stored one"] }]

/-- The UE estimates the downlink NAS COUNT from the bits received and from its own, and makes sure that it is greater than its own. -/
abbrev ueEstimatesTheCount : Rule (SecurityStep "receives a Handover Command to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueEstimatesTheCountCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "estimates the downlink NAS COUNT from the received 8 bits and its stored downlink NAS COUNT", done := true }
  broken := { roles := ["UE"], deed := "estimates the downlink NAS COUNT from the received 8 bits and its stored downlink NAS COUNT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueEstimatesTheCount.watch : Watch ueEstimatesTheCount where read := onOccasion "receives a Handover Command to EPS" ueEstimatesTheCountCases

def ueDerivesTheMappedEpsKeysCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the estimated downlink NAS COUNT is greater than the stored one"], deeds := ["derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1", "sets the downlink NAS COUNT of the 5G NAS security context to the received value after the derivation", "defines the eKSI of KASME' as in 8.6.1", "derives KNASenc and KNASint with the EPS NAS algorithm identifiers stored in the ME", "sets the EPS NAS COUNTs as in 8.6.1"] }]

/-- With this value it derives KASME' as in 8.6.1, which is known by the eKSI of 8.6.1, and then sets its downlink NAS COUNT to it. Its NAS keys take the EPS algorithms that the AMF told earlier. -/
abbrev ueDerivesTheMappedEpsKeys : Rule (SecurityStep "receives a Handover Command to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesTheMappedEpsKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1", done := true }
  broken := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesTheMappedEpsKeys.watch : Watch ueDerivesTheMappedEpsKeys where read := onOccasion "receives a Handover Command to EPS" ueDerivesTheMappedEpsKeysCases

def oldCountGivesNoKeyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the estimated downlink NAS COUNT is greater than the stored one"], deeds := ["derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1"] }]

/-- A value that is not greater gives no mapped context. -/
abbrev oldCountGivesNoKey : Rule (SecurityStep "receives a Handover Command to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oldCountGivesNoKeyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", false)], deed := "derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1", done := false }
  broken := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", false)], deed := "derives KASME' from KAMF with the estimated downlink NAS COUNT as in 8.6.1", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldCountGivesNoKey.watch : Watch oldCountGivesNoKey where read := onOccasion "receives a Handover Command to EPS" oldCountGivesNoKeyCases

def ueDerivesTheLteRadioKeysCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the estimated downlink NAS COUNT is greater than the stored one"], deeds := ["derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", "derives the {NH, NCC=2} pair as in A.4 of 33.401", "derives the KeNB to be used as in A.5 of 33.401", "derives the RRC and UP keys from KeNB and the received AS EPS algorithm identifiers as in A.7 of 33.401"] }]

/-- The UE goes the same way as the AMF and the eNB: initial KeNB, the pair with NCC 2, the KeNB of the cell, and the RRC and UP keys for the algorithms of the eNB. -/
abbrev ueDerivesTheLteRadioKeys : Rule (SecurityStep "receives a Handover Command to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesTheLteRadioKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", done := true }
  broken := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "derives the initial KeNB from KASME' with the uplink NAS COUNT 2^32-1 as in A.3 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesTheLteRadioKeys.watch : Watch ueDerivesTheLteRadioKeys where read := onOccasion "receives a Handover Command to EPS" ueDerivesTheLteRadioKeysCases

def mappedEpsContextIsUsedAtOnceCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the estimated downlink NAS COUNT is greater than the stored one"], deeds := ["takes the new mapped EPS security context into use immediately for NAS and AS"] }]

/-- The mapped EPS context is in use at once, for NAS and for the radio. -/
abbrev mappedEpsContextIsUsedAtOnce : Rule (SecurityStep "receives a Handover Command to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedEpsContextIsUsedAtOnceCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "takes the new mapped EPS security context into use immediately for NAS and AS", done := true }
  broken := { roles := ["UE"], facts := [("the estimated downlink NAS COUNT is greater than the stored one", true)], deed := "takes the new mapped EPS security context into use immediately for NAS and AS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedEpsContextIsUsedAtOnce.watch : Watch mappedEpsContextIsUsedAtOnce where read := onOccasion "receives a Handover Command to EPS" mappedEpsContextIsUsedAtOnceCases

def epsHandoverEndsProtectedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the target eNB a Handover Complete", "ciphers the Handover Complete with the new mapped EPS security context", "protects the integrity of the Handover Complete with the new mapped EPS security context"] },
   { who := ["eNB"], deeds := ["notifies the target MME with a Handover Notify"] }]

/-- The UE ciphers its Handover Complete and protects its integrity with the mapped EPS context, and the eNB then notifies the MME. -/
abbrev epsHandoverEndsProtected : Rule (SecurityStep "completes a handover to EPS") where
  sources := [⟨"33.501", "8.3.2"⟩]
  strength := .must
  actors := ["UE", "eNB"]
  applies x := x.inCase epsHandoverEndsProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the target eNB a Handover Complete", done := true }
  broken := { roles := ["UE"], deed := "sends the target eNB a Handover Complete", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsHandoverEndsProtected.watch : Watch epsHandoverEndsProtected where read := onOccasion "completes a handover to EPS" epsHandoverEndsProtectedCases

/-! ## handover from EPS to the 5G system: the AMF (33.501 8.4.2) -/

def enbAsksForTheHandoverCases : List SecurityCase :=
  [{ who := ["eNB"], deeds := ["sends the source MME a Handover Required with the identity of the UE"] }]

/-- The handover starts with a Handover Required, which names the UE. -/
abbrev enbAsksForTheHandover : Rule (SecurityStep "needs a handover of a UE to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["eNB"]
  applies x := x.inCase enbAsksForTheHandoverCases
  demands x := x.done = true
  respected := { roles := ["eNB"], deed := "sends the source MME a Handover Required with the identity of the UE", done := true }
  broken := { roles := ["eNB"], deed := "sends the source MME a Handover Required with the identity of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enbAsksForTheHandover.watch : Watch enbAsksForTheHandover where read := onOccasion "needs a handover of a UE to 5GS" enbAsksForTheHandoverCases

def mmeTransfersItsContextCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["selects the target AMF and sends it a Forward Relocation Request", "includes KASME and the eKSI", "includes the UE EPS security capabilities", "includes the selected EPS NAS algorithm identifiers", "includes the uplink and downlink EPS NAS COUNTs", "includes the {NH, NCC} pair"] },
   { who := ["MME"], so := ["it has the UE NR security capabilities stored"], deeds := ["includes the UE NR security capabilities"] }]

/-- The MME selects the AMF and gives it the EPS security context of the UE; the NR capabilities go along if it has them. -/
abbrev mmeTransfersItsContext : Rule (SecurityStep "performs a handover to 5GS as the source MME") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeTransfersItsContextCases
  demands x := x.done = true
  respected := { roles := ["MME"], deed := "selects the target AMF and sends it a Forward Relocation Request", done := true }
  broken := { roles := ["MME"], deed := "selects the target AMF and sends it a Forward Relocation Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeTransfersItsContext.watch : Watch mmeTransfersItsContext where read := onOccasion "performs a handover to 5GS as the source MME" mmeTransfersItsContextCases

def amfMapsTheEpsContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["constructs a mapped 5G security context from the EPS security context", "derives KAMF' from KASME and NH as in 8.6.2", "derives KNASenc and KNASint from KAMF' with the selected 5G NAS algorithm identifiers as in A.8", "sets the uplink and downlink 5G NAS COUNTs as in 8.6.2", "takes the value of the ngKSI from the eKSI of KASME and sets its type to a mapped security context", "associates the mapped 5G security context with the ngKSI", "stores in the mapped 5G security context the EPS NAS algorithms that the source MME gave"] }]

/-- The AMF constructs a mapped 5G context. KAMF' comes from KASME and NH as in 8.6.2; the NAS keys take the selected algorithms; the NAS COUNTs are those of 8.6.2; the ngKSI has the value of the eKSI and the mapped type. The EPS algorithms are stored in it. -/
abbrev amfMapsTheEpsContext : Rule (SecurityStep "receives a Forward Relocation Request from a source MME") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfMapsTheEpsContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "constructs a mapped 5G security context from the EPS security context", done := true }
  broken := { roles := ["AMF"], deed := "constructs a mapped 5G security context from the EPS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMapsTheEpsContext.watch : Watch amfMapsTheEpsContext where read := onOccasion "receives a Forward Relocation Request from a source MME" amfMapsTheEpsContextCases

def amfSelectsFiveGAlgorithmsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it gives the UE 5G security capabilities"], deeds := ["selects the 5G NAS security algorithms of highest priority in its configured list"] }]

/-- From the 5G capabilities of the UE, the AMF selects the NAS algorithms that stand highest in its configured list. -/
abbrev amfSelectsFiveGAlgorithms : Rule (SecurityStep "receives a Forward Relocation Request from a source MME") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfSelectsFiveGAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it gives the UE 5G security capabilities", true)], deed := "selects the 5G NAS security algorithms of highest priority in its configured list", done := true }
  broken := { roles := ["AMF"], facts := [("it gives the UE 5G security capabilities", true)], deed := "selects the 5G NAS security algorithms of highest priority in its configured list", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSelectsFiveGAlgorithms.watch : Watch amfSelectsFiveGAlgorithms where read := onOccasion "receives a Forward Relocation Request from a source MME" amfSelectsFiveGAlgorithmsCases

def amfAssumesADefaultSetCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it gives the UE 5G security capabilities"], deeds := ["assumes that the UE supports NEA0, 128-NEA1 and 128-NEA2 for the ciphering of NAS, RRC and user data", "assumes that the UE supports 128-NIA1 and 128-NIA2 for the integrity of NAS, RRC and user data", "sets the UE 5G security capabilities in the mapped context to this default set"] }]

/-- Without these capabilities, the AMF takes it that the UE supports NEA0, 128-NEA1 and 128-NEA2 for ciphering and 128-NIA1 and 128-NIA2 for integrity, for NAS, RRC and user data, and writes this set in the context. -/
abbrev amfAssumesADefaultSet : Rule (SecurityStep "receives a Forward Relocation Request from a source MME") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAssumesADefaultSetCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it gives the UE 5G security capabilities", false)], deed := "assumes that the UE supports NEA0, 128-NEA1 and 128-NEA2 for the ciphering of NAS, RRC and user data", done := true }
  broken := { roles := ["AMF"], facts := [("it gives the UE 5G security capabilities", false)], deed := "assumes that the UE supports NEA0, 128-NEA1 and 128-NEA2 for the ciphering of NAS, RRC and user data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAssumesADefaultSet.watch : Watch amfAssumesADefaultSet where read := onOccasion "receives a Forward Relocation Request from a source MME" amfAssumesADefaultSetCases

def amfDerivesATemporaryKgnbCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sets the NCC to zero", "derives the temporary KgNB from KAMF' with the uplink NAS COUNT 2^32-1 as in A.9"] }]

/-- As in an N2 handover, the AMF sets the NCC to zero and derives a temporary KgNB from KAMF' with the uplink NAS COUNT 2^32-1. -/
abbrev amfDerivesATemporaryKgnb : Rule (SecurityStep "receives a Forward Relocation Request from a source MME") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDerivesATemporaryKgnbCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sets the NCC to zero", done := true }
  broken := { roles := ["AMF"], deed := "sets the NCC to zero", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDerivesATemporaryKgnb.watch : Watch amfDerivesATemporaryKgnb where read := onOccasion "receives a Forward Relocation Request from a source MME" amfDerivesATemporaryKgnbCases

def containerTellsTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["includes a NAS MAC", "includes the selected 5G NAS security algorithms", "includes the ngKSI of KAMF'", "includes the NCC of the NH used for KAMF'", "calculates the NAS MAC as in 6.9.2.3.3 with COUNT set to 2^32-1", "increments the downlink NAS COUNT by one after it"] }]

/-- The container tells the UE the NAS algorithms, the ngKSI, and the NCC of the NH behind KAMF'. Its NAS MAC is calculated as in 6.9.2.3.3, with the greatest COUNT. The downlink NAS COUNT then goes up by one. -/
abbrev containerTellsTheUe : Rule (SecurityStep "creates a NAS Container for a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase containerTellsTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "includes a NAS MAC", done := true }
  broken := { roles := ["AMF"], deed := "includes a NAS MAC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerTellsTheUe.watch : Watch containerTellsTheUe where read := onOccasion "creates a NAS Container for a handover from EPS" containerTellsTheUeCases

def requestGivesTheTemporaryKeyCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the target node the NAS Container", "gives the pair of NCC 0 and the temporary KgNB as NH", "includes the NSCI", "includes the UE security capabilities", "sets the NCC to one", "computes an NH as in A.10", "stores the {NCC=1, NH} pair"] }]

/-- The request gives the NG-RAN node the container, the temporary KgNB as NH with the NCC 0, the indicator of a new security context, and the capabilities. The AMF then computes the NH of the NCC 1 and stores the pair. -/
abbrev requestGivesTheTemporaryKey : Rule (SecurityStep "sends a Handover Request for a UE that comes from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase requestGivesTheTemporaryKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the target node the NAS Container", done := true }
  broken := { roles := ["AMF"], deed := "sends the target node the NAS Container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGivesTheTemporaryKey.watch : Watch requestGivesTheTemporaryKey where read := onOccasion "sends a Handover Request for a UE that comes from EPS" requestGivesTheTemporaryKeyCases

/-! ## handover from EPS to the 5G system: the radio network and the UE (33.501 8.4.2) -/

def targetDerivesItsKeysCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["selects the 5G AS security algorithms from the UE security capabilities", "computes KgNB as in A.11 from the received {NCC, NH} pair, the target PCI and its frequency", "associates the received NCC with KgNB"] },
   { who := ["gNB"], deeds := ["derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB as in A.8"] },
   { who := ["ng-eNB"], deeds := ["derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB as in A.7 of 33.401"] }]

/-- The NG-RAN node selects the AS algorithms from the capabilities, computes KgNB as in A.11 for its cell, ties the NCC to it, and derives the AS keys, a gNB as in A.8 and an ng-eNB as in LTE. -/
abbrev targetDerivesItsKeys : Rule (SecurityStep "receives a Handover Request for a UE that comes from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetDerivesItsKeysCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "selects the 5G AS security algorithms from the UE security capabilities", done := true }
  broken := { roles := ["NG-RAN"], deed := "selects the 5G AS security algorithms from the UE security capabilities", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetDerivesItsKeys.watch : Watch targetDerivesItsKeys where read := onOccasion "receives a Handover Request for a UE that comes from EPS" targetDerivesItsKeysCases

def targetAnswersWithAContainerCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["sends the target AMF a Handover Request Ack", "includes the selected 5G AS algorithms in the Target to Source Container", "includes the received NCC in the Target to Source Container", "includes the NAS Container in the Target to Source Container"] },
   { who := ["NG-RAN"], so := ["it holds the NSCI"], deeds := ["sets keySetChangeIndicator to true"] },
   { who := ["NG-RAN"], no := ["it holds the NSCI"], deeds := ["sets keySetChangeIndicator to false"] }]

/-- Its answer has the algorithms, the NCC and the NAS Container in the container for the source, and keySetChangeIndicator, true if the NSCI came and false if not. -/
abbrev targetAnswersWithAContainer : Rule (SecurityStep "receives a Handover Request for a UE that comes from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase targetAnswersWithAContainerCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "sends the target AMF a Handover Request Ack", done := true }
  broken := { roles := ["NG-RAN"], deed := "sends the target AMF a Handover Request Ack", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAnswersWithAContainer.watch : Watch targetAnswersWithAContainer where read := onOccasion "receives a Handover Request for a UE that comes from EPS" targetAnswersWithAContainerCases

def securityParametersReachTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the source MME the Forward Relocation Response with the Target to Source Container"] },
   { who := ["MME"], deeds := ["sends the source eNB the Handover Command"] },
   { who := ["eNB"], deeds := ["sends the UE the Handover Command with the security related parameters of the NAS Container"] }]

/-- The container goes back to the UE, by the AMF, the MME and the eNB, in the response to the relocation and in the handover command. -/
abbrev securityParametersReachTheUe : Rule (SecurityStep "passes on the answer of the target node for a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF", "MME", "eNB"]
  applies x := x.inCase securityParametersReachTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the source MME the Forward Relocation Response with the Target to Source Container", done := true }
  broken := { roles := ["AMF"], deed := "sends the source MME the Forward Relocation Response with the Target to Source Container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityParametersReachTheUe.watch : Watch securityParametersReachTheUe where read := onOccasion "passes on the answer of the target node for a handover from EPS" securityParametersReachTheUeCases

def ueMapsToFiveGCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KAMF' from KASME in the same way as the AMF", "derives the 5G NAS keys and KgNB in the same way as the AMF and the target node", "sets the selected EPS NAS security algorithms in the 5G security context to those used with the source MME", "associates the mapped 5G security context with the ngKSI of the NAS Container", "verifies the NAS MAC in the NAS Container"] }]

/-- The UE derives KAMF', the NAS keys and KgNB as the AMF and the node did. In the mapped context it notes the EPS algorithms used with the source MME, and the ngKSI of the container. It verifies the NAS MAC. -/
abbrev ueMapsToFiveG : Rule (SecurityStep "receives a Handover Command to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMapsToFiveGCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KAMF' from KASME in the same way as the AMF", done := true }
  broken := { roles := ["UE"], deed := "derives KAMF' from KASME in the same way as the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMapsToFiveG.watch : Watch ueMapsToFiveG where read := onOccasion "receives a Handover Command to 5GS" ueMapsToFiveGCases

def mappedContextBecomesCurrentCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the NAS MAC of the NAS Container is valid"], deeds := ["makes the mapped 5G security context the current one"] }]

/-- If the NAS MAC is right, the mapped 5G context becomes the current one. -/
abbrev mappedContextBecomesCurrent : Rule (SecurityStep "receives a Handover Command to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedContextBecomesCurrentCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", true)], deed := "makes the mapped 5G security context the current one", done := true }
  broken := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", true)], deed := "makes the mapped 5G security context the current one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedContextBecomesCurrent.watch : Watch mappedContextBecomesCurrent where read := onOccasion "receives a Handover Command to 5GS" mappedContextBecomesCurrentCases

def wrongMacAbortsTheHandoverCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the NAS MAC of the NAS Container is valid"], deeds := ["aborts the handover procedure", "continues to use the existing NAS and AS security contexts"] },
   { who := ["UE"], so := ["it has derived a new NAS security context"], no := ["the NAS MAC of the NAS Container is valid"], deeds := ["discards the new NAS security context"] }]

/-- If it is wrong, the UE aborts the handover, drops a new NAS security context, and goes on with the contexts that it had. -/
abbrev wrongMacAbortsTheHandover : Rule (SecurityStep "receives a Handover Command to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase wrongMacAbortsTheHandoverCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", false)], deed := "aborts the handover procedure", done := true }
  broken := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", false)], deed := "aborts the handover procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongMacAbortsTheHandover.watch : Watch wrongMacAbortsTheHandover where read := onOccasion "receives a Handover Command to 5GS" wrongMacAbortsTheHandoverCases

def wrongMacGivesNoContextCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the NAS MAC of the NAS Container is valid"], deeds := ["makes the mapped 5G security context the current one"] }]

/-- The mapped context then does not become the current one. -/
abbrev wrongMacGivesNoContext : Rule (SecurityStep "receives a Handover Command to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase wrongMacGivesNoContextCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", false)], deed := "makes the mapped 5G security context the current one", done := false }
  broken := { roles := ["UE"], facts := [("the NAS MAC of the NAS Container is valid", false)], deed := "makes the mapped 5G security context the current one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongMacGivesNoContext.watch : Watch wrongMacGivesNoContext where read := onOccasion "receives a Handover Command to 5GS" wrongMacGivesNoContextCases

def fiveGHandoverEndsProtectedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the target node a Handover Complete", "ciphers the Handover Complete with the AS keys of the current 5G security context", "protects the integrity of the Handover Complete with the AS keys of the current 5G security context"] },
   { who := ["NG-RAN"], deeds := ["notifies the target AMF with a Handover Notify"] }]

/-- The UE ciphers its Handover Complete and protects its integrity with the AS keys of the current 5G context, and the NG-RAN node then notifies the AMF. -/
abbrev fiveGHandoverEndsProtected : Rule (SecurityStep "completes a handover to 5GS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase fiveGHandoverEndsProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the target node a Handover Complete", done := true }
  broken := { roles := ["UE"], deed := "sends the target node a Handover Complete", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveGHandoverEndsProtected.watch : Watch fiveGHandoverEndsProtected where read := onOccasion "completes a handover to 5GS" fiveGHandoverEndsProtectedCases

/-! ## registration after a handover from EPS (33.501 8.4.2) -/

def ueNamesItsNativeContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the Registration Request with the mapped 5G security context over 3GPP access"] },
   { who := ["UE"], so := ["it has a native 5G security context from a previous visit to 5GS"], deeds := ["gives the 5G GUTI of its native context as an additional GUTI"] }]

/-- The UE protects this request with the mapped context. If it has a native one from an earlier visit, it gives its 5G-GUTI as additional GUTI. -/
abbrev ueNamesItsNativeContext : Rule (SecurityStep "sends the Registration Request that follows a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNamesItsNativeContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the Registration Request with the mapped 5G security context over 3GPP access", done := true }
  broken := { roles := ["UE"], deed := "protects the Registration Request with the mapped 5G security context over 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNamesItsNativeContext.watch : Watch ueNamesItsNativeContext where read := onOccasion "sends the Registration Request that follows a handover from EPS" ueNamesItsNativeContextCases

def amfFetchesTheNativeContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["validates the integrity of the Registration Request with the mapped security context"] },
   { who := ["AMF"], so := ["the integrity of the request is valid", "the request gives an additional GUTI"], deeds := ["sends the old AMF a context request with the additional GUTI", "indicates in the context request that the UE is validated", "retrieves the native security context by the 5G GUTI"] }]

/-- The AMF checks the request with the mapped context. If it is right, the AMF asks the old AMF for the native context of the additional GUTI, and says that the UE is validated. -/
abbrev amfFetchesTheNativeContext : Rule (SecurityStep "receives the Registration Request that follows a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfFetchesTheNativeContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "validates the integrity of the Registration Request with the mapped security context", done := true }
  broken := { roles := ["AMF"], deed := "validates the integrity of the Registration Request with the mapped security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFetchesTheNativeContext.watch : Watch amfFetchesTheNativeContext where read := onOccasion "receives the Registration Request that follows a handover from EPS" amfFetchesTheNativeContextCases

def unvalidatedUeIsNotVouchedForCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the integrity of the request is valid"], deeds := ["indicates in the context request that the UE is validated"] }]

/-- If it is wrong, the AMF does not tell anyone that the UE is validated. -/
abbrev unvalidatedUeIsNotVouchedFor : Rule (SecurityStep "receives the Registration Request that follows a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unvalidatedUeIsNotVouchedForCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the integrity of the request is valid", false)], deed := "indicates in the context request that the UE is validated", done := false }
  broken := { roles := ["AMF"], facts := [("the integrity of the request is valid", false)], deed := "indicates in the context request that the UE is validated", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unvalidatedUeIsNotVouchedFor.watch : Watch unvalidatedUeIsNotVouchedFor where read := onOccasion "receives the Registration Request that follows a handover from EPS" unvalidatedUeIsNotVouchedForCases

def nativeContextComesByCommandCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it has determined to activate the native security context"], deeds := ["performs a NAS SMC procedure"] }]

/-- An AMF that decides to activate the native context does so by a NAS SMC procedure. -/
abbrev nativeContextComesByCommand : Rule (SecurityStep "receives the Registration Request that follows a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nativeContextComesByCommandCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has determined to activate the native security context", true)], deed := "performs a NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], facts := [("it has determined to activate the native security context", true)], deed := "performs a NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextComesByCommand.watch : Watch nativeContextComesByCommand where read := onOccasion "receives the Registration Request that follows a handover from EPS" nativeContextComesByCommandCases

def withoutNativeContextAuthenticateCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the local operator policy asks for it"], no := ["a native 5G security context is available for the UE"], deeds := ["runs a primary authentication via the SEAF"] }]

/-- Without any native context, the AMF should have the UE authenticated by the SEAF, as the policy of the operator allows. -/
abbrev withoutNativeContextAuthenticate : Rule (SecurityStep "receives the Registration Request that follows a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase withoutNativeContextAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the local operator policy asks for it", true), ("a native 5G security context is available for the UE", false)], deed := "runs a primary authentication via the SEAF", done := true }
  broken := { roles := ["AMF"], facts := [("the local operator policy asks for it", true), ("a native 5G security context is available for the UE", false)], deed := "runs a primary authentication via the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withoutNativeContextAuthenticate.watch : Watch withoutNativeContextAuthenticate where read := onOccasion "receives the Registration Request that follows a handover from EPS" withoutNativeContextAuthenticateCases

def oldAmfTrustsTheValidationCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["skips the integrity check", "transfers the native 5G security context to the target AMF"] }]

/-- The old AMF leaves its own check out, and transfers the native context. -/
abbrev oldAmfTrustsTheValidation : Rule (SecurityStep "receives a context request with the indication that the UE is validated after a handover from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oldAmfTrustsTheValidationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "skips the integrity check", done := true }
  broken := { roles := ["AMF"], deed := "skips the integrity check", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldAmfTrustsTheValidation.watch : Watch oldAmfTrustsTheValidation where read := onOccasion "receives a context request with the indication that the UE is validated after a handover from EPS" oldAmfTrustsTheValidationCases

def failedHandoverDeletesTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["deletes the new mapped 5G security context"] }]

/-- After a handover that failed, the AMF deletes the new mapped context. -/
abbrev failedHandoverDeletesTheContext : Rule (SecurityStep "has a handover from EPS that is not completed with success") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase failedHandoverDeletesTheContextCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "deletes the new mapped 5G security context", done := true }
  broken := { roles := ["AMF"], deed := "deletes the new mapped 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedHandoverDeletesTheContext.watch : Watch failedHandoverDeletesTheContext where read := onOccasion "has a handover from EPS that is not completed with success" failedHandoverDeletesTheContextCases

def failedHandoverContextIsNotUsedCases : List SecurityCase :=
  [{ who := ["AMF", "UE"], deeds := ["uses the new mapped 5G security context afterwards"] }]

/-- Nobody uses this context later. -/
abbrev failedHandoverContextIsNotUsed : Rule (SecurityStep "has a handover from EPS that is not completed with success") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase failedHandoverContextIsNotUsedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "uses the new mapped 5G security context afterwards", done := false }
  broken := { roles := ["AMF"], deed := "uses the new mapped 5G security context afterwards", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedHandoverContextIsNotUsed.watch : Watch failedHandoverContextIsNotUsed where read := onOccasion "has a handover from EPS that is not completed with success" failedHandoverContextIsNotUsedCases

end FiveG.Security
