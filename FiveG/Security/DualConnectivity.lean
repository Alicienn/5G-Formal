import FiveG.Security.Events

/-! A UE served by two nodes of the radio network (33.501 6.10.1 to 6.10.3 and 6.10.5 to 6.10.7): the key KSN of the second node, its counter, its algorithms and its end.
`MN` is the master node and `SN` the secondary node; a node with one of these roles has its own as well, gNB or ng-eNB. `KNG-RAN` is the key of the master node, KgNB or KeNB.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the nodes of dual connectivity, and the addition of a secondary node (33.501 6.10.1 and 6.10.2.1) -/

def variantsHaveTheirNodesCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it is NGEN-DC"], deeds := ["is an ng-eNB"] },
   { who := ["SN"], so := ["it is NGEN-DC"], deeds := ["is a gNB"] },
   { who := ["MN"], so := ["it is NE-DC"], deeds := ["is a gNB"] },
   { who := ["SN"], so := ["it is NE-DC"], deeds := ["is an ng-eNB"] },
   { who := ["MN", "SN"], so := ["it is NR-DC"], deeds := ["is a gNB"] },
   { who := ["MN"], deeds := ["is connected to the 5GC"] },
   { who := ["SN"], deeds := ["is connected to the MN by the Xn interface"] }]

/-- Which node is the master and which the secondary in each of the three variants. The master is connected to the 5GC, and the secondary to the master over Xn. -/
abbrev variantsHaveTheirNodes : Rule (SecurityStep "serves a UE in dual connectivity with the 5GC") where
  sources := [⟨"33.501", "6.10.1.2"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase variantsHaveTheirNodesCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it is NGEN-DC", true)], deed := "is an ng-eNB", done := true }
  broken := { roles := ["MN"], facts := [("it is NGEN-DC", true)], deed := "is an ng-eNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def variantsHaveTheirNodes.watch : Watch variantsHaveTheirNodes where read := onOccasion "serves a UE in dual connectivity with the 5GC" variantsHaveTheirNodesCases

def ksnIsDerivedForTheSnCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it is the addition of the SN"], deeds := ["derives KSN as in 6.10.3.2", "gives KSN to the SN"] },
   { who := ["MN"], so := ["it is a modification that needs an update of KSN"], deeds := ["derives KSN as in 6.10.3.2", "gives KSN to the SN"] }]

/-- The master node derives KSN and gives it to the secondary node when it first moves radio bearers there, and when a modification calls for another KSN. -/
abbrev ksnIsDerivedForTheSn : Rule (SecurityStep "adds an SN for a UE or modifies one, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase ksnIsDerivedForTheSnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it is the addition of the SN", true)], deed := "derives KSN as in 6.10.3.2", done := true }
  broken := { roles := ["MN"], facts := [("it is the addition of the SN", true)], deed := "derives KSN as in 6.10.3.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnIsDerivedForTheSn.watch : Watch ksnIsDerivedForTheSn where read := onOccasion "adds an SN for a UE or modifies one, as the MN" ksnIsDerivedForTheSnCases

def eachCandidateHasItsKsnCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it configures a conditional PSCell addition or change", "there are several candidate SNs"], deeds := ["derives a different KSN for each candidate SN", "uses a different SN Counter for each candidate SN", "gives each candidate SN its KSN separately"] }]

/-- For a conditional change or addition of the PSCell with several candidate secondary nodes, each of them gets a KSN of its own, from another value of the SN Counter. -/
abbrev eachCandidateHasItsKsn : Rule (SecurityStep "adds an SN for a UE or modifies one, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase eachCandidateHasItsKsnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it configures a conditional PSCell addition or change", true), ("there are several candidate SNs", true)], deed := "derives a different KSN for each candidate SN", done := true }
  broken := { roles := ["MN"], facts := [("it configures a conditional PSCell addition or change", true), ("there are several candidate SNs", true)], deed := "derives a different KSN for each candidate SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachCandidateHasItsKsn.watch : Watch eachCandidateHasItsKsn where read := onOccasion "adds an SN for a UE or modifies one, as the MN" eachCandidateHasItsKsnCases

def snIsToldTheSecurityOfTheUeCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sends the SN an SN Addition/Modification Request over Xn-C", "gives the SN the UE security capabilities in the request"] }]

/-- The request goes to the secondary node over the control plane of Xn, to agree on resources, configuration and algorithms, with the security capabilities of the UE. -/
abbrev snIsToldTheSecurityOfTheUe : Rule (SecurityStep "adds an SN for a UE or modifies one, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩, ⟨"33.501", "6.10.3.3"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snIsToldTheSecurityOfTheUeCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sends the SN an SN Addition/Modification Request over Xn-C", done := true }
  broken := { roles := ["MN"], deed := "sends the SN an SN Addition/Modification Request over Xn-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snIsToldTheSecurityOfTheUe.watch : Watch snIsToldTheSecurityOfTheUe where read := onOccasion "adds an SN for a UE or modifies one, as the MN" snIsToldTheSecurityOfTheUeCases

def snIsToldTheUpPolicyCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["gives the SN the UP security policy received from the SMF"] }]

/-- The secondary node also gets the UP security policy, as the SMF gave it. -/
abbrev snIsToldTheUpPolicy : Rule (SecurityStep "adds an SN for a UE or modifies one, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snIsToldTheUpPolicyCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "gives the SN the UP security policy received from the SMF", done := true }
  broken := { roles := ["MN"], deed := "gives the SN the UP security policy received from the SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snIsToldTheUpPolicy.watch : Watch snIsToldTheUpPolicy where read := onOccasion "adds an SN for a UE or modifies one, as the MN" snIsToldTheUpPolicyCases

def requestMayTellTheUpDecisionCases : List SecurityCase :=
  [{ who := ["MN"], so := ["a PDU session is split between the MN and the SN"], deeds := ["gives the SN its decision on UP integrity protection and ciphering"] }]

/-- For a PDU session split between the two nodes, the request may hold what the master node decided on integrity protection and ciphering of user data. -/
abbrev requestMayTellTheUpDecision : Rule (SecurityStep "adds an SN for a UE or modifies one, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .may
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase requestMayTellTheUpDecisionCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("a PDU session is split between the MN and the SN", true)], deed := "gives the SN its decision on UP integrity protection and ciphering", done := true }
  broken := { roles := ["MN"], facts := [("a PDU session is split between the MN and the SN", true)], deed := "gives the SN its decision on UP integrity protection and ciphering", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayTellTheUpDecision.watch : Watch requestMayTellTheUpDecision where read := onOccasion "adds an SN for a UE or modifies one, as the MN" requestMayTellTheUpDecisionCases

def bearerIdentityIsNotUsedAgainCases : List SecurityCase :=
  [{ who := ["MN"], so := ["an unused radio bearer identity is left"], deeds := ["gives each new radio bearer an identity that was not used since the last change of KSN"] }]

/-- Each new radio bearer on the same secondary node gets an identity that was not in use since KSN last changed. -/
abbrev bearerIdentityIsNotUsedAgain : Rule (SecurityStep "adds further radio bearers to an SN that serves the UE already") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase bearerIdentityIsNotUsedAgainCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("an unused radio bearer identity is left", true)], deed := "gives each new radio bearer an identity that was not used since the last change of KSN", done := true }
  broken := { roles := ["MN"], facts := [("an unused radio bearer identity is left", true)], deed := "gives each new radio bearer an identity that was not used since the last change of KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerIdentityIsNotUsedAgain.watch : Watch bearerIdentityIsNotUsedAgain where read := onOccasion "adds further radio bearers to an SN that serves the UE already" bearerIdentityIsNotUsedAgainCases

def exhaustedIdentitiesBringANewKsnCases : List SecurityCase :=
  [{ who := ["MN"], no := ["an unused radio bearer identity is left"], deeds := ["increments the SN Counter", "computes a fresh KSN", "performs an SN Modification procedure that updates KSN"] }]

/-- With no unused identity left, the master node takes the next value of the SN Counter, computes a fresh KSN, and then updates KSN by an SN Modification. -/
abbrev exhaustedIdentitiesBringANewKsn : Rule (SecurityStep "adds further radio bearers to an SN that serves the UE already") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase exhaustedIdentitiesBringANewKsnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("an unused radio bearer identity is left", false)], deed := "increments the SN Counter", done := true }
  broken := { roles := ["MN"], facts := [("an unused radio bearer identity is left", false)], deed := "increments the SN Counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exhaustedIdentitiesBringANewKsn.watch : Watch exhaustedIdentitiesBringANewKsn where read := onOccasion "adds further radio bearers to an SN that serves the UE already" exhaustedIdentitiesBringANewKsnCases

def snSelectsTheAlgorithmsCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["selects the ciphering algorithm of highest priority in its list that the UE supports", "selects the integrity algorithm of highest priority in its list that the UE supports"] }]

/-- The secondary node selects, for ciphering and for integrity, the algorithm that is first in its own configured list among those that the UE supports. -/
abbrev snSelectsTheAlgorithms : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩, ⟨"33.501", "6.10.3.3"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snSelectsTheAlgorithmsCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "selects the ciphering algorithm of highest priority in its list that the UE supports", done := true }
  broken := { roles := ["SN"], deed := "selects the ciphering algorithm of highest priority in its list that the UE supports", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snSelectsTheAlgorithms.watch : Watch snSelectsTheAlgorithms where read := onOccasion "receives an SN Addition/Modification Request as the SN" snSelectsTheAlgorithmsCases

def snAllocatesResourcesCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["allocates the necessary resources"] }]

/-- The secondary node allocates the resources that are needed. -/
abbrev snAllocatesResources : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snAllocatesResourcesCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "allocates the necessary resources", done := true }
  broken := { roles := ["SN"], deed := "allocates the necessary resources", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snAllocatesResources.watch : Watch snAllocatesResources where read := onOccasion "receives an SN Addition/Modification Request as the SN" snAllocatesResourcesCases

def snComputesItsRrcKeysCases : List SecurityCase :=
  [{ who := ["SN"], so := ["a new KSN was given to it"], deeds := ["computes the needed RRC keys from KSN"] }]

/-- From a new KSN the secondary node computes the RRC keys that it needs. -/
abbrev snComputesItsRrcKeys : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snComputesItsRrcKeysCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("a new KSN was given to it", true)], deed := "computes the needed RRC keys from KSN", done := true }
  broken := { roles := ["SN"], facts := [("a new KSN was given to it", true)], deed := "computes the needed RRC keys from KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snComputesItsRrcKeys.watch : Watch snComputesItsRrcKeys where read := onOccasion "receives an SN Addition/Modification Request as the SN" snComputesItsRrcKeysCases

def snMayComputeItsUpKeysThenCases : List SecurityCase :=
  [{ who := ["SN"], so := ["a new KSN was given to it"], deeds := ["derives the UP keys at the same time as the RRC keys"] }]

/-- It may derive the UP keys on the same occasion. -/
abbrev snMayComputeItsUpKeysThen : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .may
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snMayComputeItsUpKeysThenCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("a new KSN was given to it", true)], deed := "derives the UP keys at the same time as the RRC keys", done := true }
  broken := { roles := ["SN"], facts := [("a new KSN was given to it", true)], deed := "derives the UP keys at the same time as the RRC keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snMayComputeItsUpKeysThen.watch : Watch snMayComputeItsUpKeysThen where read := onOccasion "receives an SN Addition/Modification Request as the SN" snMayComputeItsUpKeysThenCases

def snAppliesTheUpPolicyCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["activates the UP security policy as in 6.10.4"] }]

/-- The secondary node activates the UP security policy as 6.10.4 has it. -/
abbrev snAppliesTheUpPolicy : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snAppliesTheUpPolicyCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "activates the UP security policy as in 6.10.4", done := true }
  broken := { roles := ["SN"], deed := "activates the UP security policy as in 6.10.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snAppliesTheUpPolicy.watch : Watch snAppliesTheUpPolicy where read := onOccasion "receives an SN Addition/Modification Request as the SN" snAppliesTheUpPolicyCases

def snAnswersWithItsChoiceCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["sends the MN an SN Addition/Modification Request Acknowledge", "tells the availability of the requested resources in the answer", "gives the identifiers of the selected algorithms in the answer"] }]

/-- The answer to the master node tells that the resources are there, and which algorithms were selected for the bearers. -/
abbrev snAnswersWithItsChoice : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩, ⟨"33.501", "6.10.3.3"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snAnswersWithItsChoiceCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "sends the MN an SN Addition/Modification Request Acknowledge", done := true }
  broken := { roles := ["SN"], deed := "sends the MN an SN Addition/Modification Request Acknowledge", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snAnswersWithItsChoice.watch : Watch snAnswersWithItsChoice where read := onOccasion "receives an SN Addition/Modification Request as the SN" snAnswersWithItsChoiceCases

def snGivesTheUpIndicationsCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["gives the UP integrity protection and encryption indications in the answer"] }]

/-- The same answer holds the indications on integrity protection and encryption of user data. -/
abbrev snGivesTheUpIndications : Rule (SecurityStep "receives an SN Addition/Modification Request as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩, ⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snGivesTheUpIndicationsCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "gives the UP integrity protection and encryption indications in the answer", done := true }
  broken := { roles := ["SN"], deed := "gives the UP integrity protection and encryption indications in the answer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snGivesTheUpIndications.watch : Watch snGivesTheUpIndications where read := onOccasion "receives an SN Addition/Modification Request as the SN" snGivesTheUpIndicationsCases

def mnPassesTheChoiceToTheUeCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sends the UE an RRC Connection Reconfiguration Request that configures the new radio bearers for the SN", "gives the UE the algorithm identifiers received from the SN"] }]

/-- The master node then has the UE configure the new radio bearers, by an RRC reconfiguration that holds the algorithms selected by the secondary node. -/
abbrev mnPassesTheChoiceToTheUe : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩, ⟨"33.501", "6.10.3.3"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnPassesTheChoiceToTheUeCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sends the UE an RRC Connection Reconfiguration Request that configures the new radio bearers for the SN", done := true }
  broken := { roles := ["MN"], deed := "sends the UE an RRC Connection Reconfiguration Request that configures the new radio bearers for the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnPassesTheChoiceToTheUe.watch : Watch mnPassesTheChoiceToTheUe where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" mnPassesTheChoiceToTheUeCases

def mnForwardsTheUpIndicationsCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["gives the UE the UP integrity protection and encryption indications received from the SN"] }]

/-- The reconfiguration holds the indications on user data that the secondary node gave. -/
abbrev mnForwardsTheUpIndications : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnForwardsTheUpIndicationsCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "gives the UE the UP integrity protection and encryption indications received from the SN", done := true }
  broken := { roles := ["MN"], deed := "gives the UE the UP integrity protection and encryption indications received from the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnForwardsTheUpIndications.watch : Watch mnForwardsTheUpIndications where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" mnForwardsTheUpIndicationsCases

def counterTellsANewKsnCases : List SecurityCase :=
  [{ who := ["MN"], so := ["a new KSN is needed"], deeds := ["includes the SN Counter"] }]

/-- The SN Counter in the reconfiguration tells the UE that it needs a new KSN. -/
abbrev counterTellsANewKsn : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase counterTellsANewKsnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("a new KSN is needed", true)], deed := "includes the SN Counter", done := true }
  broken := { roles := ["MN"], facts := [("a new KSN is needed", true)], deed := "includes the SN Counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterTellsANewKsn.watch : Watch counterTellsANewKsn where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" counterTellsANewKsnCases

def noCounterWithoutANewKsnCases : List SecurityCase :=
  [{ who := ["MN"], no := ["a new KSN is needed"], deeds := ["includes the SN Counter"] }]

/-- Since the SN Counter stands for the need of a new KSN, the master node leaves it out when none is needed. -/
abbrev noCounterWithoutANewKsn : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase noCounterWithoutANewKsnCases
  demands x := x.done = false
  respected := { roles := ["MN"], facts := [("a new KSN is needed", false)], deed := "includes the SN Counter", done := false }
  broken := { roles := ["MN"], facts := [("a new KSN is needed", false)], deed := "includes the SN Counter", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCounterWithoutANewKsn.watch : Watch noCounterWithoutANewKsn where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" noCounterWithoutANewKsnCases

def configurationsOfAnSnShareTheCounterCases : List SecurityCase :=
  [{ who := ["MN"], so := ["the SN sent several candidate PSCell configurations"], deeds := ["tells the UE that all these configurations go with the same SN Counter value"] }]

/-- When one secondary node sent several candidate configurations of the PSCell, the UE is told that one value of the SN Counter goes with all of them. -/
abbrev configurationsOfAnSnShareTheCounter : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase configurationsOfAnSnShareTheCounterCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the SN sent several candidate PSCell configurations", true)], deed := "tells the UE that all these configurations go with the same SN Counter value", done := true }
  broken := { roles := ["MN"], facts := [("the SN sent several candidate PSCell configurations", true)], deed := "tells the UE that all these configurations go with the same SN Counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configurationsOfAnSnShareTheCounter.watch : Watch configurationsOfAnSnShareTheCounter where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" configurationsOfAnSnShareTheCounterCases

def rrcSecurityPrecedesTheSnCases : List SecurityCase :=
  [{ who := ["MN"], no := ["it has activated the RRC security with the UE"], deeds := ["performs the AS SMC procedure before it sends the RRC Connection Reconfiguration Request"] }]

/-- Without active RRC security, the master node first runs the AS SMC procedure and only then sends the reconfiguration. -/
abbrev rrcSecurityPrecedesTheSn : Rule (SecurityStep "receives an SN Addition/Modification Request Acknowledge as the MN") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase rrcSecurityPrecedesTheSnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it has activated the RRC security with the UE", false)], deed := "performs the AS SMC procedure before it sends the RRC Connection Reconfiguration Request", done := true }
  broken := { roles := ["MN"], facts := [("it has activated the RRC security with the UE", false)], deed := "performs the AS SMC procedure before it sends the RRC Connection Reconfiguration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rrcSecurityPrecedesTheSn.watch : Watch rrcSecurityPrecedesTheSn where read := onOccasion "receives an SN Addition/Modification Request Acknowledge as the MN" rrcSecurityPrecedesTheSnCases

def ueVerifiesTheReconfigurationCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["validates the integrity of the request before it accepts it"] }]

/-- The UE checks the integrity of the reconfiguration before it accepts it. -/
abbrev ueVerifiesTheReconfiguration : Rule (SecurityStep "receives an RRC Connection Reconfiguration Request about an SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheReconfigurationCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "validates the integrity of the request before it accepts it", done := true }
  broken := { roles := ["UE"], deed := "validates the integrity of the request before it accepts it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheReconfiguration.watch : Watch ueVerifiesTheReconfiguration where read := onOccasion "receives an RRC Connection Reconfiguration Request about an SN" ueVerifiesTheReconfigurationCases

def tamperedReconfigurationIsRefusedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the integrity of the request is valid"], deeds := ["accepts the request"] }]

/-- A reconfiguration whose integrity check fails is not accepted. -/
abbrev tamperedReconfigurationIsRefused : Rule (SecurityStep "receives an RRC Connection Reconfiguration Request about an SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tamperedReconfigurationIsRefusedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the integrity of the request is valid", false)], deed := "accepts the request", done := false }
  broken := { roles := ["UE"], facts := [("the integrity of the request is valid", false)], deed := "accepts the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tamperedReconfigurationIsRefused.watch : Watch tamperedReconfigurationIsRefused where read := onOccasion "receives an RRC Connection Reconfiguration Request about an SN" tamperedReconfigurationIsRefusedCases

def ueComputesTheKsnOfTheCounterCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the integrity of the request is valid", "it includes an SN Counter"], deeds := ["computes KSN for the SN as in A.16"] }]

/-- The UE that finds an SN Counter in the reconfiguration computes KSN from it, as A.16 says. -/
abbrev ueComputesTheKsnOfTheCounter : Rule (SecurityStep "receives an RRC Connection Reconfiguration Request about an SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.2.2.2"⟩, ⟨"33.501", "6.10.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueComputesTheKsnOfTheCounterCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the integrity of the request is valid", true), ("it includes an SN Counter", true)], deed := "computes KSN for the SN as in A.16", done := true }
  broken := { roles := ["UE"], facts := [("the integrity of the request is valid", true), ("it includes an SN Counter", true)], deed := "computes KSN for the SN as in A.16", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueComputesTheKsnOfTheCounter.watch : Watch ueComputesTheKsnOfTheCounter where read := onOccasion "receives an RRC Connection Reconfiguration Request about an SN" ueComputesTheKsnOfTheCounterCases

def ueProtectsItsSnTrafficCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the integrity of the request is valid"], no := ["it configures SCPAC"], deeds := ["computes the needed RRC and UP keys", "activates the RRC and UP protection with the SN as the indications say", "uses the indicated algorithms for the radio bearers whose PDCP ends at the SN", "sends the MN an RRC Reconfiguration Complete"] }]

/-- The UE computes the RRC and UP keys that it needs, activates the protection that the indications tell for each bearer, with the indicated algorithms, by the scheme of 6.6.2, and confirms to the master node. -/
abbrev ueProtectsItsSnTraffic : Rule (SecurityStep "receives an RRC Connection Reconfiguration Request about an SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.3.3"⟩, ⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueProtectsItsSnTrafficCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the integrity of the request is valid", true), ("it configures SCPAC", false)], deed := "computes the needed RRC and UP keys", done := true }
  broken := { roles := ["UE"], facts := [("the integrity of the request is valid", true), ("it configures SCPAC", false)], deed := "computes the needed RRC and UP keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueProtectsItsSnTraffic.watch : Watch ueProtectsItsSnTraffic where read := onOccasion "receives an RRC Connection Reconfiguration Request about an SN" ueProtectsItsSnTrafficCases

def mnInformsTheSnCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sends the SN an SN Reconfiguration Complete over Xn-C"] }]

/-- The master node tells the secondary node over Xn how the configuration went. -/
abbrev mnInformsTheSn : Rule (SecurityStep "receives an RRC Reconfiguration Complete about an SN as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnInformsTheSnCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sends the SN an SN Reconfiguration Complete over Xn-C", done := true }
  broken := { roles := ["MN"], deed := "sends the SN an SN Reconfiguration Complete over Xn-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnInformsTheSn.watch : Watch mnInformsTheSn where read := onOccasion "receives an RRC Reconfiguration Complete about an SN as the MN" mnInformsTheSnCases

def snMayActivateAtTheCompletionCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["activates encryption, decryption and integrity protection with the UE"] }]

/-- At this message the secondary node may activate the protection with the UE. -/
abbrev snMayActivateAtTheCompletion : Rule (SecurityStep "receives an SN Reconfiguration Complete as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .may
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snMayActivateAtTheCompletionCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "activates encryption, decryption and integrity protection with the UE", done := true }
  broken := { roles := ["SN"], deed := "activates encryption, decryption and integrity protection with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snMayActivateAtTheCompletion.watch : Watch snMayActivateAtTheCompletion where read := onOccasion "receives an SN Reconfiguration Complete as the SN" snMayActivateAtTheCompletionCases

def snActivatesAtTheRandomAccessCases : List SecurityCase :=
  [{ who := ["SN"], no := ["it has already activated the protection with the UE"], deeds := ["activates encryption, decryption and integrity protection with the UE"] }]

/-- If it has not done so before, the secondary node activates the protection when the UE arrives by random access. -/
abbrev snActivatesAtTheRandomAccess : Rule (SecurityStep "receives a Random Access request from the UE as the SN") where
  sources := [⟨"33.501", "6.10.2.1"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snActivatesAtTheRandomAccessCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it has already activated the protection with the UE", false)], deed := "activates encryption, decryption and integrity protection with the UE", done := true }
  broken := { roles := ["SN"], facts := [("it has already activated the protection with the UE", false)], deed := "activates encryption, decryption and integrity protection with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snActivatesAtTheRandomAccess.watch : Watch snActivatesAtTheRandomAccess where read := onOccasion "receives a Random Access request from the UE as the SN" snActivatesAtTheRandomAccessCases

/-! ## update and deletion of KSN (33.501 6.10.2.2 and 6.10.2.3) -/

def snAsksForAKeyUpdateCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["requests the MN over Xn-C to update KSN", "sends the MN an SN Modification Required with the KSN key update indication"] }]

/-- The secondary node asks the master node over Xn for another KSN before a PDCP COUNT of its bearers wraps around, by the SN Modification that involves the master node. -/
abbrev snAsksForAKeyUpdate : Rule (SecurityStep "has an uplink or downlink PDCP COUNT about to wrap around on an SCG DRB or the SCG SRB") where
  sources := [⟨"33.501", "6.10.2.2.1"⟩, ⟨"33.501", "6.10.2.2.3"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snAsksForAKeyUpdateCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "requests the MN over Xn-C to update KSN", done := true }
  broken := { roles := ["SN"], deed := "requests the MN over Xn-C to update KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snAsksForAKeyUpdate.watch : Watch snAsksForAKeyUpdate where read := onOccasion "has an uplink or downlink PDCP COUNT about to wrap around on an SCG DRB or the SCG SRB" snAsksForAKeyUpdateCases

def ksnFollowsTheKeyOfTheMnCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["updates each KSN associated with this 5G AS security context"] }]

/-- A master node that re-keys its own AS key updates every KSN that goes with the same security context. -/
abbrev ksnFollowsTheKeyOfTheMn : Rule (SecurityStep "re-keys the active AS key of a 5G AS security context as the MN") where
  sources := [⟨"33.501", "6.10.2.2.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase ksnFollowsTheKeyOfTheMnCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "updates each KSN associated with this 5G AS security context", done := true }
  broken := { roles := ["MN"], deed := "updates each KSN associated with this 5G AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnFollowsTheKeyOfTheMn.watch : Watch ksnFollowsTheKeyOfTheMn where read := onOccasion "re-keys the active AS key of a 5G AS security context as the MN" ksnFollowsTheKeyOfTheMnCases

def freshKsnRenewsTheKeysCases : List SecurityCase :=
  [{ who := ["UE", "SN"], deeds := ["computes the RRC and UP keys again from the fresh KSN"] }]

/-- With a fresh KSN, the UE and the secondary node compute their RRC and UP keys again. -/
abbrev freshKsnRenewsTheKeys : Rule (SecurityStep "starts to use a fresh KSN") where
  sources := [⟨"33.501", "6.10.2.2.1"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase freshKsnRenewsTheKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes the RRC and UP keys again from the fresh KSN", done := true }
  broken := { roles := ["UE"], deed := "computes the RRC and UP keys again from the fresh KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshKsnRenewsTheKeys.watch : Watch freshKsnRenewsTheKeys where read := onOccasion "starts to use a fresh KSN" freshKsnRenewsTheKeysCases

def mnMayUpdateKsnCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["updates KSN for a reason of its own"] }]

/-- The master node may update KSN for whatever reason. -/
abbrev mnMayUpdateKsn : Rule (SecurityStep "has given a KSN to an SN") where
  sources := [⟨"33.501", "6.10.2.2.2"⟩]
  strength := .may
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnMayUpdateKsnCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "updates KSN for a reason of its own", done := true }
  broken := { roles := ["MN"], deed := "updates KSN for a reason of its own", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnMayUpdateKsn.watch : Watch mnMayUpdateKsn where read := onOccasion "has given a KSN to an SN" mnMayUpdateKsnCases

def mnUpdateReachesBothSidesCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["gives the SN the fresh KSN by an SN modification procedure as in 6.10.2.1", "gives the UE the SN Counter used for KSN in an integrity protected RRC Connection Reconfiguration"] }]

/-- The fresh KSN goes to the secondary node by an SN modification, and the value of the SN Counter behind it goes to the UE in a reconfiguration whose integrity is protected. -/
abbrev mnUpdateReachesBothSides : Rule (SecurityStep "has decided to update KSN") where
  sources := [⟨"33.501", "6.10.2.2.2"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnUpdateReachesBothSidesCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "gives the SN the fresh KSN by an SN modification procedure as in 6.10.2.1", done := true }
  broken := { roles := ["MN"], deed := "gives the SN the fresh KSN by an SN modification procedure as in 6.10.2.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnUpdateReachesBothSides.watch : Watch mnUpdateReachesBothSides where read := onOccasion "has decided to update KSN" mnUpdateReachesBothSidesCases

def mnAnswersTheKeyUpdateCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["derives a fresh KSN", "sends the SN the derived KSN in an SN Modification Request", "continues as in 6.10.2.1"] }]

/-- When the secondary node asks for it, the master node derives a fresh KSN, sends it in the SN Modification Request, and goes on as in 6.10.2.1. -/
abbrev mnAnswersTheKeyUpdate : Rule (SecurityStep "receives the KSN key update indication from the SN") where
  sources := [⟨"33.501", "6.10.2.2.3"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnAnswersTheKeyUpdateCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "derives a fresh KSN", done := true }
  broken := { roles := ["MN"], deed := "derives a fresh KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnAnswersTheKeyUpdate.watch : Watch mnAnswersTheKeyUpdate where read := onOccasion "receives the KSN key update indication from the SN" mnAnswersTheKeyUpdateCases

def snKeysAreDeletedCases : List SecurityCase :=
  [{ who := ["UE", "SN"], deeds := ["deletes the RRC and UP keys of the SN"] },
   { who := ["UE", "SN"], no := ["KSN was deleted earlier"], deeds := ["deletes KSN"] }]

/-- When the secondary node is released or changed, it and the UE delete the RRC and UP keys that they share, and KSN too if it is still there. -/
abbrev snKeysAreDeleted : Rule (SecurityStep "sees the last radio bearer on the SN released or moved away from the SN") where
  sources := [⟨"33.501", "6.10.2.3"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase snKeysAreDeletedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes the RRC and UP keys of the SN", done := true }
  broken := { roles := ["UE"], deed := "deletes the RRC and UP keys of the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snKeysAreDeleted.watch : Watch snKeysAreDeleted where read := onOccasion "sees the last radio bearer on the SN released or moved away from the SN" snKeysAreDeletedCases

/-! ## the SN Counter (33.501 6.10.3.1) -/

def mnKeepsTheSnCounterCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["has a 16-bit SN Counter in its AS security context", "keeps the value of the SN Counter for the duration of the current 5G AS security context"] }]

/-- The master node has an SN Counter of 16 bits in its AS security context, and keeps its value as long as this context lasts. -/
abbrev mnKeepsTheSnCounter : Rule (SecurityStep "has a 5G AS security context with a UE, as the MN") where
  sources := [⟨"33.501", "6.10.2.1"⟩, ⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnKeepsTheSnCounterCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "has a 16-bit SN Counter in its AS security context", done := true }
  broken := { roles := ["MN"], deed := "has a 16-bit SN Counter in its AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnKeepsTheSnCounter.watch : Watch mnKeepsTheSnCounter where read := onOccasion "has a 5G AS security context with a UE, as the MN" mnKeepsTheSnCounterCases

def snCounterStartsAtZeroCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sets the SN Counter to 0"] }]

/-- A new KNG-RAN, after a refresh included, puts the SN Counter back to zero. -/
abbrev snCounterStartsAtZero : Rule (SecurityStep "has a new KNG-RAN in the 5G AS security context of the SN Counter") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snCounterStartsAtZeroCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sets the SN Counter to 0", done := true }
  broken := { roles := ["MN"], deed := "sets the SN Counter to 0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snCounterStartsAtZero.watch : Watch snCounterStartsAtZero where read := onOccasion "has a new KNG-RAN in the 5G AS security context of the SN Counter" snCounterStartsAtZeroCases

def ksnTakesTheSnCounterCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["uses the SN Counter as an input"] },
   { who := ["MN"], so := ["it is the first KSN with the current KNG-RAN"], deeds := ["uses the SN Counter value 0"] }]

/-- The SN Counter is an input of each KSN. The first KSN under a KNG-RAN takes the value zero. -/
abbrev ksnTakesTheSnCounter : Rule (SecurityStep "calculates a KSN") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase ksnTakesTheSnCounterCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "uses the SN Counter as an input", done := true }
  broken := { roles := ["MN"], deed := "uses the SN Counter as an input", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnTakesTheSnCounter.watch : Watch ksnTakesTheSnCounter where read := onOccasion "calculates a KSN" ksnTakesTheSnCounterCases

def snCounterIsNotUsedTwiceCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["uses an SN Counter value that already gave a KSN with the current KNG-RAN"] }]

/-- Under one key of the master node, no value of the SN Counter gives a KSN a second time. -/
abbrev snCounterIsNotUsedTwice : Rule (SecurityStep "calculates a KSN") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩, ⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snCounterIsNotUsedTwiceCases
  demands x := x.done = false
  respected := { roles := ["MN"], deed := "uses an SN Counter value that already gave a KSN with the current KNG-RAN", done := false }
  broken := { roles := ["MN"], deed := "uses an SN Counter value that already gave a KSN with the current KNG-RAN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snCounterIsNotUsedTwice.watch : Watch snCounterIsNotUsedTwice where read := onOccasion "calculates a KSN" snCounterIsNotUsedTwiceCases

def snCounterMovesOnCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it is the first KSN with the current KNG-RAN"], deeds := ["sets the SN Counter to 1"] },
   { who := ["MN"], no := ["it is the first KSN with the current KNG-RAN"], deeds := ["increments the SN Counter"] }]

/-- After the first KSN the SN Counter is one, and it goes up with each further KSN. -/
abbrev snCounterMovesOn : Rule (SecurityStep "has calculated a KSN") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snCounterMovesOnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it is the first KSN with the current KNG-RAN", true)], deed := "sets the SN Counter to 1", done := true }
  broken := { roles := ["MN"], facts := [("it is the first KSN with the current KNG-RAN", true)], deed := "sets the SN Counter to 1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snCounterMovesOn.watch : Watch snCounterMovesOn where read := onOccasion "has calculated a KSN" snCounterMovesOnCases

def snCounterSurvivesAReleaseCases : List SecurityCase :=
  [{ who := ["MN"], no := ["a new KNG-RAN has been established since"], deeds := ["continues to increase the SN Counter"] }]

/-- When the master node comes back to a secondary node that it had released, the SN Counter goes on increasing. -/
abbrev snCounterSurvivesARelease : Rule (SecurityStep "restarts the offloading to an SN that it had released") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snCounterSurvivesAReleaseCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("a new KNG-RAN has been established since", false)], deed := "continues to increase the SN Counter", done := true }
  broken := { roles := ["MN"], facts := [("a new KNG-RAN has been established since", false)], deed := "continues to increase the SN Counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snCounterSurvivesARelease.watch : Watch snCounterSurvivesARelease where read := onOccasion "restarts the offloading to an SN that it had released" snCounterSurvivesAReleaseCases

def snCounterIsNotResetByAReleaseCases : List SecurityCase :=
  [{ who := ["MN"], no := ["a new KNG-RAN has been established since"], deeds := ["starts the SN Counter again from a value already used"] }]

/-- The release is no reason to start the SN Counter again. -/
abbrev snCounterIsNotResetByARelease : Rule (SecurityStep "restarts the offloading to an SN that it had released") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase snCounterIsNotResetByAReleaseCases
  demands x := x.done = false
  respected := { roles := ["MN"], facts := [("a new KNG-RAN has been established since", false)], deed := "starts the SN Counter again from a value already used", done := false }
  broken := { roles := ["MN"], facts := [("a new KNG-RAN has been established since", false)], deed := "starts the SN Counter again from a value already used", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snCounterIsNotResetByARelease.watch : Watch snCounterIsNotResetByARelease where read := onOccasion "restarts the offloading to an SN that it had released" snCounterIsNotResetByAReleaseCases

def keyIsRefreshedBeforeTheCounterWrapsCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["refreshes the current KNG-RAN before the SN Counter wraps around", "does so by an intra-cell handover as in 6.7.3.3"] }]

/-- Before the SN Counter wraps around, the master node refreshes its KNG-RAN by the intra-cell handover of 6.7.3.3. -/
abbrev keyIsRefreshedBeforeTheCounterWraps : Rule (SecurityStep "has an SN Counter that is about to wrap around") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase keyIsRefreshedBeforeTheCounterWrapsCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "refreshes the current KNG-RAN before the SN Counter wraps around", done := true }
  broken := { roles := ["MN"], deed := "refreshes the current KNG-RAN before the SN Counter wraps around", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyIsRefreshedBeforeTheCounterWraps.watch : Watch keyIsRefreshedBeforeTheCounterWraps where read := onOccasion "has an SN Counter that is about to wrap around" keyIsRefreshedBeforeTheCounterWrapsCases

def ueMayForgetTheSnCounterCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["does not keep the SN Counter", "does not verify the freshness of the SN Counter"] }]

/-- The UE may drop the SN Counter once it has KSN, and need not check that the value is fresh. -/
abbrev ueMayForgetTheSnCounter : Rule (SecurityStep "has computed KSN from the SN Counter given by the MN") where
  sources := [⟨"33.501", "6.10.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayForgetTheSnCounterCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "does not keep the SN Counter", done := true }
  broken := { roles := ["UE"], deed := "does not keep the SN Counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayForgetTheSnCounter.watch : Watch ueMayForgetTheSnCounter where read := onOccasion "has computed KSN from the SN Counter given by the MN" ueMayForgetTheSnCounterCases

/-! ## keys and algorithms of the secondary node (33.501 6.10.3.2 and 6.10.3.3) -/

def ksnIsDerivedAsInTheAnnexCases : List SecurityCase :=
  [{ who := ["UE", "MN"], deeds := ["derives KSN as in A.16"] }]

/-- The UE and the master node derive KSN as in A.16. -/
abbrev ksnIsDerivedAsInTheAnnex : Rule (SecurityStep "derives keys for an SN") where
  sources := [⟨"33.501", "6.10.3.2"⟩]
  strength := .must
  actors := ["UE", "MN", "NG-RAN"]
  applies x := x.inCase ksnIsDerivedAsInTheAnnexCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KSN as in A.16", done := true }
  broken := { roles := ["UE"], deed := "derives KSN as in A.16", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnIsDerivedAsInTheAnnex.watch : Watch ksnIsDerivedAsInTheAnnex where read := onOccasion "derives keys for an SN" ksnIsDerivedAsInTheAnnexCases

def snKeysComeFromKsnCases : List SecurityCase :=
  [{ who := ["SN", "UE"], so := ["the SN is an ng-eNB"], deeds := ["derives the RRC and UP keys of the SN from KSN as in A.7 of 33.401"] },
   { who := ["SN", "UE"], so := ["the SN is a gNB"], deeds := ["derives the RRC and UP keys of the SN from KSN as in A.8"] }]

/-- The UE and the secondary node derive the RRC and UP keys from KSN, with the function of LTE for an ng-eNB and that of A.8 for a gNB. -/
abbrev snKeysComeFromKsn : Rule (SecurityStep "derives keys for an SN") where
  sources := [⟨"33.501", "6.10.3.2"⟩]
  strength := .must
  actors := ["SN", "NG-RAN", "UE"]
  applies x := x.inCase snKeysComeFromKsnCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("the SN is an ng-eNB", true)], deed := "derives the RRC and UP keys of the SN from KSN as in A.7 of 33.401", done := true }
  broken := { roles := ["SN"], facts := [("the SN is an ng-eNB", true)], deed := "derives the RRC and UP keys of the SN from KSN as in A.7 of 33.401", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snKeysComeFromKsn.watch : Watch snKeysComeFromKsn where read := onOccasion "derives keys for an SN" snKeysComeFromKsnCases

def ksnMayBeDeletedAfterUseCases : List SecurityCase :=
  [{ who := ["SN", "UE"], so := ["all the RRC and UP keys of the SN have been derived from it"], deeds := ["deletes KSN"] }]

/-- KSN may be deleted once every RRC and UP key of the secondary node has been derived from it. -/
abbrev ksnMayBeDeletedAfterUse : Rule (SecurityStep "holds KSN") where
  sources := [⟨"33.501", "6.10.3.2"⟩]
  strength := .may
  actors := ["SN", "NG-RAN", "UE"]
  applies x := x.inCase ksnMayBeDeletedAfterUseCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("all the RRC and UP keys of the SN have been derived from it", true)], deed := "deletes KSN", done := true }
  broken := { roles := ["SN"], facts := [("all the RRC and UP keys of the SN have been derived from it", true)], deed := "deletes KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnMayBeDeletedAfterUse.watch : Watch ksnMayBeDeletedAfterUse where read := onOccasion "holds KSN" ksnMayBeDeletedAfterUseCases

def ksnIsNotDeletedBeforeUseCases : List SecurityCase :=
  [{ who := ["SN", "UE"], no := ["all the RRC and UP keys of the SN have been derived from it", "the SN is released or changed", "a new KSN replaces it"], deeds := ["deletes KSN"] }]

/-- KSN is not deleted while keys are still to be derived from it, unless it is replaced or the secondary node is released or changed. -/
abbrev ksnIsNotDeletedBeforeUse : Rule (SecurityStep "holds KSN") where
  sources := [⟨"33.501", "6.10.3.2"⟩]
  strength := .must
  actors := ["SN", "NG-RAN", "UE"]
  applies x := x.inCase ksnIsNotDeletedBeforeUseCases
  demands x := x.done = false
  respected := { roles := ["SN"], facts := [("all the RRC and UP keys of the SN have been derived from it", false), ("the SN is released or changed", false), ("a new KSN replaces it", false)], deed := "deletes KSN", done := false }
  broken := { roles := ["SN"], facts := [("all the RRC and UP keys of the SN have been derived from it", false), ("the SN is released or changed", false), ("a new KSN replaces it", false)], deed := "deletes KSN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksnIsNotDeletedBeforeUse.watch : Watch ksnIsNotDeletedBeforeUse where read := onOccasion "holds KSN" ksnIsNotDeletedBeforeUseCases

def mnKnowsBothCapabilitiesCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["receives them from the AMF or from the previous NG-RAN node", "receives both the LTE and the NR security capabilities"] }]

/-- The master node gets the security capabilities of the UE, those for LTE and those for NR, from the AMF or from the node that served the UE before. -/
abbrev mnKnowsBothCapabilities : Rule (SecurityStep "receives the security capabilities of a UE as the MN") where
  sources := [⟨"33.501", "6.10.3.3"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnKnowsBothCapabilitiesCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "receives them from the AMF or from the previous NG-RAN node", done := true }
  broken := { roles := ["MN"], deed := "receives them from the AMF or from the previous NG-RAN node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnKnowsBothCapabilities.watch : Watch mnKnowsBothCapabilities where read := onOccasion "receives the security capabilities of a UE as the MN" mnKnowsBothCapabilitiesCases

/-! ## handover, counter check and radio link failure in dual connectivity (33.501 6.10.5 to 6.10.7) -/

def handoverReleasesTheSnCases : List SecurityCase :=
  [{ who := ["UE", "SN"], deeds := ["releases the radio bearers between the UE and the SN", "deletes the RRC and UP keys of the SN"] }]

/-- In a handover the radio bearers between the UE and the secondary node are released, and both delete the RRC and UP keys that they share. -/
abbrev handoverReleasesTheSn : Rule (SecurityStep "goes through an N2 or Xn handover in dual connectivity") where
  sources := [⟨"33.501", "6.10.5"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase handoverReleasesTheSnCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "releases the radio bearers between the UE and the SN", done := true }
  broken := { roles := ["UE"], deed := "releases the radio bearers between the UE and the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverReleasesTheSn.watch : Watch handoverReleasesTheSn where read := onOccasion "goes through an N2 or Xn handover in dual connectivity" handoverReleasesTheSnCases

def targetMnRenewsKsnCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it is the target MN", "an SN is used after the handover"], deeds := ["derives a new KSN"] }]

/-- The keys of a secondary node used after the handover come from a new KSN that the target master node derives. -/
abbrev targetMnRenewsKsn : Rule (SecurityStep "goes through an N2 or Xn handover in dual connectivity") where
  sources := [⟨"33.501", "6.10.5"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase targetMnRenewsKsnCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it is the target MN", true), ("an SN is used after the handover", true)], deed := "derives a new KSN", done := true }
  broken := { roles := ["MN"], facts := [("it is the target MN", true), ("an SN is used after the handover", true)], deed := "derives a new KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetMnRenewsKsn.watch : Watch targetMnRenewsKsn where read := onOccasion "goes through an N2 or Xn handover in dual connectivity" targetMnRenewsKsnCases

def snMayAskForACounterCheckCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["requests the MN to run a counter check as in 6.13"] }]

/-- The secondary node may have the master node run the counter check of 6.13 for the DRBs that it serves. -/
abbrev snMayAskForACounterCheck : Rule (SecurityStep "wants to verify the PDCP COUNTs of the DRBs offloaded to it") where
  sources := [⟨"33.501", "6.10.6"⟩]
  strength := .may
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snMayAskForACounterCheckCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "requests the MN to run a counter check as in 6.13", done := true }
  broken := { roles := ["SN"], deed := "requests the MN to run a counter check as in 6.13", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snMayAskForACounterCheck.watch : Watch snMayAskForACounterCheck where read := onOccasion "wants to verify the PDCP COUNTs of the DRBs offloaded to it" snMayAskForACounterCheckCases

def counterCheckRequestIsCompleteCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["sends the request to the MN over Xn-C", "gives the expected PDCP COUNT values", "gives the identities of the associated radio bearers"] }]

/-- This request goes over Xn with the PDCP COUNT values that the secondary node expects and the identities of their radio bearers. -/
abbrev counterCheckRequestIsComplete : Rule (SecurityStep "requests the MN to run a counter check") where
  sources := [⟨"33.501", "6.10.6"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase counterCheckRequestIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "sends the request to the MN over Xn-C", done := true }
  broken := { roles := ["SN"], deed := "sends the request to the MN over Xn-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterCheckRequestIsComplete.watch : Watch counterCheckRequestIsComplete where read := onOccasion "requests the MN to run a counter check" counterCheckRequestIsCompleteCases

def reestablishmentIsWithTheMnCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["runs the RRC re-establishment procedure of 6.11 with the MN"] }]

/-- The UE re-establishes its RRC connection with the master node, as in 6.11. -/
abbrev reestablishmentIsWithTheMn : Rule (SecurityStep "has a radio link failure in dual connectivity") where
  sources := [⟨"33.501", "6.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reestablishmentIsWithTheMnCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "runs the RRC re-establishment procedure of 6.11 with the MN", done := true }
  broken := { roles := ["UE"], deed := "runs the RRC re-establishment procedure of 6.11 with the MN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishmentIsWithTheMn.watch : Watch reestablishmentIsWithTheMn where read := onOccasion "has a radio link failure in dual connectivity" reestablishmentIsWithTheMnCases

def reestablishmentReleasesTheSnCases : List SecurityCase :=
  [{ who := ["UE", "SN", "MN"], deeds := ["has the radio bearers between the UE and the SN released"] }]

/-- During the re-establishment the radio bearers between the UE and the secondary node are released. -/
abbrev reestablishmentReleasesTheSn : Rule (SecurityStep "has a radio link failure in dual connectivity") where
  sources := [⟨"33.501", "6.10.7"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN", "MN"]
  applies x := x.inCase reestablishmentReleasesTheSnCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has the radio bearers between the UE and the SN released", done := true }
  broken := { roles := ["UE"], deed := "has the radio bearers between the UE and the SN released", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishmentReleasesTheSn.watch : Watch reestablishmentReleasesTheSn where read := onOccasion "has a radio link failure in dual connectivity" reestablishmentReleasesTheSnCases

end FiveG.Security
