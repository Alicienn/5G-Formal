import FiveG.Security.Events

/-! Changes of cell prepared in advance, with their keys: the subsequent conditional change of the PSCell, SCPAC (33.501 6.10.2.4), and the mobility triggered by layer 1 or 2, LTM (6.17); and what protects the traffic between a UE and its secondary node (6.10.4).
`MN` is the master node and `SN` the secondary node, here often a candidate for it.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## subsequent conditional changes of the PSCell: preparation (33.501 6.10.2.4.1 and 6.10.2.4.2) -/

def mnMayPrepareSeveralCellsCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["gives the UE candidate SCG configurations for candidate SNs"] }]

/-- The master node may give the UE one or more configurations prepared for one or more candidate secondary nodes. -/
abbrev mnMayPrepareSeveralCells : Rule (SecurityStep "configures SCPAC for a UE") where
  sources := [⟨"33.501", "6.10.2.4.1"⟩]
  strength := .may
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnMayPrepareSeveralCellsCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "gives the UE candidate SCG configurations for candidate SNs", done := true }
  broken := { roles := ["MN"], deed := "gives the UE candidate SCG configurations for candidate SNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnMayPrepareSeveralCells.watch : Watch mnMayPrepareSeveralCells where read := onOccasion "configures SCPAC for a UE" mnMayPrepareSeveralCellsCases

def eachSnHasItsCounterValuesCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["assigns each candidate SN a sequence of distinct SN Counter values", "takes the values from the SN Counter of dual connectivity", "keeps the sequences of the candidate SNs free of common values", "gives the UE the sequences"] }]

/-- Each candidate secondary node has a sequence of values of the SN Counter, all distinct and shared with no other candidate. They are taken from the counter of dual connectivity, and the UE gets the sequences. -/
abbrev eachSnHasItsCounterValues : Rule (SecurityStep "configures SCPAC for a UE") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase eachSnHasItsCounterValuesCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "assigns each candidate SN a sequence of distinct SN Counter values", done := true }
  broken := { roles := ["MN"], deed := "assigns each candidate SN a sequence of distinct SN Counter values", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachSnHasItsCounterValues.watch : Watch eachSnHasItsCounterValues where read := onOccasion "configures SCPAC for a UE" eachSnHasItsCounterValuesCases

def eachSnHasTheKeysOfItsValuesCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["derives the KSN keys of these values from the KgNB of the UE as in A.16", "gives each candidate SN its KSN keys with their SN Counter values in the SN Addition Request"] }]

/-- The master node derives the KSN of each of these values from the KgNB of the UE, and gives each candidate its keys and their values in the request. -/
abbrev eachSnHasTheKeysOfItsValues : Rule (SecurityStep "configures SCPAC for a UE") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase eachSnHasTheKeysOfItsValuesCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "derives the KSN keys of these values from the KgNB of the UE as in A.16", done := true }
  broken := { roles := ["MN"], deed := "derives the KSN keys of these values from the KgNB of the UE as in A.16", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachSnHasTheKeysOfItsValues.watch : Watch eachSnHasTheKeysOfItsValues where read := onOccasion "configures SCPAC for a UE" eachSnHasTheKeysOfItsValuesCases

def eachCandidateIsAskedCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sends each candidate SN an SN Addition/Modification Request over Xn-C", "gives each candidate SN the UE security capabilities", "gives each candidate SN the UP security policy received from the SMF"] }]

/-- Each candidate gets a request, with the security capabilities of the UE and the UP security policy of the SMF. -/
abbrev eachCandidateIsAsked : Rule (SecurityStep "configures SCPAC for a UE") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase eachCandidateIsAskedCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sends each candidate SN an SN Addition/Modification Request over Xn-C", done := true }
  broken := { roles := ["MN"], deed := "sends each candidate SN an SN Addition/Modification Request over Xn-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachCandidateIsAsked.watch : Watch eachCandidateIsAsked where read := onOccasion "configures SCPAC for a UE" eachCandidateIsAskedCases

def candidatesComeInOneMessageCases : List SecurityCase :=
  [{ who := ["MN"], so := ["the candidate SNs have acknowledged the requests"], deeds := ["sends the UE an RRC Reconfiguration Request that configures the new DRBs for the target SNs"] },
   { who := ["MN"], so := ["the candidate SNs have acknowledged the requests", "a new KgNB is activated"], deeds := ["includes all the candidate SCG configurations in the RRC Reconfiguration Request that activates the new KgNB"] }]

/-- After the answers, the master node has the UE configure the new DRBs for the target nodes, with all the prepared configurations in the one reconfiguration that activates the new KgNB. -/
abbrev candidatesComeInOneMessage : Rule (SecurityStep "configures SCPAC for a UE") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase candidatesComeInOneMessageCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the candidate SNs have acknowledged the requests", true)], deed := "sends the UE an RRC Reconfiguration Request that configures the new DRBs for the target SNs", done := true }
  broken := { roles := ["MN"], facts := [("the candidate SNs have acknowledged the requests", true)], deed := "sends the UE an RRC Reconfiguration Request that configures the new DRBs for the target SNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidatesComeInOneMessage.watch : Watch candidatesComeInOneMessage where read := onOccasion "configures SCPAC for a UE" candidatesComeInOneMessageCases

def largestCounterValueIsKeptCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["keeps the largest assigned SN Counter value", "increments the largest assigned SN Counter value for the next use"] }]

/-- The master node remembers the largest value that it assigned, and goes up from there for the next KSN of dual connectivity and for the next sequence. -/
abbrev largestCounterValueIsKept : Rule (SecurityStep "has assigned SN Counter values for SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase largestCounterValueIsKeptCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "keeps the largest assigned SN Counter value", done := true }
  broken := { roles := ["MN"], deed := "keeps the largest assigned SN Counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def largestCounterValueIsKept.watch : Watch largestCounterValueIsKept where read := onOccasion "has assigned SN Counter values for SCPAC" largestCounterValueIsKeptCases

def countersAreStoredCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["stores the sequences of SN Counter values"] },
   { who := ["SN"], deeds := ["stores the KSN keys with their SN Counter values"] }]

/-- The UE stores the sequences, and each secondary node its keys with their values. -/
abbrev countersAreStored : Rule (SecurityStep "receives its SN Counter values for SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase countersAreStoredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the sequences of SN Counter values", done := true }
  broken := { roles := ["UE"], deed := "stores the sequences of SN Counter values", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countersAreStored.watch : Watch countersAreStored where read := onOccasion "receives its SN Counter values for SCPAC" countersAreStoredCases

def newKgnbBringsNewSequencesCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["derives a new sequence of distinct SN Counter values for each candidate SN", "sends the UE the new sequences in the RRC Reconfiguration that activates the new KgNB", "derives the KSN keys of the new values for each target SN", "gives each SN its new KSN keys with their SN Counter values"] }]

/-- A new KgNB makes the master node start again: other sequences, sent to the UE in the very reconfiguration that activates the key, and other keys with their values for each target secondary node. -/
abbrev newKgnbBringsNewSequences : Rule (SecurityStep "has a new KgNB for a UE with SCPAC configured, as the MN") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase newKgnbBringsNewSequencesCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "derives a new sequence of distinct SN Counter values for each candidate SN", done := true }
  broken := { roles := ["MN"], deed := "derives a new sequence of distinct SN Counter values for each candidate SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKgnbBringsNewSequences.watch : Watch newKgnbBringsNewSequences where read := onOccasion "has a new KgNB for a UE with SCPAC configured, as the MN" newKgnbBringsNewSequencesCases

def oldSequencesAreReplacedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["deletes the stored sequences of SN Counter values", "stores the new SN Counter values"] },
   { who := ["SN"], deeds := ["deletes the stored KSN keys with their SN Counter values", "stores the new KSN keys with their SN Counter values"] }]

/-- What was stored for the old KgNB is deleted, and the new values stored, with their keys at the secondary node. -/
abbrev oldSequencesAreReplaced : Rule (SecurityStep "receives new SN Counter values for SCPAC after a change of KgNB") where
  sources := [⟨"33.501", "6.10.2.4.2"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase oldSequencesAreReplacedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes the stored sequences of SN Counter values", done := true }
  broken := { roles := ["UE"], deed := "deletes the stored sequences of SN Counter values", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSequencesAreReplaced.watch : Watch oldSequencesAreReplaced where read := onOccasion "receives new SN Counter values for SCPAC after a change of KgNB" oldSequencesAreReplacedCases

def singleValueMayBeConfiguredCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["runs a CPAC procedure with a single SN Counter value"] }]

/-- Beside such a list, the master node may still run a CPAC that configures one single value. -/
abbrev singleValueMayBeConfigured : Rule (SecurityStep "has given the UE and the SN a list of SN Counter values for a subsequent CPAC") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .may
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase singleValueMayBeConfiguredCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "runs a CPAC procedure with a single SN Counter value", done := true }
  broken := { roles := ["MN"], deed := "runs a CPAC procedure with a single SN Counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleValueMayBeConfigured.watch : Watch singleValueMayBeConfigured where read := onOccasion "has given the UE and the SN a list of SN Counter values for a subsequent CPAC" singleValueMayBeConfiguredCases

def singleValueIsUniqueCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["uses a value that is unique for the current KgNB"] }]

/-- This single value is unique under the current KgNB. -/
abbrev singleValueIsUnique : Rule (SecurityStep "runs a CPAC procedure with a single SN Counter value") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase singleValueIsUniqueCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "uses a value that is unique for the current KgNB", done := true }
  broken := { roles := ["MN"], deed := "uses a value that is unique for the current KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleValueIsUnique.watch : Watch singleValueIsUnique where read := onOccasion "runs a CPAC procedure with a single SN Counter value" singleValueIsUniqueCases

def singleValueStaysOutOfTheListsCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["uses a value of a list configured earlier with the current KgNB", "adds the value to a later list for the current KgNB", "changes the configured lists of SN Counter values"] }]

/-- The single value is in no list configured before with this KgNB and goes in no later one, and the lists stay as they are. -/
abbrev singleValueStaysOutOfTheLists : Rule (SecurityStep "runs a CPAC procedure with a single SN Counter value") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase singleValueStaysOutOfTheListsCases
  demands x := x.done = false
  respected := { roles := ["MN"], deed := "uses a value of a list configured earlier with the current KgNB", done := false }
  broken := { roles := ["MN"], deed := "uses a value of a list configured earlier with the current KgNB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def singleValueStaysOutOfTheLists.watch : Watch singleValueStaysOutOfTheLists where read := onOccasion "runs a CPAC procedure with a single SN Counter value" singleValueStaysOutOfTheListsCases

/-! ## subsequent conditional changes of the PSCell: access (33.501 6.10.2.4.1, 6.10.2.4.3 and 6.10.2.4.4) -/

def ueMaySelectACandidateCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["selects and executes one of the configurations by its measurements"] }]

/-- The UE may select one of the configurations by its measurements, and execute it to change its PSCell. -/
abbrev ueMaySelectACandidate : Rule (SecurityStep "has candidate configurations of SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMaySelectACandidateCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "selects and executes one of the configurations by its measurements", done := true }
  broken := { roles := ["UE"], deed := "selects and executes one of the configurations by its measurements", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMaySelectACandidate.watch : Watch ueMaySelectACandidate where read := onOccasion "has candidate configurations of SCPAC" ueMaySelectACandidateCases

def ueExecutesOneCandidateCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["executes more than one of the configurations for one change"] }]

/-- The UE does not execute two of these configurations at a time. -/
abbrev ueExecutesOneCandidate : Rule (SecurityStep "has candidate configurations of SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueExecutesOneCandidateCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "executes more than one of the configurations for one change", done := false }
  broken := { roles := ["UE"], deed := "executes more than one of the configurations for one change", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueExecutesOneCandidate.watch : Watch ueExecutesOneCandidate where read := onOccasion "has candidate configurations of SCPAC" ueExecutesOneCandidateCases

def selectedConfigurationStaysValidCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it has completed the access to the selected cell"], deeds := ["keeps the configuration of the selected cell valid"] }]

/-- The configuration that the UE selected stays valid once it has reached the cell, so that it can come back without a new one. -/
abbrev selectedConfigurationStaysValid : Rule (SecurityStep "has candidate configurations of SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectedConfigurationStaysValidCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it has completed the access to the selected cell", true)], deed := "keeps the configuration of the selected cell valid", done := true }
  broken := { roles := ["UE"], facts := [("it has completed the access to the selected cell", true)], deed := "keeps the configuration of the selected cell valid", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedConfigurationStaysValid.watch : Watch selectedConfigurationStaysValid where read := onOccasion "has candidate configurations of SCPAC" selectedConfigurationStaysValidCases

def ueTakesTheFirstUnusedValueCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["selects the first unused SN Counter value of the sequence of this SN", "derives KSN from this value as in A.16", "initiates the access procedure"] }]

/-- Whether or not it was there before, the UE takes the first unused value in the sequence of this secondary node, derives KSN from it as in A.16, and starts the access. -/
abbrev ueTakesTheFirstUnusedValue : Rule (SecurityStep "accesses a target PSCell or SN under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTakesTheFirstUnusedValueCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "selects the first unused SN Counter value of the sequence of this SN", done := true }
  broken := { roles := ["UE"], deed := "selects the first unused SN Counter value of the sequence of this SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTakesTheFirstUnusedValue.watch : Watch ueTakesTheFirstUnusedValue where read := onOccasion "accesses a target PSCell or SN under SCPAC" ueTakesTheFirstUnusedValueCases

def ueNamesTheValueCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the MN an RRC Reconfiguration Complete", "gives the SN Counter value that it used in the RRC Reconfiguration Complete"] }]

/-- The UE tells the master node, when it completes the reconfiguration, which value it used. -/
abbrev ueNamesTheValue : Rule (SecurityStep "accesses a target PSCell or SN under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNamesTheValueCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the MN an RRC Reconfiguration Complete", done := true }
  broken := { roles := ["UE"], deed := "sends the MN an RRC Reconfiguration Complete", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNamesTheValue.watch : Watch ueNamesTheValue where read := onOccasion "accesses a target PSCell or SN under SCPAC" ueNamesTheValueCases

def userKeysComeFromKsnCases : List SecurityCase :=
  [{ who := ["UE", "SN"], so := ["UP ciphering is configured"], deeds := ["derives KUPenc from KSN"] },
   { who := ["UE", "SN"], so := ["UP integrity protection is configured"], deeds := ["derives KUPint from KSN"] }]

/-- The UE and the secondary node derive from KSN the keys for the user data, each one when its protection is configured. -/
abbrev userKeysComeFromKsn : Rule (SecurityStep "accesses a target PSCell or SN under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase userKeysComeFromKsnCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("UP ciphering is configured", true)], deed := "derives KUPenc from KSN", done := true }
  broken := { roles := ["UE"], facts := [("UP ciphering is configured", true)], deed := "derives KUPenc from KSN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userKeysComeFromKsn.watch : Watch userKeysComeFromKsn where read := onOccasion "accesses a target PSCell or SN under SCPAC" userKeysComeFromKsnCases

def ueActivatesTheIndicatedProtectionCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["computes the needed UP keys", "activates the UP protection as the indications for the DRBs say"] }]

/-- The UE computes the UP keys that it needs and activates the protection that the indications tell for each DRB. -/
abbrev ueActivatesTheIndicatedProtection : Rule (SecurityStep "accesses a target PSCell or SN under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueActivatesTheIndicatedProtectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "computes the needed UP keys", done := true }
  broken := { roles := ["UE"], deed := "computes the needed UP keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueActivatesTheIndicatedProtection.watch : Watch ueActivatesTheIndicatedProtection where read := onOccasion "accesses a target PSCell or SN under SCPAC" ueActivatesTheIndicatedProtectionCases

def mnRelaysTheValueCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["sends the target SN an SN Reconfiguration Complete over Xn-C", "gives the received SN Counter value in it"] }]

/-- The master node passes this value on to the target secondary node over Xn. -/
abbrev mnRelaysTheValue : Rule (SecurityStep "receives the SN Counter value that the UE used under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mnRelaysTheValueCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "sends the target SN an SN Reconfiguration Complete over Xn-C", done := true }
  broken := { roles := ["MN"], deed := "sends the target SN an SN Reconfiguration Complete over Xn-C", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mnRelaysTheValue.watch : Watch mnRelaysTheValue where read := onOccasion "receives the SN Counter value that the UE used under SCPAC" mnRelaysTheValueCases

def snActivatesAtOneOfTheTwoCases : List SecurityCase :=
  [{ who := ["SN"], deeds := ["has activated encryption and decryption, and integrity protection and verification, with the UE"] }]

/-- Either of the two messages makes the secondary node activate the protection with the UE; after both, it is active. -/
abbrev snActivatesAtOneOfTheTwo : Rule (SecurityStep "has received both the SN Reconfiguration Complete and the Random Access request of a UE under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snActivatesAtOneOfTheTwoCases
  demands x := x.done = true
  respected := { roles := ["SN"], deed := "has activated encryption and decryption, and integrity protection and verification, with the UE", done := true }
  broken := { roles := ["SN"], deed := "has activated encryption and decryption, and integrity protection and verification, with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snActivatesAtOneOfTheTwo.watch : Watch snActivatesAtOneOfTheTwo where read := onOccasion "has received both the SN Reconfiguration Complete and the Random Access request of a UE under SCPAC" snActivatesAtOneOfTheTwoCases

def snTakesTheFirstUnusedKeyCases : List SecurityCase :=
  [{ who := ["SN"], so := ["protected user data have arrived"], deeds := ["chooses the first unused KSN of the UE", "computes the needed UP keys from the chosen KSN"] },
   { who := ["SN"], so := ["it activates the UP protection at the Random Access request"], deeds := ["chooses the first unused KSN of the UE", "computes the needed UP keys from the chosen KSN"] }]

/-- User data, or the random access at which it activates the protection, can come before the value does. The secondary node then takes the first unused KSN of this UE, and computes from it the UP keys that it needs. -/
abbrev snTakesTheFirstUnusedKey : Rule (SecurityStep "is reached by a UE under SCPAC before it has the SN Counter value that the UE used") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snTakesTheFirstUnusedKeyCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("protected user data have arrived", true)], deed := "chooses the first unused KSN of the UE", done := true }
  broken := { roles := ["SN"], facts := [("protected user data have arrived", true)], deed := "chooses the first unused KSN of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snTakesTheFirstUnusedKey.watch : Watch snTakesTheFirstUnusedKey where read := onOccasion "is reached by a UE under SCPAC before it has the SN Counter value that the UE used" snTakesTheFirstUnusedKeyCases

def snTakesTheKeyOfTheValueCases : List SecurityCase :=
  [{ who := ["SN"], so := ["it activates the UP protection at this message"], deeds := ["chooses the KSN of the received SN Counter value", "activates the UP protection with the UP keys computed from it"] }]

/-- A secondary node that activates the protection at this message takes the KSN that goes with the value, and computes the UP keys from it. -/
abbrev snTakesTheKeyOfTheValue : Rule (SecurityStep "receives an SN Reconfiguration Complete with the SN Counter value that the UE used under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snTakesTheKeyOfTheValueCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it activates the UP protection at this message", true)], deed := "chooses the KSN of the received SN Counter value", done := true }
  broken := { roles := ["SN"], facts := [("it activates the UP protection at this message", true)], deed := "chooses the KSN of the received SN Counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snTakesTheKeyOfTheValue.watch : Watch snTakesTheKeyOfTheValue where read := onOccasion "receives an SN Reconfiguration Complete with the SN Counter value that the UE used under SCPAC" snTakesTheKeyOfTheValueCases

def snLooksForAMismatchCases : List SecurityCase :=
  [{ who := ["SN"], so := ["it had chosen a KSN before"], deeds := ["checks whether the SN Counter value of the chosen KSN equals the received one"] },
   { who := ["SN"], so := ["it had chosen a KSN before"], no := ["the SN Counter value of the chosen KSN equals the received one"], deeds := ["chooses the KSN of the received SN Counter value", "activates the UP protection with the UP keys computed from it"] }]

/-- A secondary node that had already chosen a KSN compares its value with the received one. If they differ, it goes over to the KSN of the received value, and computes the UP keys again. -/
abbrev snLooksForAMismatch : Rule (SecurityStep "receives an SN Reconfiguration Complete with the SN Counter value that the UE used under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.3"⟩, ⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snLooksForAMismatchCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it had chosen a KSN before", true)], deed := "checks whether the SN Counter value of the chosen KSN equals the received one", done := true }
  broken := { roles := ["SN"], facts := [("it had chosen a KSN before", true)], deed := "checks whether the SN Counter value of the chosen KSN equals the received one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snLooksForAMismatch.watch : Watch snLooksForAMismatch where read := onOccasion "receives an SN Reconfiguration Complete with the SN Counter value that the UE used under SCPAC" snLooksForAMismatchCases

def usedKeyIsDeletedCases : List SecurityCase :=
  [{ who := ["SN"], so := ["it has found that there is no KSN mismatch"], deeds := ["deletes this KSN and its SN Counter value"] }]

/-- Once it is sure that there is no mismatch, the secondary node deletes this KSN and its value. -/
abbrev usedKeyIsDeleted : Rule (SecurityStep "holds the KSN configured for SCPAC that it chose for a UE") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase usedKeyIsDeletedCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it has found that there is no KSN mismatch", true)], deed := "deletes this KSN and its SN Counter value", done := true }
  broken := { roles := ["SN"], facts := [("it has found that there is no KSN mismatch", true)], deed := "deletes this KSN and its SN Counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedKeyIsDeleted.watch : Watch usedKeyIsDeleted where read := onOccasion "holds the KSN configured for SCPAC that it chose for a UE" usedKeyIsDeletedCases

def keyIsKeptUntilTheCheckCases : List SecurityCase :=
  [{ who := ["SN"], no := ["it has found that there is no KSN mismatch", "new KSN keys replace the stored ones"], deeds := ["deletes this KSN and its SN Counter value"] }]

/-- Before it is sure, it deletes neither, unless a new KgNB has replaced them. -/
abbrev keyIsKeptUntilTheCheck : Rule (SecurityStep "holds the KSN configured for SCPAC that it chose for a UE") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase keyIsKeptUntilTheCheckCases
  demands x := x.done = false
  respected := { roles := ["SN"], facts := [("it has found that there is no KSN mismatch", false), ("new KSN keys replace the stored ones", false)], deed := "deletes this KSN and its SN Counter value", done := false }
  broken := { roles := ["SN"], facts := [("it has found that there is no KSN mismatch", false), ("new KSN keys replace the stored ones", false)], deed := "deletes this KSN and its SN Counter value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyIsKeptUntilTheCheck.watch : Watch keyIsKeptUntilTheCheck where read := onOccasion "holds the KSN configured for SCPAC that it chose for a UE" keyIsKeptUntilTheCheckCases

def unconfirmedUeIsLetGoCases : List SecurityCase :=
  [{ who := ["SN"], no := ["it has received the SN Reconfiguration Complete"], deeds := ["terminates the connection with the UE"] }]

/-- If the master node does not send this message, the secondary node ends the connection with the UE. -/
abbrev unconfirmedUeIsLetGo : Rule (SecurityStep "has waited for the SN Reconfiguration Complete of a UE that reached it under SCPAC") where
  sources := [⟨"33.501", "6.10.2.4.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase unconfirmedUeIsLetGoCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it has received the SN Reconfiguration Complete", false)], deed := "terminates the connection with the UE", done := true }
  broken := { roles := ["SN"], facts := [("it has received the SN Reconfiguration Complete", false)], deed := "terminates the connection with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unconfirmedUeIsLetGo.watch : Watch unconfirmedUeIsLetGo where read := onOccasion "has waited for the SN Reconfiguration Complete of a UE that reached it under SCPAC" unconfirmedUeIsLetGoCases

/-! ## traffic between the UE and the secondary node (33.501 6.10.4) -/

def snTrafficKeysMayComeAtOnceCases : List SecurityCase :=
  [{ who := ["UE", "SN"], deeds := ["calculates all the RRC and UP keys of the SN at once", "calculates each of the RRC and UP keys of the SN when it is needed"] }]

/-- The UE and the secondary node may calculate all these keys together, or each one when it is needed. -/
abbrev snTrafficKeysMayComeAtOnce : Rule (SecurityStep "is to calculate the RRC and UP keys of an SN") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .may
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase snTrafficKeysMayComeAtOnceCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "calculates all the RRC and UP keys of the SN at once", done := true }
  broken := { roles := ["UE"], deed := "calculates all the RRC and UP keys of the SN at once", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snTrafficKeysMayComeAtOnce.watch : Watch snTrafficKeysMayComeAtOnce where read := onOccasion "is to calculate the RRC and UP keys of an SN" snTrafficKeysMayComeAtOnceCases

def snTrafficHasItsKeysCases : List SecurityCase :=
  [{ who := ["UE", "SN"], so := ["the PDCP of an SRB ends at the SN"], deeds := ["uses KRRCenc and KRRCint of the SN for the SRB"] },
   { who := ["UE", "SN"], so := ["the PDCP of a DRB ends at the SN"], deeds := ["uses KUPenc of the SN for the DRBs"] }]

/-- KRRCenc and KRRCint are the keys of the SRB whose PDCP ends at the secondary node, and KUPenc that of its DRBs. -/
abbrev snTrafficHasItsKeys : Rule (SecurityStep "protects the traffic between a UE and an SN") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase snTrafficHasItsKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the PDCP of an SRB ends at the SN", true)], deed := "uses KRRCenc and KRRCint of the SN for the SRB", done := true }
  broken := { roles := ["UE"], facts := [("the PDCP of an SRB ends at the SN", true)], deed := "uses KRRCenc and KRRCint of the SN for the SRB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snTrafficHasItsKeys.watch : Watch snTrafficHasItsKeys where read := onOccasion "protects the traffic between a UE and an SN" snTrafficHasItsKeysCases

def snTrafficHasItsMechanismCases : List SecurityCase :=
  [{ who := ["UE", "SN"], so := ["the SN is a gNB"], deeds := ["protects RRC as in 6.5 with the algorithms of annex D", "protects and activates user data as in 6.6 with the algorithms of annex D"] },
   { who := ["UE", "SN"], so := ["the SN is an ng-eNB"], deeds := ["protects RRC as in 7.4 of 33.401 with the algorithms of its annex C", "protects user data as in 7.3 of 33.401 with the algorithms of its annex C"] },
   { who := ["UE", "SN"], so := ["the SN is an ng-eNB", "the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["protects the integrity of user data as the UP security policy says"] }]

/-- With a gNB, RRC is protected as in 6.5 and user data as in 6.6, with the algorithms of annex D; with an ng-eNB, both as in LTE, and the integrity of user data too, if the UE told that it supports it there, as the UP security policy has it. -/
abbrev snTrafficHasItsMechanism : Rule (SecurityStep "protects the traffic between a UE and an SN") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["UE", "SN", "NG-RAN"]
  applies x := x.inCase snTrafficHasItsMechanismCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the SN is a gNB", true)], deed := "protects RRC as in 6.5 with the algorithms of annex D", done := true }
  broken := { roles := ["UE"], facts := [("the SN is a gNB", true)], deed := "protects RRC as in 6.5 with the algorithms of annex D", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snTrafficHasItsMechanism.watch : Watch snTrafficHasItsMechanism where read := onOccasion "protects the traffic between a UE and an SN" snTrafficHasItsMechanismCases

def splitSessionHasOneProtectionCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["ensures that all the DRBs of the PDU session have the same UP integrity protection and ciphering activation", "tells the SN its UP integrity protection and ciphering decision for each DRB offloaded to the SN"] },
   { who := ["SN"], deeds := ["activates UP integrity protection and ciphering as the MN decided"] }]

/-- The master node sees to it that all the DRBs of the session have the same integrity protection and the same ciphering. So it tells the secondary node its decision on every DRB that will end there, and the secondary node follows it. -/
abbrev splitSessionHasOneProtection : Rule (SecurityStep "has the DRBs of one PDU session split between the MN and the SN") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase splitSessionHasOneProtectionCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "ensures that all the DRBs of the PDU session have the same UP integrity protection and ciphering activation", done := true }
  broken := { roles := ["MN"], deed := "ensures that all the DRBs of the PDU session have the same UP integrity protection and ciphering activation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitSessionHasOneProtection.watch : Watch splitSessionHasOneProtection where read := onOccasion "has the DRBs of one PDU session split between the MN and the SN" splitSessionHasOneProtectionCases

def impossibleIntegrityIsRejectedCases : List SecurityCase :=
  [{ who := ["MN"], so := ["the UP security policy has integrity protection required", "it is NGEN-DC"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["rejects the PDU session"] }]

/-- In NGEN-DC the master node is an ng-eNB: if the UE did not tell that it supports integrity protection there and the policy requires it, the PDU session is rejected. -/
abbrev impossibleIntegrityIsRejected : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase impossibleIntegrityIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NGEN-DC", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "rejects the PDU session", done := true }
  broken := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NGEN-DC", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "rejects the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def impossibleIntegrityIsRejected.watch : Watch impossibleIntegrityIsRejected where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" impossibleIntegrityIsRejectedCases

def protectedSessionStaysAtTheGnbCases : List SecurityCase :=
  [{ who := ["MN"], so := ["the UP security policy has integrity protection required", "it is NE-DC", "it activates UP integrity protection for the PDU session"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["offloads a DRB of the PDU session to the SN"] },
   { who := ["MN"], so := ["the UP security policy has integrity protection preferred", "it is NE-DC", "it has activated a DRB of the PDU session with integrity protection on"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["offloads a DRB of the PDU session to the SN"] }]

/-- In NE-DC the secondary node is the ng-eNB. With such a UE, no DRB goes there from a session whose integrity protection the master node activates: as a whole if the policy requires it, or for any of its DRBs if the policy prefers it. -/
abbrev protectedSessionStaysAtTheGnb : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase protectedSessionStaysAtTheGnbCases
  demands x := x.done = false
  respected := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NE-DC", true), ("it activates UP integrity protection for the PDU session", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "offloads a DRB of the PDU session to the SN", done := false }
  broken := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NE-DC", true), ("it activates UP integrity protection for the PDU session", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "offloads a DRB of the PDU session to the SN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedSessionStaysAtTheGnb.watch : Watch protectedSessionStaysAtTheGnb where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" protectedSessionStaysAtTheGnbCases

def unprotectedSessionMayGoToTheNgEnbCases : List SecurityCase :=
  [{ who := ["MN"], so := ["the UP security policy has integrity protection preferred", "it is NE-DC", "it has activated all the DRBs of the PDU session with integrity protection off"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB", "the UP security policy has integrity protection required", "it has activated a DRB of the PDU session with integrity protection on"], deeds := ["offloads a DRB of the PDU session to the SN"] }]

/-- If the policy only prefers integrity protection and all the DRBs of the session have it off, the master node may move DRBs to the ng-eNB. -/
abbrev unprotectedSessionMayGoToTheNgEnb : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .may
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase unprotectedSessionMayGoToTheNgEnbCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the UP security policy has integrity protection preferred", true), ("it is NE-DC", true), ("it has activated all the DRBs of the PDU session with integrity protection off", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false), ("the UP security policy has integrity protection required", false), ("it has activated a DRB of the PDU session with integrity protection on", false)], deed := "offloads a DRB of the PDU session to the SN", done := true }
  broken := { roles := ["MN"], facts := [("the UP security policy has integrity protection preferred", true), ("it is NE-DC", true), ("it has activated all the DRBs of the PDU session with integrity protection off", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false), ("the UP security policy has integrity protection required", false), ("it has activated a DRB of the PDU session with integrity protection on", false)], deed := "offloads a DRB of the PDU session to the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedSessionMayGoToTheNgEnb.watch : Watch unprotectedSessionMayGoToTheNgEnb where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" unprotectedSessionMayGoToTheNgEnbCases

def integrityStaysOffCases : List SecurityCase :=
  [{ who := ["MN", "SN"], so := ["the UP security policy has integrity protection not needed"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["activates UP integrity protection"] },
   { who := ["MN", "SN"], so := ["the UP security policy has integrity protection preferred", "it is NGEN-DC"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["activates UP integrity protection"] },
   { who := ["SN"], so := ["the UP security policy has integrity protection preferred", "it is NE-DC", "the DRBs of the PDU session are offloaded to it"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["activates UP integrity protection"] }]

/-- With such a UE, integrity protection of user data stays off at both nodes when the policy does not need it; in NGEN-DC also when the policy prefers it; and then in NE-DC at the secondary node, for the DRBs moved there. -/
abbrev integrityStaysOff : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase integrityStaysOffCases
  demands x := x.done = false
  respected := { roles := ["MN"], facts := [("the UP security policy has integrity protection not needed", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "activates UP integrity protection", done := false }
  broken := { roles := ["MN"], facts := [("the UP security policy has integrity protection not needed", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "activates UP integrity protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityStaysOff.watch : Watch integrityStaysOff where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" integrityStaysOffCases

def snIndicatesNoIntegrityCases : List SecurityCase :=
  [{ who := ["SN"], so := ["the UP security policy has integrity protection preferred", "it is NE-DC", "the DRBs of the PDU session are offloaded to it"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["sets the UP integrity protection indication to off"] }]

/-- In that last case the secondary node sets its indication on integrity protection to off. -/
abbrev snIndicatesNoIntegrity : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snIndicatesNoIntegrityCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("the UP security policy has integrity protection preferred", true), ("it is NE-DC", true), ("the DRBs of the PDU session are offloaded to it", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "sets the UP integrity protection indication to off", done := true }
  broken := { roles := ["SN"], facts := [("the UP security policy has integrity protection preferred", true), ("it is NE-DC", true), ("the DRBs of the PDU session are offloaded to it", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "sets the UP integrity protection indication to off", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snIndicatesNoIntegrity.watch : Watch snIndicatesNoIntegrity where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" snIndicatesNoIntegrityCases

def eachGnbDecidesForItsSessionsCases : List SecurityCase :=
  [{ who := ["MN", "SN"], so := ["the UP security policy has integrity protection required", "it is NR-DC"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["makes the decision for the PDU sessions that end at it"] },
   { who := ["MN", "SN"], so := ["the UP security policy has integrity protection preferred", "it is NR-DC"], no := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["makes the decision for the PDU sessions that end at it"] }]

/-- In NR-DC, for a UE without this support and a policy that requires or prefers integrity protection, each node decides for the PDU sessions that end at it. -/
abbrev eachGnbDecidesForItsSessions : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase eachGnbDecidesForItsSessionsCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NR-DC", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "makes the decision for the PDU sessions that end at it", done := true }
  broken := { roles := ["MN"], facts := [("the UP security policy has integrity protection required", true), ("it is NR-DC", true), ("the UE indicated that it supports UP integrity protection with ng-eNB", false)], deed := "makes the decision for the PDU sessions that end at it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachGnbDecidesForItsSessions.watch : Watch eachGnbDecidesForItsSessions where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" eachGnbDecidesForItsSessionsCases

def policyDecidesForASupportingUeCases : List SecurityCase :=
  [{ who := ["MN", "SN"], so := ["the UE indicated that it supports UP integrity protection with ng-eNB"], deeds := ["decides as the UP security policy says for the PDU sessions that end at it", "gives all the DRBs of one PDU session the same integrity protection"] }]

/-- For a UE that supports integrity protection with an ng-eNB, each node follows the policy for the PDU sessions that end at it, and the DRBs of one session all have it on, or all off. -/
abbrev policyDecidesForASupportingUe : Rule (SecurityStep "decides on the UP integrity protection of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase policyDecidesForASupportingUeCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("the UE indicated that it supports UP integrity protection with ng-eNB", true)], deed := "decides as the UP security policy says for the PDU sessions that end at it", done := true }
  broken := { roles := ["MN"], facts := [("the UE indicated that it supports UP integrity protection with ng-eNB", true)], deed := "decides as the UP security policy says for the PDU sessions that end at it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyDecidesForASupportingUe.watch : Watch policyDecidesForASupportingUe where read := onOccasion "decides on the UP integrity protection of a PDU session in dual connectivity" policyDecidesForASupportingUeCases

def policyDecidesCipheringCases : List SecurityCase :=
  [{ who := ["MN", "SN"], deeds := ["decides as the UP security policy says for the PDU sessions that end at it", "gives all the DRBs of one PDU session the same ciphering"] }]

/-- Ciphering follows the policy in every variant, at the node where the PDU session ends, and is on for all the DRBs of one session or off for all. -/
abbrev policyDecidesCiphering : Rule (SecurityStep "decides on the UP ciphering of a PDU session in dual connectivity") where
  sources := [⟨"33.501", "6.10.4"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "SN"]
  applies x := x.inCase policyDecidesCipheringCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "decides as the UP security policy says for the PDU sessions that end at it", done := true }
  broken := { roles := ["MN"], deed := "decides as the UP security policy says for the PDU sessions that end at it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyDecidesCiphering.watch : Watch policyDecidesCiphering where read := onOccasion "decides on the UP ciphering of a PDU session in dual connectivity" policyDecidesCipheringCases

/-! ## mobility triggered by layer 1 or 2 (33.501 6.17) -/

def ltmRequestHoldsTheSecurityCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["gives the {KNG-RAN*, NCC} pair of each candidate cell in the HANDOVER REQUEST", "gives the UE 5G security capabilities in the HANDOVER REQUEST", "gives the ciphering and integrity algorithms of the serving cell in the HANDOVER REQUEST", "gives the UP security policy of the UE in the HANDOVER REQUEST", "gives the UE security context in the HANDOVER REQUEST"] }]

/-- The HANDOVER REQUEST to each candidate gNB holds, for each candidate cell, KNG-RAN* and its NCC, and with the UE context the 5G security capabilities, the algorithms of the serving cell and the UP security policy. -/
abbrev ltmRequestHoldsTheSecurity : Rule (SecurityStep "prepares LTM as the serving gNB, without dual connectivity") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ltmRequestHoldsTheSecurityCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "gives the {KNG-RAN*, NCC} pair of each candidate cell in the HANDOVER REQUEST", done := true }
  broken := { roles := ["gNB"], deed := "gives the {KNG-RAN*, NCC} pair of each candidate cell in the HANDOVER REQUEST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmRequestHoldsTheSecurity.watch : Watch ltmRequestHoldsTheSecurity where read := onOccasion "prepares LTM as the serving gNB, without dual connectivity" ltmRequestHoldsTheSecurityCases

def ltmCandidateAnswersCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it accepts a candidate cell"], deeds := ["gives the LTM configuration of each accepted cell in the HANDOVER REQUEST ACKNOWLEDGE", "gives the selected AS security algorithms in the LTM configuration", "gives the UP security activation status in the LTM configuration"] }]

/-- For the cells that it accepts, the candidate gNB answers with their configurations, which hold the selected AS algorithms and whether the protection of user data is active. -/
abbrev ltmCandidateAnswers : Rule (SecurityStep "receives a HANDOVER REQUEST that prepares LTM") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ltmCandidateAnswersCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it accepts a candidate cell", true)], deed := "gives the LTM configuration of each accepted cell in the HANDOVER REQUEST ACKNOWLEDGE", done := true }
  broken := { roles := ["gNB"], facts := [("it accepts a candidate cell", true)], deed := "gives the LTM configuration of each accepted cell in the HANDOVER REQUEST ACKNOWLEDGE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmCandidateAnswers.watch : Watch ltmCandidateAnswers where read := onOccasion "receives a HANDOVER REQUEST that prepares LTM" ltmCandidateAnswersCases

def ueGetsTheLtmConfigurationsCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["sends the UE an RRCReconfiguration with the LTM candidate configurations", "gives the selected AS security algorithms in the configurations", "gives the UP security activation status in the configurations"] }]

/-- The serving gNB passes the configurations to the UE in an RRCReconfiguration, with the same security data. -/
abbrev ueGetsTheLtmConfigurations : Rule (SecurityStep "has the LTM configurations of the candidate cells") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ueGetsTheLtmConfigurationsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "sends the UE an RRCReconfiguration with the LTM candidate configurations", done := true }
  broken := { roles := ["gNB"], deed := "sends the UE an RRCReconfiguration with the LTM candidate configurations", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueGetsTheLtmConfigurations.watch : Watch ueGetsTheLtmConfigurations where read := onOccasion "has the LTM configurations of the candidate cells" ueGetsTheLtmConfigurationsCases

def ltmKeysAreUpdatedCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["generates KNG-RAN* for each candidate cell as in A.11", "sends the candidate gNBs the new {KNG-RAN*, NCC} pair of each cell in an LTM Configuration Update"] }]

/-- The candidate cells then need other keys: the serving gNB generates KNG-RAN* again as in A.11, and sends the new pair of each cell in an LTM Configuration Update. -/
abbrev ltmKeysAreUpdated : Rule (SecurityStep "has a newly derived KgNB, or a new unused pair of {NCC, NH}, for a UE with LTM candidate cells") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ltmKeysAreUpdatedCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "generates KNG-RAN* for each candidate cell as in A.11", done := true }
  broken := { roles := ["gNB"], deed := "generates KNG-RAN* for each candidate cell as in A.11", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmKeysAreUpdated.watch : Watch ltmKeysAreUpdated where read := onOccasion "has a newly derived KgNB, or a new unused pair of {NCC, NH}, for a UE with LTM candidate cells" ltmKeysAreUpdatedCases

def cellSwitchTellsTheNccCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["gives the NCC of KNG-RAN* in the Cell Switch Command MAC CE"] }]

/-- The command for the cell switch tells the UE the NCC with which KNG-RAN* was derived. -/
abbrev cellSwitchTellsTheNcc : Rule (SecurityStep "orders a cell switch of LTM") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase cellSwitchTellsTheNccCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "gives the NCC of KNG-RAN* in the Cell Switch Command MAC CE", done := true }
  broken := { roles := ["gNB"], deed := "gives the NCC of KNG-RAN* in the Cell Switch Command MAC CE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchTellsTheNcc.watch : Watch cellSwitchTellsTheNcc where read := onOccasion "orders a cell switch of LTM" cellSwitchTellsTheNccCases

def ueSwitchesWithTheNewKeyCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives KNG-RAN* as in 6.9.2.3.4", "switches to the target gNB"] }]

/-- The UE derives KNG-RAN* as in 6.9.2.3.4 and goes to the target gNB. -/
abbrev ueSwitchesWithTheNewKey : Rule (SecurityStep "receives a Cell Switch Command MAC CE of LTM") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSwitchesWithTheNewKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KNG-RAN* as in 6.9.2.3.4", done := true }
  broken := { roles := ["UE"], deed := "derives KNG-RAN* as in 6.9.2.3.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSwitchesWithTheNewKey.watch : Watch ueSwitchesWithTheNewKey where read := onOccasion "receives a Cell Switch Command MAC CE of LTM" ueSwitchesWithTheNewKeyCases

def ltmTargetMayCorrectItsSecurityCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it gives the NSCI"], deeds := ["starts an intra-gNB-CU handover to refresh KNG-RAN*"] },
   { who := ["gNB"], so := ["it gives the UE 5G security capabilities"], deeds := ["updates the UE 5G security capabilities", "starts an intra-gNB-CU handover to indicate the selected algorithms"] },
   { who := ["gNB"], so := ["it gives a UP security policy"], deeds := ["starts an intra-gNB-CU handover to activate or de-activate the UP protection as the policy says"] }]

/-- What the AMF or the SMF sends then may lead the target gNB to correct the capabilities, and to an intra-gNB-CU handover that refreshes the key, follows the policy for user data, or tells the algorithms. -/
abbrev ltmTargetMayCorrectItsSecurity : Rule (SecurityStep "receives after an LTM cell switch a Path-Switch Acknowledge") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .may
  actors := ["gNB"]
  applies x := x.inCase ltmTargetMayCorrectItsSecurityCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it gives the NSCI", true)], deed := "starts an intra-gNB-CU handover to refresh KNG-RAN*", done := true }
  broken := { roles := ["gNB"], facts := [("it gives the NSCI", true)], deed := "starts an intra-gNB-CU handover to refresh KNG-RAN*", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmTargetMayCorrectItsSecurity.watch : Watch ltmTargetMayCorrectItsSecurity where read := onOccasion "receives after an LTM cell switch a Path-Switch Acknowledge" ltmTargetMayCorrectItsSecurityCases

def ltmConfigurationFollowsCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["it gives the NSCI"], deeds := ["releases or updates the LTM configuration at the candidate cells"] },
   { who := ["gNB"], so := ["it gives the UE 5G security capabilities"], deeds := ["releases or updates the LTM configuration at the candidate cells"] },
   { who := ["gNB"], so := ["it gives a UP security policy"], deeds := ["releases or updates the LTM configuration at the candidate cells"] }]

/-- In each of these cases the target gNB releases the LTM configuration of the candidate cells or brings it up to date. -/
abbrev ltmConfigurationFollows : Rule (SecurityStep "receives after an LTM cell switch a Path-Switch Acknowledge") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ltmConfigurationFollowsCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("it gives the NSCI", true)], deed := "releases or updates the LTM configuration at the candidate cells", done := true }
  broken := { roles := ["gNB"], facts := [("it gives the NSCI", true)], deed := "releases or updates the LTM configuration at the candidate cells", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigurationFollows.watch : Watch ltmConfigurationFollows where read := onOccasion "receives after an LTM cell switch a Path-Switch Acknowledge" ltmConfigurationFollowsCases

def ueFollowsTheLtmConfigurationCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["the configuration of the UE no longer matches"], deeds := ["updates the UE with the configuration that matches that of the network"] }]

/-- Where the UE needs it, the serving gNB then gives it the algorithms and the status of the protection of user data that match the network. -/
abbrev ueFollowsTheLtmConfiguration : Rule (SecurityStep "has changed the LTM configuration in the network") where
  sources := [⟨"33.501", "6.17.1"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase ueFollowsTheLtmConfigurationCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("the configuration of the UE no longer matches", true)], deed := "updates the UE with the configuration that matches that of the network", done := true }
  broken := { roles := ["gNB"], facts := [("the configuration of the UE no longer matches", true)], deed := "updates the UE with the configuration that matches that of the network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFollowsTheLtmConfiguration.watch : Watch ueFollowsTheLtmConfiguration where read := onOccasion "has changed the LTM configuration in the network" ueFollowsTheLtmConfigurationCases

def scgLtmIsSecuredLikeScpacCases : List SecurityCase :=
  [{ who := ["UE", "MN", "SN"], deeds := ["applies the security mechanism and procedures of 6.10.2.4"] }]

/-- A move by LTM between secondary nodes applies the mechanism and the procedures of 6.10.2.4. -/
abbrev scgLtmIsSecuredLikeScpac : Rule (SecurityStep "runs an inter-SN SCG LTM") where
  sources := [⟨"33.501", "6.17.2"⟩]
  strength := .must
  actors := ["UE", "MN", "NG-RAN", "SN"]
  applies x := x.inCase scgLtmIsSecuredLikeScpacCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "applies the security mechanism and procedures of 6.10.2.4", done := true }
  broken := { roles := ["UE"], deed := "applies the security mechanism and procedures of 6.10.2.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgLtmIsSecuredLikeScpac.watch : Watch scgLtmIsSecuredLikeScpac where read := onOccasion "runs an inter-SN SCG LTM" scgLtmIsSecuredLikeScpacCases

def mcgLtmFollowsTheSingleCaseCases : List SecurityCase :=
  [{ who := ["MN"], deeds := ["follows the procedure of 6.17.1"] },
   { who := ["MN"], so := ["KgNB is available"], deeds := ["gives the SN the KSN"] }]

/-- A move by LTM between master nodes goes as without dual connectivity. The master node gives KSN to the secondary node as soon as KgNB is there. -/
abbrev mcgLtmFollowsTheSingleCase : Rule (SecurityStep "runs an inter-MN MCG LTM with an SN") where
  sources := [⟨"33.501", "6.17.2"⟩]
  strength := .must
  actors := ["MN", "NG-RAN"]
  applies x := x.inCase mcgLtmFollowsTheSingleCaseCases
  demands x := x.done = true
  respected := { roles := ["MN"], deed := "follows the procedure of 6.17.1", done := true }
  broken := { roles := ["MN"], deed := "follows the procedure of 6.17.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mcgLtmFollowsTheSingleCase.watch : Watch mcgLtmFollowsTheSingleCase where read := onOccasion "runs an inter-MN MCG LTM with an SN" mcgLtmFollowsTheSingleCaseCases

def ueKeepsTheCounterInMcgLtmCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives the keys of the SN with the existing SN Counter", "sends the MN an RRC Reconfiguration Complete", "activates the chosen encryption, decryption and integrity protection keys with the SN"] }]

/-- The UE derives the keys of the secondary node with the SN Counter that it has, confirms to the master node, and activates its protection with the secondary node. -/
abbrev ueKeepsTheCounterInMcgLtm : Rule (SecurityStep "receives the MAC CE with the NCC in an inter-MN MCG LTM with an SN") where
  sources := [⟨"33.501", "6.17.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueKeepsTheCounterInMcgLtmCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives the keys of the SN with the existing SN Counter", done := true }
  broken := { roles := ["UE"], deed := "derives the keys of the SN with the existing SN Counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueKeepsTheCounterInMcgLtm.watch : Watch ueKeepsTheCounterInMcgLtm where read := onOccasion "receives the MAC CE with the NCC in an inter-MN MCG LTM with an SN" ueKeepsTheCounterInMcgLtmCases

def snDefersEarlyMessagesCases : List SecurityCase :=
  [{ who := ["SN"], no := ["it has received KSN"], deeds := ["defers the messages until the security activation"] }]

/-- Uplink messages that come before KSN wait at the secondary node until security is active. -/
abbrev snDefersEarlyMessages : Rule (SecurityStep "receives uplink messages of a UE during an inter-MN MCG LTM") where
  sources := [⟨"33.501", "6.17.2"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snDefersEarlyMessagesCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it has received KSN", false)], deed := "defers the messages until the security activation", done := true }
  broken := { roles := ["SN"], facts := [("it has received KSN", false)], deed := "defers the messages until the security activation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snDefersEarlyMessages.watch : Watch snDefersEarlyMessages where read := onOccasion "receives uplink messages of a UE during an inter-MN MCG LTM" snDefersEarlyMessagesCases

def snActivatesInMcgLtmCases : List SecurityCase :=
  [{ who := ["SN"], so := ["it has received KSN"], deeds := ["activates the chosen encryption, decryption and integrity protection with the UE"] }]

/-- Either of the two messages is enough: with the first that comes, the secondary node activates the protection, and does not wait for the other. It needs KSN for this; while KSN is missing it defers what it receives, as another rule says. -/
abbrev snActivatesInMcgLtm : Rule (SecurityStep "receives the first of the SN Reconfiguration Complete and the Random Access request of a UE in an inter-MN MCG LTM") where
  sources := [⟨"33.501", "6.17.2"⟩]
  strength := .must
  actors := ["SN", "NG-RAN"]
  applies x := x.inCase snActivatesInMcgLtmCases
  demands x := x.done = true
  respected := { roles := ["SN"], facts := [("it has received KSN", true)], deed := "activates the chosen encryption, decryption and integrity protection with the UE", done := true }
  broken := { roles := ["SN"], facts := [("it has received KSN", true)], deed := "activates the chosen encryption, decryption and integrity protection with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snActivatesInMcgLtm.watch : Watch snActivatesInMcgLtm where read := onOccasion "receives the first of the SN Reconfiguration Complete and the Random Access request of a UE in an inter-MN MCG LTM" snActivatesInMcgLtmCases

end FiveG.Security
