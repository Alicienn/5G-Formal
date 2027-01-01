import FiveG.Security.Packets

/-! Keys changed while they are in use (33.501 6.9.4).
A `refresh` gives new keys because a counter is about to run out; a `re-keying` comes from another KAMF or from a NAS COUNT that is new. `KgNB` stands for KeNB too where the node is an ng-eNB.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## who starts what (33.501 6.9.4.1) -/

def keyChangesArePossibleCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["supports the refresh of KgNB and of the RRC and UP keys on the fly", "supports the re-keying of KgNB and of the RRC and UP keys on the fly"] },
   { who := ["UE", "AMF"], deeds := ["supports the re-keying of KNASint and KNASenc on the fly"] }]

/-- The keys of the access stratum can be refreshed and re-keyed, and those of NAS re-keyed, while in use: KgNB when the PDCP COUNTs are about to wrap around, after an authentication, and when a native context is activated after a handover from E-UTRAN. -/
abbrev keyChangesArePossible : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "6.9.4.1"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase keyChangesArePossibleCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "supports the refresh of KgNB and of the RRC and UP keys on the fly", done := true }
  broken := { roles := ["UE"], deed := "supports the refresh of KgNB and of the RRC and UP keys on the fly", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyChangesArePossible.watch : Watch keyChangesArePossible where read := onProtectedOccasion "declares what it supports" keyChangesArePossibleCases

def nodeStartsTheRefreshCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["initiates an AS key refresh"] }]

/-- The gNB or the ng-eNB starts a refresh of the keys of the access stratum. -/
abbrev nodeStartsTheRefresh : Rule (SecurityStep "has PDCP COUNTs about to be used again with the same radio bearer identity and the same KgNB") where
  sources := [⟨"33.501", "6.9.4.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase nodeStartsTheRefreshCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "initiates an AS key refresh", done := true }
  broken := { roles := ["NG-RAN"], deed := "initiates an AS key refresh", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeStartsTheRefresh.watch : Watch nodeStartsTheRefresh where read := onProtectedOccasion "has PDCP COUNTs about to be used again with the same radio bearer identity and the same KgNB" nodeStartsTheRefreshCases

def amfStartsTheRekeyingCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is a 5G AS security context"], deeds := ["initiates the re-keying of the AS keys"] },
   { who := ["AMF"], so := ["it is a 5G NAS security context"], deeds := ["initiates the re-keying of KNASint and KNASenc"] }]

/-- The AMF starts the re-keying: of the access stratum for another AS security context, of NAS for another NAS security context. -/
abbrev amfStartsTheRekeying : Rule (SecurityStep "has a security context to activate that differs from the currently active one") where
  sources := [⟨"33.501", "6.9.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStartsTheRekeyingCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is a 5G AS security context", true)], deed := "initiates the re-keying of the AS keys", done := true }
  broken := { roles := ["AMF"], facts := [("it is a 5G AS security context", true)], deed := "initiates the re-keying of the AS keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStartsTheRekeying.watch : Watch amfStartsTheRekeying where read := onProtectedOccasion "has a security context to activate that differs from the currently active one" amfStartsTheRekeyingCases

def wholeHierarchyGoesDownwardsCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["re-keys KAMF first, then KNASenc and KNASint, then KgNB and its derived keys", "activates the NAS keys by a NAS SMC procedure"] }]

/-- KAMF comes first, then KNASenc and KNASint, then KgNB and the keys under it. A NAS security mode command procedure activates the keys of NAS. -/
abbrev wholeHierarchyGoesDownwards : Rule (SecurityStep "changes the whole key hierarchy on the fly") where
  sources := [⟨"33.501", "6.9.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase wholeHierarchyGoesDownwardsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "re-keys KAMF first, then KNASenc and KNASint, then KgNB and its derived keys", done := true }
  broken := { roles := ["AMF"], deed := "re-keys KAMF first, then KNASenc and KNASint, then KgNB and its derived keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeHierarchyGoesDownwards.watch : Watch wholeHierarchyGoesDownwards where read := onProtectedOccasion "changes the whole key hierarchy on the fly" wholeHierarchyGoesDownwardsCases

def asKeysChangeInTheCellCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["uses a procedure based on an intra-cell handover", "indicates to the UE to change the current KgNB"] },
   { who := ["NG-RAN"], so := ["it is an AS key re-keying"], deeds := ["indicates to the UE that a key change on-the-fly is taking place"] }]

/-- The node does this by a procedure based on a handover within the cell, in which it tells the UE to change its KgNB. In a re-keying it also tells it that the key changes on the fly. -/
abbrev asKeysChangeInTheCell : Rule (SecurityStep "changes the AS keys of a UE on the fly") where
  sources := [⟨"33.501", "6.9.4.1"⟩, ⟨"33.501", "6.9.4.4"⟩, ⟨"33.501", "6.9.4.5"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase asKeysChangeInTheCellCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "uses a procedure based on an intra-cell handover", done := true }
  broken := { roles := ["NG-RAN"], deed := "uses a procedure based on an intra-cell handover", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asKeysChangeInTheCell.watch : Watch asKeysChangeInTheCell where read := onProtectedOccasion "changes the AS keys of a UE on the fly" asKeysChangeInTheCellCases

/-! ## the keys of NAS (33.501 6.9.4.2 and 6.9.4.3) -/

def newKamfGivesNewNasKeysCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["derives new NAS keys from the new KAMF as in A.8"] }]

/-- New NAS keys are derived from it as A.8 says. -/
abbrev newKamfGivesNewNasKeys : Rule (SecurityStep "has a new KAMF from a primary authentication") where
  sources := [⟨"33.501", "6.9.4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase newKamfGivesNewNasKeysCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives new NAS keys from the new KAMF as in A.8", done := true }
  broken := { roles := ["UE"], deed := "derives new NAS keys from the new KAMF as in A.8", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKamfGivesNewNasKeys.watch : Watch newKamfGivesNewNasKeys where read := onProtectedOccasion "has a new KAMF from a primary authentication" newKamfGivesNewNasKeysCases

def nativeContextComesBackCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["takes the NAS keys into use by a NAS SMC procedure"] }]

/-- The UE and the AMF take its NAS keys into use by a NAS security mode command procedure. -/
abbrev nativeContextComesBack : Rule (SecurityStep "re-activates a non-current full native 5G security context after a handover from E-UTRAN") where
  sources := [⟨"33.501", "6.9.4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nativeContextComesBackCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the NAS keys into use by a NAS SMC procedure", done := true }
  broken := { roles := ["UE"], deed := "takes the NAS keys into use by a NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextComesBack.watch : Watch nativeContextComesBack where read := onProtectedOccasion "re-activates a non-current full native 5G security context after a handover from E-UTRAN" nativeContextComesBackCases

def nasCountDoesNotWrapCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["activates fresh NAS keys from a primary authentication or a native security context with sufficiently low NAS COUNTs before the wrap around"] }]

/-- Before this happens, the AMF activates fresh NAS keys from a primary authentication, or a native context whose NAS COUNTs are low enough. -/
abbrev nasCountDoesNotWrap : Rule (SecurityStep "has a NAS COUNT that is about to wrap around in the current security context") where
  sources := [⟨"33.501", "6.9.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nasCountDoesNotWrapCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "activates fresh NAS keys from a primary authentication or a native security context with sufficiently low NAS COUNTs before the wrap around", done := true }
  broken := { roles := ["AMF"], deed := "activates fresh NAS keys from a primary authentication or a native security context with sufficiently low NAS COUNTs before the wrap around", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasCountDoesNotWrap.watch : Watch nasCountDoesNotWrap where read := onProtectedOccasion "has a NAS COUNT that is about to wrap around in the current security context" nasCountDoesNotWrapCases

def amfMayRefreshInTwoWaysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["triggers a primary authentication"] },
   { who := ["AMF"], so := ["it has received an initial NAS message"], deeds := ["derives a new KAMF horizontally"] }]

/-- When a NAS COUNT is about to wrap around, or when its policy wants newer NAS keys, the AMF may run a primary authentication, or derive a new KAMF horizontally when it receives an initial NAS message. -/
abbrev amfMayRefreshInTwoWays : Rule (SecurityStep "determines that the NAS keys need a refresh") where
  sources := [⟨"33.501", "6.9.4.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayRefreshInTwoWaysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "triggers a primary authentication", done := true }
  broken := { roles := ["AMF"], deed := "triggers a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayRefreshInTwoWays.watch : Watch amfMayRefreshInTwoWays where read := onProtectedOccasion "determines that the NAS keys need a refresh" amfMayRefreshInTwoWaysCases

def horizontalRefreshNeedsAnInitialMessageCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it has received an initial NAS message"], deeds := ["derives a new KAMF horizontally"] }]

/-- Without an initial NAS message, whose uplink NAS COUNT it needs, it does not derive a new KAMF so. -/
abbrev horizontalRefreshNeedsAnInitialMessage : Rule (SecurityStep "determines that the NAS keys need a refresh") where
  sources := [⟨"33.501", "6.9.4.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase horizontalRefreshNeedsAnInitialMessageCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it has received an initial NAS message", false)], deed := "derives a new KAMF horizontally", done := false }
  broken := { roles := ["AMF"], facts := [("it has received an initial NAS message", false)], deed := "derives a new KAMF horizontally", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def horizontalRefreshNeedsAnInitialMessage.watch : Watch horizontalRefreshNeedsAnInitialMessage where read := onProtectedOccasion "determines that the NAS keys need a refresh" horizontalRefreshNeedsAnInitialMessageCases

def horizontalRefreshIsCarriedThroughCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["uses the uplink NAS COUNT of the initial NAS message in the derivation", "resets the uplink and downlink NAS COUNTs", "derives new NAS keys from the new KAMF and the algorithms in use"] },
   { who := ["AMF"], deeds := ["activates the new KAMF by a NAS SMC procedure"] }]

/-- The AMF uses the uplink NAS COUNT of the initial NAS message, sets the NAS COUNTs back, derives new NAS keys from the new KAMF for the algorithms in use, and activates the new KAMF by a NAS security mode command procedure. The UE does the same derivation, sets its NAS COUNTs back and derives the same NAS keys. -/
abbrev horizontalRefreshIsCarriedThrough : Rule (SecurityStep "refreshes the NAS keys by a horizontal derivation of KAMF") where
  sources := [⟨"33.501", "6.9.4.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase horizontalRefreshIsCarriedThroughCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the uplink NAS COUNT of the initial NAS message in the derivation", done := true }
  broken := { roles := ["UE"], deed := "uses the uplink NAS COUNT of the initial NAS message in the derivation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def horizontalRefreshIsCarriedThrough.watch : Watch horizontalRefreshIsCarriedThrough where read := onProtectedOccasion "refreshes the NAS keys by a horizontal derivation of KAMF" horizontalRefreshIsCarriedThroughCases

def horizontalRefreshReachesTheAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["AS security is established between the UE and the node"], deeds := ["derives a new initial KgNB from the new KAMF as in A.9", "associates the new initial KgNB with the NCC value 0"] },
   { who := ["AMF"], so := ["AS security is established between the UE and the node"], deeds := ["sends the new initial KgNB to the gNB or ng-eNB"] }]

/-- If the UE also has AS security, both sides derive a new initial KgNB from the new KAMF as A.9 says, with an NCC of zero, and the AMF sends it to the node, which starts its re-keying. -/
abbrev horizontalRefreshReachesTheAccess : Rule (SecurityStep "refreshes the NAS keys by a horizontal derivation of KAMF") where
  sources := [⟨"33.501", "6.9.4.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase horizontalRefreshReachesTheAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("AS security is established between the UE and the node", true)], deed := "derives a new initial KgNB from the new KAMF as in A.9", done := true }
  broken := { roles := ["UE"], facts := [("AS security is established between the UE and the node", true)], deed := "derives a new initial KgNB from the new KAMF as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def horizontalRefreshReachesTheAccess.watch : Watch horizontalRefreshReachesTheAccess where read := onProtectedOccasion "refreshes the NAS keys by a horizontal derivation of KAMF" horizontalRefreshReachesTheAccessCases

/-! ## the keys of the access stratum (33.501 6.9.4.4) -/

def rekeyingHasFourOccasionsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a partial native 5G security context is activated after a successful authentication"], deeds := ["initiates the re-keying of KgNB"] },
   { who := ["AMF"], so := ["the NAS and AS security contexts are synchronised in a handover"], deeds := ["initiates the re-keying of KgNB"] },
   { who := ["AMF"], so := ["a non-current full native 5G security context is re-activated after a handover from E-UTRAN"], deeds := ["initiates the re-keying of KgNB"] },
   { who := ["AMF"], so := ["a new KgNB is to be created from the current KAMF"], deeds := ["initiates the re-keying of KgNB"] }]

/-- The AMF may start it as part of activating a partial native context after a successful authentication, to bring the contexts of NAS and of the access stratum together in a handover, as part of activating a full native context again after a handover from E-UTRAN, or to make a new KgNB from the present KAMF. -/
abbrev rekeyingHasFourOccasions : Rule (SecurityStep "considers a re-keying of KgNB") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase rekeyingHasFourOccasionsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a partial native 5G security context is activated after a successful authentication", true)], deed := "initiates the re-keying of KgNB", done := true }
  broken := { roles := ["AMF"], facts := [("a partial native 5G security context is activated after a successful authentication", true)], deed := "initiates the re-keying of KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rekeyingHasFourOccasions.watch : Watch rekeyingHasFourOccasions where read := onProtectedOccasion "considers a re-keying of KgNB" rekeyingHasFourOccasionsCases

def rekeyingHasNoOtherOccasionCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["a partial native 5G security context is activated after a successful authentication", "the NAS and AS security contexts are synchronised in a handover", "a non-current full native 5G security context is re-activated after a handover from E-UTRAN", "a new KgNB is to be created from the current KAMF"], deeds := ["initiates the re-keying of KgNB"] }]

/-- In none of these four cases, it does not. -/
abbrev rekeyingHasNoOtherOccasion : Rule (SecurityStep "considers a re-keying of KgNB") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rekeyingHasNoOtherOccasionCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("a partial native 5G security context is activated after a successful authentication", false), ("the NAS and AS security contexts are synchronised in a handover", false), ("a non-current full native 5G security context is re-activated after a handover from E-UTRAN", false), ("a new KgNB is to be created from the current KAMF", false)], deed := "initiates the re-keying of KgNB", done := false }
  broken := { roles := ["AMF"], facts := [("a partial native 5G security context is activated after a successful authentication", false), ("the NAS and AS security contexts are synchronised in a handover", false), ("a non-current full native 5G security context is re-activated after a handover from E-UTRAN", false), ("a new KgNB is to be created from the current KAMF", false)], deed := "initiates the re-keying of KgNB", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rekeyingHasNoOtherOccasion.watch : Watch rekeyingHasNoOtherOccasion where read := onProtectedOccasion "considers a re-keying of KgNB" rekeyingHasNoOtherOccasionCases

def rekeyingUsesAFreshCountCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["derives the new KgNB from KAMF and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", "sends the new KgNB to the node in a NGAP UE CONTEXT MODIFICATION REQUEST"] },
   { who := ["AMF"], so := ["a new KgNB is to be created from the current KAMF"], deeds := ["runs a NAS SMC procedure first"] }]

/-- The AMF derives the new KgNB as A.9 says, from KAMF and the uplink NAS COUNT of the latest NAS SECURITY MODE COMPLETE. To make it from the present KAMF, it first runs a NAS security mode command procedure, which gives a NAS COUNT that is new. It sends KgNB to the node in a UE CONTEXT MODIFICATION REQUEST. -/
abbrev rekeyingUsesAFreshCount : Rule (SecurityStep "re-keys KgNB for a UE outside a handover") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rekeyingUsesAFreshCountCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "derives the new KgNB from KAMF and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["AMF"], deed := "derives the new KgNB from KAMF and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rekeyingUsesAFreshCount.watch : Watch rekeyingUsesAFreshCount where read := onProtectedOccasion "re-keys KgNB for a UE outside a handover" rekeyingUsesAFreshCountCases

def nodeRunsTheKeyChangeCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["runs the key change on-the-fly procedure with the UE", "takes the received KgNB as the basis of its KNG-RAN* derivation"] }]

/-- The node changes the keys with the UE, and derives KNG-RAN* from the KgNB received, by the same steps as in a handover. -/
abbrev nodeRunsTheKeyChange : Rule (SecurityStep "receives a new KgNB in a NGAP UE CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase nodeRunsTheKeyChangeCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "runs the key change on-the-fly procedure with the UE", done := true }
  broken := { roles := ["NG-RAN"], deed := "runs the key change on-the-fly procedure with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeRunsTheKeyChange.watch : Watch nodeRunsTheKeyChange where read := onProtectedOccasion "receives a new KgNB in a NGAP UE CONTEXT MODIFICATION REQUEST" nodeRunsTheKeyChangeCases

def ueDerivesATemporaryKgnbCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["derives a temporary KgNB from the KAMF of the current 5G NAS security context and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", "derives KNG-RAN* from the temporary KgNB"] }]

/-- The UE derives a temporary KgNB as A.9 says, from the KAMF of its current NAS security context and the uplink NAS COUNT of the latest NAS SECURITY MODE COMPLETE, and KNG-RAN* from it, as in a handover. -/
abbrev ueDerivesATemporaryKgnb : Rule (SecurityStep "is told that the procedure is a key change on-the-fly") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesATemporaryKgnbCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives a temporary KgNB from the KAMF of the current 5G NAS security context and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["UE"], deed := "derives a temporary KgNB from the KAMF of the current 5G NAS security context and the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesATemporaryKgnb.watch : Watch ueDerivesATemporaryKgnb where read := onProtectedOccasion "is told that the procedure is a key change on-the-fly" ueDerivesATemporaryKgnbCases

def failedRekeyingNeedsANewCountCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["has completed another NAS SMC procedure before it"] }]

/-- The AMF first completes another NAS security mode command procedure, so that KgNB is a new one. -/
abbrev failedRekeyingNeedsANewCount : Rule (SecurityStep "starts another re-keying of KgNB after one that failed") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase failedRekeyingNeedsANewCountCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "has completed another NAS SMC procedure before it", done := true }
  broken := { roles := ["AMF"], deed := "has completed another NAS SMC procedure before it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRekeyingNeedsANewCount.watch : Watch failedRekeyingNeedsANewCount where read := onProtectedOccasion "starts another re-keying of KgNB after one that failed" failedRekeyingNeedsANewCountCases

def oldNhIsDeletedCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "NG-RAN"], deeds := ["deletes any old NH"] }]

/-- The UE, the AMF and the node delete any old NH. -/
abbrev oldNhIsDeleted : Rule (SecurityStep "completes a UE context modification with a new KgNB") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase oldNhIsDeletedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deletes any old NH", done := true }
  broken := { roles := ["UE"], deed := "deletes any old NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldNhIsDeleted.watch : Watch oldNhIsDeleted where read := onProtectedOccasion "completes a UE context modification with a new KgNB" oldNhIsDeletedCases

def freshNhComesFromTheActiveKeyCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["uses the KAMF of the currently active 5G NAS security context"] },
   { who := ["AMF"], so := ["it is sent in a CreateUEContext Request, a HANDOVER REQUEST or a PATH SWITCH REQUEST ACKNOWLEDGE"], deeds := ["computes the value to send as in 6.9.2.3.2 and 6.9.2.3.3"] }]

/-- The UE and the AMF compute it from the KAMF of the NAS security context that is active. What the AMF sends in a CreateUEContext Request, a HANDOVER REQUEST or a PATH SWITCH REQUEST ACKNOWLEDGE follows 6.9.2.3.2 and 6.9.2.3.3. -/
abbrev freshNhComesFromTheActiveKey : Rule (SecurityStep "computes a fresh NH") where
  sources := [⟨"33.501", "6.9.4.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase freshNhComesFromTheActiveKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the KAMF of the currently active 5G NAS security context", done := true }
  broken := { roles := ["UE"], deed := "uses the KAMF of the currently active 5G NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshNhComesFromTheActiveKey.watch : Watch freshNhComesFromTheActiveKey where read := onProtectedOccasion "computes a fresh NH" freshNhComesFromTheActiveKeyCases

end FiveG.Security
