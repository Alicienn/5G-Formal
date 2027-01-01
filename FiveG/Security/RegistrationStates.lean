import FiveG.Security.Packets

/-! What becomes of the security contexts when a UE registers and de-registers (33.501 6.8.1.1), and of the keys when it goes from CM-IDLE to CM-CONNECTED and back (6.8.1.2, 6.8.1.3).
"The remaining security parameters" are those left once the mapped and the partial contexts are deleted. "KgNB" stands for KeNB too where the node is an ng-eNB. "The message that left CM-IDLE" is the initial NAS message: a REGISTRATION REQUEST, a SERVICE REQUEST or a CONTROL PLANE SERVICE REQUEST.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## states for each access (33.501 6.8.1.1.0 and 6.8.1.2.0) -/

def registrationStateIsPerAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["runs one state machine for 3GPP access and another for non-3GPP access"] },
   { who := ["AMF"], deeds := ["associates a registration state per access type with the UE"] },
   { who := ["UDM"], deeds := ["manages an independent registration procedure for each access"] }]

/-- The UE and the AMF each have one state machine for the registration over 3GPP access and another for non-3GPP access; the AMF ties a registration state to the UE for each access type. The UDM manages a separate registration procedure for each access. -/
abbrev registrationStateIsPerAccess : Rule (SecurityStep "keeps the registration state of a UE") where
  sources := [⟨"33.501", "6.8.1.1.0"⟩]
  strength := .must
  actors := ["UE", "AMF", "UDM"]
  applies x := x.inCase registrationStateIsPerAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "runs one state machine for 3GPP access and another for non-3GPP access", done := true }
  broken := { roles := ["UE"], deed := "runs one state machine for 3GPP access and another for non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationStateIsPerAccess.watch : Watch registrationStateIsPerAccess where read := onProtectedOccasion "keeps the registration state of a UE" registrationStateIsPerAccessCases

def connectionStateIsPerAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["runs one state machine for 3GPP access and another for non-3GPP access"] }]

/-- It is the same for the connection states: one state machine for each of the two accesses, in the UE and in the AMF. -/
abbrev connectionStateIsPerAccess : Rule (SecurityStep "keeps the connection state of a UE") where
  sources := [⟨"33.501", "6.8.1.2.0"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase connectionStateIsPerAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "runs one state machine for 3GPP access and another for non-3GPP access", done := true }
  broken := { roles := ["UE"], deed := "runs one state machine for 3GPP access and another for non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionStateIsPerAccess.watch : Watch connectionStateIsPerAccess where read := onProtectedOccasion "keeps the connection state of a UE" connectionStateIsPerAccessCases

/-! ## from RM-REGISTERED to RM-DEREGISTERED (33.501 6.8.1.1.1) -/

def deregisteringMessageIsProtectedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["there is a current 5G NAS security context"], deeds := ["protects the message with the current 5G NAS security context"] }]

/-- It is protected with the current 5G NAS security context, mapped or native, if there is one. -/
abbrev deregisteringMessageIsProtected : Rule (SecurityStep "sends a NAS message that leads to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase deregisteringMessageIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("there is a current 5G NAS security context", true)], deed := "protects the message with the current 5G NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("there is a current 5G NAS security context", true)], deed := "protects the message with the current 5G NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregisteringMessageIsProtected.watch : Watch deregisteringMessageIsProtected where read := onProtectedOccasion "sends a NAS message that leads to RM-DEREGISTERED" deregisteringMessageIsProtectedCases

def nativeContextBecomesCurrentCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["there is a full non-current native 5G NAS security context", "the current 5G NAS security context is mapped"], deeds := ["makes the non-current native context the current one"] },
   { who := ["UE", "AMF"], deeds := ["deletes the mapped and the partial 5G NAS security contexts"] }]

/-- When the UE de-registers, both sides first make a full native context that is not current the current one if the current one is mapped. Then they delete every mapped and every partial context. -/
abbrev nativeContextBecomesCurrent : Rule (SecurityStep "goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nativeContextBecomesCurrentCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("there is a full non-current native 5G NAS security context", true), ("the current 5G NAS security context is mapped", true)], deed := "makes the non-current native context the current one", done := true }
  broken := { roles := ["UE"], facts := [("there is a full non-current native 5G NAS security context", true), ("the current 5G NAS security context is mapped", true)], deed := "makes the non-current native context the current one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextBecomesCurrent.watch : Watch nativeContextBecomesCurrent where read := onProtectedOccasion "goes to RM-DEREGISTERED" nativeContextBecomesCurrentCases

def remainingParametersAreRemovedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is because of a registration reject"], no := ["24.501 gives another handling for this reject"], deeds := ["removes the remaining security parameters"] },
   { who := ["UE", "AMF"], so := ["it is initiated by the UDM or the ARPF", "the message is subscription withdrawn"], deeds := ["removes the remaining security parameters"] },
   { who := ["UE", "AMF"], so := ["it is a UE-initiated de-registration", "the reason is switch off"], deeds := ["removes the remaining security parameters other than the current native context"] }]

/-- The remaining security parameters are removed on both sides after a registration reject, unless 24.501 treats this reject otherwise; after a withdrawal of the subscription by the home network; and when the UE is switched off, all but the current native context. -/
abbrev remainingParametersAreRemoved : Rule (SecurityStep "goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase remainingParametersAreRemovedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is because of a registration reject", true), ("24.501 gives another handling for this reject", false)], deed := "removes the remaining security parameters", done := true }
  broken := { roles := ["UE"], facts := [("it is because of a registration reject", true), ("24.501 gives another handling for this reject", false)], deed := "removes the remaining security parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingParametersAreRemoved.watch : Watch remainingParametersAreRemoved where read := onProtectedOccasion "goes to RM-DEREGISTERED" remainingParametersAreRemovedCases

def nativeContextOutlivesSwitchOffCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is a UE-initiated de-registration", "the reason is switch off"], deeds := ["keeps the current native 5G NAS security context"] }]

/-- When the UE is switched off, the current native context should stay stored on both sides. -/
abbrev nativeContextOutlivesSwitchOff : Rule (SecurityStep "goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .should
  actors := ["UE", "AMF"]
  applies x := x.inCase nativeContextOutlivesSwitchOffCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is a UE-initiated de-registration", true), ("the reason is switch off", true)], deed := "keeps the current native 5G NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("it is a UE-initiated de-registration", true), ("the reason is switch off", true)], deed := "keeps the current native 5G NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextOutlivesSwitchOff.watch : Watch nativeContextOutlivesSwitchOff where read := onProtectedOccasion "goes to RM-DEREGISTERED" nativeContextOutlivesSwitchOffCases

def remainingParametersAreKeptCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is a UE-initiated de-registration"], no := ["the reason is switch off"], deeds := ["keeps all the remaining security parameters"] },
   { who := ["UE", "AMF"], so := ["it is an explicit AMF-initiated de-registration", "the type is re-registration required"], deeds := ["keeps all the remaining security parameters"] },
   { who := ["UE", "AMF"], so := ["it is an implicit AMF-initiated de-registration"], deeds := ["keeps all the remaining security parameters"] }]

/-- They are kept on both sides when the UE de-registers for another reason than its switching off, when the AMF de-registers it and asks it to register again, and when the AMF de-registers it implicitly. -/
abbrev remainingParametersAreKept : Rule (SecurityStep "goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase remainingParametersAreKeptCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is a UE-initiated de-registration", true), ("the reason is switch off", false)], deed := "keeps all the remaining security parameters", done := true }
  broken := { roles := ["UE"], facts := [("it is a UE-initiated de-registration", true), ("the reason is switch off", false)], deed := "keeps all the remaining security parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingParametersAreKept.watch : Watch remainingParametersAreKept where read := onProtectedOccasion "goes to RM-DEREGISTERED" remainingParametersAreKeptCases

def otherCasesFollowNasCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is because of a registration reject"], deeds := ["handles the remaining security parameters as 24.501 says"] },
   { who := ["UE", "AMF"], so := ["it enters the state without any of the procedures of 6.8.1.1.1"], deeds := ["handles the remaining security parameters as 24.501 says"] }]

/-- What is done after a registration reject depends on its cause, as 24.501 says; 24.501 also decides when the UE or the AMF comes to this state by none of these procedures. -/
abbrev otherCasesFollowNas : Rule (SecurityStep "goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase otherCasesFollowNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is because of a registration reject", true)], deed := "handles the remaining security parameters as 24.501 says", done := true }
  broken := { roles := ["UE"], facts := [("it is because of a registration reject", true)], deed := "handles the remaining security parameters as 24.501 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCasesFollowNas.watch : Watch otherCasesFollowNas where read := onProtectedOccasion "goes to RM-DEREGISTERED" otherCasesFollowNasCases

def storedContextFollowsTheUsimCases : List SecurityCase :=
  [{ who := ["ME"], so := ["it has a full native 5G NAS security context in volatile memory", "the USIM supports RM parameters storage"], deeds := ["stores the full native context on the USIM", "marks the context on the USIM as valid"] },
   { who := ["ME"], so := ["it has a full native 5G NAS security context in volatile memory"], no := ["the USIM supports RM parameters storage"], deeds := ["stores the full native context in its non-volatile memory", "marks the context in its non-volatile memory as valid"] },
   { who := ["ME"], so := ["it has a full native 5G NAS security context in volatile memory"], deeds := ["stores the NAS COUNTs of each access with their NAS connection identifier"] },
   { who := ["ME"], no := ["it has a full native 5G NAS security context in volatile memory"], deeds := ["marks the native contexts stored on the USIM or in its non-volatile memory as invalid"] }]

/-- A ME with a full native context in its volatile memory stores it, and marks it valid, on the USIM if this one can store such parameters, and in its own non-volatile memory if not. The NAS COUNTs of each access go with it, with the identifier of the NAS connection. A ME without one marks invalid what the USIM or its non-volatile memory still holds. -/
abbrev storedContextFollowsTheUsim : Rule (SecurityStep "stores its native 5G NAS security context when it goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase storedContextFollowsTheUsimCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("it has a full native 5G NAS security context in volatile memory", true), ("the USIM supports RM parameters storage", true)], deed := "stores the full native context on the USIM", done := true }
  broken := { roles := ["ME"], facts := [("it has a full native 5G NAS security context in volatile memory", true), ("the USIM supports RM parameters storage", true)], deed := "stores the full native context on the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedContextFollowsTheUsim.watch : Watch storedContextFollowsTheUsim where read := onProtectedOccasion "stores its native 5G NAS security context when it goes to RM-DEREGISTERED" storedContextFollowsTheUsimCases

def storedContextLeavesThingsOutCases : List SecurityCase :=
  [{ who := ["ME"], so := ["it has a full native 5G NAS security context in volatile memory"], deeds := ["stores KNASint or KNASenc with the context", "stores the UE security capabilities with the context"] },
   { who := ["ME"], so := ["it has a full native 5G NAS security context in volatile memory", "the USIM supports RM parameters storage"], deeds := ["keeps a native context in its non-volatile memory"] }]

/-- KNASint, KNASenc and the UE security capabilities are not stored with it. When the context is on the USIM, the ME keeps no native context in its non-volatile memory. -/
abbrev storedContextLeavesThingsOut : Rule (SecurityStep "stores its native 5G NAS security context when it goes to RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase storedContextLeavesThingsOutCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("it has a full native 5G NAS security context in volatile memory", true)], deed := "stores KNASint or KNASenc with the context", done := false }
  broken := { roles := ["ME"], facts := [("it has a full native 5G NAS security context in volatile memory", true)], deed := "stores KNASint or KNASenc with the context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedContextLeavesThingsOut.watch : Watch storedContextLeavesThingsOut where read := onProtectedOccasion "stores its native 5G NAS security context when it goes to RM-DEREGISTERED" storedContextLeavesThingsOutCases

/-! ## from RM-DEREGISTERED to RM-REGISTERED (33.501 6.8.1.1.2) -/

def storedContextIsRetrievedCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports RM parameters storage", "the context stored on the USIM is marked as valid"], no := ["a current 5G NAS security context is available in the ME"], deeds := ["retrieves the native context from the USIM"] },
   { who := ["ME"], so := ["the context stored in its non-volatile memory is marked as valid"], no := ["a current 5G NAS security context is available in the ME", "the USIM supports RM parameters storage"], deeds := ["retrieves the native context from its non-volatile memory"] }]

/-- A ME without a current context takes back the native one that is stored, if it is marked valid: from the USIM if this one can store such parameters, from its own non-volatile memory if not. -/
abbrev storedContextIsRetrieved : Rule (SecurityStep "starts to leave RM-DEREGISTERED in order to register") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase storedContextIsRetrievedCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("the context stored on the USIM is marked as valid", true), ("a current 5G NAS security context is available in the ME", false)], deed := "retrieves the native context from the USIM", done := true }
  broken := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("the context stored on the USIM is marked as valid", true), ("a current 5G NAS security context is available in the ME", false)], deed := "retrieves the native context from the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedContextIsRetrieved.watch : Watch storedContextIsRetrieved where read := onProtectedOccasion "starts to leave RM-DEREGISTERED in order to register" storedContextIsRetrievedCases

def invalidContextIsNotRetrievedCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports RM parameters storage"], no := ["the context stored on the USIM is marked as valid"], deeds := ["retrieves the native context from the USIM"] },
   { who := ["ME"], no := ["the USIM supports RM parameters storage", "the context stored in its non-volatile memory is marked as valid"], deeds := ["retrieves the native context from its non-volatile memory"] }]

/-- A stored context that is not marked valid is not taken back. -/
abbrev invalidContextIsNotRetrieved : Rule (SecurityStep "starts to leave RM-DEREGISTERED in order to register") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase invalidContextIsNotRetrievedCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("the context stored on the USIM is marked as valid", false)], deed := "retrieves the native context from the USIM", done := false }
  broken := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true), ("the context stored on the USIM is marked as valid", false)], deed := "retrieves the native context from the USIM", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidContextIsNotRetrieved.watch : Watch invalidContextIsNotRetrieved where read := onProtectedOccasion "starts to leave RM-DEREGISTERED in order to register" invalidContextIsNotRetrievedCases

def storedContextBecomesInvalidCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports RM parameters storage"], deeds := ["marks the context stored on the USIM as invalid"] },
   { who := ["ME"], no := ["the USIM supports RM parameters storage"], deeds := ["marks the context stored in its non-volatile memory as invalid"] }]

/-- From then on the stored context is marked invalid, on the USIM or in the non-volatile memory. -/
abbrev storedContextBecomesInvalid : Rule (SecurityStep "starts to leave RM-DEREGISTERED in order to register") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase storedContextBecomesInvalidCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true)], deed := "marks the context stored on the USIM as invalid", done := true }
  broken := { roles := ["ME"], facts := [("the USIM supports RM parameters storage", true)], deed := "marks the context stored on the USIM as invalid", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedContextBecomesInvalid.watch : Watch storedContextBecomesInvalid where read := onProtectedOccasion "starts to leave RM-DEREGISTERED in order to register" storedContextBecomesInvalidCases

def retrievedContextIsCompletedCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["derives KNASint and KNASenc from KAMF", "makes the context with these keys the current 5G NAS security context"] }]

/-- The ME derives KNASint and KNASenc from KAMF, and the context with these keys becomes the current one. -/
abbrev retrievedContextIsCompleted : Rule (SecurityStep "has retrieved its stored native 5G NAS security context") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase retrievedContextIsCompletedCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "derives KNASint and KNASenc from KAMF", done := true }
  broken := { roles := ["ME"], deed := "derives KNASint and KNASenc from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedContextIsCompleted.watch : Watch retrievedContextIsCompleted where read := onProtectedOccasion "has retrieved its stored native 5G NAS security context" retrievedContextIsCompletedCases

def countsAreUpdatedInMemoryCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["updates in volatile memory the NAS COUNTs and the NAS connection identifier of this access"] }]

/-- The ME keeps up to date in its volatile memory the NAS COUNTs of this access, with the identifier of the NAS connection. -/
abbrev countsAreUpdatedInMemory : Rule (SecurityStep "protects a NAS message with a 5G NAS security context") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase countsAreUpdatedInMemoryCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "updates in volatile memory the NAS COUNTs and the NAS connection identifier of this access", done := true }
  broken := { roles := ["ME"], deed := "updates in volatile memory the NAS COUNTs and the NAS connection identifier of this access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsAreUpdatedInMemory.watch : Watch countsAreUpdatedInMemory where read := onProtectedOccasion "protects a NAS message with a 5G NAS security context" countsAreUpdatedInMemoryCases

def contextIsStoredAfterAFailureCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["stores the 5G NAS security context with the NAS COUNTs and the NAS connection identifier of this access on the USIM or in non-volatile memory", "marks the stored context as valid"] }]

/-- The ME stores the context again, on the USIM or in its non-volatile memory, with the NAS COUNTs of this access as they are now and the identifier of the NAS connection, and marks it valid. -/
abbrev contextIsStoredAfterAFailure : Rule (SecurityStep "fails to leave RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase contextIsStoredAfterAFailureCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "stores the 5G NAS security context with the NAS COUNTs and the NAS connection identifier of this access on the USIM or in non-volatile memory", done := true }
  broken := { roles := ["ME"], deed := "stores the 5G NAS security context with the NAS COUNTs and the NAS connection identifier of this access on the USIM or in non-volatile memory", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIsStoredAfterAFailure.watch : Watch contextIsStoredAfterAFailure where read := onProtectedOccasion "fails to leave RM-DEREGISTERED" contextIsStoredAfterAFailureCases

def registrationUsesTheContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends a REGISTRATION REQUEST", "protects its integrity with the NAS COUNTs and the NAS connection identifier of this access"] }]

/-- The UE sends a REGISTRATION REQUEST whose integrity is protected with the NAS COUNTs and the identifier of the NAS connection of this access. -/
abbrev registrationUsesTheContext : Rule (SecurityStep "registers with a full native 5G NAS security context") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registrationUsesTheContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends a REGISTRATION REQUEST", done := true }
  broken := { roles := ["UE"], deed := "sends a REGISTRATION REQUEST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationUsesTheContext.watch : Watch registrationUsesTheContext where read := onProtectedOccasion "registers with a full native 5G NAS security context" registrationUsesTheContextCases

def usedContextBecomesCurrentCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["deletes any existing current 5G security context", "makes the context that the UE used the current one"] }]

/-- The AMF deletes the current context, if there is one, and the context that the UE used becomes the current one. -/
abbrev usedContextBecomesCurrent : Rule (SecurityStep "receives a REGISTRATION REQUEST protected with a 5G NAS security context that is not its current one") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase usedContextBecomesCurrentCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "deletes any existing current 5G security context", done := true }
  broken := { roles := ["AMF"], deed := "deletes any existing current 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedContextBecomesCurrent.watch : Watch usedContextBecomesCurrent where read := onProtectedOccasion "receives a REGISTRATION REQUEST protected with a 5G NAS security context that is not its current one" usedContextBecomesCurrentCases

def missingContextBringsAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it has a full native 5G NAS security context of the UE", "the UE is let in without authentication for emergency services"], deeds := ["runs a primary authentication"] }]

/-- Without a full native context of the UE, because the request was not protected or because the context is no longer stored, the AMF runs a primary authentication, unless the UE is let in without authentication for emergency services. -/
abbrev missingContextBringsAuthentication : Rule (SecurityStep "receives a REGISTRATION REQUEST of a UE that leaves RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase missingContextBringsAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has a full native 5G NAS security context of the UE", false), ("the UE is let in without authentication for emergency services", false)], deed := "runs a primary authentication", done := true }
  broken := { roles := ["AMF"], facts := [("it has a full native 5G NAS security context of the UE", false), ("the UE is let in without authentication for emergency services", false)], deed := "runs a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingContextBringsAuthentication.watch : Watch missingContextBringsAuthentication where read := onProtectedOccasion "receives a REGISTRATION REQUEST of a UE that leaves RM-DEREGISTERED" missingContextBringsAuthenticationCases

def authenticationMayComeAnywayCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it has a full native 5G NAS security context of the UE"], deeds := ["runs a primary authentication", "runs a NAS SMC procedure after the authentication"] }]

/-- With such a context, the policy of the AMF may still call for a new primary authentication and a NAS security mode command procedure. -/
abbrev authenticationMayComeAnyway : Rule (SecurityStep "receives a REGISTRATION REQUEST of a UE that leaves RM-DEREGISTERED") where
  sources := [⟨"33.501", "6.8.1.1.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase authenticationMayComeAnywayCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it has a full native 5G NAS security context of the UE", true)], deed := "runs a primary authentication", done := true }
  broken := { roles := ["AMF"], facts := [("it has a full native 5G NAS security context of the UE", true)], deed := "runs a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationMayComeAnyway.watch : Watch authenticationMayComeAnyway where read := onProtectedOccasion "receives a REGISTRATION REQUEST of a UE that leaves RM-DEREGISTERED" authenticationMayComeAnywayCases

def newKeysNeedACommandCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends a NAS SECURITY MODE COMMAND"] },
   { who := ["AMF"], so := ["the REGISTRATION REQUEST asked for PDU sessions to be re-activated"], deeds := ["runs the NAS SMC procedure before the AS SMC"] }]

/-- After a primary authentication, the AMF sends a NAS SECURITY MODE COMMAND to take the new NAS keys into use; if the UE asked for PDU sessions to be re-activated, it does so before the AS security mode command. -/
abbrev newKeysNeedACommand : Rule (SecurityStep "has run a primary authentication with a registered or registering UE") where
  sources := [⟨"33.501", "6.8.1.1.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newKeysNeedACommandCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends a NAS SECURITY MODE COMMAND", done := true }
  broken := { roles := ["AMF"], deed := "sends a NAS SECURITY MODE COMMAND", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKeysNeedACommand.watch : Watch newKeysNeedACommand where read := onProtectedOccasion "has run a primary authentication with a registered or registering UE" newKeysNeedACommandCases

def countsRestartWithTheKeyCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the authentication is successful"], deeds := ["sets the uplink and downlink NAS COUNTs to zero"] }]

/-- Both sides set the uplink and the downlink NAS COUNT for the new KAMF to their start value, zero. -/
abbrev countsRestartWithTheKey : Rule (SecurityStep "has run a primary authentication with a registered or registering UE") where
  sources := [⟨"33.501", "6.8.1.1.2.3"⟩, ⟨"33.501", "6.8.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase countsRestartWithTheKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the authentication is successful", true)], deed := "sets the uplink and downlink NAS COUNTs to zero", done := true }
  broken := { roles := ["UE"], facts := [("the authentication is successful", true)], deed := "sets the uplink and downlink NAS COUNTs to zero", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsRestartWithTheKey.watch : Watch countsRestartWithTheKey where read := onProtectedOccasion "has run a primary authentication with a registered or registering UE" countsRestartWithTheKeyCases

def commandUsesTheNewKeysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["protects the NAS SECURITY MODE COMMAND with the new NAS keys"] },
   { who := ["UE"], deeds := ["protects the NAS SECURITY MODE COMPLETE with the new NAS keys"] }]

/-- The NAS SECURITY MODE COMMAND and the NAS SECURITY MODE COMPLETE are both protected with the new NAS keys. -/
abbrev commandUsesTheNewKeys : Rule (SecurityStep "takes new NAS keys into use by a NAS SMC procedure") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.1.2.3"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase commandUsesTheNewKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "protects the NAS SECURITY MODE COMMAND with the new NAS keys", done := true }
  broken := { roles := ["AMF"], deed := "protects the NAS SECURITY MODE COMMAND with the new NAS keys", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandUsesTheNewKeys.watch : Watch commandUsesTheNewKeys where read := onProtectedOccasion "takes new NAS keys into use by a NAS SMC procedure" commandUsesTheNewKeysCases

def completeStartsTheCountCases : List SecurityCase :=
  [{ who := ["UE"], so := ["KAMF comes from a primary authentication just run"], deeds := ["gives the NAS SECURITY MODE COMPLETE the start value of the uplink NAS COUNT"] }]

/-- After a primary authentication, the NAS SECURITY MODE COMPLETE carries the start value of the uplink NAS COUNT, from which KgNB is derived. -/
abbrev completeStartsTheCount : Rule (SecurityStep "takes new NAS keys into use by a NAS SMC procedure") where
  sources := [⟨"33.501", "6.8.1.1.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completeStartsTheCountCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("KAMF comes from a primary authentication just run", true)], deed := "gives the NAS SECURITY MODE COMPLETE the start value of the uplink NAS COUNT", done := true }
  broken := { roles := ["UE"], facts := [("KAMF comes from a primary authentication just run", true)], deed := "gives the NAS SECURITY MODE COMPLETE the start value of the uplink NAS COUNT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeStartsTheCount.watch : Watch completeStartsTheCount where read := onProtectedOccasion "takes new NAS keys into use by a NAS SMC procedure" completeStartsTheCountCases

def changedAlgorithmsNeedACommandCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends a NAS SECURITY MODE COMMAND with the new NAS algorithm identifiers"] }]

/-- The AMF tells the UE the new algorithms in a NAS SECURITY MODE COMMAND, which also takes the keys derived again into use. -/
abbrev changedAlgorithmsNeedACommand : Rule (SecurityStep "takes over a UE at its registration with other NAS algorithms than those of the source AMF") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase changedAlgorithmsNeedACommandCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends a NAS SECURITY MODE COMMAND with the new NAS algorithm identifiers", done := true }
  broken := { roles := ["AMF"], deed := "sends a NAS SECURITY MODE COMMAND with the new NAS algorithm identifiers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAlgorithmsNeedACommand.watch : Watch changedAlgorithmsNeedACommand where read := onProtectedOccasion "takes over a UE at its registration with other NAS algorithms than those of the source AMF" changedAlgorithmsNeedACommandCases

def secondAccessUsesTheContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["takes the available full 5G NAS security context into use directly", "protects the REGISTRATION REQUEST with it and the NAS COUNTs of this access"] }]

/-- The UE takes the full native context that both sides have into use at once, and protects the REGISTRATION REQUEST with it and with the NAS COUNTs of this second access. -/
abbrev secondAccessUsesTheContext : Rule (SecurityStep "registers over a second access with the AMF that serves it over the first") where
  sources := [⟨"33.501", "6.8.1.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase secondAccessUsesTheContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the available full 5G NAS security context into use directly", done := true }
  broken := { roles := ["UE"], deed := "takes the available full 5G NAS security context into use directly", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondAccessUsesTheContext.watch : Watch secondAccessUsesTheContext where read := onProtectedOccasion "registers over a second access with the AMF that serves it over the first" secondAccessUsesTheContextCases

def secondAccessMayAuthenticateCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["runs a new primary authentication"] }]

/-- The AMF may run a new primary authentication in this registration. -/
abbrev secondAccessMayAuthenticate : Rule (SecurityStep "has a UE that registers over a second access") where
  sources := [⟨"33.501", "6.8.1.1.2.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase secondAccessMayAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "runs a new primary authentication", done := true }
  broken := { roles := ["AMF"], deed := "runs a new primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondAccessMayAuthenticate.watch : Watch secondAccessMayAuthenticate where read := onProtectedOccasion "has a UE that registers over a second access" secondAccessMayAuthenticateCases

def newContextReachesBothAccessesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["runs a NAS SMC procedure over the access of the authentication with the NAS COUNTs of this access"] },
   { who := ["AMF"], so := ["the UE is in CM-CONNECTED on the other access"], deeds := ["runs a NAS SMC procedure over the other access with the NAS COUNTs of that access"] }]

/-- The AMF takes the new partial context into use over the access of the authentication, with a NAS SECURITY MODE COMMAND and the NAS COUNTs of this access. Over the other access, where the UE is connected, it takes another one, with the NAS COUNTs of that access, as 6.4.2.2 says. -/
abbrev newContextReachesBothAccesses : Rule (SecurityStep "has run a primary authentication with a UE registered over both accesses") where
  sources := [⟨"33.501", "6.8.1.1.2.4"⟩, ⟨"33.501", "6.8.1.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newContextReachesBothAccessesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "runs a NAS SMC procedure over the access of the authentication with the NAS COUNTs of this access", done := true }
  broken := { roles := ["AMF"], deed := "runs a NAS SMC procedure over the access of the authentication with the NAS COUNTs of this access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextReachesBothAccesses.watch : Watch newContextReachesBothAccesses where read := onProtectedOccasion "has run a primary authentication with a UE registered over both accesses" newContextReachesBothAccessesCases

/-! ## from CM-IDLE to CM-CONNECTED and back (33.501 6.8.1.2) -/

def initialMessageUsesTheContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends an initial NAS message"] },
   { who := ["UE"], so := ["a full native 5G NAS security context is available in the UE and the AMF"], deeds := ["takes this context into use directly", "protects the initial NAS message with this context"] },
   { who := ["UE"], so := ["it has a current 5G NAS security context"], deeds := ["protects the integrity of the initial NAS message with the NAS COUNTs and the NAS connection identifier of this access"] },
   { who := ["ME"], no := ["it has a current 5G NAS security context"], deeds := ["signals in the initial NAS message that no key is available"] }]

/-- The UE sends an initial NAS message. If it has a full native NAS security context in common with the AMF, it takes it into use at once for this message. With a current context, mapped or native, it protects the integrity of this message with the NAS COUNTs and the identifier of the NAS connection of this access. Without one, the ME tells in this message that it has no key. -/
abbrev initialMessageUsesTheContext : Rule (SecurityStep "leaves CM-IDLE for CM-CONNECTED") where
  sources := [⟨"33.501", "6.8.1.2.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase initialMessageUsesTheContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends an initial NAS message", done := true }
  broken := { roles := ["UE"], deed := "sends an initial NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialMessageUsesTheContext.watch : Watch initialMessageUsesTheContext where read := onProtectedOccasion "leaves CM-IDLE for CM-CONNECTED" initialMessageUsesTheContextCases

def noKeyIsSaidOnlyWithoutOneCases : List SecurityCase :=
  [{ who := ["ME"], so := ["it has a current 5G NAS security context"], deeds := ["signals in the initial NAS message that no key is available"] }]

/-- A ME with a current context does not say that it has no key. -/
abbrev noKeyIsSaidOnlyWithoutOne : Rule (SecurityStep "leaves CM-IDLE for CM-CONNECTED") where
  sources := [⟨"33.501", "6.8.1.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase noKeyIsSaidOnlyWithoutOneCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("it has a current 5G NAS security context", true)], deed := "signals in the initial NAS message that no key is available", done := false }
  broken := { roles := ["ME"], facts := [("it has a current 5G NAS security context", true)], deed := "signals in the initial NAS message that no key is available", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noKeyIsSaidOnlyWithoutOne.watch : Watch noKeyIsSaidOnlyWithoutOne where read := onProtectedOccasion "leaves CM-IDLE for CM-CONNECTED" noKeyIsSaidOnlyWithoutOneCases

def amfCanCheckTheNeedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["can check whether a new authentication is required"] }]

/-- The AMF should be able to check whether a new authentication is needed, for instance after a handover between operators. -/
abbrev amfCanCheckTheNeed : Rule (SecurityStep "has a UE that goes to CM-CONNECTED") where
  sources := [⟨"33.501", "6.8.1.2.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase amfCanCheckTheNeedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "can check whether a new authentication is required", done := true }
  broken := { roles := ["AMF"], deed := "can check whether a new authentication is required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfCanCheckTheNeed.watch : Watch amfCanCheckTheNeed where read := onProtectedOccasion "has a UE that goes to CM-CONNECTED" amfCanCheckTheNeedCases

def bearersAreAskedByNasCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends a SERVICE REQUEST or a REGISTRATION REQUEST with PDU session(s) to be re-activated"] }]

/-- The UE starts this by a SERVICE REQUEST, or by a REGISTRATION REQUEST that asks for PDU sessions to be re-activated. -/
abbrev bearersAreAskedByNas : Rule (SecurityStep "wants protected radio bearers over 3GPP access") where
  sources := [⟨"33.501", "6.8.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bearersAreAskedByNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends a SERVICE REQUEST or a REGISTRATION REQUEST with PDU session(s) to be re-activated", done := true }
  broken := { roles := ["UE"], deed := "sends a SERVICE REQUEST or a REGISTRATION REQUEST with PDU session(s) to be re-activated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersAreAskedByNas.watch : Watch bearersAreAskedByNas where read := onProtectedOccasion "wants protected radio bearers over 3GPP access" bearersAreAskedByNasCases

def amfMayStartTheBearersCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["downlink user data or signalling is pending"], deeds := ["initiates the protection of radio bearers"] }]

/-- The AMF may set up protected radio bearers all the same when user data or signalling waits for the UE. -/
abbrev amfMayStartTheBearers : Rule (SecurityStep "receives a REGISTRATION REQUEST that asks for no PDU session to be re-activated") where
  sources := [⟨"33.501", "6.8.1.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayStartTheBearersCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("downlink user data or signalling is pending", true)], deed := "initiates the protection of radio bearers", done := true }
  broken := { roles := ["AMF"], facts := [("downlink user data or signalling is pending", true)], deed := "initiates the protection of radio bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayStartTheBearers.watch : Watch amfMayStartTheBearers where read := onProtectedOccasion "receives a REGISTRATION REQUEST that asks for no PDU session to be re-activated" amfMayStartTheBearersCases

def kgnbComesFromTheRightCountCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["uses the KDF of Annex A", "uses the KAMF of the current 5G NAS security context", "takes the uplink NAS COUNT of 3GPP access"] },
   { who := ["UE", "AMF"], no := ["a NAS SMC procedure came after the message that left CM-IDLE"], deeds := ["uses the uplink NAS COUNT of the message that left CM-IDLE"] },
   { who := ["UE", "AMF"], so := ["a NAS SMC procedure came after the message that left CM-IDLE"], deeds := ["uses the uplink NAS COUNT of the most recent NAS SECURITY MODE COMPLETE"] },
   { who := ["UE", "AMF"], so := ["a primary authentication created KAMF in this procedure"], deeds := ["uses the start value of the uplink NAS COUNT", "uses the fresh KAMF"] }]

/-- The UE and the AMF derive it with the function of Annex A, from the KAMF of the current NAS security context and an uplink NAS COUNT of 3GPP access. This is the one of the message that left CM-IDLE if no NAS security mode command procedure came after it, the one of the latest NAS SECURITY MODE COMPLETE if one did; after a primary authentication, this is the start value, with the fresh KAMF. A UE that used Control Plane CIoT optimisation does the same. -/
abbrev kgnbComesFromTheRightCount : Rule (SecurityStep "derives the initial KgNB or KeNB for a UE") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.1.2.3"⟩, ⟨"33.501", "6.8.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase kgnbComesFromTheRightCountCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the KDF of Annex A", done := true }
  broken := { roles := ["UE"], deed := "uses the KDF of Annex A", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kgnbComesFromTheRightCount.watch : Watch kgnbComesFromTheRightCount where read := onProtectedOccasion "derives the initial KgNB or KeNB for a UE" kgnbComesFromTheRightCountCases

def olderCountIsNotUsedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["a NAS SMC procedure came after the message that left CM-IDLE"], deeds := ["uses the uplink NAS COUNT of the message that left CM-IDLE"] }]

/-- Once there was a NAS SECURITY MODE COMPLETE, the NAS COUNT of the earlier message no longer serves. -/
abbrev olderCountIsNotUsed : Rule (SecurityStep "derives the initial KgNB or KeNB for a UE") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase olderCountIsNotUsedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("a NAS SMC procedure came after the message that left CM-IDLE", true)], deed := "uses the uplink NAS COUNT of the message that left CM-IDLE", done := false }
  broken := { roles := ["UE"], facts := [("a NAS SMC procedure came after the message that left CM-IDLE", true)], deed := "uses the uplink NAS COUNT of the message that left CM-IDLE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def olderCountIsNotUsed.watch : Watch olderCountIsNotUsed where read := onProtectedOccasion "derives the initial KgNB or KeNB for a UE" olderCountIsNotUsedCases

def amfGivesKgnbCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives it to the serving gNB or ng-eNB in the INITIAL CONTEXT SETUP"] }]

/-- The AMF gives it to the serving node in the NGAP procedure INITIAL CONTEXT SETUP. -/
abbrev amfGivesKgnb : Rule (SecurityStep "has derived the initial KgNB or KeNB for a UE that leaves CM-IDLE") where
  sources := [⟨"33.501", "6.8.1.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesKgnbCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives it to the serving gNB or ng-eNB in the INITIAL CONTEXT SETUP", done := true }
  broken := { roles := ["AMF"], deed := "gives it to the serving gNB or ng-eNB in the INITIAL CONTEXT SETUP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesKgnb.watch : Watch amfGivesKgnb where read := onProtectedOccasion "has derived the initial KgNB or KeNB for a UE that leaves CM-IDLE" amfGivesKgnbCases

def ranSendsTheAsCommandCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["sends an AS SMC to the UE"] }]

/-- The gNB or the ng-eNB sends the UE an AS SECURITY MODE COMMAND, to activate the security of the access stratum with this KgNB. -/
abbrev ranSendsTheAsCommand : Rule (SecurityStep "sets up radio bearers after a SERVICE REQUEST, or a REGISTRATION REQUEST that asked for PDU sessions to be re-activated") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.2.2"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranSendsTheAsCommandCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "sends an AS SMC to the UE", done := true }
  broken := { roles := ["NG-RAN"], deed := "sends an AS SMC to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranSendsTheAsCommand.watch : Watch ranSendsTheAsCommand where read := onProtectedOccasion "sets up radio bearers after a SERVICE REQUEST, or a REGISTRATION REQUEST that asked for PDU sessions to be re-activated" ranSendsTheAsCommandCases

def trafficKeysComeFromKgnbCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["derives the RRC protection keys and the UP protection keys from it"] }]

/-- The UE and the node derive the keys of RRC and of user data from it, as 6.2 describes. -/
abbrev trafficKeysComeFromKgnb : Rule (SecurityStep "has a new initial KgNB or KeNB") where
  sources := [⟨"33.501", "6.8.1.1.2.2"⟩, ⟨"33.501", "6.8.1.2.1"⟩, ⟨"33.501", "6.8.1.2.2"⟩, ⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase trafficKeysComeFromKgnbCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives the RRC protection keys and the UP protection keys from it", done := true }
  broken := { roles := ["UE"], deed := "derives the RRC protection keys and the UP protection keys from it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficKeysComeFromKgnb.watch : Watch trafficKeysComeFromKgnb where read := onProtectedOccasion "has a new initial KgNB or KeNB" trafficKeysComeFromKgnbCases

def asSecurityEndsWithTheConnectionCases : List SecurityCase :=
  [{ who := ["UE", "NG-RAN"], deeds := ["releases all radio bearers", "deletes the AS security context and its keys"] }]

/-- When the RRC connection is released, the UE and the node release all the radio bearers, and delete the AS security context and the keys that they hold for it. -/
abbrev asSecurityEndsWithTheConnection : Rule (SecurityStep "goes from CM-CONNECTED to CM-IDLE") where
  sources := [⟨"33.501", "6.8.1.2.1"⟩, ⟨"33.501", "6.8.1.2.4"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase asSecurityEndsWithTheConnectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "releases all radio bearers", done := true }
  broken := { roles := ["UE"], deed := "releases all radio bearers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asSecurityEndsWithTheConnection.watch : Watch asSecurityEndsWithTheConnection where read := onProtectedOccasion "goes from CM-CONNECTED to CM-IDLE" asSecurityEndsWithTheConnectionCases

def nasContextSurvivesCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["keeps the 5G NAS security context stored"] }]

/-- The UE and the AMF keep the NAS security context. -/
abbrev nasContextSurvives : Rule (SecurityStep "goes from CM-CONNECTED to CM-IDLE") where
  sources := [⟨"33.501", "6.8.1.2.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasContextSurvivesCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "keeps the 5G NAS security context stored", done := true }
  broken := { roles := ["UE"], deed := "keeps the 5G NAS security context stored", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasContextSurvives.watch : Watch nasContextSurvives where read := onProtectedOccasion "goes from CM-CONNECTED to CM-IDLE" nasContextSurvivesCases

/-! ## non-3GPP access (33.501 6.8.1.2.3) -/

def ipsecProtectsNonThreeGppCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["establishes an IPsec tunnel with the other side", "gives each child SA key material of its own as in RFC 7296"] },
   { who := ["N3IWF"], so := ["a PDU session is set up"], deeds := ["determines the number of child SAs and the QoS profiles of each from the policies and the configuration"] }]

/-- An IPsec tunnel is set up between the UE and the N3IWF. Each of its child SAs has key material of its own, exchanged as RFC 7296 says. The N3IWF decides from policies and configuration how many child SAs a PDU session gets, and which QoS profiles go with each. -/
abbrev ipsecProtectsNonThreeGpp : Rule (SecurityStep "protects the traffic of a UE over non-3GPP access") where
  sources := [⟨"33.501", "6.8.1.2.3"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase ipsecProtectsNonThreeGppCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "establishes an IPsec tunnel with the other side", done := true }
  broken := { roles := ["UE"], deed := "establishes an IPsec tunnel with the other side", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecProtectsNonThreeGpp.watch : Watch ipsecProtectsNonThreeGpp where read := onProtectedOccasion "protects the traffic of a UE over non-3GPP access" ipsecProtectsNonThreeGppCases

def mainSaCarriesNasOnlyCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["sends something else than NAS messages over the main SA"] }]

/-- The main SA carries NAS messages and nothing else. -/
abbrev mainSaCarriesNasOnly : Rule (SecurityStep "protects the traffic of a UE over non-3GPP access") where
  sources := [⟨"33.501", "6.8.1.2.3"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase mainSaCarriesNasOnlyCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "sends something else than NAS messages over the main SA", done := false }
  broken := { roles := ["UE"], deed := "sends something else than NAS messages over the main SA", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mainSaCarriesNasOnly.watch : Watch mainSaCarriesNasOnly where read := onProtectedOccasion "protects the traffic of a UE over non-3GPP access" mainSaCarriesNasOnlyCases

def childSasMayBeOneOrMoreCases : List SecurityCase :=
  [{ who := ["N3IWF"], so := ["a PDU session is set up"], deeds := ["associates all the QoS profiles with one child SA", "establishes different child SAs for different QoS flows"] }]

/-- The N3IWF may put all the QoS profiles of a PDU session on one child SA, or have different child SAs for different QoS flows. -/
abbrev childSasMayBeOneOrMore : Rule (SecurityStep "protects the traffic of a UE over non-3GPP access") where
  sources := [⟨"33.501", "6.8.1.2.3"⟩]
  strength := .may
  actors := ["N3IWF"]
  applies x := x.inCase childSasMayBeOneOrMoreCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("a PDU session is set up", true)], deed := "associates all the QoS profiles with one child SA", done := true }
  broken := { roles := ["N3IWF"], facts := [("a PDU session is set up", true)], deed := "associates all the QoS profiles with one child SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSasMayBeOneOrMore.watch : Watch childSasMayBeOneOrMore where read := onProtectedOccasion "protects the traffic of a UE over non-3GPP access" childSasMayBeOneOrMoreCases

/-! ## a registration in NG-RAN (33.501 6.8.1.3) -/

def registeredUeUsesItsContextCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["goes to CM-CONNECTED before the Registration procedure", "protects the integrity of the REGISTRATION REQUEST with its current 5G security context and its algorithms", "gives the 5G-GUTI and the ngKSI of this context"] }]

/-- The UE first goes to CM-CONNECTED. It protects the integrity of the REGISTRATION REQUEST with its current context and the algorithms of this context, and gives the 5G-GUTI and the ngKSI that go with it. -/
abbrev registeredUeUsesItsContext : Rule (SecurityStep "sends a REGISTRATION REQUEST while it is registered") where
  sources := [⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredUeUsesItsContextCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "goes to CM-CONNECTED before the Registration procedure", done := true }
  broken := { roles := ["UE"], deed := "goes to CM-CONNECTED before the Registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredUeUsesItsContext.watch : Watch registeredUeUsesItsContext where read := onProtectedOccasion "sends a REGISTRATION REQUEST while it is registered" registeredUeUsesItsContextCases

def registrationRequestIsNotCipheredCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["ciphers the REGISTRATION REQUEST"] }]

/-- The REGISTRATION REQUEST as a whole is not ciphered. -/
abbrev registrationRequestIsNotCiphered : Rule (SecurityStep "sends a REGISTRATION REQUEST") where
  sources := [⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registrationRequestIsNotCipheredCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "ciphers the REGISTRATION REQUEST", done := false }
  broken := { roles := ["UE"], deed := "ciphers the REGISTRATION REQUEST", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationRequestIsNotCiphered.watch : Watch registrationRequestIsNotCiphered where read := onProtectedOccasion "sends a REGISTRATION REQUEST" registrationRequestIsNotCipheredCases

def bearersComeWithTheRegistrationCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message asks for PDU sessions to be re-activated"], deeds := ["derives KgNB or KeNB to have radio bearers established"] },
   { who := ["AMF"], so := ["it chooses to establish radio bearers for pending downlink data or signalling"], deeds := ["derives KgNB or KeNB to have radio bearers established"] }]

/-- If the UE asks for PDU sessions to be re-activated, or if the AMF chooses to set up radio bearers for user data or signalling that waits, the bearers are set up during the registration and KgNB is derived. -/
abbrev bearersComeWithTheRegistration : Rule (SecurityStep "receives a REGISTRATION REQUEST of a registered UE over 3GPP access") where
  sources := [⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase bearersComeWithTheRegistrationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message asks for PDU sessions to be re-activated", true)], deed := "derives KgNB or KeNB to have radio bearers established", done := true }
  broken := { roles := ["AMF"], facts := [("the message asks for PDU sessions to be re-activated", true)], deed := "derives KgNB or KeNB to have radio bearers established", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearersComeWithTheRegistration.watch : Watch bearersComeWithTheRegistration where read := onProtectedOccasion "receives a REGISTRATION REQUEST of a registered UE over 3GPP access" bearersComeWithTheRegistrationCases

def kn3iwfComesFromItsCountCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["uses the uplink NAS COUNT of non-3GPP access of the most recent NAS SECURITY MODE COMPLETE", "uses the KAMF related to it"] }]

/-- The UE and the AMF derive KN3IWF from the uplink NAS COUNT of non-3GPP access of the latest NAS SECURITY MODE COMPLETE, and the KAMF that goes with it. -/
abbrev kn3iwfComesFromItsCount : Rule (SecurityStep "derives KN3IWF for a registration over non-3GPP access") where
  sources := [⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase kn3iwfComesFromItsCountCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the uplink NAS COUNT of non-3GPP access of the most recent NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["UE"], deed := "uses the uplink NAS COUNT of non-3GPP access of the most recent NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kn3iwfComesFromItsCount.watch : Watch kn3iwfComesFromItsCount where read := onProtectedOccasion "derives KN3IWF for a registration over non-3GPP access" kn3iwfComesFromItsCountCases

def kn3iwfServesTheSaCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["uses KN3IWF as in 7.2.1"] }]

/-- The UE and the N3IWF set the SA up with KN3IWF, as 7.2.1 describes. -/
abbrev kn3iwfServesTheSa : Rule (SecurityStep "establishes the IPsec SA of a registration over non-3GPP access") where
  sources := [⟨"33.501", "6.8.1.3"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase kn3iwfServesTheSaCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses KN3IWF as in 7.2.1", done := true }
  broken := { roles := ["UE"], deed := "uses KN3IWF as in 7.2.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kn3iwfServesTheSa.watch : Watch kn3iwfServesTheSa where read := onProtectedOccasion "establishes the IPsec SA of a registration over non-3GPP access" kn3iwfServesTheSaCases

end FiveG.Security
