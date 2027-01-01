import FiveG.Security.Packets

/-! The protection of NAS: two NAS connections at once (33.501 6.4.2), integrity and replay (6.4.3), ciphering (6.4.4), NAS COUNTs (6.4.5), the first message of a UE that was idle (6.4.6) and SMS (6.4.7).
The two accesses of a UE are "this access", the one that the occasion names, and "the other access". A context is `in use` on an access once its keys protect what goes over it.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## two NAS connections (33.501 6.4.2) -/

def eachContextIsCompleteCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["holds in each context the full set of 5G parameters, with the NAS parameters of both access types", "holds in each context a pair of NAS COUNTs for 3GPP access and another for non-3GPP access"] }]

/-- Each of the two contexts holds all the 5G parameters by itself, those of NAS for both types of access included, such as a pair of NAS COUNTs for 3GPP access and another for non-3GPP access. -/
abbrev eachContextIsComplete : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eachContextIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "holds in each context the full set of 5G parameters, with the NAS parameters of both access types", done := true }
  broken := { roles := ["UE"], deed := "holds in each context the full set of 5G parameters, with the NAS parameters of both access types", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachContextIsComplete.watch : Watch eachContextIsComplete where read := onProtectedOccasion "is registered in two PLMNs over two accesses" eachContextIsCompleteCases

def mechanismsApplyOnEachAccessCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["applies the NAS and AS security mechanisms on each access independently, with the context of its PLMN"] }]

/-- On each access, the UE applies all the mechanisms of NAS and of the access stratum by themselves, with the context that belongs to the network of this access. -/
abbrev mechanismsApplyOnEachAccess : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mechanismsApplyOnEachAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "applies the NAS and AS security mechanisms on each access independently, with the context of its PLMN", done := true }
  broken := { roles := ["UE"], deed := "applies the NAS and AS security mechanisms on each access independently, with the context of its PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mechanismsApplyOnEachAccess.watch : Watch mechanismsApplyOnEachAccess where read := onProtectedOccasion "is registered in two PLMNs over two accesses" mechanismsApplyOnEachAccessCases

def connectionHasItsParametersCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["keeps an uplink and a downlink NAS COUNT for each NAS connection", "keeps a unique NAS connection identifier for each NAS connection", "tells the parameters of the connections apart by the NAS connection identifier", "keeps all the other parameters common to the NAS connections"] }]

/-- In the common context, each NAS connection has an identifier of its own and its own pair of NAS COUNTs, one for each direction. The identifier is what tells the parameters of one connection from those of another. Everything else, such as the algorithms, is common. -/
abbrev connectionHasItsParameters : Rule (SecurityStep "holds the common NAS security context of a UE registered over two accesses in one PLMN") where
  sources := [⟨"33.501", "6.4.2.2"⟩, ⟨"33.501", "6.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase connectionHasItsParametersCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "keeps an uplink and a downlink NAS COUNT for each NAS connection", done := true }
  broken := { roles := ["UE"], deed := "keeps an uplink and a downlink NAS COUNT for each NAS connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionHasItsParameters.watch : Watch connectionHasItsParameters where read := onProtectedOccasion "holds the common NAS security context of a UE registered over two accesses in one PLMN" connectionHasItsParametersCases

def connectionIdentifierHasItsValueCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the connection is over 3GPP access"], deeds := ["sets it to 0x01"] },
   { who := ["UE", "AMF"], so := ["the connection is over non-3GPP access"], deeds := ["sets it to 0x02"] }]

/-- The NAS connection identifier is 0x01 over 3GPP access and 0x02 over non-3GPP access. -/
abbrev connectionIdentifierHasItsValue : Rule (SecurityStep "sets the identifier of a NAS connection") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase connectionIdentifierHasItsValueCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the connection is over 3GPP access", true)], deed := "sets it to 0x01", done := true }
  broken := { roles := ["UE"], facts := [("the connection is over 3GPP access", true)], deed := "sets it to 0x01", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionIdentifierHasItsValue.watch : Watch connectionIdentifierHasItsValue where read := onProtectedOccasion "sets the identifier of a NAS connection" connectionIdentifierHasItsValueCases

def newContextIsForThisAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the UE is registered over both accesses with this AMF", "the other access is in CM-CONNECTED"], no := ["it is a move over 3GPP access or an interworking with EPS"], deeds := ["activates the new context over this access"] },
   { who := ["AMF"], so := ["the UE is registered over both accesses with this AMF", "the other access is in CM-CONNECTED"], no := ["it is a move over 3GPP access or an interworking with EPS"], deeds := ["triggers a NAS SMC procedure over the other access, in the current NAS procedure or a subsequent one"] }]

/-- Outside a move, when the NAS keys of a UE with two connections are renewed over one access while the UE is connected over the other one too, the new context is activated over the first access. The AMF then runs a NAS security mode command procedure over the other access, in the NAS procedure under way or in a later one. -/
abbrev newContextIsForThisAccess : Rule (SecurityStep "takes a new NAS security context into use over this access, after a re-keying or a refresh of the NAS keys") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase newContextIsForThisAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "activates the new context over this access", done := true }
  broken := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "activates the new context over this access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newContextIsForThisAccess.watch : Watch newContextIsForThisAccess where read := onProtectedOccasion "takes a new NAS security context into use over this access, after a re-keying or a refresh of the NAS keys" newContextIsForThisAccessCases

def otherAccessKeepsItsContextCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the UE is registered over both accesses with this AMF", "the other access is in CM-CONNECTED"], no := ["it is a move over 3GPP access or an interworking with EPS"], deeds := ["changes the NAS security context in use on the other access"] }]

/-- As long as this second procedure has not run, neither side changes the context in use on the other access, where the UE is connected. -/
abbrev otherAccessKeepsItsContext : Rule (SecurityStep "takes a new NAS security context into use over this access, after a re-keying or a refresh of the NAS keys") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase otherAccessKeepsItsContextCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "changes the NAS security context in use on the other access", done := false }
  broken := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "changes the NAS security context in use on the other access", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessKeepsItsContext.watch : Watch otherAccessKeepsItsContext where read := onProtectedOccasion "takes a new NAS security context into use over this access, after a re-keying or a refresh of the NAS keys" otherAccessKeepsItsContextCases

def secondCommandRepeatsTheFirstCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives the ngKSI that goes with the new context", "chooses the same algorithms as over the first access"] }]

/-- In the second procedure, the AMF gives the ngKSI of the same new context and chooses the same algorithms as over the first access. -/
abbrev secondCommandRepeatsTheFirst : Rule (SecurityStep "runs the second NAS SMC procedure, over the other access, for one new context") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase secondCommandRepeatsTheFirstCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives the ngKSI that goes with the new context", done := true }
  broken := { roles := ["AMF"], deed := "gives the ngKSI that goes with the new context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondCommandRepeatsTheFirst.watch : Watch secondCommandRepeatsTheFirst where read := onProtectedOccasion "runs the second NAS SMC procedure, over the other access, for one new context" secondCommandRepeatsTheFirstCases

def oldContextIsDeletedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the procedure is successful"], deeds := ["deletes the old NAS security context"] }]

/-- Once the second procedure has succeeded, both sides delete the old NAS security context. -/
abbrev oldContextIsDeleted : Rule (SecurityStep "ends the second NAS SMC procedure, over the other access, for one new context") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase oldContextIsDeletedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the procedure is successful", true)], deed := "deletes the old NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("the procedure is successful", true)], deed := "deletes the old NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldContextIsDeleted.watch : Watch oldContextIsDeleted where read := onProtectedOccasion "ends the second NAS SMC procedure, over the other access, for one new context" oldContextIsDeletedCases

def oldContextIsKeptUntilThenCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], no := ["the procedure is successful"], deeds := ["deletes the old NAS security context"] }]

/-- If it has not succeeded, the old context is still in use over the other access and is not deleted. -/
abbrev oldContextIsKeptUntilThen : Rule (SecurityStep "ends the second NAS SMC procedure, over the other access, for one new context") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase oldContextIsKeptUntilThenCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the procedure is successful", false)], deed := "deletes the old NAS security context", done := false }
  broken := { roles := ["UE"], facts := [("the procedure is successful", false)], deed := "deletes the old NAS security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldContextIsKeptUntilThen.watch : Watch oldContextIsKeptUntilThen where read := onProtectedOccasion "ends the second NAS SMC procedure, over the other access, for one new context" oldContextIsKeptUntilThenCases

def commandServesTheIdleAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the UE is registered over both accesses with this AMF"], no := ["it is a move over 3GPP access or an interworking with EPS", "the other access is in CM-CONNECTED", "the context is already in use on the other access"], deeds := ["activates the context on the other access too"] }]

/-- Outside a move, when the UE is not connected over the other access, as far as the AMF knows for the AMF and as it is for the UE, the command that the AMF sends and the UE receives also brings the context to the other access, unless it is in use there already. -/
abbrev commandServesTheIdleAccess : Rule (SecurityStep "passes a NAS SECURITY MODE COMMAND over this access to renew the NAS keys") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase commandServesTheIdleAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("it is a move over 3GPP access or an interworking with EPS", false), ("the other access is in CM-CONNECTED", false), ("the context is already in use on the other access", false)], deed := "activates the context on the other access too", done := true }
  broken := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("it is a move over 3GPP access or an interworking with EPS", false), ("the other access is in CM-CONNECTED", false), ("the context is already in use on the other access", false)], deed := "activates the context on the other access too", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandServesTheIdleAccess.watch : Watch commandServesTheIdleAccess where read := onProtectedOccasion "passes a NAS SECURITY MODE COMMAND over this access to renew the NAS keys" commandServesTheIdleAccessCases

def commandLeavesTheConnectedAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the UE is registered over both accesses with this AMF", "the other access is in CM-CONNECTED"], no := ["it is a move over 3GPP access or an interworking with EPS"], deeds := ["activates the context on the other access too"] }]

/-- When the UE is connected over the other access, this command does not bring the context there. -/
abbrev commandLeavesTheConnectedAccess : Rule (SecurityStep "passes a NAS SECURITY MODE COMMAND over this access to renew the NAS keys") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase commandLeavesTheConnectedAccessCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "activates the context on the other access too", done := false }
  broken := { roles := ["UE"], facts := [("the UE is registered over both accesses with this AMF", true), ("the other access is in CM-CONNECTED", true), ("it is a move over 3GPP access or an interworking with EPS", false)], deed := "activates the context on the other access too", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandLeavesTheConnectedAccess.watch : Watch commandLeavesTheConnectedAccess where read := onProtectedOccasion "passes a NAS SECURITY MODE COMMAND over this access to renew the NAS keys" commandLeavesTheConnectedAccessCases

def accessesAreAlignedAfterAMoveCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE came by a handover from EPS", "the AMF has the context in use on non-3GPP access"], deeds := ["runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use"] },
   { who := ["AMF"], so := ["the UE came by a handover from EPS"], deeds := ["runs a NAS SMC procedure over one access to take into use the context of the other"] },
   { who := ["AMF"], so := ["the UE came by a handover from EPS", "the AMF has the context in use on non-3GPP access", "the context in use on non-3GPP access is native"], deeds := ["runs a NAS SMC procedure over 3GPP access to take the context of non-3GPP access into use"] }]

/-- After a move over 3GPP access, the AMF brings the two accesses to one context with a NAS security mode command procedure. If it lacks the context in use on non-3GPP access, it runs it there. After a handover from EPS, it runs it over one of the two; over 3GPP access if the context of non-3GPP access is native, so that the native one is used. -/
abbrev accessesAreAlignedAfterAMove : Rule (SecurityStep "has a UE that moved over 3GPP access and is connected over non-3GPP access too") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase accessesAreAlignedAfterAMoveCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE came by a handover from EPS", false), ("the AMF has the context in use on non-3GPP access", false)], deed := "runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use", done := true }
  broken := { roles := ["AMF"], facts := [("the UE came by a handover from EPS", false), ("the AMF has the context in use on non-3GPP access", false)], deed := "runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessesAreAlignedAfterAMove.watch : Watch accessesAreAlignedAfterAMove where read := onProtectedOccasion "has a UE that moved over 3GPP access and is connected over non-3GPP access too" accessesAreAlignedAfterAMoveCases

def nativeContextIsNotReplacedByMappedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE came by a handover from EPS", "the AMF has the context in use on non-3GPP access", "the context in use on non-3GPP access is native"], deeds := ["runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use"] }]

/-- In the last case the mapped context does not go to non-3GPP access in place of the native one. -/
abbrev nativeContextIsNotReplacedByMapped : Rule (SecurityStep "has a UE that moved over 3GPP access and is connected over non-3GPP access too") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nativeContextIsNotReplacedByMappedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the UE came by a handover from EPS", true), ("the AMF has the context in use on non-3GPP access", true), ("the context in use on non-3GPP access is native", true)], deed := "runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use", done := false }
  broken := { roles := ["AMF"], facts := [("the UE came by a handover from EPS", true), ("the AMF has the context in use on non-3GPP access", true), ("the context in use on non-3GPP access is native", true)], deed := "runs a NAS SMC procedure over non-3GPP access to take the context of 3GPP access into use", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextIsNotReplacedByMapped.watch : Watch nativeContextIsNotReplacedByMapped where read := onProtectedOccasion "has a UE that moved over 3GPP access and is connected over non-3GPP access too" nativeContextIsNotReplacedByMappedCases

def acceptServesTheIdleAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], no := ["the UE is in CM-CONNECTED on non-3GPP access", "the context of 3GPP access is already in use on non-3GPP access"], deeds := ["activates the context of 3GPP access on non-3GPP access"] }]

/-- When the UE is not connected over non-3GPP access, the REGISTRATION ACCEPT over 3GPP access makes the AMF, which sends it, and the UE, which receives it, activate the context of 3GPP access on non-3GPP access too, unless it is in use there already. -/
abbrev acceptServesTheIdleAccess : Rule (SecurityStep "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase acceptServesTheIdleAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE is in CM-CONNECTED on non-3GPP access", false), ("the context of 3GPP access is already in use on non-3GPP access", false)], deed := "activates the context of 3GPP access on non-3GPP access", done := true }
  broken := { roles := ["UE"], facts := [("the UE is in CM-CONNECTED on non-3GPP access", false), ("the context of 3GPP access is already in use on non-3GPP access", false)], deed := "activates the context of 3GPP access on non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptServesTheIdleAccess.watch : Watch acceptServesTheIdleAccess where read := onProtectedOccasion "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses" acceptServesTheIdleAccessCases

def acceptLeavesTheConnectedAccessCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the UE is in CM-CONNECTED on non-3GPP access"], deeds := ["activates the context of 3GPP access on non-3GPP access"] }]

/-- When the UE is connected over non-3GPP access, this message does not change the context there: a NAS security mode command procedure does. -/
abbrev acceptLeavesTheConnectedAccess : Rule (SecurityStep "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase acceptLeavesTheConnectedAccessCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UE is in CM-CONNECTED on non-3GPP access", true)], deed := "activates the context of 3GPP access on non-3GPP access", done := false }
  broken := { roles := ["UE"], facts := [("the UE is in CM-CONNECTED on non-3GPP access", true)], deed := "activates the context of 3GPP access on non-3GPP access", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptLeavesTheConnectedAccess.watch : Watch acceptLeavesTheConnectedAccess where read := onProtectedOccasion "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses" acceptLeavesTheConnectedAccessCases

def nativeContextIsKeptCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the context in use on 3GPP access is mapped", "a native context was in use on non-3GPP access"], no := ["the UE is in CM-CONNECTED on non-3GPP access"], deeds := ["keeps the native context of non-3GPP access"] }]

/-- If the context of 3GPP access is a mapped one, both sides keep the native context that was in use on non-3GPP access. -/
abbrev nativeContextIsKept : Rule (SecurityStep "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nativeContextIsKeptCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the context in use on 3GPP access is mapped", true), ("a native context was in use on non-3GPP access", true), ("the UE is in CM-CONNECTED on non-3GPP access", false)], deed := "keeps the native context of non-3GPP access", done := true }
  broken := { roles := ["UE"], facts := [("the context in use on 3GPP access is mapped", true), ("a native context was in use on non-3GPP access", true), ("the UE is in CM-CONNECTED on non-3GPP access", false)], deed := "keeps the native context of non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeContextIsKept.watch : Watch nativeContextIsKept where read := onProtectedOccasion "passes a REGISTRATION ACCEPT over 3GPP access after a move of a UE registered over both accesses" nativeContextIsKeptCases

def keptContextNeedsACommandCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["runs a NAS SMC procedure"] }]

/-- To use this native context again, the AMF runs a NAS security mode command procedure. -/
abbrev keptContextNeedsACommand : Rule (SecurityStep "takes into use the native context kept from non-3GPP access") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase keptContextNeedsACommandCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "runs a NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], deed := "runs a NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptContextNeedsACommand.watch : Watch keptContextNeedsACommand where read := onProtectedOccasion "takes into use the native context kept from non-3GPP access" keptContextNeedsACommandCases

def mismatchMayBeRepairedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["aligns the contexts by a NAS SMC procedure in a subsequent registration procedure"] }]

/-- The AMF can bring the two accesses back to one context with a NAS security mode command procedure, in a registration procedure that comes later, begun by the UE itself or after a SERVICE REJECT. -/
abbrev mismatchMayBeRepaired : Rule (SecurityStep "finds the accesses of a UE with different NAS security contexts after a state mismatch") where
  sources := [⟨"33.501", "6.4.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mismatchMayBeRepairedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "aligns the contexts by a NAS SMC procedure in a subsequent registration procedure", done := true }
  broken := { roles := ["AMF"], deed := "aligns the contexts by a NAS SMC procedure in a subsequent registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchMayBeRepaired.watch : Watch mismatchMayBeRepaired where read := onProtectedOccasion "finds the accesses of a UE with different NAS security contexts after a state mismatch" mismatchMayBeRepairedCases

/-! ## integrity, ciphering and replay (33.501 6.4.3 and 6.4.4) -/

def nasProtectsItselfCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["provides integrity protection in the NAS protocol", "provides confidentiality protection in the NAS protocol"] }]

/-- Integrity protection and confidentiality protection of NAS signalling are both part of the NAS protocol. -/
abbrev nasProtectsItself : Rule (SecurityStep "protects NAS signalling") where
  sources := [⟨"33.501", "6.4.1"⟩, ⟨"33.501", "6.4.3.0"⟩, ⟨"33.501", "6.4.4.0"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasProtectsItselfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "provides integrity protection in the NAS protocol", done := true }
  broken := { roles := ["UE"], deed := "provides integrity protection in the NAS protocol", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasProtectsItself.watch : Watch nasProtectsItself where read := onProtectedOccasion "protects NAS signalling" nasProtectsItselfCases

def nasAlgorithmInputsAreSetCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is for integrity"], deeds := ["sets KEY to KNASint"] },
   { who := ["UE", "AMF"], so := ["it is for ciphering"], deeds := ["sets KEY to KNASenc", "gives the length of the key stream as a further input"] },
   { who := ["UE", "AMF"], deeds := ["sets BEARER to the NAS connection identifier", "sets COUNT to eight zero bits and the 24-bit NAS COUNT of this connection and direction", "runs the algorithm as Annex D specifies"] },
   { who := ["UE", "AMF"], so := ["the message is uplink"], deeds := ["sets DIRECTION to 0"] },
   { who := ["UE", "AMF"], so := ["the message is downlink"], deeds := ["sets DIRECTION to 1"] }]

/-- The inputs of the 128-bit algorithms of NAS: KEY is KNASint for integrity and KNASenc for ciphering; BEARER the NAS connection identifier; DIRECTION 0 uplink and 1 downlink; COUNT eight zero bits, then the 24 bits of the NAS COUNT of this connection for this direction. Ciphering also takes the length of the key stream. Annex D says how they are run. -/
abbrev nasAlgorithmInputsAreSet : Rule (SecurityStep "runs an integrity or ciphering algorithm on a NAS message") where
  sources := [⟨"33.501", "6.4.3.1"⟩, ⟨"33.501", "6.4.4.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasAlgorithmInputsAreSetCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for integrity", true)], deed := "sets KEY to KNASint", done := true }
  broken := { roles := ["UE"], facts := [("it is for integrity", true)], deed := "sets KEY to KNASint", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasAlgorithmInputsAreSet.watch : Watch nasAlgorithmInputsAreSet where read := onProtectedOccasion "runs an integrity or ciphering algorithm on a NAS message" nasAlgorithmInputsAreSetCases

def nasCountIsBuiltCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["builds the NAS COUNT from a 16-bit overflow counter and the 8-bit sequence number of the message"] },
   { who := ["UE", "AMF"], so := ["the sequence number passes its maximum"], deeds := ["increments the overflow counter"] }]

/-- A NAS COUNT is an overflow counter of 16 bits followed by the sequence number of 8 bits that the message carries. The overflow counter goes up by one each time that the sequence number passes its maximum. -/
abbrev nasCountIsBuilt : Rule (SecurityStep "counts a NAS message") where
  sources := [⟨"33.501", "6.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasCountIsBuiltCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "builds the NAS COUNT from a 16-bit overflow counter and the 8-bit sequence number of the message", done := true }
  broken := { roles := ["UE"], deed := "builds the NAS COUNT from a 16-bit overflow counter and the 8-bit sequence number of the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasCountIsBuilt.watch : Watch nasCountIsBuilt where read := onProtectedOccasion "counts a NAS message" nasCountIsBuiltCases

def overflowCountsOnlyWrapsCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], no := ["the sequence number passes its maximum"], deeds := ["increments the overflow counter"] }]

/-- At any other message the overflow counter stays as it is. -/
abbrev overflowCountsOnlyWraps : Rule (SecurityStep "counts a NAS message") where
  sources := [⟨"33.501", "6.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase overflowCountsOnlyWrapsCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the sequence number passes its maximum", false)], deed := "increments the overflow counter", done := false }
  broken := { roles := ["UE"], facts := [("the sequence number passes its maximum", false)], deed := "increments the overflow counter", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overflowCountsOnlyWraps.watch : Watch overflowCountsOnlyWraps where read := onProtectedOccasion "counts a NAS message" overflowCountsOnlyWrapsCases

def nasProtectionStartsByItsProceduresCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is integrity protection"], deeds := ["does so by a NAS SMC procedure or after an inter-system handover from EPC"] },
   { who := ["UE", "AMF"], so := ["it is ciphering"], deeds := ["does so by a NAS SMC procedure or after an inter-system handover from EPC"] }]

/-- Integrity protection and ciphering of NAS are activated by a NAS security mode command procedure or after a handover from EPC, and in no other way. -/
abbrev nasProtectionStartsByItsProcedures : Rule (SecurityStep "activates a protection of NAS") where
  sources := [⟨"33.501", "6.4.3.2"⟩, ⟨"33.501", "6.4.4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasProtectionStartsByItsProceduresCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is integrity protection", true)], deed := "does so by a NAS SMC procedure or after an inter-system handover from EPC", done := true }
  broken := { roles := ["UE"], facts := [("it is integrity protection", true)], deed := "does so by a NAS SMC procedure or after an inter-system handover from EPC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasProtectionStartsByItsProcedures.watch : Watch nasProtectionStartsByItsProcedures where read := onProtectedOccasion "activates a protection of NAS" nasProtectionStartsByItsProceduresCases

def replayProtectionComesWithIntegrityCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["it is integrity protection"], no := ["the integrity algorithm is the null one"], deeds := ["activates replay protection"] }]

/-- Replay protection is activated together with integrity protection, unless the algorithm chosen is the null one. -/
abbrev replayProtectionComesWithIntegrity : Rule (SecurityStep "activates a protection of NAS") where
  sources := [⟨"33.501", "6.4.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase replayProtectionComesWithIntegrityCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is integrity protection", true), ("the integrity algorithm is the null one", false)], deed := "activates replay protection", done := true }
  broken := { roles := ["UE"], facts := [("it is integrity protection", true), ("the integrity algorithm is the null one", false)], deed := "activates replay protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replayProtectionComesWithIntegrity.watch : Watch replayProtectionComesWithIntegrity where read := onProtectedOccasion "activates a protection of NAS" replayProtectionComesWithIntegrityCases

def nasCountIsAcceptedOnceCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["replay protection is activated"], deeds := ["accepts the message"] }]

/-- With replay protection, a receiver accepts a given NAS COUNT once for each NAS security context. -/
abbrev nasCountIsAcceptedOnce : Rule (SecurityStep "receives a NAS message whose NAS COUNT it accepted before with the same NAS security context") where
  sources := [⟨"33.501", "6.4.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasCountIsAcceptedOnceCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("replay protection is activated", true)], deed := "accepts the message", done := false }
  broken := { roles := ["UE"], facts := [("replay protection is activated", true)], deed := "accepts the message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasCountIsAcceptedOnce.watch : Watch nasCountIsAcceptedOnce where read := onProtectedOccasion "receives a NAS message whose NAS COUNT it accepted before with the same NAS security context" nasCountIsAcceptedOnceCases

def unprotectedNasIsRefusedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["NAS integrity is activated", "the message has no integrity protection"], no := ["24.501 exempts the message from this"], deeds := ["accepts the message"] },
   { who := ["UE", "AMF"], so := ["NAS ciphering is activated", "the message is not ciphered"], no := ["its procedure sends the message without ciphering", "24.501 exempts the message from this"], deeds := ["accepts the message"] },
   { who := ["UE", "AMF"], so := ["the message has no integrity protection"], no := ["NAS integrity is activated", "integrity protection cannot be applied in this case"], deeds := ["accepts the message"] },
   { who := ["UE", "AMF"], so := ["the message is not ciphered"], no := ["NAS ciphering is activated", "ciphering cannot be applied in this case"], deeds := ["accepts the message"] }]

/-- Once NAS integrity is activated, a message without it is not accepted, apart from those for which 24.501 makes an exception; the same for ciphering, apart from those that the procedures themselves send without ciphering, such as the SECURITY MODE COMMAND. Before that, such a message is not accepted either if the protection could have been applied. -/
abbrev unprotectedNasIsRefused : Rule (SecurityStep "receives a NAS message that lacks a protection") where
  sources := [⟨"33.501", "6.4.3.2"⟩, ⟨"33.501", "6.4.4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase unprotectedNasIsRefusedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("NAS integrity is activated", true), ("the message has no integrity protection", true), ("24.501 exempts the message from this", false)], deed := "accepts the message", done := false }
  broken := { roles := ["UE"], facts := [("NAS integrity is activated", true), ("the message has no integrity protection", true), ("24.501 exempts the message from this", false)], deed := "accepts the message", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedNasIsRefused.watch : Watch unprotectedNasIsRefused where read := onProtectedOccasion "receives a NAS message that lacks a protection" unprotectedNasIsRefusedCases

def unprotectedNasMayBeAcceptedBeforeCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["the message has no integrity protection", "integrity protection cannot be applied in this case", "the message is not ciphered", "ciphering cannot be applied in this case"], no := ["NAS integrity is activated", "NAS ciphering is activated"], deeds := ["accepts the message"] },
   { who := ["UE", "AMF"], so := ["the message is not ciphered", "ciphering cannot be applied in this case"], no := ["the message has no integrity protection", "NAS ciphering is activated"], deeds := ["accepts the message"] }]

/-- Before the activation, a message may be accepted without a protection that cannot be applied to it. -/
abbrev unprotectedNasMayBeAcceptedBefore : Rule (SecurityStep "receives a NAS message that lacks a protection") where
  sources := [⟨"33.501", "6.4.3.2"⟩, ⟨"33.501", "6.4.4.2"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase unprotectedNasMayBeAcceptedBeforeCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the message has no integrity protection", true), ("integrity protection cannot be applied in this case", true), ("the message is not ciphered", true), ("ciphering cannot be applied in this case", true), ("NAS integrity is activated", false), ("NAS ciphering is activated", false)], deed := "accepts the message", done := true }
  broken := { roles := ["UE"], facts := [("the message has no integrity protection", true), ("integrity protection cannot be applied in this case", true), ("the message is not ciphered", true), ("ciphering cannot be applied in this case", true), ("NAS integrity is activated", false), ("NAS ciphering is activated", false)], deed := "accepts the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedNasMayBeAcceptedBefore.watch : Watch unprotectedNasMayBeAcceptedBefore where read := onProtectedOccasion "receives a NAS message that lacks a protection" unprotectedNasMayBeAcceptedBeforeCases

def nasProtectionStaysOnCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["deactivates NAS integrity protection", "deactivates NAS ciphering"] },
   { who := ["UE", "AMF"], so := ["the integrity algorithm in use is not the null one"], deeds := ["changes to the null integrity algorithm"] }]

/-- Integrity protection and ciphering of NAS stay activated until the context is deleted on one side. An integrity algorithm other than the null one does not give way to the null one. -/
abbrev nasProtectionStaysOn : Rule (SecurityStep "keeps a 5G security context with which NAS is protected") where
  sources := [⟨"33.501", "6.4.3.2"⟩, ⟨"33.501", "6.4.4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasProtectionStaysOnCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "deactivates NAS integrity protection", done := false }
  broken := { roles := ["UE"], deed := "deactivates NAS integrity protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasProtectionStaysOn.watch : Watch nasProtectionStaysOn where read := onProtectedOccasion "keeps a 5G security context with which NAS is protected" nasProtectionStaysOnCases

def nasIntegrityIsCheckedCases : List SecurityCase :=
  [{ who := ["ME", "AMF"], deeds := ["supervises whether the integrity check fails"] }]

/-- The ME and the AMF both watch for NAS messages that fail the integrity check. -/
abbrev nasIntegrityIsChecked : Rule (SecurityStep "receives a NAS message after the start of NAS integrity protection") where
  sources := [⟨"33.501", "6.4.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase nasIntegrityIsCheckedCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "supervises whether the integrity check fails", done := true }
  broken := { roles := ["ME"], deed := "supervises whether the integrity check fails", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasIntegrityIsChecked.watch : Watch nasIntegrityIsChecked where read := onProtectedOccasion "receives a NAS message after the start of NAS integrity protection" nasIntegrityIsCheckedCases

def failedNasMessageIsDiscardedCases : List SecurityCase :=
  [{ who := ["ME", "AMF"], so := ["NAS integrity protection has started"], no := ["24.501 makes an exception for the message"], deeds := ["discards the message"] },
   { who := ["AMF"], so := ["NAS integrity protection has started", "24.501 makes an exception for the message"], deeds := ["takes the actions of 24.501 for the message"] }]

/-- A message whose NAS-MAC is wrong or absent, after the start of integrity protection, is discarded. For the messages that 24.501 excepts, the AMF does what 24.501 says. -/
abbrev failedNasMessageIsDiscarded : Rule (SecurityStep "finds the NAS-MAC of a received message faulty or missing") where
  sources := [⟨"33.501", "6.4.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase failedNasMessageIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("NAS integrity protection has started", true), ("24.501 makes an exception for the message", false)], deed := "discards the message", done := true }
  broken := { roles := ["ME"], facts := [("NAS integrity protection has started", true), ("24.501 makes an exception for the message", false)], deed := "discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedNasMessageIsDiscarded.watch : Watch failedNasMessageIsDiscarded where read := onProtectedOccasion "finds the NAS-MAC of a received message faulty or missing" failedNasMessageIsDiscardedCases

/-! ## NAS COUNTs (33.501 6.4.5) -/

def nasCountsStartOnlyWithANewKeyCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the context is a partial native one just created by a primary authentication", "the context is a mapped one just generated in a move from an MME", "a new KAMF is taken into use in a target AMF in a mobility registration update or a handover", "a KAMF derived horizontally is taken into use in the same AMF"], deeds := ["does so"] },
   { who := ["UE", "AMF"], so := ["the KAMF has been used with these NAS COUNTs before"], deeds := ["does so"] }]

/-- The AMF puts the NAS COUNTs at their start value in three cases only: a partial native context that a primary authentication has just created, a mapped context made in a move from an MME, a new KAMF that a target AMF takes into use in a registration update or a handover. A KAMF derived horizontally within one AMF is left out here, because 6.9.4.3 resets the NAS COUNTs for it. For one and the same KAMF neither side ever does it again. -/
abbrev nasCountsStartOnlyWithANewKey : Rule (SecurityStep "sets the NAS COUNTs of a 5G NAS security context to the start value") where
  sources := [⟨"33.501", "6.4.5"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase nasCountsStartOnlyWithANewKeyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the context is a partial native one just created by a primary authentication", false), ("the context is a mapped one just generated in a move from an MME", false), ("a new KAMF is taken into use in a target AMF in a mobility registration update or a handover", false), ("a KAMF derived horizontally is taken into use in the same AMF", false)], deed := "does so", done := false }
  broken := { roles := ["AMF"], facts := [("the context is a partial native one just created by a primary authentication", false), ("the context is a mapped one just generated in a move from an MME", false), ("a new KAMF is taken into use in a target AMF in a mobility registration update or a handover", false), ("a KAMF derived horizontally is taken into use in the same AMF", false)], deed := "does so", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasCountsStartOnlyWithANewKey.watch : Watch nasCountsStartOnlyWithANewKey where read := onProtectedOccasion "sets the NAS COUNTs of a 5G NAS security context to the start value" nasCountsStartOnlyWithANewKeyCases

def nasCountStartsAtZeroCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["sets it to 0"] }]

/-- The start value of a NAS COUNT is zero. -/
abbrev nasCountStartsAtZero : Rule (SecurityStep "gives a NAS COUNT its start value") where
  sources := [⟨"33.501", "6.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasCountStartsAtZeroCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sets it to 0", done := true }
  broken := { roles := ["UE"], deed := "sets it to 0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasCountStartsAtZero.watch : Watch nasCountStartsAtZero where read := onProtectedOccasion "gives a NAS COUNT its start value" nasCountStartsAtZeroCases

/-! ## the first NAS message of a UE that was idle (33.501 6.4.6) -/

def initialMessageIsProtectedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["gives the cleartext IEs needed to establish security"] },
   { who := ["UE"], so := ["it has a NAS security context"], deeds := ["gives the complete initial NAS message ciphered in a NAS container", "protects the integrity of the whole message"] }]

/-- A UE that leaves the idle state sends its initial NAS message with the cleartext IEs, those that set up security among them. With a NAS security context it also puts the complete message, ciphered, in a NAS container, and protects the integrity of the whole. -/
abbrev initialMessageIsProtected : Rule (SecurityStep "sends an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase initialMessageIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "gives the cleartext IEs needed to establish security", done := true }
  broken := { roles := ["UE"], deed := "gives the cleartext IEs needed to establish security", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialMessageIsProtected.watch : Watch initialMessageIsProtected where read := onProtectedOccasion "sends an initial NAS message" initialMessageIsProtectedCases

def onlyCleartextIesAreClearCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["gives another IE in clear than the cleartext IEs"] }]

/-- The cleartext IEs are the identifiers of the subscription, the UE security capabilities, the ngKSI, the sign that the UE comes from EPC, the Additional GUTI, and the TAU REQUEST when an idle UE comes from LTE. Nothing else goes in clear; without a NAS security context, the message holds nothing else. -/
abbrev onlyCleartextIesAreClear : Rule (SecurityStep "sends an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onlyCleartextIesAreClearCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "gives another IE in clear than the cleartext IEs", done := false }
  broken := { roles := ["UE"], deed := "gives another IE in clear than the cleartext IEs", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyCleartextIesAreClear.watch : Watch onlyCleartextIesAreClear where read := onProtectedOccasion "sends an initial NAS message" onlyCleartextIesAreClearCases

def nullCipheringContextIsDiscardedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the PLMN is neither the registered PLMN nor an equivalent one", "it has a NAS security context with NEA0"], deeds := ["discards the NAS security context", "follows 6.4.6 for its initial NAS message"] }]

/-- A UE that selects, while idle, a PLMN other than its registered PLMN and the equivalent ones discards a NAS security context with NEA0, and protects its initial NAS message as a UE of this clause does. -/
abbrev nullCipheringContextIsDiscarded : Rule (SecurityStep "selects a PLMN in 5GMM-IDLE") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullCipheringContextIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the PLMN is neither the registered PLMN nor an equivalent one", true), ("it has a NAS security context with NEA0", true)], deed := "discards the NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("the PLMN is neither the registered PLMN nor an equivalent one", true), ("it has a NAS security context with NEA0", true)], deed := "discards the NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCipheringContextIsDiscarded.watch : Watch nullCipheringContextIsDiscarded where read := onProtectedOccasion "selects a PLMN in 5GMM-IDLE" nullCipheringContextIsDiscardedCases

def unknownContextBringsAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it found the security context of the UE locally or at the last visited AMF", "it fetched a new KAMF with keyAmfHDerivationInd from the last visited AMF", "the UE is let in without authentication for emergency services"], deeds := ["initiates an authentication procedure with the UE"] },
   { who := ["AMF"], so := ["the message was protected"], no := ["the integrity check succeeds", "it fetched a new KAMF with keyAmfHDerivationInd from the last visited AMF", "the UE is let in without authentication for emergency services"], deeds := ["initiates an authentication procedure with the UE"] }]

/-- An AMF that finds the context of the UE neither at home nor at the last visited AMF, or for which the integrity check fails, starts an authentication with the UE. -/
abbrev unknownContextBringsAuthentication : Rule (SecurityStep "receives an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unknownContextBringsAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it found the security context of the UE locally or at the last visited AMF", false), ("it fetched a new KAMF with keyAmfHDerivationInd from the last visited AMF", false), ("the UE is let in without authentication for emergency services", false)], deed := "initiates an authentication procedure with the UE", done := true }
  broken := { roles := ["AMF"], facts := [("it found the security context of the UE locally or at the last visited AMF", false), ("it fetched a new KAMF with keyAmfHDerivationInd from the last visited AMF", false), ("the UE is let in without authentication for emergency services", false)], deed := "initiates an authentication procedure with the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownContextBringsAuthentication.watch : Watch unknownContextBringsAuthentication where read := onProtectedOccasion "receives an initial NAS message" unknownContextBringsAuthenticationCases

def knownContextMaySufficeAloneCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message was protected", "it found the security context of the UE locally or at the last visited AMF", "the integrity check succeeds"], deeds := ["omits the authentication and the NAS SMC procedure"] },
   { who := ["AMF"], so := ["the message was protected", "it fetched the old security context from the last visited AMF"], deeds := ["deciphers the NAS container with the fetched context"] },
   { who := ["AMF"], so := ["it fetched a new KAMF with keyAmfHDerivationInd from the last visited AMF"], deeds := ["omits the authentication"] }]

/-- With a protected message and the same context as the UE, held already or fetched as it was from the last visited AMF, the AMF may go on without authentication and without a NAS security mode command procedure. With a new KAMF from the last visited AMF, it may leave out the authentication. -/
abbrev knownContextMaySufficeAlone : Rule (SecurityStep "receives an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase knownContextMaySufficeAloneCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message was protected", true), ("it found the security context of the UE locally or at the last visited AMF", true), ("the integrity check succeeds", true)], deed := "omits the authentication and the NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], facts := [("the message was protected", true), ("it found the security context of the UE locally or at the last visited AMF", true), ("the integrity check succeeds", true)], deed := "omits the authentication and the NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownContextMaySufficeAlone.watch : Watch knownContextMaySufficeAlone where read := onProtectedOccasion "receives an initial NAS message" knownContextMaySufficeAloneCases

def noShortcutWithoutTheContextCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the message was protected"], deeds := ["omits the authentication and the NAS SMC procedure"] },
   { who := ["AMF"], so := ["the message was protected"], no := ["the integrity check succeeds"], deeds := ["omits the authentication and the NAS SMC procedure"] },
   { who := ["AMF"], so := ["the message was protected"], no := ["it found the security context of the UE locally or at the last visited AMF"], deeds := ["omits the authentication and the NAS SMC procedure"] }]

/-- These steps are not both left out when the message was not protected, when its check failed, or when the AMF has no context that is the same as that of the UE. -/
abbrev noShortcutWithoutTheContext : Rule (SecurityStep "receives an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noShortcutWithoutTheContextCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the message was protected", false)], deed := "omits the authentication and the NAS SMC procedure", done := false }
  broken := { roles := ["AMF"], facts := [("the message was protected", false)], deed := "omits the authentication and the NAS SMC procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noShortcutWithoutTheContext.watch : Watch noShortcutWithoutTheContext where read := onProtectedOccasion "receives an initial NAS message" noShortcutWithoutTheContextCases

def containerIsTheMessageAtOnceCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message was protected", "it found the security context of the UE locally or at the last visited AMF", "the integrity check succeeds", "no NAS SMC procedure is run"], deeds := ["answers the complete initial NAS message of the NAS container"] }]

/-- When the AMF has the same context and goes on at once, the message that it answers is the complete one of the NAS container. -/
abbrev containerIsTheMessageAtOnce : Rule (SecurityStep "receives an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase containerIsTheMessageAtOnceCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message was protected", true), ("it found the security context of the UE locally or at the last visited AMF", true), ("the integrity check succeeds", true), ("no NAS SMC procedure is run", true)], deed := "answers the complete initial NAS message of the NAS container", done := true }
  broken := { roles := ["AMF"], facts := [("the message was protected", true), ("it found the security context of the UE locally or at the last visited AMF", true), ("the integrity check succeeds", true), ("no NAS SMC procedure is run", true)], deed := "answers the complete initial NAS message of the NAS container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerIsTheMessageAtOnce.watch : Watch containerIsTheMessageAtOnce where read := onProtectedOccasion "receives an initial NAS message" containerIsTheMessageAtOnceCases

def commandFollowsAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the authentication is successful"], deeds := ["sends the NAS SECURITY MODE COMMAND"] }]

/-- When the authentication has succeeded, the AMF sends the NAS SECURITY MODE COMMAND. -/
abbrev commandFollowsAuthentication : Rule (SecurityStep "has run the authentication that an initial NAS message called for") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandFollowsAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the authentication is successful", true)], deed := "sends the NAS SECURITY MODE COMMAND", done := true }
  broken := { roles := ["AMF"], facts := [("the authentication is successful", true)], deed := "sends the NAS SECURITY MODE COMMAND", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandFollowsAuthentication.watch : Watch commandFollowsAuthentication where read := onProtectedOccasion "has run the authentication that an initial NAS message called for" commandFollowsAuthenticationCases

def noCommandAfterAFailureCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the authentication is successful", "the UE is let in without authentication for emergency services"], deeds := ["sends the NAS SECURITY MODE COMMAND"] }]

/-- When it has not, the AMF sends none, unless it lets the UE in without authentication for emergency services. -/
abbrev noCommandAfterAFailure : Rule (SecurityStep "has run the authentication that an initial NAS message called for") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noCommandAfterAFailureCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the authentication is successful", false), ("the UE is let in without authentication for emergency services", false)], deed := "sends the NAS SECURITY MODE COMMAND", done := false }
  broken := { roles := ["AMF"], facts := [("the authentication is successful", false), ("the UE is let in without authentication for emergency services", false)], deed := "sends the NAS SECURITY MODE COMMAND", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCommandAfterAFailure.watch : Watch noCommandAfterAFailure where read := onProtectedOccasion "has run the authentication that an initial NAS message called for" noCommandAfterAFailureCases

def completeMessageIsRequestedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message was protected"], no := ["the integrity check succeeds"], deeds := ["asks for the complete initial NAS message"] },
   { who := ["AMF"], so := ["the message was protected"], no := ["it found the security context of the UE locally or at the last visited AMF"], deeds := ["asks for the complete initial NAS message"] },
   { who := ["AMF"], so := ["the message was protected"], no := ["it could decipher the NAS container"], deeds := ["asks for the complete initial NAS message"] }]

/-- The AMF asks, by a flag of the command, for the complete initial NAS message when this message was protected but failed the integrity check, its context was not found, or the NAS container could not be deciphered because the last visited AMF gave a new KAMF. -/
abbrev completeMessageIsRequested : Rule (SecurityStep "sends a NAS SECURITY MODE COMMAND after an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase completeMessageIsRequestedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message was protected", true), ("the integrity check succeeds", false)], deed := "asks for the complete initial NAS message", done := true }
  broken := { roles := ["AMF"], facts := [("the message was protected", true), ("the integrity check succeeds", false)], deed := "asks for the complete initial NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeMessageIsRequested.watch : Watch completeMessageIsRequested where read := onProtectedOccasion "sends a NAS SECURITY MODE COMMAND after an initial NAS message" completeMessageIsRequestedCases

def completeAnswersTheCommandCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends a NAS SECURITY MODE COMPLETE", "ciphers the NAS SECURITY MODE COMPLETE", "protects the integrity of the NAS SECURITY MODE COMPLETE"] }]

/-- The UE answers the command that it accepts with a NAS SECURITY MODE COMPLETE, ciphered and with its integrity protected. -/
abbrev completeAnswersTheCommand : Rule (SecurityStep "accepts a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.4.6"⟩, ⟨"33.501", "6.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completeAnswersTheCommandCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends a NAS SECURITY MODE COMPLETE", done := true }
  broken := { roles := ["UE"], deed := "sends a NAS SECURITY MODE COMPLETE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeAnswersTheCommand.watch : Watch completeAnswersTheCommand where read := onProtectedOccasion "accepts a NAS SECURITY MODE COMMAND" completeAnswersTheCommandCases

def completeHoldsTheInitialMessageCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the AMF asked for the complete initial NAS message"], deeds := ["gives the complete initial NAS message in a NAS container"] },
   { who := ["UE"], so := ["it sent the initial NAS message unprotected"], deeds := ["gives the complete initial NAS message in a NAS container"] }]

/-- The NAS SECURITY MODE COMPLETE holds the complete initial NAS message in a NAS container if the AMF asked for it or if the UE had sent this message unprotected. -/
abbrev completeHoldsTheInitialMessage : Rule (SecurityStep "accepts a NAS SECURITY MODE COMMAND") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completeHoldsTheInitialMessageCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the AMF asked for the complete initial NAS message", true)], deed := "gives the complete initial NAS message in a NAS container", done := true }
  broken := { roles := ["UE"], facts := [("the AMF asked for the complete initial NAS message", true)], deed := "gives the complete initial NAS message in a NAS container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeHoldsTheInitialMessage.watch : Watch completeHoldsTheInitialMessage where read := onProtectedOccasion "accepts a NAS SECURITY MODE COMMAND" completeHoldsTheInitialMessageCases

def containerIsTheMessageToAnswerCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["answers the complete initial NAS message of the NAS container"] }]

/-- The AMF then takes the complete message of the NAS container as the one to respond to. -/
abbrev containerIsTheMessageToAnswer : Rule (SecurityStep "receives a NAS SECURITY MODE COMPLETE with a NAS container") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase containerIsTheMessageToAnswerCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "answers the complete initial NAS message of the NAS container", done := true }
  broken := { roles := ["AMF"], deed := "answers the complete initial NAS message of the NAS container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerIsTheMessageToAnswer.watch : Watch containerIsTheMessageToAnswer where read := onProtectedOccasion "receives a NAS SECURITY MODE COMPLETE with a NAS container" containerIsTheMessageToAnswerCases

def answerToTheInitialMessageIsProtectedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["NAS security is established with the UE"], deeds := ["sends its response", "ciphers the response", "protects the integrity of the response"] }]

/-- The AMF sends its response to the initial NAS message, ciphered and with its integrity protected, once NAS security is established with the UE. -/
abbrev answerToTheInitialMessageIsProtected : Rule (SecurityStep "answers an initial NAS message") where
  sources := [⟨"33.501", "6.4.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answerToTheInitialMessageIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("NAS security is established with the UE", true)], deed := "sends its response", done := true }
  broken := { roles := ["AMF"], facts := [("NAS security is established with the UE", true)], deed := "sends its response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerToTheInitialMessageIsProtected.watch : Watch answerToTheInitialMessageIsProtected where read := onProtectedOccasion "answers an initial NAS message" answerToTheInitialMessageIsProtectedCases

/-! ## SMS over NAS (33.501 6.4.7) -/

def smsRegistrationMayBeProtectedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["protects the NAS message by the NAS security mechanisms"] }]

/-- The NAS messages of a registration or a de-registration for SMS can have the protection of NAS. -/
abbrev smsRegistrationMayBeProtected : Rule (SecurityStep "registers or de-registers a UE for SMS over NAS") where
  sources := [⟨"33.501", "6.4.7"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase smsRegistrationMayBeProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the NAS message by the NAS security mechanisms", done := true }
  broken := { roles := ["UE"], deed := "protects the NAS message by the NAS security mechanisms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsRegistrationMayBeProtected.watch : Watch smsRegistrationMayBeProtected where read := onProtectedOccasion "registers or de-registers a UE for SMS over NAS" smsRegistrationMayBeProtectedCases

def smsIsProtectedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["NAS security is active between the UE and the AMF"], deeds := ["ciphers the message with the NAS security context", "protects the integrity of the message with the NAS security context"] }]

/-- Once NAS security is active between the UE and the AMF, an SMS goes, over either access, in a NAS TRANSPORT message that is ciphered and has its integrity protected with the NAS security context. -/
abbrev smsIsProtected : Rule (SecurityStep "sends an SMS in a NAS TRANSPORT message") where
  sources := [⟨"33.501", "6.4.7"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase smsIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("NAS security is active between the UE and the AMF", true)], deed := "ciphers the message with the NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("NAS security is active between the UE and the AMF", true)], deed := "ciphers the message with the NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsIsProtected.watch : Watch smsIsProtected where read := onProtectedOccasion "sends an SMS in a NAS TRANSPORT message" smsIsProtectedCases

end FiveG.Security
