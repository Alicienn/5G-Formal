import FiveG.Nas.Reading

/-! Abnormal cases of the UE-initiated procedure, in the UE and in the network (24.501 5.5.2.2.6, 5.5.2.2.7). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Lower layers fail, or bar the access -/

/-- Lower layer failure or release of the N1 NAS signalling connection before DEREGISTRATION ACCEPT is received: the procedure is aborted. -/
abbrev connectionLossAborts : Rule (Step connectionLost) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.concerns [aborts ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true)], deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionLossAborts.watch : Watch connectionLossAborts where read := ueSteps connectionLost

/-- Lower layer failure or release of the N1 NAS signalling connection before DEREGISTRATION ACCEPT is received: if the procedure was performed because 5GS services are disabled, the UE enters 5GMM-NULL. -/
abbrev connectionLossEntersNull : Rule (Step connectionLost) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.reason = disabling5gs ∧ x.concerns [enters nullState]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], reason := disabling5gs, deed := enters nullState, done := true }
  broken := { facts := [(underWay, true)], reason := disabling5gs, deed := enters nullState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionLossEntersNull.watch : Watch connectionLossEntersNull where read := ueSteps connectionLost

/-- Lower layer failure or release of the N1 NAS signalling connection before DEREGISTRATION ACCEPT is received: if "normal de-registration" was requested for another reason than the disabling of 5GS services, the UE enters 5GMM-DEREGISTERED. -/
abbrev connectionLossEntersDeregistered : Rule (Step connectionLost) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.notDueTo [disabling5gs] ∧ x.concerns [enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionLossEntersDeregistered.watch : Watch connectionLossEntersDeregistered where read := ueSteps connectionLost

/-- Lower layer failure or release of the N1 NAS signalling connection: T3521 is stopped if still running. -/
abbrev connectionLossStopsT3521 : Rule (Step connectionLost) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is (runs t3521) ∧ x.concerns [stops t3521]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := true }
  broken := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionLossStopsT3521.watch : Watch connectionLossStopsT3521 where read := ueSteps connectionLost

/-- The access attempt is barred: the UE does not start the signalling for the de-registration procedure. -/
abbrev barredNotSent : Rule (Step accessBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(underWay, false)], reason := otherReason, deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, false)], reason := otherReason, deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredNotSent.watch : Watch barredNotSent where read := ueSteps accessBarred

/-- The access attempt is barred: the UE stays in the current serving cell and applies the normal cell reselection process. -/
abbrev barredStays : Rule (Step accessBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs staysInCell, performs cellReselection]
  demands x := x.done = true
  respected := { facts := [(underWay, false)], reason := otherReason, deed := performs staysInCell, done := true }
  broken := { facts := [(underWay, false)], reason := otherReason, deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredStays.watch : Watch barredStays where read := ueSteps accessBarred

/-- The access attempt is barred: this does not trigger the selection of a different core network type (EPC or 5GCN). -/
abbrev barredKeepsCoreNetwork : Rule (Step accessBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs coreNetworkChange]
  demands x := x.done = false
  respected := { facts := [(underWay, false)], reason := otherReason, deed := performs coreNetworkChange, done := false }
  broken := { facts := [(underWay, false)], reason := otherReason, deed := performs coreNetworkChange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredKeepsCoreNetwork.watch : Watch barredKeepsCoreNetwork where read := ueSteps accessBarred

/-- The access attempt is barred: the UE may perform a local de-registration, immediately or after an implementation-dependent time. -/
abbrev barredMayLeaveLocally : Rule (Step accessBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs localDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, false)], reason := otherReason, deed := performs localDeregistration, done := true }
  broken := { facts := [(underWay, false)], reason := otherReason, deed := performs localDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredMayLeaveLocally.watch : Watch barredMayLeaveLocally where read := ueSteps accessBarred

/-- The signalling for the de-registration procedure is started, if still needed, when the lower layers indicate that the barring is alleviated. -/
abbrev signalsOnceUnbarred : Rule (Step barringAlleviated) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is stillNeeded ∧ x.isNot underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(stillNeeded, true), (underWay, false)], deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(stillNeeded, true), (underWay, false)], deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signalsOnceUnbarred.watch : Watch signalsOnceUnbarred where read := ueSteps barringAlleviated

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has not been sent: the UE does not start the signalling for the de-registration procedure. -/
abbrev mostBarredNotSent : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredNotSent.watch : Watch mostBarredNotSent where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has not been sent: the UE stays in the current serving cell and applies the normal cell reselection process. -/
abbrev mostBarredStays : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs staysInCell, performs cellReselection]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs staysInCell, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredStays.watch : Watch mostBarredStays where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has not been sent: this does not trigger the selection of a different core network type (EPC or 5GCN). -/
abbrev mostBarredKeepsCoreNetwork : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs coreNetworkChange]
  demands x := x.done = false
  respected := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs coreNetworkChange, done := false }
  broken := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs coreNetworkChange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredKeepsCoreNetwork.watch : Watch mostBarredKeepsCoreNetwork where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has not been sent: the UE may perform a local de-registration, immediately or after an implementation-dependent time. -/
abbrev mostBarredMayLeaveLocally : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.isNot underWay ∧ x.reason ≠ "" ∧ x.concerns [performs localDeregistration]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs localDeregistration, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, false)], reason := otherReason, deed := performs localDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredMayLeaveLocally.watch : Watch mostBarredMayLeaveLocally where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has been sent: the procedure is aborted. -/
abbrev mostBarredOnceSentAborts : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.is underWay ∧ x.concerns [aborts ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, true)], deed := aborts ueDeregistration, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, true)], deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredOnceSentAborts.watch : Watch mostBarredOnceSentAborts where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has been sent: if the procedure was performed because 5GS services are disabled, the UE enters 5GMM-NULL. -/
abbrev mostBarredOnceSentEntersNull : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.is underWay ∧ x.reason = disabling5gs ∧ x.concerns [enters nullState]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, true)], reason := disabling5gs, deed := enters nullState, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, true)], reason := disabling5gs, deed := enters nullState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredOnceSentEntersNull.watch : Watch mostBarredOnceSentEntersNull where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has been sent: if "normal de-registration" was requested for another reason than the disabling of 5GS services, the UE enters 5GMM-DEREGISTERED. -/
abbrev mostBarredOnceSentEntersDeregistered : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.is underWay ∧ x.isNot asksSwitchOff ∧ x.notDueTo [disabling5gs] ∧ x.concerns [enters deregistered]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredOnceSentEntersDeregistered.watch : Watch mostBarredOnceSentEntersDeregistered where read := ueSteps mostBarred

/-- Access barring is applicable for all access categories except 0 and 2, or except 0, the category of the attempt is not one of these, and the DEREGISTRATION REQUEST has been sent: T3521 is stopped if still running. -/
abbrev mostBarredStopsT3521 : Rule (Step mostBarred) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot categoryExempt ∧ x.is underWay ∧ x.is (runs t3521) ∧ x.concerns [stops t3521]
  demands x := x.done = true
  respected := { facts := [(categoryExempt, false), (underWay, true), (runs t3521, true)], deed := stops t3521, done := true }
  broken := { facts := [(categoryExempt, false), (underWay, true), (runs t3521, true)], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostBarredStopsT3521.watch : Watch mostBarredStopsT3521 where read := ueSteps mostBarred

/-! ## T3521 expires -/

/-- If the procedure was performed based on conditions of 23.122 annex C, on the expiry of T3521 it is aborted, and the UE locally releases the N1 NAS signalling connection and enters 5GMM-DEREGISTERED. -/
abbrev steeringGivesUpAtExpiry : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.reason = steering ∧ x.concerns [aborts ueDeregistration, performs n1Release, enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], reason := steering, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true)], reason := steering, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringGivesUpAtExpiry.watch : Watch steeringGivesUpAtExpiry where read := ueSteps (expires t3521)

/-- If the procedure was performed based on conditions of 23.122 annex C, the DEREGISTRATION REQUEST is not retransmitted. -/
abbrev steeringDoesNotRepeat : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.reason = steering ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(underWay, true)], reason := steering, deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, true)], reason := steering, deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringDoesNotRepeat.watch : Watch steeringDoesNotRepeat where read := ueSteps (expires t3521)

/-- Otherwise, on the first four expiries of T3521 the UE retransmits the DEREGISTRATION REQUEST, and resets and restarts T3521. -/
abbrev repeatsAtExpiry : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot fifthExpiry ∧ x.notDueTo [steering] ∧ x.concerns [comesToSend ueRequestName, sendsAgain ueRequestName, starts t3521]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, false)], reason := otherReason, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, false)], reason := otherReason, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsAtExpiry.watch : Watch repeatsAtExpiry where read := ueSteps (expires t3521)

/-- Otherwise, the procedure is aborted on the fifth expiry of T3521, not on the first four. -/
abbrev doesNotAbortBeforeFifth : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot fifthExpiry ∧ x.notDueTo [steering] ∧ x.concerns [aborts ueDeregistration]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (fifthExpiry, false)], reason := otherReason, deed := aborts ueDeregistration, done := false }
  broken := { facts := [(underWay, true), (fifthExpiry, false)], reason := otherReason, deed := aborts ueDeregistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotAbortBeforeFifth.watch : Watch doesNotAbortBeforeFifth where read := ueSteps (expires t3521)

/-- On the fifth expiry of T3521, the DEREGISTRATION REQUEST is not retransmitted and T3521 is not started again. -/
abbrev doesNotRepeatAtFifth : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.concerns [sendsKind ueRequestName, starts t3521]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (fifthExpiry, true)], deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, true), (fifthExpiry, true)], deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotRepeatAtFifth.watch : Watch doesNotRepeatAtFifth where read := ueSteps (expires t3521)

/-- On the fifth expiry of T3521, if the procedure was not performed based on conditions of 23.122 annex C: the procedure is aborted. -/
abbrev fifthExpiryAborts : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.notDueTo [steering] ∧ x.concerns [aborts ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, true)], reason := otherReason, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, true)], reason := otherReason, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fifthExpiryAborts.watch : Watch fifthExpiryAborts where read := ueSteps (expires t3521)

/-- On the fifth expiry of T3521, if the procedure was not performed based on conditions of 23.122 annex C: if the procedure was performed because 5GS services are disabled, the UE enters 5GMM-NULL. -/
abbrev fifthExpiryEntersNull : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.reason = disabling5gs ∧ x.concerns [enters nullState]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, true)], reason := disabling5gs, deed := enters nullState, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, true)], reason := disabling5gs, deed := enters nullState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fifthExpiryEntersNull.watch : Watch fifthExpiryEntersNull where read := ueSteps (expires t3521)

/-- On the fifth expiry of T3521, if the procedure was not performed based on conditions of 23.122 annex C: if "normal de-registration" was requested for another reason than the disabling of 5GS services, the UE enters 5GMM-DEREGISTERED. -/
abbrev fifthExpiryEntersDeregistered : Rule (Step (expires t3521)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.notDueTo [steering] ∧ x.isNot asksSwitchOff ∧ x.notDueTo [disabling5gs] ∧ x.concerns [enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, true), (asksSwitchOff, false)], reason := otherReason, deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fifthExpiryEntersDeregistered.watch : Watch fifthExpiryEntersDeregistered where read := ueSteps (expires t3521)

/-! ## Other messages come -/

/-- If the UE receives a DEREGISTRATION REQUEST before its own procedure for "switch off" is completed, it ignores this message and its procedure continues. -/
abbrev ignoresRequestWhileSwitchingOff : Rule (Step getsWhileSwitchingOff) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [ignores theMessage, continues ueDeregistration]
  demands x := x.done = true
  respected := { facts := [], deed := ignores theMessage, done := true }
  broken := { facts := [], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresRequestWhileSwitchingOff.watch : Watch ignoresRequestWhileSwitchingOff where read := ueSteps getsWhileSwitchingOff

/-- A DEREGISTRATION REQUEST that comes before the own procedure for "switch off" is completed gets no DEREGISTRATION ACCEPT. -/
abbrev noAcceptWhileSwitchingOff : Rule (Step getsWhileSwitchingOff) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [sendsKind ueAcceptName]
  demands x := x.done = false
  respected := { facts := [], deed := sendsKind ueAcceptName, done := false }
  broken := { facts := [], deed := sendsKind ueAcceptName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAcceptWhileSwitchingOff.watch : Watch noAcceptWhileSwitchingOff where read := ueSteps getsWhileSwitchingOff

/-- If its own procedure is not for "switch off", the UE treats a DEREGISTRATION REQUEST that comes before it is completed as 5.5.2.3.2 says: it does not ignore it, and accepts it. -/
abbrev treatsRequestOtherwise : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩, ⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot ownSwitchOff ∧ x.concerns [comesToSend ueAcceptName]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (ownSwitchOff, false)], deed := comesToSend ueAcceptName, done := true }
  broken := { facts := [(underWay, true), (ownSwitchOff, false)], deed := comesToSend ueAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsRequestOtherwise.watch : Watch treatsRequestOtherwise where read := ueSteps (gets networkRequestName)

/-- If its own procedure is not for "switch off", the UE does not ignore a DEREGISTRATION REQUEST that comes before it is completed. -/
abbrev doesNotIgnoreRequest : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot ownSwitchOff ∧ x.concerns [ignores theMessage]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (ownSwitchOff, false)], deed := ignores theMessage, done := false }
  broken := { facts := [(underWay, true), (ownSwitchOff, false)], deed := ignores theMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotIgnoreRequest.watch : Watch doesNotIgnoreRequest where read := ueSteps (gets networkRequestName)

/-- If the message received says "re-registration required" while the own procedure is with "normal de-registration", and both are for the same access type, the UE need not initiate an initial registration. -/
abbrev needNotReregister : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot ownSwitchOff ∧ x.is asksReregistration ∧ (∀ a ∈ Access.all, x.is (requestFor a) ↔ x.is (ownFor a)) ∧ x.concerns [initial (comesToSend registrationRequestName)]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (ownSwitchOff, false), (asksReregistration, true), (requestFor .gpp, true), (ownFor .gpp, true)], deed := initial (comesToSend registrationRequestName), done := false }
  broken := { facts := [(underWay, true), (ownSwitchOff, false), (asksReregistration, true), (requestFor .gpp, true), (ownFor .gpp, true)], deed := initial (comesToSend registrationRequestName), done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def needNotReregister.watch : Watch needNotReregister where read := ueSteps (gets networkRequestName)

/-- If the message received says "re-registration required" while the own procedure is with "normal de-registration", and the access types are not the same, the UE initiates an initial registration for the access type that the network indicated and the UE did not. -/
abbrev reregistersOverOther : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot ownSwitchOff ∧ x.is asksReregistration ∧ ∃ a ∈ Access.all, x.is (requestFor a) ∧ x.isNot (ownFor a) ∧ x.deed = (initial (comesToSend registrationRequestName)).over a
  demands x := x.done = true
  respected := { facts := [(underWay, true), (ownSwitchOff, false), (asksReregistration, true), (requestFor .non, true), (ownFor .non, false)], deed := (initial (comesToSend registrationRequestName)).over .non, done := true }
  broken := { facts := [(underWay, true), (ownSwitchOff, false), (asksReregistration, true), (requestFor .non, true), (ownFor .non, false)], deed := (initial (comesToSend registrationRequestName)).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reregistersOverOther.watch : Watch reregistersOverOther where read := ueSteps (gets networkRequestName)

/-- If the UE receives a message used in a 5GMM common procedure before its procedure for "switch off" is completed, it ignores this message and the de-registration continues. -/
abbrev ignoresCommonWhileSwitchingOff : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is asksSwitchOff ∧ x.concerns [ignores theMessage, continues ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, true)], deed := ignores theMessage, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, true)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCommonWhileSwitchingOff.watch : Watch ignoresCommonWhileSwitchingOff where read := ueSteps getsCommon

/-- Otherwise, if the UE receives a CONFIGURATION UPDATE COMMAND before the de-registration is completed, it ignores it and proceeds with the de-registration. -/
abbrev ignoresConfigurationUpdate : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.is isConfigurationUpdate ∧ x.concerns [ignores theMessage, continues ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, true)], deed := ignores theMessage, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, true)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresConfigurationUpdate.watch : Watch ignoresConfigurationUpdate where read := ueSteps getsCommon

/-- Otherwise, if the UE receives a DL NAS TRANSPORT with payload container type "Service-level-AA container" before the de-registration is completed, it ignores it and the de-registration continues. -/
abbrev ignoresServiceLevelAa : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.is isServiceLevelAa ∧ x.concerns [ignores theMessage, continues ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false), (isServiceLevelAa, true)], deed := ignores theMessage, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false), (isServiceLevelAa, true)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresServiceLevelAa.watch : Watch ignoresServiceLevelAa where read := ueSteps getsCommon

/-- Otherwise, if the UE receives another message used in a 5GMM common procedure before the de-registration is completed, both procedures continue. -/
abbrev commonProcedureGoesOn : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.isNot isConfigurationUpdate ∧ x.isNot isServiceLevelAa ∧ x.concerns [continues commonProcedure, continues ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues commonProcedure, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues commonProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonProcedureGoesOn.watch : Watch commonProcedureGoesOn where read := ueSteps getsCommon

/-- Otherwise, the UE does not ignore another message used in a 5GMM common procedure. -/
abbrev doesNotIgnoreCommon : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.isNot isConfigurationUpdate ∧ x.isNot isServiceLevelAa ∧ x.concerns [ignores theMessage]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := false }
  broken := { facts := [(underWay, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotIgnoreCommon.watch : Watch doesNotIgnoreCommon where read := ueSteps getsCommon

/-! ## The TAI changes, the transmission fails, the RRC connection is suspended -/

/-- The current TAI is not in the stored TAI list before the procedure is completed, and the de-registration is due neither to USIM removal, nor to switch off, nor to the last running Tsor-cm timer: the UE aborts it, and first performs a registration procedure for mobility or periodic update used for mobility ("mobility registration updating"). -/
abbrev taiChangeAborts : Rule (Step leavesTaiList) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.notDueTo [usimRemoval, switchOff, steering] ∧ x.concerns [aborts ueDeregistration, mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiChangeAborts.watch : Watch taiChangeAborts where read := ueSteps leavesTaiList

/-- The current TAI is not in the stored TAI list before the procedure is completed, and the de-registration is due to none of these reasons: it is initiated again only after the registration procedure, not at once. -/
abbrev taiChangeWaits : Rule (Step leavesTaiList) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.notDueTo [usimRemoval, switchOff, steering] ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], reason := otherReason, deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiChangeWaits.watch : Watch taiChangeWaits where read := ueSteps leavesTaiList

/-- The current TAI is not in the stored TAI list before the procedure is completed, and the de-registration is due to USIM removal, switch off or the last running Tsor-cm timer: the UE aborts it, performs a local de-registration and enters 5GMM-DEREGISTERED. -/
abbrev taiChangeLeavesLocally : Rule (Step leavesTaiList) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.reason ∈ [usimRemoval, switchOff, steering] ∧ x.concerns [aborts ueDeregistration, performs localDeregistration, enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], reason := steering, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true)], reason := steering, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiChangeLeavesLocally.watch : Watch taiChangeLeavesLocally where read := ueSteps leavesTaiList

/-- The current TAI is not in the stored TAI list before the procedure is completed: T3521 is stopped if still running. -/
abbrev taiChangeStopsT3521 : Rule (Step leavesTaiList) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is (runs t3521) ∧ x.concerns [stops t3521]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := true }
  broken := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def taiChangeStopsT3521.watch : Watch taiChangeStopsT3521 where read := ueSteps leavesTaiList

/-- A de-registration that was aborted because the current TAI is not in the TAI list is initiated again after the registration procedure is successfully performed. -/
abbrev initiatesAgain : Rule (Step registrationDone) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is deregistrationDue ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(deregistrationDue, true)], deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(deregistrationDue, true)], deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesAgain.watch : Watch initiatesAgain where read := ueSteps registrationDone

/-- The DEREGISTRATION REQUEST could not be transmitted and the current TAI is not in the TAI list, and the de-registration is due neither to USIM removal, nor to switch off, nor to the last running Tsor-cm timer: the UE aborts it, and first performs a registration procedure for mobility or periodic update. -/
abbrev failureElsewhereAborts : Rule (Step requestNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot inTaiList ∧ x.isNot asksSwitchOff ∧ x.notDueTo [usimRemoval, switchOff, steering] ∧ x.concerns [aborts ueDeregistration, comesToSend registrationRequestName]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (inTaiList, false), (asksSwitchOff, false)], reason := otherReason, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (inTaiList, false), (asksSwitchOff, false)], reason := otherReason, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereAborts.watch : Watch failureElsewhereAborts where read := ueSteps requestNotTransmitted

/-- The DEREGISTRATION REQUEST could not be transmitted and the current TAI is not in the TAI list, and the de-registration is due to none of these reasons: it is initiated again only after the registration procedure, not at once. -/
abbrev failureElsewhereWaits : Rule (Step requestNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot inTaiList ∧ x.isNot asksSwitchOff ∧ x.notDueTo [usimRemoval, switchOff, steering] ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (inTaiList, false), (asksSwitchOff, false)], reason := otherReason, deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, true), (inTaiList, false), (asksSwitchOff, false)], reason := otherReason, deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereWaits.watch : Watch failureElsewhereWaits where read := ueSteps requestNotTransmitted

/-- The DEREGISTRATION REQUEST could not be transmitted and the current TAI is not in the TAI list, and the de-registration is due to USIM removal, switch off or the last running Tsor-cm timer: the UE aborts it, performs a local de-registration and enters 5GMM-DEREGISTERED. -/
abbrev failureElsewhereLeavesLocally : Rule (Step requestNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot inTaiList ∧ x.reason ∈ [usimRemoval, switchOff, steering] ∧ x.concerns [aborts ueDeregistration, performs localDeregistration, enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (inTaiList, false)], reason := steering, deed := aborts ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (inTaiList, false)], reason := steering, deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereLeavesLocally.watch : Watch failureElsewhereLeavesLocally where read := ueSteps requestNotTransmitted

/-- The DEREGISTRATION REQUEST could not be transmitted and the current TAI is not in the TAI list: T3521 is stopped if still running. -/
abbrev failureElsewhereStopsT3521 : Rule (Step requestNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot inTaiList ∧ x.is (runs t3521) ∧ x.concerns [stops t3521]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (inTaiList, false), (runs t3521, true)], deed := stops t3521, done := true }
  broken := { facts := [(underWay, true), (inTaiList, false), (runs t3521, true)], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereStopsT3521.watch : Watch failureElsewhereStopsT3521 where read := ueSteps requestNotTransmitted

/-- The DEREGISTRATION REQUEST could not be transmitted and the current TAI did not change, or is still in the TAI list: the UE restarts the de-registration procedure. -/
abbrev restartsAfterFailure : Rule (Step requestNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is inTaiList ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (inTaiList, true)], deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(underWay, true), (inTaiList, true)], deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsAfterFailure.watch : Watch restartsAfterFailure where read := ueSteps requestNotTransmitted

/-- The RRC connection has been suspended during a de-registration for "switch off": the UE may perform a local de-registration, immediately or after an implementation-dependent time. -/
abbrev suspendedMayLeaveLocally : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is asksSwitchOff ∧ x.concerns [performs localDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, true)], deed := performs localDeregistration, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, true)], deed := performs localDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedMayLeaveLocally.watch : Watch suspendedMayLeaveLocally where read := ueSteps rrcSuspended

/-- The RRC connection has been suspended during another de-registration: the UE waits for an implementation-dependent time, and does not restart the procedure before. -/
abbrev suspendedWaits : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.concerns [sendsKind ueRequestName]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], deed := sendsKind ueRequestName, done := false }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], deed := sendsKind ueRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedWaits.watch : Watch suspendedWaits where read := ueSteps rrcSuspended

/-- The RRC connection has been suspended during another de-registration: the UE waits for an implementation-dependent time. -/
abbrev suspendedStartsWait : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.concerns [starts ueWait]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], deed := starts ueWait, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], deed := starts ueWait, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedStartsWait.watch : Watch suspendedStartsWait where read := ueSteps rrcSuspended

/-- Upon expiry of this implementation-dependent time, the UE restarts the de-registration procedure if it is still needed. -/
abbrev restartsAfterWait : Rule (Step (expires ueWait)) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is stillNeeded ∧ x.isNot underWay ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(stillNeeded, true), (underWay, false)], deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(stillNeeded, true), (underWay, false)], deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsAfterWait.watch : Watch restartsAfterWait where read := ueSteps (expires ueWait)

/-- The RRC connection has been suspended: T3521 is stopped if still running. -/
abbrev suspendedStopsT3521 : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.5.2.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is underWay ∧ x.is (runs t3521) ∧ x.concerns [stops t3521]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := true }
  broken := { facts := [(underWay, true), (runs t3521, true)], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedStopsT3521.watch : Watch suspendedStopsT3521 where read := ueSteps rrcSuspended

/-! ## In the network -/

/-- A UE without a valid subscription for an SNPN with a non-globally-unique identity de-registers there, not for "switch off": the network initiates the de-registration procedure, with 5GMM cause #74. -/
abbrev answersTemporarilyNotAuthorized : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ x.is snpnCell ∧ x.isNot hasSnpnSubscription ∧ x.isNot globallyUniqueSnpn ∧ x.concerns [comesToSend networkRequestName, withCause (comesToSend networkRequestName) 74]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, false)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, false)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersTemporarilyNotAuthorized.watch : Watch answersTemporarilyNotAuthorized where read := networkSteps (gets ueRequestName)

/-- A UE without a valid subscription for an SNPN with a globally-unique identity de-registers there, not for "switch off": the network initiates the de-registration procedure, with 5GMM cause #75. -/
abbrev answersPermanentlyNotAuthorized : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ x.is snpnCell ∧ x.isNot hasSnpnSubscription ∧ x.is globallyUniqueSnpn ∧ x.concerns [comesToSend networkRequestName, withCause (comesToSend networkRequestName) 75]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, true)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(asksSwitchOff, false), (snpnCell, true), (hasSnpnSubscription, false), (globallyUniqueSnpn, true)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersPermanentlyNotAuthorized.watch : Watch answersPermanentlyNotAuthorized where read := networkSteps (gets ueRequestName)

/-- A UE that supports CAG de-registers, not for "switch off", in a CAG cell of which no CAG-ID is authorized by its "allowed CAG list": the AMF initiates the de-registration procedure, with 5GMM cause #76. -/
abbrev answersCagNotAuthorized : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ x.is cagCell ∧ x.isNot cellCagAuthorized ∧ x.is supportsCag ∧ x.concerns [comesToSend networkRequestName, withCause (comesToSend networkRequestName) 76]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, true)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, true)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersCagNotAuthorized.watch : Watch answersCagNotAuthorized where read := networkSteps (gets ueRequestName)

/-- A UE that supports CAG and is only allowed to access 5GS via CAG cells de-registers, not for "switch off", in a non-CAG cell: the AMF initiates the de-registration procedure, with 5GMM cause #76. -/
abbrev answersCagCellsOnly : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ x.isNot cagCell ∧ x.is onlyViaCag ∧ x.is supportsCag ∧ x.concerns [comesToSend networkRequestName, withCause (comesToSend networkRequestName) 76]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (cagCell, false), (onlyViaCag, true), (supportsCag, true)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(asksSwitchOff, false), (cagCell, false), (onlyViaCag, true), (supportsCag, true)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersCagCellsOnly.watch : Watch answersCagCellsOnly where read := networkSteps (gets ueRequestName)

/-- In both CAG cases, for a UE that does not support CAG, the AMF initiates the de-registration procedure as 5.5.2.3.5 g says. -/
abbrev answersWithoutCag : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩, ⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ ((x.is cagCell ∧ x.isNot cellCagAuthorized) ∨ (x.isNot cagCell ∧ x.is onlyViaCag)) ∧ x.isNot supportsCag ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersWithoutCag.watch : Watch answersWithoutCag where read := networkSteps (gets ueRequestName)

/-- In both CAG cases, for a UE that does not support CAG, the request of the AMF does not have 5GMM cause #76. -/
abbrev no76WithoutCag : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩, ⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ ((x.is cagCell ∧ x.isNot cellCagAuthorized) ∨ (x.isNot cagCell ∧ x.is onlyViaCag)) ∧ x.isNot supportsCag ∧ x.concerns [withCause (comesToSend networkRequestName) 76]
  demands x := x.done = false
  respected := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := withCause (comesToSend networkRequestName) 76, done := false }
  broken := { facts := [(asksSwitchOff, false), (cagCell, true), (cellCagAuthorized, false), (supportsCag, false)], deed := withCause (comesToSend networkRequestName) 76, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def no76WithoutCag.watch : Watch no76WithoutCag where read := networkSteps (gets ueRequestName)

/-- In none of these cases does the network initiate the de-registration procedure if the UE de-registers for "switch off". -/
abbrev doesNotAnswerSwitchOff : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksSwitchOff ∧ ((x.is snpnCell ∧ x.isNot hasSnpnSubscription) ∨ (x.is cagCell ∧ x.isNot cellCagAuthorized) ∨ (x.isNot cagCell ∧ x.is onlyViaCag)) ∧ x.isNot underWay ∧ x.concerns [comesToSend networkRequestName]
  demands x := x.done = false
  respected := { facts := [(asksSwitchOff, true), (snpnCell, true), (hasSnpnSubscription, false), (underWay, false)], deed := comesToSend networkRequestName, done := false }
  broken := { facts := [(asksSwitchOff, true), (snpnCell, true), (hasSnpnSubscription, false), (underWay, false)], deed := comesToSend networkRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotAnswerSwitchOff.watch : Watch doesNotAnswerSwitchOff where read := networkSteps (gets ueRequestName)

/-- If the network receives a REGISTRATION REQUEST for "initial registration" or "emergency registration" before the UE-initiated procedure, not for switch off, is completed, it aborts the de-registration and progresses the registration. -/
abbrev registrationOvertakesUe : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is peerUnderWay ∧ (x.is (registrationType 1) ∨ x.is (registrationType 4)) ∧ x.concerns [aborts ueDeregistration, continues registrationProcedure]
  demands x := x.done = true
  respected := { facts := [(peerUnderWay, true), (registrationType 1, true)], deed := aborts ueDeregistration, done := true }
  broken := { facts := [(peerUnderWay, true), (registrationType 1, true)], deed := aborts ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationOvertakesUe.watch : Watch registrationOvertakesUe where read := networkSteps (gets registrationRequestName)

end FiveG.Nas
