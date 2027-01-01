import FiveG.Nas.Mobility.Vocabulary

/-! The release of the N1 NAS signalling connection, and timer T3540 (24.501 5.3.1.3). -/
namespace FiveG.Nas

def idleWhenAsReleasedCases : List StepCase :=
  [([], [], [entersIdle, considersReleased])]

/-- In N1 mode, once lower layers say that the access stratum connection is released, the UE enters 5GMM-IDLE mode and considers the N1 NAS signalling connection released. -/
abbrev idleWhenAsReleased : Rule (Step asReleased) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleWhenAsReleasedCases
  demands x := x.done = true
  respected := { facts := [], deed := entersIdle, done := true }
  broken := { facts := [], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleWhenAsReleased.watch : Watch idleWhenAsReleased where read := fun es => onlyAbout (idleWhenAsReleasedCases.flatMap (·.2.2)) (ueSteps asReleased .whole es)

def restartsEcallTimersCases : List StepCase :=
  [([eCallOnlyMode, connectionForEcall], [], [stops t3444, starts t3444]),
   ([eCallOnlyMode, connectionForTestCall], [], [stops t3445, starts t3445])]

/-- A UE configured for eCall only mode in 3GPP access stops and restarts with its initial value T3444 when the released connection was for eCall over IMS, and T3445 when it was for a test or terminal reconfiguration call. -/
abbrev restartsEcallTimers : Rule (Step asReleased) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsEcallTimersCases
  demands x := x.done = true
  respected := { facts := [(eCallOnlyMode, true), (connectionForEcall, true)], deed := stops t3444, done := true }
  broken := { facts := [(eCallOnlyMode, true), (connectionForEcall, true)], deed := stops t3444, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsEcallTimers.watch : Watch restartsEcallTimers where read := fun es => onlyAbout (restartsEcallTimersCases.flatMap (·.2.2)) (ueSteps asReleased .whole es)

def t3540AfterCauseCases : List StepCase :=
  [([listACause], [], [starts t3540])]

/-- The UE starts T3540 when it receives a 5GMM cause of the list a), not as an abnormal case. -/
abbrev t3540AfterCause : Rule (Step getsCauseValue) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterCauseCases
  demands x := x.done = true
  respected := { facts := [(listACause, true)], deed := starts t3540, done := true }
  broken := { facts := [(listACause, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterCause.watch : Watch t3540AfterCause where read := fun es => onlyAbout (t3540AfterCauseCases.flatMap (·.2.2)) (ueSteps getsCauseValue .whole es)

def t3540MayAfterCause3or6Cases : List StepCase :=
  [([cause3or6], [], [starts t3540])]

/-- The UE may start T3540 when it receives the 5GMM cause #3 or #6, or an AUTHENTICATION REJECT. -/
abbrev t3540MayAfterCause3or6 : Rule (Step getsCauseValue) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayAfterCause3or6Cases
  demands x := x.done = true
  respected := { facts := [(cause3or6, true)], deed := starts t3540, done := true }
  broken := { facts := [(cause3or6, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayAfterCause3or6.watch : Watch t3540MayAfterCause3or6 where read := fun es => onlyAbout (t3540MayAfterCause3or6Cases.flatMap (·.2.2)) (ueSteps getsCauseValue .whole es)

def t3540MayAfterAuthenticationRejectCases : List StepCase :=
  [([], [], [starts t3540])]

/-- The same for an AUTHENTICATION REJECT. -/
abbrev t3540MayAfterAuthenticationReject : Rule (Step getsAuthenticationReject) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayAfterAuthenticationRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := starts t3540, done := true }
  broken := { facts := [], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayAfterAuthenticationReject.watch : Watch t3540MayAfterAuthenticationReject where read := fun es => onlyAbout (t3540MayAfterAuthenticationRejectCases.flatMap (·.2.2)) (ueSteps getsAuthenticationReject .whole es)

def t3540AfterServiceRejectCases : List StepCase :=
  [([caseIOf5617, startedFromIdle], [], [starts t3540]),
   ([cause9or10], [], [starts t3540]),
   ([cause28], [emergencySessionEstablished], [starts t3540]),
   ([cause22Usable, startedFromIdle], [], [starts t3540]),
   ([startedT3448, startedFromIdle], [], [starts t3540])]

/-- The UE starts T3540 on a SERVICE REJECT: of case i) of 5.6.1.7 for a procedure started in 5GMM-IDLE mode; with #9 or #10; with #28 and no emergency PDU session established; with #22 and a T3346 value that is neither zero nor deactivated, for a procedure started in 5GMM-IDLE mode; with a T3448 value IE that makes it start T3448, for a procedure started in 5GMM-IDLE mode. -/
abbrev t3540AfterServiceReject : Rule (Step getsServiceReject) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterServiceRejectCases
  demands x := x.done = true
  respected := { facts := [(caseIOf5617, true), (startedFromIdle, true)], deed := starts t3540, done := true }
  broken := { facts := [(caseIOf5617, true), (startedFromIdle, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterServiceReject.watch : Watch t3540AfterServiceReject where read := fun es => onlyAbout (t3540AfterServiceRejectCases.flatMap (·.2.2)) (ueSteps getsServiceReject .whole es)

def t3540AfterRegistrationAcceptCases : List StepCase :=
  [([on3gpp, noPendingNssaiNorDeletion, setNoFollowOn, noUplinkToRestore, noAllowedToRestore, idleOrReleaseAsked, noUserPlaneSetUp, noPc5Need], [], [starts t3540]),
   ([on3gpp, noPendingNssaiNorDeletion, setNoFollowOn, noUplinkToRestore, noAllowedToRestore, idleOrReleaseAsked, releaseAskedAndSupported, noPc5Need], [], [starts t3540]),
   ([startedT3448], [], [starts t3540])]

/-- In 3GPP access the UE starts T3540 on a REGISTRATION ACCEPT that leaves nothing to do: no Pending NSSAI nor deletion of radio capability IDs, no follow-on request, no user-plane resources to re-establish, a registration started in 5GMM-IDLE mode or asking for the release, no user plane set up unless the release was asked and supported, no need of resources over PC5. It also does so on a REGISTRATION ACCEPT with a T3448 value IE that makes it start T3448. -/
abbrev t3540AfterRegistrationAccept : Rule (Step getsRegistrationAccept) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterRegistrationAcceptCases
  demands x := x.done = true
  respected := { facts := [(on3gpp, true), (noPendingNssaiNorDeletion, true), (setNoFollowOn, true), (noUplinkToRestore, true), (noAllowedToRestore, true), (idleOrReleaseAsked, true), (noUserPlaneSetUp, true), (noPc5Need, true)], deed := starts t3540, done := true }
  broken := { facts := [(on3gpp, true), (noPendingNssaiNorDeletion, true), (setNoFollowOn, true), (noUplinkToRestore, true), (noAllowedToRestore, true), (idleOrReleaseAsked, true), (noUserPlaneSetUp, true), (noPc5Need, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterRegistrationAccept.watch : Watch t3540AfterRegistrationAccept where read := fun es => onlyAbout (t3540AfterRegistrationAcceptCases.flatMap (·.2.2)) (ueSteps getsRegistrationAccept .whole es)

def t3540MayAfterUnavailabilityCases : List StepCase :=
  [([gaveUnavailabilityNoStart], [], [starts t3540])]

/-- The UE may start T3540 at the completion of a registration in which it gave unavailability information without its start. -/
abbrev t3540MayAfterUnavailability : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayAfterUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(gaveUnavailabilityNoStart, true)], deed := starts t3540, done := true }
  broken := { facts := [(gaveUnavailabilityNoStart, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayAfterUnavailability.watch : Watch t3540MayAfterUnavailability where read := fun es => onlyAbout (t3540MayAfterUnavailabilityCases.flatMap (·.2.2)) (ueSteps completesRegistration .whole es)

def t3540AfterRegistrationRejectCases : List StepCase :=
  [([cause9or10], [], [starts t3540])]

/-- The UE starts T3540 on a REGISTRATION REJECT with #9 or #10. -/
abbrev t3540AfterRegistrationReject : Rule (Step getsRegistrationReject) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterRegistrationRejectCases
  demands x := x.done = true
  respected := { facts := [(cause9or10, true)], deed := starts t3540, done := true }
  broken := { facts := [(cause9or10, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterRegistrationReject.watch : Watch t3540AfterRegistrationReject where read := fun es => onlyAbout (t3540AfterRegistrationRejectCases.flatMap (·.2.2)) (ueSteps getsRegistrationReject .whole es)

def t3540AfterRegistrationAskedCases : List StepCase :=
  [([registrationRequestedForSlices, noUserPlaneSetUp], [], [starts t3540])]

/-- The UE starts T3540 on a CONFIGURATION UPDATE COMMAND that asks for a registration, with new NSSAI, the slicing subscription change or nothing else, when no user-plane resources are set up. -/
abbrev t3540AfterRegistrationAsked : Rule (Step getsConfigurationCommand) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterRegistrationAskedCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestedForSlices, true), (noUserPlaneSetUp, true)], deed := starts t3540, done := true }
  broken := { facts := [(registrationRequestedForSlices, true), (noUserPlaneSetUp, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterRegistrationAsked.watch : Watch t3540AfterRegistrationAsked where read := fun es => onlyAbout (t3540AfterRegistrationAskedCases.flatMap (·.2.2)) (ueSteps getsConfigurationCommand .whole es)

def t3540AfterServiceAcceptCases : List StepCase :=
  [([on3gpp, serviceNeedsNoUserPlane, noAllowedToRestore, startedFromIdle, noUserPlaneSetUp, noPc5Need], [], [starts t3540]),
   ([on3gpp, askedRelease], [], [starts t3540]),
   ([on3gpp, askedPagingRejectionWithCommand], [], [starts t3540]),
   ([startedT3448, startedFromIdle], [], [starts t3540])]

/-- In 3GPP access the UE starts T3540 on a SERVICE ACCEPT: when the service request needed no user plane, nothing is to be re-established for the Allowed PDU session status, it started in 5GMM-IDLE mode, no user plane is set up and no resources over PC5 are needed; when it asked for the release of the connection; when it asked for the rejection of paging and got a CONFIGURATION UPDATE COMMAND; and, in any access, with a T3448 value IE that makes it start T3448 for a procedure started in 5GMM-IDLE mode. -/
abbrev t3540AfterServiceAccept : Rule (Step getsServiceAccept) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterServiceAcceptCases
  demands x := x.done = true
  respected := { facts := [(on3gpp, true), (serviceNeedsNoUserPlane, true), (noAllowedToRestore, true), (startedFromIdle, true), (noUserPlaneSetUp, true), (noPc5Need, true)], deed := starts t3540, done := true }
  broken := { facts := [(on3gpp, true), (serviceNeedsNoUserPlane, true), (noAllowedToRestore, true), (startedFromIdle, true), (noUserPlaneSetUp, true), (noPc5Need, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterServiceAccept.watch : Watch t3540AfterServiceAccept where read := fun es => onlyAbout (t3540AfterServiceAcceptCases.flatMap (·.2.2)) (ueSteps getsServiceAccept .whole es)

def t3540MayAfterNoMoreDataCases : List StepCase :=
  [([usesControlPlane, noMoreDataAsked], [], [starts t3540])]

/-- A UE using 5GS services with control plane CIoT 5GS optimization may start T3540 on a SERVICE ACCEPT of a CONTROL PLANE SERVICE REQUEST with CIoT user data and no further data expected. -/
abbrev t3540MayAfterNoMoreData : Rule (Step getsServiceAccept) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayAfterNoMoreDataCases
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true), (noMoreDataAsked, true)], deed := starts t3540, done := true }
  broken := { facts := [(usesControlPlane, true), (noMoreDataAsked, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayAfterNoMoreData.watch : Watch t3540MayAfterNoMoreData where read := fun es => onlyAbout (t3540MayAfterNoMoreDataCases.flatMap (·.2.2)) (ueSteps getsServiceAccept .whole es)

def t3540MayAfterLastDataCases : List StepCase :=
  [([usesControlPlane], [], [starts t3540])]

/-- Such a UE may also start T3540 when it sends a UL NAS TRANSPORT with CIoT user data and no further data expected. -/
abbrev t3540MayAfterLastData : Rule (Step sendsCiotTransport) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayAfterLastDataCases
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true)], deed := starts t3540, done := true }
  broken := { facts := [(usesControlPlane, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayAfterLastData.watch : Watch t3540MayAfterLastData where read := fun es => onlyAbout (t3540MayAfterLastDataCases.flatMap (·.2.2)) (ueSteps sendsCiotTransport .whole es)

def t3540AfterCagRefusalCases : List StepCase :=
  [([on3gpp, cagRefusesCell], [emergencySessionEstablished], [starts t3540])]

/-- In 3GPP access, without an emergency PDU session, the UE starts T3540 at the completion of a configuration update or registration whose CAG information list does not let it stay in the current cell. -/
abbrev t3540AfterCagRefusal : Rule (Step completesUpdateOrRegistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterCagRefusalCases
  demands x := x.done = true
  respected := { facts := [(on3gpp, true), (cagRefusesCell, true), (emergencySessionEstablished, false)], deed := starts t3540, done := true }
  broken := { facts := [(on3gpp, true), (cagRefusesCell, true), (emergencySessionEstablished, false)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterCagRefusal.watch : Watch t3540AfterCagRefusal where read := fun es => onlyAbout (t3540AfterCagRefusalCases.flatMap (·.2.2)) (ueSteps completesUpdateOrRegistration .whole es)

/-- The cases of `t3540AfterCause22`.
Differs: FiveG.Nas.t3540MayAfterAuthenticationRejectCases, the same cases for another rule -/
def t3540AfterCause22Cases : List StepCase :=
  [([], [], [starts t3540])]

/-- The UE starts T3540 when it receives #22 with a T3346 value that is neither zero nor deactivated in another message than SERVICE REJECT. -/
abbrev t3540AfterCause22 : Rule (Step getsCause22Elsewhere) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterCause22Cases
  demands x := x.done = true
  respected := { facts := [], deed := starts t3540, done := true }
  broken := { facts := [], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterCause22.watch : Watch t3540AfterCause22 where read := fun es => onlyAbout (t3540AfterCause22Cases.flatMap (·.2.2)) (ueSteps getsCause22Elsewhere .whole es)

/-- The cases of `t3540AfterDeregistrationAccept`.
Differs: FiveG.Nas.t3540MayAfterAuthenticationRejectCases, FiveG.Nas.t3540AfterCause22Cases, the same cases for another rule -/
def t3540AfterDeregistrationAcceptCases : List StepCase :=
  [([], [], [starts t3540])]

/-- The UE starts T3540 when it receives a DEREGISTRATION ACCEPT. -/
abbrev t3540AfterDeregistrationAccept : Rule (Step getsDeregistrationAccept) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterDeregistrationAcceptCases
  demands x := x.done = true
  respected := { facts := [], deed := starts t3540, done := true }
  broken := { facts := [], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterDeregistrationAccept.watch : Watch t3540AfterDeregistrationAccept where read := fun es => onlyAbout (t3540AfterDeregistrationAcceptCases.flatMap (·.2.2)) (ueSteps getsDeregistrationAccept .whole es)

def t3540AfterReregistrationAskedCases : List StepCase :=
  [([reregistrationRequired], [], [starts t3540])]

/-- The UE starts T3540 at the completion of a de-registration asked by the network with re-registration required. -/
abbrev t3540AfterReregistrationAsked : Rule (Step completesNetworkDeregistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540AfterReregistrationAskedCases
  demands x := x.done = true
  respected := { facts := [(reregistrationRequired, true)], deed := starts t3540, done := true }
  broken := { facts := [(reregistrationRequired, true)], deed := starts t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540AfterReregistrationAsked.watch : Watch t3540AfterReregistrationAsked where read := fun es => onlyAbout (t3540AfterReregistrationAskedCases.flatMap (·.2.2)) (ueSteps completesNetworkDeregistration .whole es)

def t3540ExpiryCases : List StepCase :=
  [([t3540Case "a"], [], [performs n1Release]),
   ([t3540Case "a1"], [], [performs n1Release]),
   ([t3540Case "b"], [], [performs n1Release]),
   ([t3540Case "b1"], [], [performs n1Release]),
   ([t3540Case "f"], [], [performs n1Release]),
   ([t3540Case "g"], [], [performs n1Release]),
   ([t3540Case "h"], [], [performs n1Release]),
   ([t3540Case "i"], [], [performs n1Release]),
   ([t3540Case "j"], [], [performs n1Release]),
   ([t3540Case "k"], [], [performs n1Release]),
   ([t3540Case "m"], [], [performs n1Release]),
   ([t3540Case "n"], [], [performs n1Release]),
   ([t3540Case "c"], [], [performs n1Release, registrationAfterReject]),
   ([t3540Case "d"], [], [performs n1Release, registrationAfterReject]),
   ([t3540Case "e"], [], [performs n1Release, registrationAs55132]),
   ([t3540Case "l"], [], [performs n1Release, registrationAs55122])]

/-- When T3540 expires, the UE releases locally the N1 NAS signalling connection; after a rejection with #9 or #10 (cases c and d) it also initiates the registration as 5.5.1.3 or 5.6.1.5 say; after a CONFIGURATION UPDATE COMMAND asking for a registration (case e) it performs a new registration as 5.5.1.3.2 says; after a de-registration with re-registration required (case l) it initiates the registration as 5.5.1.2.2 says. -/
abbrev t3540Expiry : Rule (Step (expires t3540)) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540ExpiryCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "a"), true)], deed := performs n1Release, done := true }
  broken := { facts := [((t3540Case "a"), true)], deed := performs n1Release, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540Expiry.watch : Watch t3540Expiry where read := fun es => onlyAbout (t3540ExpiryCases.flatMap (·.2.2)) (ueSteps (expires t3540) .whole es)

def t3540StopsForEmergencyCases : List StepCase :=
  [([t3540Case "a"], [], [stops t3540, performs n1Release, proceedsAs551]),
   ([t3540Case "m"], [], [stops t3540, performs n1Release, proceedsAs551]),
   ([t3540Case "c"], [], [stops t3540, performs n1Release, proceedsAs551]),
   ([t3540Case "d"], [], [stops t3540, performs n1Release, proceedsAs551]),
   ([t3540Case "e"], [], [stops t3540, performs n1Release, proceedsAs551]),
   ([t3540Case "b", noUserPlaneSetUp], [], [stops t3540, performs n1Release, proceedsAs561]),
   ([t3540Case "f", noUserPlaneSetUp], [], [stops t3540, performs n1Release, proceedsAs561]),
   ([t3540Case "i", noUserPlaneSetUp], [], [stops t3540, performs n1Release, proceedsAs561])]

/-- When upper layers ask for emergency services fallback or an emergency PDU session, the UE stops T3540 and releases locally the connection before going on as 5.5.1 says, in cases a, m, c, d and e; and as 5.6.1 says in cases b, f and i when no user-plane resources are established. -/
abbrev t3540StopsForEmergency : Rule (Step emergencyAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForEmergencyCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "a"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "a"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForEmergency.watch : Watch t3540StopsForEmergency where read := fun es => onlyAbout (t3540StopsForEmergencyCases.flatMap (·.2.2)) (ueSteps emergencyAsked .whole es)

def t3540MayStopAfterServiceRejectCases : List StepCase :=
  [([t3540Case "a1"], [], [stops t3540, performs n1Release, proceedsAs561])]

/-- In case a1, when upper layers ask for emergency services fallback or an emergency PDU session, the UE may stop T3540 and release locally the connection before going on as 5.6.1 says. -/
abbrev t3540MayStopAfterServiceReject : Rule (Step emergencyAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayStopAfterServiceRejectCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "a1"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "a1"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayStopAfterServiceReject.watch : Watch t3540MayStopAfterServiceReject where read := fun es => onlyAbout (t3540MayStopAfterServiceRejectCases.flatMap (·.2.2)) (ueSteps emergencyAsked .whole es)

def t3540MayStopForImsCases : List StepCase :=
  [([t3540Case "a1", notRejectedByReject], [], [stops t3540, performs n1Release, proceedsAs561])]

/-- In case a1, the same for an MO MMTEL voice call, MO SMS or IMS registration related signalling that the SERVICE REJECT did not reject. -/
abbrev t3540MayStopForIms : Rule (Step imsServiceAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayStopForImsCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "a1"), true), (notRejectedByReject, true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "a1"), true), (notRejectedByReject, true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayStopForIms.watch : Watch t3540MayStopForIms where read := fun es => onlyAbout (t3540MayStopForImsCases.flatMap (·.2.2)) (ueSteps imsServiceAsked .whole es)

def t3540StopsWithUserPlaneCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540]),
   ([t3540Case "f"], [], [stops t3540]),
   ([t3540Case "e"], [], [stops t3540]),
   ([t3540Case "m"], [], [stops t3540]),
   ([t3540Case "b", signallingForEmergency], [], [stops t3540, sendsSignallingOnConnection]),
   ([t3540Case "f", signallingForEmergency], [], [stops t3540, sendsSignallingOnConnection])]

/-- In cases b, f, e and m, when lower layers say that the user-plane resources are set up, the UE stops T3540. In cases b and f, if its uplink signalling is for emergency services fallback or an emergency PDU session, it sends it via the existing connection. -/
abbrev t3540StopsWithUserPlane : Rule (Step userPlaneSetUp) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsWithUserPlaneCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsWithUserPlane.watch : Watch t3540StopsWithUserPlane where read := fun es => onlyAbout (t3540StopsWithUserPlaneCases.flatMap (·.2.2)) (ueSteps userPlaneSetUp .whole es)

def t3540MaySendWithUserPlaneCases : List StepCase :=
  [([t3540Case "b"], [], [sendsSignallingOnConnection, sendsDataOnUserPlane]),
   ([t3540Case "f"], [], [sendsSignallingOnConnection, sendsDataOnUserPlane]),
   ([t3540Case "e"], [], [sendsDataOnUserPlane])]

/-- Then, in cases b and f, it may send uplink signalling via the existing connection or user data via the user plane; in case e, user data via the user plane. -/
abbrev t3540MaySendWithUserPlane : Rule (Step userPlaneSetUp) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MaySendWithUserPlaneCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := sendsSignallingOnConnection, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := sendsSignallingOnConnection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MaySendWithUserPlane.watch : Watch t3540MaySendWithUserPlane where read := fun es => onlyAbout (t3540MaySendWithUserPlaneCases.flatMap (·.2.2)) (ueSteps userPlaneSetUp .whole es)

def t3540StopsForDeregistrationCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540, respondsDeregistration]),
   ([t3540Case "f"], [], [stops t3540, respondsDeregistration]),
   ([t3540Case "i"], [], [stops t3540, respondsDeregistration])]

/-- In cases b, f and i, on a DEREGISTRATION REQUEST, the UE stops T3540 and answers via the existing connection as 5.5.2.3 says. -/
abbrev t3540StopsForDeregistration : Rule (Step getsNetworkDeregistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForDeregistrationCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForDeregistration.watch : Watch t3540StopsForDeregistration where read := fun es => onlyAbout (t3540StopsForDeregistrationCases.flatMap (·.2.2)) (ueSteps getsNetworkDeregistration .whole es)

def t3540StopsForCommonCases : List StepCase :=
  [([t3540Case "b"], [commandWithoutAck, commonIsStatus], [stops t3540, respondsCommon]),
   ([t3540Case "f"], [commandWithoutAck, commonIsStatus], [stops t3540, respondsCommon]),
   ([t3540Case "i"], [commandWithoutAck, commonIsStatus], [stops t3540, respondsCommon])]

/-- In cases b, f and i, on a message of a network-initiated 5GMM common procedure, other than a CONFIGURATION UPDATE COMMAND without request of acknowledgement and a 5GMM STATUS, the UE stops T3540 and answers via the existing connection as 5.4 says. -/
abbrev t3540StopsForCommon : Rule (Step getsCommonMessage) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForCommonCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true), (commandWithoutAck, false), (commonIsStatus, false)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true), (commandWithoutAck, false), (commonIsStatus, false)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForCommon.watch : Watch t3540StopsForCommon where read := fun es => onlyAbout (t3540StopsForCommonCases.flatMap (·.2.2)) (ueSteps getsCommonMessage .whole es)

def t3540WaitsForOtherServicesCases : List StepCase :=
  [([t3540Case "b", noUserPlaneSetUp], [], [initiatesNasSignalling]),
   ([t3540Case "f", noUserPlaneSetUp], [], [initiatesNasSignalling]),
   ([t3540Case "i", noUserPlaneSetUp], [], [initiatesNasSignalling])]

/-- In cases b, f and i, without user-plane resources established, a UE asked for other services waits for the local release at the expiry of T3540, or for T3540 to be stopped, before initiating NAS signalling. -/
abbrev t3540WaitsForOtherServices : Rule (Step otherServiceAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540WaitsForOtherServicesCases
  demands x := x.done = false
  respected := { facts := [((t3540Case "b"), true), (noUserPlaneSetUp, true)], deed := initiatesNasSignalling, done := false }
  broken := { facts := [((t3540Case "b"), true), (noUserPlaneSetUp, true)], deed := initiatesNasSignalling, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540WaitsForOtherServices.watch : Watch t3540WaitsForOtherServices where read := fun es => onlyAbout (t3540WaitsForOtherServicesCases.flatMap (·.2.2)) (ueSteps otherServiceAsked .whole es)

def t3540StopsForDlTransportCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540]),
   ([t3540Case "f"], [], [stops t3540]),
   ([t3540Case "i"], [], [stops t3540])]

/-- In cases b, f and i, on a DL NAS TRANSPORT, the UE stops T3540. -/
abbrev t3540StopsForDlTransport : Rule (Step getsDlTransport) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForDlTransportCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForDlTransport.watch : Watch t3540StopsForDlTransport where read := fun es => onlyAbout (t3540StopsForDlTransportCases.flatMap (·.2.2)) (ueSteps getsDlTransport .whole es)

def t3540MaySignalAfterDlTransportCases : List StepCase :=
  [([t3540Case "b"], [], [sendsSignallingOnConnection]),
   ([t3540Case "f"], [], [sendsSignallingOnConnection]),
   ([t3540Case "i"], [], [sendsSignallingOnConnection])]

/-- It may then send uplink signalling via the existing connection. -/
abbrev t3540MaySignalAfterDlTransport : Rule (Step getsDlTransport) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MaySignalAfterDlTransportCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := sendsSignallingOnConnection, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := sendsSignallingOnConnection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MaySignalAfterDlTransport.watch : Watch t3540MaySignalAfterDlTransport where read := fun es => onlyAbout (t3540MaySignalAfterDlTransportCases.flatMap (·.2.2)) (ueSteps getsDlTransport .whole es)

def t3540StopsForNotificationCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540, sendsSignallingOnConnection]),
   ([t3540Case "f"], [], [stops t3540, sendsSignallingOnConnection]),
   ([t3540Case "i"], [], [stops t3540, sendsSignallingOnConnection])]

/-- In cases b, f and i, on a NOTIFICATION of case a) of 5.6.3.1, the UE stops T3540 and sends uplink signalling via the existing connection. -/
abbrev t3540StopsForNotification : Rule (Step getsNotificationA) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForNotificationCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForNotification.watch : Watch t3540StopsForNotification where read := fun es => onlyAbout (t3540StopsForNotificationCases.flatMap (·.2.2)) (ueSteps getsNotificationA .whole es)

/-- The cases of `t3540StopsForUpdate`.
Differs: FiveG.Nas.t3540StopsForDlTransportCases, the same cases for another rule -/
def t3540StopsForUpdateCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540]),
   ([t3540Case "f"], [], [stops t3540]),
   ([t3540Case "i"], [], [stops t3540])]

/-- In cases b, f and i, the UE stops T3540 when it initiates a registration for mobility and periodic registration update as 5.5.1.2.7 h, i, j, 5.5.1.3.7 j, k or 5.5.1.3.2 a say. -/
abbrev t3540StopsForUpdate : Rule (Step initiatesUpdateFor) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForUpdateCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForUpdate.watch : Watch t3540StopsForUpdate where read := fun es => onlyAbout (t3540StopsForUpdateCases.flatMap (·.2.2)) (ueSteps initiatesUpdateFor .whole es)

def t3540StopsWhenReleasedCases : List StepCase :=
  [([t3540Case "c"], [], [stops t3540, registrationAs55135]),
   ([t3540Case "d"], [], [stops t3540, registrationAs55135]),
   ([t3540Case "e"], [], [stops t3540, registrationAs55132])]

/-- In cases c and d, when lower layers say that the access stratum connection is released, the UE stops T3540 and performs a new registration as 5.5.1.3.5 or 5.6.1.5 say; in case e, as 5.5.1.3.2 says. -/
abbrev t3540StopsWhenReleased : Rule (Step asReleased) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsWhenReleasedCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "c"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "c"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsWhenReleased.watch : Watch t3540StopsWhenReleased where read := fun es => onlyAbout (t3540StopsWhenReleasedCases.flatMap (·.2.2)) (ueSteps asReleased .whole es)

def t3540StopsForSignallingCases : List StepCase :=
  [([t3540Case "m"], [], [stops t3540])]

/-- In case m, a request of upper layers to send NAS signalling not associated with CIoT user data makes the UE stop T3540. -/
abbrev t3540StopsForSignalling : Rule (Step nasSignallingAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540StopsForSignallingCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "m"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "m"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540StopsForSignalling.watch : Watch t3540StopsForSignalling where read := fun es => onlyAbout (t3540StopsForSignallingCases.flatMap (·.2.2)) (ueSteps nasSignallingAsked .whole es)

def t3540NoCiotDataCases : List StepCase :=
  [([t3540Case "m"], [], [sendsCiotControlPlane])]

/-- In case m, the UE sends no CIoT user data via the control plane until T3540 expires or is stopped. -/
abbrev t3540NoCiotData : Rule (Step ciotDataToSend) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540NoCiotDataCases
  demands x := x.done = false
  respected := { facts := [((t3540Case "m"), true)], deed := sendsCiotControlPlane, done := false }
  broken := { facts := [((t3540Case "m"), true)], deed := sendsCiotControlPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540NoCiotData.watch : Watch t3540NoCiotData where read := fun es => onlyAbout (t3540NoCiotDataCases.flatMap (·.2.2)) (ueSteps ciotDataToSend .whole es)

def t3540MayStopForExceptionCases : List StepCase :=
  [([t3540Case "b"], [], [stops t3540, performs n1Release, proceedsAs56122]),
   ([t3540Case "j"], [], [stops t3540, performs n1Release, proceedsAs56122]),
   ([t3540Case "m"], [], [stops t3540, performs n1Release, proceedsAs56122])]

/-- In cases b, j and m, asked to send user data via the control plane for an exceptional event with exception data reporting allowed, the UE may stop T3540 and release locally the connection before going on as 5.6.1.2.2 says. -/
abbrev t3540MayStopForException : Rule (Step exceptionDataAsked) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase t3540MayStopForExceptionCases
  demands x := x.done = true
  respected := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := true }
  broken := { facts := [((t3540Case "b"), true)], deed := stops t3540, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540MayStopForException.watch : Watch t3540MayStopForException where read := fun es => onlyAbout (t3540MayStopForExceptionCases.flatMap (·.2.2)) (ueSteps exceptionDataAsked .whole es)

def mayReleaseWhenFollowOnUnusableCases : List StepCase :=
  [([followOnUnusable], [], [releasesUponCompletion])]

/-- A UE that set Follow-on request pending but cannot send the pending signalling, with nothing else pending and no user plane, may release locally the connection at the completion of the registration. -/
abbrev mayReleaseWhenFollowOnUnusable : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseWhenFollowOnUnusableCases
  demands x := x.done = true
  respected := { facts := [(followOnUnusable, true)], deed := releasesUponCompletion, done := true }
  broken := { facts := [(followOnUnusable, true)], deed := releasesUponCompletion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseWhenFollowOnUnusable.watch : Watch mayReleaseWhenFollowOnUnusable where read := fun es => onlyAbout (mayReleaseWhenFollowOnUnusableCases.flatMap (·.2.2)) (ueSteps completesRegistration .whole es)

def mayReleaseInPlmnSearchCases : List StepCase :=
  [([], [runs t3540], [performs n1Release])]

/-- If T3540 is not running when the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH or 5GMM-REGISTERED.PLMN-SEARCH, it may release locally the N1 NAS signalling connection. -/
abbrev mayReleaseInPlmnSearch : Rule (Step entersPlmnSearchState) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseInPlmnSearchCases
  demands x := x.done = true
  respected := { facts := [((runs t3540), false)], deed := performs n1Release, done := true }
  broken := { facts := [((runs t3540), false)], deed := performs n1Release, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseInPlmnSearch.watch : Watch mayReleaseInPlmnSearch where read := fun es => onlyAbout (mayReleaseInPlmnSearchCases.flatMap (·.2.2)) (ueSteps entersPlmnSearchState .whole es)

def releasesAfterUnavailableDeregistrationCases : List StepCase :=
  [([gaveUnavailabilityInDeregistration], [runs t3540], [performs n1Release, enters deregisteredNoCell])]

/-- If T3540 is not running and the UE gave unavailability information without its start in the DEREGISTRATION REQUEST, it releases locally the connection at the completion of the de-registration and enters 5GMM-DEREGISTERED.NO-CELL-AVAILABLE. -/
abbrev releasesAfterUnavailableDeregistration : Rule (Step completesUeDeregistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesAfterUnavailableDeregistrationCases
  demands x := x.done = true
  respected := { facts := [(gaveUnavailabilityInDeregistration, true), ((runs t3540), false)], deed := performs n1Release, done := true }
  broken := { facts := [(gaveUnavailabilityInDeregistration, true), ((runs t3540), false)], deed := performs n1Release, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterUnavailableDeregistration.watch : Watch releasesAfterUnavailableDeregistration where read := fun es => onlyAbout (releasesAfterUnavailableDeregistrationCases.flatMap (·.2.2)) (ueSteps completesUeDeregistration .whole es)

def releasesAfterUnavailableRegistrationCases : List StepCase :=
  [([gaveUnavailabilityInRegistration], [runs t3540], [performs n1Release, enters noCellAvailable])]

/-- The same with the REGISTRATION REQUEST, at the completion of the registration, entering 5GMM-REGISTERED.NO-CELL-AVAILABLE. -/
abbrev releasesAfterUnavailableRegistration : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesAfterUnavailableRegistrationCases
  demands x := x.done = true
  respected := { facts := [(gaveUnavailabilityInRegistration, true), ((runs t3540), false)], deed := performs n1Release, done := true }
  broken := { facts := [(gaveUnavailabilityInRegistration, true), ((runs t3540), false)], deed := performs n1Release, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterUnavailableRegistration.watch : Watch releasesAfterUnavailableRegistration where read := fun es => onlyAbout (releasesAfterUnavailableRegistrationCases.flatMap (·.2.2)) (ueSteps completesRegistration .whole es)

end FiveG.Nas
