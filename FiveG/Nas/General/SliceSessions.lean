import FiveG.Nas.General.Vocabulary

/-! Session management in network slices (24.501 4.6.3) -/
namespace FiveG.Nas

def mayAskSessionInSliceCases : List StepCase :=
  [([noAdequateSession], [], [asksSessionInSlice])]

/-- Without a PDU session that suits the data, the UE may ask for one in a slice, by the procedure of 6.4.1. -/
abbrev mayAskSessionInSlice : Rule (Step ueNeedsSession) where
  sources := [⟨"24.501", "4.6.3.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskSessionInSliceCases
  demands x := x.done = true
  respected := { facts := [(noAdequateSession, true)], deed := asksSessionInSlice, done := true }
  broken := { facts := [(noAdequateSession, true)], deed := asksSessionInSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskSessionInSlice.watch : Watch mayAskSessionInSlice where read := fun es => onlyAbout (mayAskSessionInSliceCases.flatMap (·.2.2)) (ueSteps ueNeedsSession .whole es)

def sessionSliceContentsCases : List StepCase :=
  [([noAdequateSession], [], [sessionSliceFromAllowed]),
   ([noAdequateSession, sessionMappedKnown], [], [sessionWithMapped]),
   ([], [], [choosesSessionByUrsp])]

/-- The S-NSSAI of the request is part of the allowed NSSAI of the serving network, with its mapped S-NSSAI if the network gave one; the UE chooses between a new and an established session by URSP or local configuration. -/
abbrev sessionSliceContents : Rule (Step ueNeedsSession) where
  sources := [⟨"24.501", "4.6.3.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionSliceContentsCases
  demands x := x.done = true
  respected := { facts := [(noAdequateSession, true)], deed := sessionSliceFromAllowed, done := true }
  broken := { facts := [(noAdequateSession, true)], deed := sessionSliceFromAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionSliceContents.watch : Watch sessionSliceContents where read := fun es => onlyAbout (sessionSliceContentsCases.flatMap (·.2.2)) (ueSteps ueNeedsSession .whole es)

def givesBothSlicesForReplacedCases : List StepCase :=
  [([bothReplacementSupport], [], [givesBothSlices]),
   ([vplmnMapping], [], [givesBothSlices]),
   ([hplmnMapping], [], [givesBothSlices])]

/-- Asking for a session with an S-NSSAI to be replaced whose alternative it knows, the UE gives both, for serving network as for HPLMN S-NSSAIs. -/
abbrev givesBothSlicesForReplaced : Rule (Step ueAsksReplacedSession) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesBothSlicesForReplacedCases
  demands x := x.done = true
  respected := { facts := [(bothReplacementSupport, true)], deed := givesBothSlices, done := true }
  broken := { facts := [(bothReplacementSupport, true)], deed := givesBothSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesBothSlicesForReplaced.watch : Watch givesBothSlicesForReplaced where read := fun es => onlyAbout (givesBothSlicesForReplacedCases.flatMap (·.2.2)) (ueSteps ueAsksReplacedSession .whole es)

def keepsReplacedBackOffCases : List StepCase :=
  [([backOffOnReplaced], [], [stopsReplacedBackOff])]

/-- The UE should not stop T3584 or T3585 of the S-NSSAI to be replaced during the PDU session establishment. -/
abbrev keepsReplacedBackOff : Rule (Step ueAsksReplacedSession) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase keepsReplacedBackOffCases
  demands x := x.done = false
  respected := { facts := [(backOffOnReplaced, true)], deed := stopsReplacedBackOff, done := false }
  broken := { facts := [(backOffOnReplaced, true)], deed := stopsReplacedBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsReplacedBackOff.watch : Watch keepsReplacedBackOff where read := fun es => onlyAbout (keepsReplacedBackOffCases.flatMap (·.2.2)) (ueSteps ueAsksReplacedSession .whole es)

def replacesAtEstablishmentCases : List StepCase :=
  [([bothReplacementSupport], [], [updatesForReplacement])]

/-- When both support replacement and the AMF decides to replace the S-NSSAI of a session request, the AMF runs the generic UE configuration update within it to give the alternative S-NSSAI and the mapping. -/
abbrev replacesAtEstablishment : Rule (Step nwGetsReplacedSession) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase replacesAtEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(bothReplacementSupport, true)], deed := updatesForReplacement, done := true }
  broken := { facts := [(bothReplacementSupport, true)], deed := updatesForReplacement, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesAtEstablishment.watch : Watch replacesAtEstablishment where read := fun es => onlyAbout (replacesAtEstablishmentCases.flatMap (·.2.2)) (networkSteps nwGetsReplacedSession .whole es)

def forwardsBothCases : List StepCase :=
  [([vplmnMapping], [], [forwardsBothSlices]),
   ([hplmnMapping], [], [forwardsBothSlices])]

/-- The AMF sends both the S-NSSAI and its alternative to the SMF. -/
abbrev forwardsBoth : Rule (Step nwGetsReplacedSession) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase forwardsBothCases
  demands x := x.done = true
  respected := { facts := [(vplmnMapping, true)], deed := forwardsBothSlices, done := true }
  broken := { facts := [(vplmnMapping, true)], deed := forwardsBothSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsBoth.watch : Watch forwardsBoth where read := fun es => onlyAbout (forwardsBothCases.flatMap (·.2.2)) (networkSteps nwGetsReplacedSession .whole es)

def smfUsesAltCases : List StepCase :=
  [([], [], [proceedsWithAlt]),
   ([sessionAccepted], [], [acceptWithAlt])]

/-- With both, the SMF goes on with the alternative S-NSSAI and gives it in the PDU SESSION ESTABLISHMENT ACCEPT. -/
abbrev smfUsesAlt : Rule (Step smfGetsBothSlices) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfUsesAltCases
  demands x := x.done = true
  respected := { facts := [], deed := proceedsWithAlt, done := true }
  broken := { facts := [], deed := proceedsWithAlt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUsesAlt.watch : Watch smfUsesAlt where read := fun es => onlyAbout (smfUsesAltCases.flatMap (·.2.2)) (networkSteps smfGetsBothSlices .whole es)

def smfAppliesSliceChangeCases : List StepCase :=
  [([smfRetains], [], [modifiesWithSlice]),
   ([smfReactivates, sscMode3], [], [modifiesForReactivation]),
   ([smfReactivates], [sscMode3], [releasesForReactivation])]

/-- With an alternative S-NSSAI, or the replaced one back, for an existing session: retained, the SMF sends the new S-NSSAI in a network-requested modification; re-activated, it triggers the reactivation by a modification in SSC mode 3, by a release in SSC mode 1 or 2. -/
abbrev smfAppliesSliceChange : Rule (Step smfGetsSliceChange) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfAppliesSliceChangeCases
  demands x := x.done = true
  respected := { facts := [(smfRetains, true)], deed := modifiesWithSlice, done := true }
  broken := { facts := [(smfRetains, true)], deed := modifiesWithSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAppliesSliceChange.watch : Watch smfAppliesSliceChange where read := fun es => onlyAbout (smfAppliesSliceChangeCases.flatMap (·.2.2)) (networkSteps smfGetsSliceChange .whole es)

def reestablishesWithSlicesCases : List StepCase :=
  [([], [], [givesSlicesOfChange])]

/-- Re-establishing such a session, the UE gives the S-NSSAI to be replaced and its alternative, or the replaced S-NSSAI once back. -/
abbrev reestablishesWithSlices : Rule (Step ueReestablishesAfterChange) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reestablishesWithSlicesCases
  demands x := x.done = true
  respected := { facts := [], deed := givesSlicesOfChange, done := true }
  broken := { facts := [], deed := givesSlicesOfChange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesWithSlices.watch : Watch reestablishesWithSlices where read := fun es => onlyAbout (reestablishesWithSlicesCases.flatMap (·.2.2)) (ueSteps ueReestablishesAfterChange .whole es)

def stopsBackOffWhenBackCases : List StepCase :=
  [([backOffOnReplacedRuns], [], [stopsReplacedBackOff])]

/-- When the replaced S-NSSAI is available and the AMF gives the updated lists, the UE should stop its T3584 or T3585. -/
abbrev stopsBackOffWhenBack : Rule (Step ueGetsReplacedBack) where
  sources := [⟨"24.501", "4.6.3.4"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase stopsBackOffWhenBackCases
  demands x := x.done = true
  respected := { facts := [(backOffOnReplacedRuns, true)], deed := stopsReplacedBackOff, done := true }
  broken := { facts := [(backOffOnReplacedRuns, true)], deed := stopsReplacedBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsBackOffWhenBack.watch : Watch stopsBackOffWhenBack where read := fun es => onlyAbout (stopsBackOffWhenBackCases.flatMap (·.2.2)) (ueSteps ueGetsReplacedBack .whole es)

def smNsacCases : List StepCase :=
  [([], [emergencyOrPrioritySession, onboardingSession], [performsSmNsac]),
   ([sliceSessionsFull], [transferToGpp, emergencyOrPrioritySession, onboardingSession], [rejectsByCongestion]),
   ([sliceSessionsFull, transferToGpp], [emergencyOrPrioritySession, onboardingSession], [rejectsUserPlane])]

/-- The SMF performs NSAC on the S-NSSAI at establishment and at a transfer to 3GPP access; when the slice has reached its maximum number of PDU sessions, it rejects the establishment by S-NSSAI based congestion control, or the user-plane resources of the transfer. -/
abbrev smNsac : Rule (Step smfAdmitsSession) where
  sources := [⟨"24.501", "4.6.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smNsacCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrPrioritySession, false), (onboardingSession, false)], deed := performsSmNsac, done := true }
  broken := { facts := [(emergencyOrPrioritySession, false), (onboardingSession, false)], deed := performsSmNsac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smNsac.watch : Watch smNsac where read := fun es => onlyAbout (smNsacCases.flatMap (·.2.2)) (networkSteps smfAdmitsSession .whole es)

def maySkipSmNsacCases : List StepCase :=
  [([emergencyOrPrioritySession], [], [skipsSmNsac])]

/-- By operator policy, NSAC may not apply, or its result be ignored, for sessions for emergency or priority services. -/
abbrev maySkipSmNsac : Rule (Step smfAdmitsSession) where
  sources := [⟨"24.501", "4.6.3.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase maySkipSmNsacCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrPrioritySession, true)], deed := skipsSmNsac, done := true }
  broken := { facts := [(emergencyOrPrioritySession, true)], deed := skipsSmNsac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySkipSmNsac.watch : Watch maySkipSmNsac where read := fun es => onlyAbout (maySkipSmNsacCases.flatMap (·.2.2)) (networkSteps smfAdmitsSession .whole es)

def noSmNsacOnboardingCases : List StepCase :=
  [([onboardingSession], [], [performsSmNsac]),
   ([onboardingSession], [], [rejectsByCongestion])]

/-- No NSAC for a PDU session for onboarding services in SNPN. -/
abbrev noSmNsacOnboarding : Rule (Step smfAdmitsSession) where
  sources := [⟨"24.501", "4.6.3.1"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSmNsacOnboardingCases
  demands x := x.done = false
  respected := { facts := [(onboardingSession, true)], deed := performsSmNsac, done := false }
  broken := { facts := [(onboardingSession, true)], deed := performsSmNsac, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSmNsacOnboarding.watch : Watch noSmNsacOnboarding where read := fun es => onlyAbout (noSmNsacOnboardingCases.flatMap (·.2.2)) (networkSteps smfAdmitsSession .whole es)

def epsCountingCases : List StepCase :=
  [([], [], [countsInEps]),
   ([maxUesOrSessions], [], [rejectsPdn26])]

/-- When EPS counting is required, the network performs NSAC at PDN connection establishment and rejects the request with ESM cause #26 when the maximum number of UEs or PDU sessions is reached. -/
abbrev epsCounting : Rule (Step nwAdmitsPdn) where
  sources := [⟨"24.501", "4.6.3.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase epsCountingCases
  demands x := x.done = true
  respected := { facts := [], deed := countsInEps, done := true }
  broken := { facts := [], deed := countsInEps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsCounting.watch : Watch epsCounting where read := fun es => onlyAbout (epsCountingCases.flatMap (·.2.2)) (networkSteps nwAdmitsPdn .whole es)

def mayRejectForRateCases : List StepCase :=
  [([], [], [rejectsByCongestion])]

/-- When the slice data rate limit or the UE-Slice-MBR is exceeded, the SMF may reject the PDU session establishment by S-NSSAI based congestion control. -/
abbrev mayRejectForRate : Rule (Step smfMeetsRateLimit) where
  sources := [⟨"24.501", "4.6.3.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayRejectForRateCases
  demands x := x.done = true
  respected := { facts := [], deed := rejectsByCongestion, done := true }
  broken := { facts := [], deed := rejectsByCongestion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectForRate.watch : Watch mayRejectForRate where read := fun es => onlyAbout (mayRejectForRateCases.flatMap (·.2.2)) (networkSteps smfMeetsRateLimit .whole es)

def mayEstablishWhenTimedCases : List StepCase :=
  [([timeSaysAvailable], [timeSaysUnavailable], [establishesTimedSession])]

/-- When time validity information says the S-NSSAI is available, the UE may establish a session in it. -/
abbrev mayEstablishWhenTimed : Rule (Step ueTimeValidityForSessions) where
  sources := [⟨"24.501", "4.6.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayEstablishWhenTimedCases
  demands x := x.done = true
  respected := { facts := [(timeSaysAvailable, true), (timeSaysUnavailable, false)], deed := establishesTimedSession, done := true }
  broken := { facts := [(timeSaysAvailable, true), (timeSaysUnavailable, false)], deed := establishesTimedSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEstablishWhenTimed.watch : Watch mayEstablishWhenTimed where read := fun es => onlyAbout (mayEstablishWhenTimedCases.flatMap (·.2.2)) (ueSteps ueTimeValidityForSessions .whole es)

def releasesWhenTimedOutCases : List StepCase :=
  [([timeSaysUnavailable, ueConnectedOrInactive], [], [releasesTimedSessions]),
   ([timeSaysUnavailable], [ueConnectedOrInactive], [releasesTimedLocally])]

/-- When it says the S-NSSAI is not available, the UE releases its sessions by the UE-requested release in 5GMM-CONNECTED mode, locally in 5GMM-IDLE mode. -/
abbrev releasesWhenTimedOut : Rule (Step ueTimeValidityForSessions) where
  sources := [⟨"24.501", "4.6.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesWhenTimedOutCases
  demands x := x.done = true
  respected := { facts := [(timeSaysUnavailable, true), (ueConnectedOrInactive, true)], deed := releasesTimedSessions, done := true }
  broken := { facts := [(timeSaysUnavailable, true), (ueConnectedOrInactive, true)], deed := releasesTimedSessions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesWhenTimedOut.watch : Watch releasesWhenTimedOut where read := fun es => onlyAbout (releasesWhenTimedOutCases.flatMap (·.2.2)) (ueSteps ueTimeValidityForSessions .whole es)

def amfReleasesTimedCases : List StepCase :=
  [([], [], [asksSmfTimedRelease])]

/-- The AMF asks the SMF to release the sessions of an S-NSSAI that its time validity says is unavailable, whatever the mode of the UE. -/
abbrev amfReleasesTimed : Rule (Step nwTimedSliceGone) where
  sources := [⟨"24.501", "4.6.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfReleasesTimedCases
  demands x := x.done = true
  respected := { facts := [], deed := asksSmfTimedRelease, done := true }
  broken := { facts := [], deed := asksSmfTimedRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReleasesTimed.watch : Watch amfReleasesTimed where read := fun es => onlyAbout (amfReleasesTimedCases.flatMap (·.2.2)) (networkSteps nwTimedSliceGone .whole es)

def mayUsePartialSliceCases : List StepCase :=
  [([taiAllowsSlice], [], [establishesTimedSession]),
   ([taiAllowsSlice, hasSessionOfSlice], [], [asksSliceUserPlane]),
   ([taiAllowsSlice, hasSessionOfSlice], [], [sendsSliceCiotData])]

/-- Where the TA allows the S-NSSAI of the partially allowed NSSAI, the UE may establish a session for it, re-establish the user plane of an existing one, or send CIoT user data. -/
abbrev mayUsePartialSlice : Rule (Step ueUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUsePartialSliceCases
  demands x := x.done = true
  respected := { facts := [(taiAllowsSlice, true)], deed := establishesTimedSession, done := true }
  broken := { facts := [(taiAllowsSlice, true)], deed := establishesTimedSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUsePartialSlice.watch : Watch mayUsePartialSlice where read := fun es => onlyAbout (mayUsePartialSliceCases.flatMap (·.2.2)) (ueSteps ueUsesPartialSlice .whole es)

def holdsPartialSliceCases : List StepCase :=
  [([hasSessionOfSlice], [taiAllowsSlice], [keepsSmContexts])]

/-- Elsewhere, the UE keeps the 5GSM contexts of the existing session. -/
abbrev holdsPartialSlice : Rule (Step ueUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase holdsPartialSliceCases
  demands x := x.done = true
  respected := { facts := [(hasSessionOfSlice, true), (taiAllowsSlice, false)], deed := keepsSmContexts, done := true }
  broken := { facts := [(hasSessionOfSlice, true), (taiAllowsSlice, false)], deed := keepsSmContexts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsPartialSlice.watch : Watch holdsPartialSlice where read := fun es => onlyAbout (holdsPartialSliceCases.flatMap (·.2.2)) (ueSteps ueUsesPartialSlice .whole es)

def quietOutsidePartialCases : List StepCase :=
  [([], [taiAllowsSlice], [establishesTimedSession]),
   ([hasSessionOfSlice], [taiAllowsSlice], [asksSliceUserPlane]),
   ([hasSessionOfSlice], [taiAllowsSlice], [sendsSliceCiotData]),
   ([hasSessionOfSlice], [taiAllowsSlice], [starts5gsmOther])]

/-- Elsewhere, the UE neither establishes a session for the S-NSSAI, nor asks for user-plane resources or sends CIoT user data for an existing one, nor starts any 5GSM procedure for it but a release or a modification for PS data off status. -/
abbrev quietOutsidePartial : Rule (Step ueUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase quietOutsidePartialCases
  demands x := x.done = false
  respected := { facts := [(taiAllowsSlice, false)], deed := establishesTimedSession, done := false }
  broken := { facts := [(taiAllowsSlice, false)], deed := establishesTimedSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quietOutsidePartial.watch : Watch quietOutsidePartial where read := fun es => onlyAbout (quietOutsidePartialCases.flatMap (·.2.2)) (ueSteps ueUsesPartialSlice .whole es)

def smfPartialSliceCases : List StepCase :=
  [([smfSeesTaiForbids], [], [keepsSmContexts]),
   ([smfSeesTaiAllows, alwaysOnNoUserPlane], [smfSeesTaiForbids], [smfSetsUpUserPlane])]

/-- Where the TA does not allow the S-NSSAI, the SMF keeps the 5GSM contexts; where it does and an always-on session in 5GMM-CONNECTED lacks user plane, the SMF attempts to set it up. -/
abbrev smfPartialSlice : Rule (Step smfUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfPartialSliceCases
  demands x := x.done = true
  respected := { facts := [(smfSeesTaiForbids, true)], deed := keepsSmContexts, done := true }
  broken := { facts := [(smfSeesTaiForbids, true)], deed := keepsSmContexts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfPartialSlice.watch : Watch smfPartialSlice where read := fun es => onlyAbout (smfPartialSliceCases.flatMap (·.2.2)) (networkSteps smfUsesPartialSlice .whole es)

def smfQuietOutsidePartialCases : List StepCase :=
  [([smfSeesTaiForbids], [], [smfSendsCiotData])]

/-- Where the TA does not allow it, the SMF sends no CIoT user data. -/
abbrev smfQuietOutsidePartial : Rule (Step smfUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfQuietOutsidePartialCases
  demands x := x.done = false
  respected := { facts := [(smfSeesTaiForbids, true)], deed := smfSendsCiotData, done := false }
  broken := { facts := [(smfSeesTaiForbids, true)], deed := smfSendsCiotData, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfQuietOutsidePartial.watch : Watch smfQuietOutsidePartial where read := fun es => onlyAbout (smfQuietOutsidePartialCases.flatMap (·.2.2)) (networkSteps smfUsesPartialSlice .whole es)

def smfMayUsePartialCases : List StepCase :=
  [([smfSeesTaiAllows], [smfSeesTaiForbids], [smfSendsCiotData]),
   ([smfSeesTaiForbids], [], [smfReleasesSession]),
   ([], [smfSeesTaiAllows, smfSeesTaiForbids], [smfSetsUpUserPlane]),
   ([], [smfSeesTaiAllows, smfSeesTaiForbids], [smfSendsCiotData])]

/-- Where the TA allows it, the SMF may send CIoT user data; where not, it may release the session; when it cannot tell, it may by operator policy set up the user plane or send CIoT user data. -/
abbrev smfMayUsePartial : Rule (Step smfUsesPartialSlice) where
  sources := [⟨"24.501", "4.6.3.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfMayUsePartialCases
  demands x := x.done = true
  respected := { facts := [(smfSeesTaiAllows, true), (smfSeesTaiForbids, false)], deed := smfSendsCiotData, done := true }
  broken := { facts := [(smfSeesTaiAllows, true), (smfSeesTaiForbids, false)], deed := smfSendsCiotData, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayUsePartial.watch : Watch smfMayUsePartial where read := fun es => onlyAbout (smfMayUsePartialCases.flatMap (·.2.2)) (networkSteps smfUsesPartialSlice .whole es)

def ueQuietOutsideAosCases : List StepCase :=
  [([], [], [establishesTimedSession]),
   ([hasSessionOfSlice], [], [asksSliceUserPlane]),
   ([hasSessionOfSlice], [], [sendsSliceCiotData]),
   ([hasSessionOfSlice], [], [starts5gsmOutsideAos])]

/-- Outside the NS-AoS, the UE neither establishes a session for the S-NSSAI, nor asks for user plane or sends CIoT user data for its sessions, nor starts a 5GSM procedure for them but a release or a modification setting PS data off status to deactivated. -/
abbrev ueQuietOutsideAos : Rule (Step ueOutsideAosSessions) where
  sources := [⟨"24.501", "4.6.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueQuietOutsideAosCases
  demands x := x.done = false
  respected := { facts := [], deed := establishesTimedSession, done := false }
  broken := { facts := [], deed := establishesTimedSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueQuietOutsideAos.watch : Watch ueQuietOutsideAos where read := fun es => onlyAbout (ueQuietOutsideAosCases.flatMap (·.2.2)) (ueSteps ueOutsideAosSessions .whole es)

def smfQuietOutsideAosCases : List StepCase :=
  [([smfSeesOutsideAos], [], [smfSetsUpUserPlane]),
   ([smfSeesOutsideAos], [], [smfSendsCiotData])]

/-- Outside the NS-AoS, the SMF neither sets up user plane for the sessions of the S-NSSAI nor sends CIoT user data. -/
abbrev smfQuietOutsideAos : Rule (Step smfAosSessions) where
  sources := [⟨"24.501", "4.6.3.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfQuietOutsideAosCases
  demands x := x.done = false
  respected := { facts := [(smfSeesOutsideAos, true)], deed := smfSetsUpUserPlane, done := false }
  broken := { facts := [(smfSeesOutsideAos, true)], deed := smfSetsUpUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfQuietOutsideAos.watch : Watch smfQuietOutsideAos where read := fun es => onlyAbout (smfQuietOutsideAosCases.flatMap (·.2.2)) (networkSteps smfAosSessions .whole es)

def smfInsideAosCases : List StepCase :=
  [([smfSeesInsideAos, alwaysOnNoUserPlane], [smfSeesOutsideAos], [smfSetsUpUserPlane])]

/-- Inside the NS-AoS, with an always-on session in 5GMM-CONNECTED without user plane, the SMF attempts to set it up. -/
abbrev smfInsideAos : Rule (Step smfAosSessions) where
  sources := [⟨"24.501", "4.6.3.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfInsideAosCases
  demands x := x.done = true
  respected := { facts := [(smfSeesInsideAos, true), (alwaysOnNoUserPlane, true), (smfSeesOutsideAos, false)], deed := smfSetsUpUserPlane, done := true }
  broken := { facts := [(smfSeesInsideAos, true), (alwaysOnNoUserPlane, true), (smfSeesOutsideAos, false)], deed := smfSetsUpUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfInsideAos.watch : Watch smfInsideAos where read := fun es => onlyAbout (smfInsideAosCases.flatMap (·.2.2)) (networkSteps smfAosSessions .whole es)

def smfMayUseAosCases : List StepCase :=
  [([], [smfSeesInsideAos, smfSeesOutsideAos], [smfSetsUpUserPlane]),
   ([], [smfSeesInsideAos, smfSeesOutsideAos], [smfSendsCiotData])]

/-- When it cannot tell, the SMF may by operator policy set up user plane or send CIoT user data. -/
abbrev smfMayUseAos : Rule (Step smfAosSessions) where
  sources := [⟨"24.501", "4.6.3.7"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfMayUseAosCases
  demands x := x.done = true
  respected := { facts := [(smfSeesInsideAos, false), (smfSeesOutsideAos, false)], deed := smfSetsUpUserPlane, done := true }
  broken := { facts := [(smfSeesInsideAos, false), (smfSeesOutsideAos, false)], deed := smfSetsUpUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayUseAos.watch : Watch smfMayUseAos where read := fun es => onlyAbout (smfMayUseAosCases.flatMap (·.2.2)) (networkSteps smfAosSessions .whole es)

end FiveG.Nas
