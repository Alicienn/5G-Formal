import FiveG.Nas.Registration.Vocabulary

/-! the PDU session statuses, the Uplink data status and the other elements of the REGISTRATION REQUEST of the update for particular cases (24.501 5.5.1.3.2) -/
namespace FiveG.Nas

def mayGiveUplinkStatusCases : List StepCase :=
  [([forUpdate], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, nonAllowedArea], [givesUplinkStatus, marksPendingSessions]),
   ([forUpdate, nonAllowedArea, forEmergency], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksPendingSessions]),
   ([forUpdate, nonAllowedArea, highPriority], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksPendingSessions]),
   ([forUpdate, nonAllowedArea], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, inRegistrationArea, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksPendingSessions])]

/-- Except for case b), the UE may include the Uplink data status IE to mark the PDU sessions of the access of the message, without control plane only indication, that have pending user data or active multicast MBS sessions. -/
abbrev mayGiveUplinkStatus : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveUplinkStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (onlyPeriodic, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false), (nonAllowedArea, false)], deed := givesUplinkStatus, done := true }
  broken := { facts := [(forUpdate, true), (onlyPeriodic, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false), (nonAllowedArea, false)], deed := givesUplinkStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveUplinkStatus.watch : Watch mayGiveUplinkStatus where read := fun es => onlyAbout (mayGiveUplinkStatusCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def marksAlwaysOnCases : List StepCase :=
  [([forUpdate, alwaysOnWithoutResources], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, nonAllowedArea], [givesUplinkStatus, marksAlwaysOnPending]),
   ([forUpdate, alwaysOnWithoutResources, nonAllowedArea, forEmergency], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksAlwaysOnPending]),
   ([forUpdate, alwaysOnWithoutResources, nonAllowedArea, highPriority], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksAlwaysOnPending]),
   ([forUpdate, alwaysOnWithoutResources, nonAllowedArea], [onlyPeriodic, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction, inRegistrationArea, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus, marksAlwaysOnPending])]

/-- Except for case b), a UE with always-on PDU sessions of the access of the message without user-plane resources includes the Uplink data status IE and marks them as having pending user data. -/
abbrev marksAlwaysOn : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase marksAlwaysOnCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (alwaysOnWithoutResources, true), (onlyPeriodic, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false), (nonAllowedArea, false)], deed := givesUplinkStatus, done := true }
  broken := { facts := [(forUpdate, true), (alwaysOnWithoutResources, true), (onlyPeriodic, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false), (nonAllowedArea, false)], deed := givesUplinkStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksAlwaysOn.watch : Watch marksAlwaysOn where read := fun es => onlyAbout (marksAlwaysOnCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def uplinkStatusLeavesOutCases : List StepCase :=
  [([forUpdate, outsideLadnArea, inRegistrationArea], [], [marksThisSession]),
   ([forUpdate, sessionSliceNotHere], [], [marksThisSession]),
   ([forUpdate, sessionOutsideNsAos], [], [marksThisSession]),
   ([forUpdate, sessionNotAlwaysOnIdle], [], [marksThisSession])]

/-- The Uplink data status IE marks no PDU session for LADN while the UE is outside the LADN service area and inside its registration area; none whose S-NSSAI is not allowed where the UE camps, or whose NS-AoS it is outside, always-on or not; none that is not always-on and has no uplink data pending. -/
abbrev uplinkStatusLeavesOut : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uplinkStatusLeavesOutCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (outsideLadnArea, true), (inRegistrationArea, true)], deed := marksThisSession, done := false }
  broken := { facts := [(forUpdate, true), (outsideLadnArea, true), (inRegistrationArea, true)], deed := marksThisSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkStatusLeavesOut.watch : Watch uplinkStatusLeavesOut where read := fun es => onlyAbout (uplinkStatusLeavesOutCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def noUplinkStatusHereCases : List StepCase :=
  [([forUpdate, nonAllowedArea, inRegistrationArea], [forEmergency, highPriority, fallbackNoSignalling, rrcFailureNoSignalling], [givesUplinkStatus]),
   ([forUpdate, musimAsksRelease], [], [givesUplinkStatus]),
   ([forUpdate, fallbackPending], [], [givesUplinkStatus]),
   ([forUpdate, liftsPagingRestriction], [], [givesUplinkStatus]),
   ([forUpdate, unavailabilityWithoutStart], [], [givesUplinkStatus, givesAllowedStatusIe]),
   ([forUpdate, musimAsksRelease, networkSupportsRelease], [], [givesAllowedStatusIe])]

/-- No Uplink data status IE in a non-allowed area inside the registration area, but for emergency services or high priority access; nor when a MUSIM UE asks for the release of the connection, with an emergency services fallback pending, for case zi), or for case zm1) without a start of the unavailability period, which also excludes the Allowed PDU session status IE, as does the release asked in a network that supports it. -/
abbrev noUplinkStatusHere : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUplinkStatusHereCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (nonAllowedArea, true), (inRegistrationArea, true), (forEmergency, false), (highPriority, false), (fallbackNoSignalling, false), (rrcFailureNoSignalling, false)], deed := givesUplinkStatus, done := false }
  broken := { facts := [(forUpdate, true), (nonAllowedArea, true), (inRegistrationArea, true), (forEmergency, false), (highPriority, false), (fallbackNoSignalling, false), (rrcFailureNoSignalling, false)], deed := givesUplinkStatus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUplinkStatusHere.watch : Watch noUplinkStatusHere where read := fun es => onlyAbout (noUplinkStatusHereCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def givesAllowedWhenPagedCases : List StepCase :=
  [([forUpdate, pagedForNon3gpp], [unavailabilityWithoutStart, musimAsksRelease], [givesAllowedStatusIe]),
   ([forUpdate, withAllowedStatus, sessionsReturnable], [], [allowsReturnOver3gpp]),
   ([forUpdate, withAllowedStatus, nonAllowedArea], [], [handlesAsIn "5.3.5.2"]),
   ([forUpdate, withAllowedStatus, dataOffNotExempt], [], [marksNotTransferable])]

/-- Paged with the access type non-3GPP access, the UE includes the Allowed PDU session status IE; it indicates there the PDU sessions over non-3GPP access whose S-NSSAI allows them over 3GPP access in the current TAI and NS-AoS, sets it as 5.3.5.2 says in a non-allowed area, and marks as not transferable a session whose data off status is activated and that serves no exempt service. -/
abbrev givesAllowedWhenPaged : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesAllowedWhenPagedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (pagedForNon3gpp, true), (unavailabilityWithoutStart, false), (musimAsksRelease, false)], deed := givesAllowedStatusIe, done := true }
  broken := { facts := [(forUpdate, true), (pagedForNon3gpp, true), (unavailabilityWithoutStart, false), (musimAsksRelease, false)], deed := givesAllowedStatusIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAllowedWhenPaged.watch : Watch givesAllowedWhenPaged where read := fun es => onlyAbout (givesAllowedWhenPagedCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def allowsNoneOtherwiseCases : List StepCase :=
  [([forUpdate, withAllowedStatus], [sessionsReturnable], [allowsSomeSession])]

/-- Without such PDU sessions, the Allowed PDU session status IE indicates none. -/
abbrev allowsNoneOtherwise : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowsNoneOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (withAllowedStatus, true), (sessionsReturnable, false)], deed := allowsSomeSession, done := false }
  broken := { facts := [(forUpdate, true), (withAllowedStatus, true), (sessionsReturnable, false)], deed := allowsSomeSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsNoneOtherwise.watch : Watch allowsNoneOtherwise where read := fun es => onlyAbout (allowsNoneOtherwiseCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def mayGiveSessionStatusCases : List StepCase :=
  [([forUpdate, fromIdleNow], [], [givesSessionStatus]),
   ([forUpdate, singleRegistration, afterS1Change], [], [givesMappedSessionStatus]),
   ([forUpdate, singleRegistration, fromS1Idle, toldN26], [], [includesTauRequest])]

/-- From 5GMM-IDLE mode the UE may include the PDU session status IE for the sessions of the access that are not inactive; after a change from S1 mode in single-registration mode, it may include it for the sessions mapped from PDN connections that can interwork, and, from 5GMM-IDLE mode when interworking without N26 is supported, a TRACKING AREA UPDATE REQUEST in the EPS NAS message container IE. -/
abbrev mayGiveSessionStatus : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveSessionStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fromIdleNow, true)], deed := givesSessionStatus, done := true }
  broken := { facts := [(forUpdate, true), (fromIdleNow, true)], deed := givesSessionStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSessionStatus.watch : Watch mayGiveSessionStatus where read := fun es => onlyAbout (mayGiveSessionStatusCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def s1ChangeItemsCases : List StepCase :=
  [([forUpdate, singleRegistration, fromS1Idle, toldNoN26], [], [includesTauRequest]),
   ([forUpdate, singleRegistration, afterS1Change, bearersDeactivatedLocally], [], [givesBearerStatus])]

/-- After a change from S1 mode in single-registration mode, the UE includes a TRACKING AREA UPDATE REQUEST in the EPS NAS message container IE from 5GMM-IDLE mode when interworking without N26 is not supported, and the EPS bearer context status IE when it deactivated EPS bearer contexts locally in S1 mode. -/
abbrev s1ChangeItems : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase s1ChangeItemsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (singleRegistration, true), (fromS1Idle, true), (toldNoN26, true)], deed := includesTauRequest, done := true }
  broken := { facts := [(forUpdate, true), (singleRegistration, true), (fromS1Idle, true), (toldNoN26, true)], deed := includesTauRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1ChangeItems.watch : Watch s1ChangeItems where read := fun es => onlyAbout (s1ChangeItemsCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def releaseAskedInRequestCases : List StepCase :=
  [([forUpdate, musimAsksRelease, networkSupportsRelease], [], [asksConnectionRelease, saysNoFollowOn])]

/-- A MUSIM UE that asks a network supporting it for the release of the NAS signalling connection says so in the UE request type IE and sets no follow-on request pending. -/
abbrev releaseAskedInRequest : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releaseAskedInRequestCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (musimAsksRelease, true), (networkSupportsRelease, true)], deed := asksConnectionRelease, done := true }
  broken := { facts := [(forUpdate, true), (musimAsksRelease, true), (networkSupportsRelease, true)], deed := asksConnectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseAskedInRequest.watch : Watch releaseAskedInRequest where read := fun es => onlyAbout (releaseAskedInRequestCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def mayAskReleaseOrRestrictionCases : List StepCase :=
  [([forUpdate, musimAsksRelease, networkSupportsRelease, networkSupportsRestriction], [liftsPagingRestriction], [givesPagingRestrictionIe]),
   ([forUpdate, liftsPagingRestriction, gmmIdle, networkSupportsRelease], [], [asksConnectionRelease])]

/-- With this request, in a network supporting the paging restriction, the UE may give its paging restriction preference; for case zi), in 5GMM-IDLE mode and in a network supporting the release, it may ask for the release while asking to remove the paging restriction. -/
abbrev mayAskReleaseOrRestriction : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskReleaseOrRestrictionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (musimAsksRelease, true), (networkSupportsRelease, true), (networkSupportsRestriction, true), (liftsPagingRestriction, false)], deed := givesPagingRestrictionIe, done := true }
  broken := { facts := [(forUpdate, true), (musimAsksRelease, true), (networkSupportsRelease, true), (networkSupportsRestriction, true), (liftsPagingRestriction, false)], deed := givesPagingRestrictionIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskReleaseOrRestriction.watch : Watch mayAskReleaseOrRestriction where read := fun es => onlyAbout (mayAskReleaseOrRestrictionCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def noRestrictionToLiftCases : List StepCase :=
  [([forUpdate, liftsPagingRestriction], [], [givesPagingRestrictionIe])]

/-- For case zi), the UE includes no Paging restriction IE. -/
abbrev noRestrictionToLift : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRestrictionToLiftCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (liftsPagingRestriction, true)], deed := givesPagingRestrictionIe, done := false }
  broken := { facts := [(forUpdate, true), (liftsPagingRestriction, true)], deed := givesPagingRestrictionIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRestrictionToLift.watch : Watch noRestrictionToLift where read := fun es => onlyAbout (noRestrictionToLiftCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def fallbackUplinkStatusCases : List StepCase :=
  [([forUpdate, fallbackNoSignalling], [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, fallbackNoSignalling, nonAllowedArea, fallbackEmergencyWasActive], [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, fallbackNoSignalling, nonAllowedArea, highPriority], [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, fallbackNoSignalling, joinedMbsInactive], [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksMbsSessions]),
   ([forUpdate, rrcFailureNoSignalling], [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, rrcFailureNoSignalling, nonAllowedArea, fallbackEmergencyWasActive], [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, rrcFailureNoSignalling, nonAllowedArea, highPriority], [unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksFallbackSessions]),
   ([forUpdate, rrcFailureNoSignalling, joinedMbsInactive], [nonAllowedArea, unavailabilityWithoutStart, musimAsksRelease, fallbackPending, liftsPagingRestriction], [givesUplinkStatus, marksMbsSessions])]

/-- For cases o) and f), the UE marks in the Uplink data status IE the PDU sessions with pending user data and those whose user-plane resources were active before the indication, and those of the multicast MBS sessions joined while in RRC inactive; in a non-allowed area only when that active session is an emergency PDU session or the UE has high priority access. -/
abbrev fallbackUplinkStatus : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackUplinkStatusCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (fallbackNoSignalling, true), (nonAllowedArea, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false)], deed := givesUplinkStatus, done := true }
  broken := { facts := [(forUpdate, true), (fallbackNoSignalling, true), (nonAllowedArea, false), (unavailabilityWithoutStart, false), (musimAsksRelease, false), (fallbackPending, false), (liftsPagingRestriction, false)], deed := givesUplinkStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackUplinkStatus.watch : Watch fallbackUplinkStatus where read := fun es => onlyAbout (fallbackUplinkStatusCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def noFallbackStatusHereCases : List StepCase :=
  [([forUpdate, fallbackNoSignalling, nonAllowedArea], [fallbackEmergencyWasActive, highPriority], [givesUplinkStatus]),
   ([forUpdate, rrcFailureNoSignalling, nonAllowedArea], [fallbackEmergencyWasActive, highPriority], [givesUplinkStatus])]

/-- For cases o) and f), the UE in a non-allowed area includes no Uplink data status IE, unless the session active before the indication is an emergency PDU session or it has high priority access. -/
abbrev noFallbackStatusHere : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFallbackStatusHereCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (fallbackNoSignalling, true), (nonAllowedArea, true), (fallbackEmergencyWasActive, false), (highPriority, false)], deed := givesUplinkStatus, done := false }
  broken := { facts := [(forUpdate, true), (fallbackNoSignalling, true), (nonAllowedArea, true), (fallbackEmergencyWasActive, false), (highPriority, false)], deed := givesUplinkStatus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFallbackStatusHere.watch : Watch noFallbackStatusHere where read := fun es => onlyAbout (noFallbackStatusHereCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def reportsUnavailabilityCases : List StepCase :=
  [([forUpdate, unavailabilityToGive, unavailabilitySupported], [], [givesUnavailabilityInfo]),
   ([forUpdate, unavailabilityWithoutStart], [], [saysNoFollowOn]),
   ([forUpdate, unavailabilityToGive, discontinuousCoverageGap, unavailabilitySupported], [], [saysCoverageGap])]

/-- For case zm1), the UE includes the Unavailability information IE if the network supported the unavailability period at the last registration; without a start of the period, it sets no follow-on request pending; if it gives this IE because of a gap of satellite coverage, it says so in the Unavailability type bit. -/
abbrev reportsUnavailability : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reportsUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (unavailabilityToGive, true), (unavailabilitySupported, true)], deed := givesUnavailabilityInfo, done := true }
  broken := { facts := [(forUpdate, true), (unavailabilityToGive, true), (unavailabilitySupported, true)], deed := givesUnavailabilityInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsUnavailability.watch : Watch reportsUnavailability where read := fun es => onlyAbout (reportsUnavailabilityCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def switchesNon3gppPathCases : List StepCase :=
  [([forUpdate, pathSwitchNeeded], [], [sendsOverNewNon3gpp, marksSwitchedSessions]),
   ([forUpdate, pathSwitchNeeded, keepsOldNon3gpp], [], [givesPathSwitchInfo])]

/-- For case zp), the UE sends the REGISTRATION REQUEST over the new non-3GPP access, marks there the PDU sessions to be switched or established over it, and asks with the NSONR bit to keep the old resources meanwhile if it wants to. -/
abbrev switchesNon3gppPath : Rule (Step fillsInitialRest) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase switchesNon3gppPathCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (pathSwitchNeeded, true)], deed := sendsOverNewNon3gpp, done := true }
  broken := { facts := [(forUpdate, true), (pathSwitchNeeded, true)], deed := sendsOverNewNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchesNon3gppPath.watch : Watch switchesNon3gppPath where read := fun es => onlyAbout (switchesNon3gppPathCases.flatMap (·.2.2)) (ueSteps fillsInitialRest .whole es)

def mayReleaseForRadioChangeCases : List StepCase :=
  [([], [], [releasesToIdle])]

/-- Its radio capability changed in 5GMM-CONNECTED mode, the UE may release the connection locally and enter 5GMM-IDLE mode. -/
abbrev mayReleaseForRadioChange : Rule (Step radioChangesConnected) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseForRadioChangeCases
  demands x := x.done = true
  respected := { facts := [], deed := releasesToIdle, done := true }
  broken := { facts := [], deed := releasesToIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseForRadioChange.watch : Watch mayReleaseForRadioChange where read := fun es => onlyAbout (mayReleaseForRadioChangeCases.flatMap (·.2.2)) (ueSteps radioChangesConnected .whole es)

def updatesAfterRadioReleaseCases : List StepCase :=
  [([releasedForRadioChange], [], [startsUpdate, setsRcuBit])]

/-- It then initiates the update, with the NG-RAN-RCU bit set to radio capability update needed. -/
abbrev updatesAfterRadioRelease : Rule (Step radioChangesConnected) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesAfterRadioReleaseCases
  demands x := x.done = true
  respected := { facts := [(releasedForRadioChange, true)], deed := startsUpdate, done := true }
  broken := { facts := [(releasedForRadioChange, true)], deed := startsUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterRadioRelease.watch : Watch updatesAfterRadioRelease where read := fun es => onlyAbout (updatesAfterRadioReleaseCases.flatMap (·.2.2)) (ueSteps radioChangesConnected .whole es)

end FiveG.Nas
