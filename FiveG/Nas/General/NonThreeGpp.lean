import FiveG.Nas.General.Vocabulary

/-! NAS over non-3GPP access (24.501 4.7) -/
namespace FiveG.Nas

def non3gppConnectionCases : List StepCase :=
  [([asConnectionUp], [], [considersN1Up]),
   ([asConnectionUp, idleRegisteredNon3gpp], [], [serviceRequestNon3gpp]),
   ([plmnChangeNon3gpp], [], [registersAnewNon3gpp])]

/-- Over non-3GPP access, the UE considers the N1 NAS signalling connection established when the lower layers say the access stratum connection is; registered and idle there, it then initiates the service request procedure; a change of PLMN needs a new registration. -/
abbrev non3gppConnection : Rule (Step ueOverNon3gpp) where
  sources := [⟨"24.501", "4.7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase non3gppConnectionCases
  demands x := x.done = true
  respected := { facts := [(asConnectionUp, true)], deed := considersN1Up, done := true }
  broken := { facts := [(asConnectionUp, true)], deed := considersN1Up, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppConnection.watch : Watch non3gppConnection where read := fun es => onlyAbout (non3gppConnectionCases.flatMap (·.2.2)) (ueSteps ueOverNon3gpp .whole es)

def mayNameSessionsNon3gppCases : List StepCase :=
  [([asConnectionUp, idleRegisteredNon3gpp, pendingDataNon3gpp], [], [namesSessionsToResume])]

/-- In that service request, the UE may name the PDU sessions of non-3GPP access with pending user data. -/
abbrev mayNameSessionsNon3gpp : Rule (Step ueOverNon3gpp) where
  sources := [⟨"24.501", "4.7.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayNameSessionsNon3gppCases
  demands x := x.done = true
  respected := { facts := [(asConnectionUp, true), (idleRegisteredNon3gpp, true), (pendingDataNon3gpp, true)], deed := namesSessionsToResume, done := true }
  broken := { facts := [(asConnectionUp, true), (idleRegisteredNon3gpp, true), (pendingDataNon3gpp, true)], deed := namesSessionsToResume, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNameSessionsNon3gpp.watch : Watch mayNameSessionsNon3gpp where read := fun es => onlyAbout (mayNameSessionsNon3gppCases.flatMap (·.2.2)) (ueSteps ueOverNon3gpp .whole es)

def notOverNon3gppUeCases : List StepCase :=
  [([], [], [updatesForAreaNon3gpp]),
   ([], [], [periodicNon3gpp]),
   ([], [], [allowedStatusNon3gpp]),
   ([], [], [pagingRestrictionNon3gpp]),
   ([], [], [eCallInactivityNon3gpp]),
   ([], [], [micoNon3gpp]),
   ([], [], [ciotNon3gpp]),
   ([], [], [uacNon3gpp]),
   ([], [], [partialNon3gpp]),
   ([], [], [disasterNon3gpp]),
   ([], [], [modesNon3gpp]),
   ([], [], [ladnNon3gpp]),
   ([], [], [drxNon3gpp]),
   ([], [], [racsNon3gpp]),
   ([], [], [cagNon3gpp]),
   ([], [], [unavailabilityNon3gpp]),
   ([], [], [atucNon3gpp]),
   ([], [], [rejectsPagingNon3gpp]),
   ([], [], [rateControlNon3gpp]),
   ([], [], [cause82Non3gpp]),
   ([], [], [mbsNon3gpp]),
   ([], [], [redundantNon3gpp])]

/-- Over non-3GPP access, the UE performs no registration for a change of registration area or periodic update, puts neither the Allowed PDU session status IE nor the Paging restriction IE in its requests, and does not use there what does not apply: eCall inactivity, MICO, CIoT optimizations, unified access control, partial NSSAIs, disaster roaming, registration modes, LADN, DRX, RACS, CAG, unavailability period, access technology utilization control, paging rejection or voice paging indication, rate controls, cause #82, MBS, redundant sessions. -/
abbrev notOverNon3gppUe : Rule (Step ueOverNon3gpp) where
  sources := [⟨"24.501", "4.7.2.1"⟩, ⟨"24.501", "4.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notOverNon3gppUeCases
  demands x := x.done = false
  respected := { facts := [], deed := updatesForAreaNon3gpp, done := false }
  broken := { facts := [], deed := updatesForAreaNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notOverNon3gppUe.watch : Watch notOverNon3gppUe where read := fun es => onlyAbout (notOverNon3gppUeCases.flatMap (·.2.2)) (ueSteps ueOverNon3gpp .whole es)

def notOverNon3gppNwCases : List StepCase :=
  [([], [], [pagesNon3gpp]),
   ([requestOverNon3gpp], [], [deletesPagingRestriction]),
   ([requestOverNon3gpp], [], [stopsRestrictingPaging]),
   ([], [non3gppIsWireline], [serviceAreaNon3gpp]),
   ([], [], [releasesN1Non3gpp]),
   ([], [], [areaListNon3gpp]),
   ([], [], [ladnNon3gpp]),
   ([], [], [drxNon3gpp]),
   ([], [], [micoNon3gpp]),
   ([], [], [ciotNon3gpp]),
   ([], [], [racsNon3gpp]),
   ([], [], [cagNon3gpp]),
   ([], [], [partialNon3gpp]),
   ([], [], [unavailabilityNon3gpp]),
   ([], [], [disasterNon3gpp]),
   ([], [], [eCallInactivityNon3gpp]),
   ([], [], [atucNon3gpp]),
   ([], [], [rateControlNon3gpp]),
   ([], [], [cause82Non3gpp]),
   ([], [], [mbsNon3gpp]),
   ([], [], [redundantNon3gpp])]

/-- Over non-3GPP access, the network does not page, keeps the paging restriction preferences and goes on restricting paging when a request comes there, applies service area restrictions only over wireline access, uses no N1 NAS signalling connection release, gives a registration area of a single TAI, and does not use what does not apply there. -/
abbrev notOverNon3gppNw : Rule (Step nwOverNon3gpp) where
  sources := [⟨"24.501", "4.7.2.1"⟩, ⟨"24.501", "4.7.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase notOverNon3gppNwCases
  demands x := x.done = false
  respected := { facts := [], deed := pagesNon3gpp, done := false }
  broken := { facts := [], deed := pagesNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notOverNon3gppNw.watch : Watch notOverNon3gppNw where read := fun es => onlyAbout (notOverNon3gppNwCases.flatMap (·.2.2)) (networkSteps nwOverNon3gpp .whole es)

def emergencyLeavesNon3gppCases : List StepCase :=
  [([], [], [abortsNon3gppProcedure, selectsEmergencyDomain])]

/-- An emergency call trigger makes the UE abort the ongoing procedure over non-3GPP access and select a domain for the emergency session over 3GPP access. -/
abbrev emergencyLeavesNon3gpp : Rule (Step ueEmergencyTrigger) where
  sources := [⟨"24.501", "4.7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyLeavesNon3gppCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsNon3gppProcedure, done := true }
  broken := { facts := [], deed := abortsNon3gppProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyLeavesNon3gpp.watch : Watch emergencyLeavesNon3gpp where read := fun es => onlyAbout (emergencyLeavesNon3gppCases.flatMap (·.2.2)) (ueSteps ueEmergencyTrigger .whole es)

def establishmentCauseNon3gppCases : List StepCase :=
  [([], [], [determinesIdentitiesNon3gpp, givesCauseToLower]),
   ([identity1], [], [causeMps]),
   ([identity2], [identity1], [causeMcs]),
   ([identity11or15], [identity1, identity2], [causeHighPriority]),
   ([identity12to14], [identity1, identity2, identity11or15], [causeHighPriority]),
   ([attemptEmergency], [identity1, identity2, identity11or15, identity12to14], [causeEmergency]),
   ([attemptMoSignalling], [attemptEmergency, identity1, identity2, identity11or15, identity12to14], [causeMoSignalling]),
   ([attemptMoData], [attemptEmergency, attemptMoSignalling, identity1, identity2, identity11or15, identity12to14], [causeMoData]),
   ([attemptMoSms], [attemptEmergency, attemptMoSignalling, attemptMoData, identity1, identity2, identity11or15, identity12to14], [causeMoSms]),
   ([attemptVoice], [attemptEmergency, attemptMoSignalling, attemptMoData, attemptMoSms, identity1, identity2, identity11or15, identity12to14], [causeVoice]),
   ([attemptVideo], [attemptEmergency, attemptMoSignalling, attemptMoData, attemptMoSms, attemptVoice, identity1, identity2, identity11or15, identity12to14], [causeVideo])]

/-- The UE determines the access identities, picks the establishment cause by table 4.7.2.2.1, the lowest rule that matches winning (identity 1, 2, 11 or 15, 12 to 14, then the type of attempt with identity 0), and gives it to the lower layers. -/
abbrev establishmentCauseNon3gpp : Rule (Step ueOpensN1Non3gpp) where
  sources := [⟨"24.501", "4.7.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentCauseNon3gppCases
  demands x := x.done = true
  respected := { facts := [], deed := determinesIdentitiesNon3gpp, done := true }
  broken := { facts := [], deed := determinesIdentitiesNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentCauseNon3gpp.watch : Watch establishmentCauseNon3gpp where read := fun es => onlyAbout (establishmentCauseNon3gppCases.flatMap (·.2.2)) (ueSteps ueOpensN1Non3gpp .whole es)

def idleAttemptByCallCases : List StepCase :=
  [([voiceOngoing], [], [mapsToVoice]),
   ([videoOngoing], [voiceOngoing], [mapsToVideo]),
   ([smsIpOngoing], [videoOngoing, voiceOngoing], [mapsToSmsIp])]

/-- A service request or registration initiated in 5GMM-IDLE over non-3GPP access is an MO MMTel voice call attempt during a voice call, else a video call attempt during a video call, else an MO SMS over IP attempt during SMSoIP. -/
abbrev idleAttemptByCall : Rule (Step ueStartsIdleProcedure) where
  sources := [⟨"24.501", "4.7.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleAttemptByCallCases
  demands x := x.done = true
  respected := { facts := [(voiceOngoing, true)], deed := mapsToVoice, done := true }
  broken := { facts := [(voiceOngoing, true)], deed := mapsToVoice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleAttemptByCall.watch : Watch idleAttemptByCall where read := fun es => onlyAbout (idleAttemptByCallCases.flatMap (·.2.2)) (ueSteps ueStartsIdleProcedure .whole es)

def limitedServiceNon3gppCases : List StepCase :=
  [([noUsimInMe], [], [entersLimitedNon3gpp]),
   ([illegalUeNon3gpp], [], [entersLimitedNon3gpp, deemsUsimInvalid]),
   ([rejectedNon3gppCause], [], [entersLimitedNon3gpp])]

/-- Without USIM, or after the rejection causes listed for non-3GPP access, the UE enters the limited service state there; after an illegal UE or ME cause, the USIM is invalid. -/
abbrev limitedServiceNon3gpp : Rule (Step ueLosesNon3gppService) where
  sources := [⟨"24.501", "4.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase limitedServiceNon3gppCases
  demands x := x.done = true
  respected := { facts := [(noUsimInMe, true)], deed := entersLimitedNon3gpp, done := true }
  broken := { facts := [(noUsimInMe, true)], deed := entersLimitedNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedServiceNon3gpp.watch : Watch limitedServiceNon3gpp where read := fun es => onlyAbout (limitedServiceNon3gppCases.flatMap (·.2.2)) (ueSteps ueLosesNon3gppService .whole es)

def inLimitedNon3gppCases : List StepCase :=
  [([validUsim], [], [selectsNetworkAs24502]),
   ([wantsEmergencyRegistration], [], [takesN3iwfPlmn])]

/-- In the limited service state with a valid USIM, the UE selects a network as 24.502 says; registering for emergency services, it takes the PLMN of the current N3IWF or TNGF as selected. -/
abbrev inLimitedNon3gpp : Rule (Step ueInLimitedNon3gpp) where
  sources := [⟨"24.501", "4.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inLimitedNon3gppCases
  demands x := x.done = true
  respected := { facts := [(validUsim, true)], deed := selectsNetworkAs24502, done := true }
  broken := { facts := [(validUsim, true)], deed := selectsNetworkAs24502, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inLimitedNon3gpp.watch : Watch inLimitedNon3gpp where read := fun es => onlyAbout (inLimitedNon3gppCases.flatMap (·.2.2)) (ueSteps ueInLimitedNon3gpp .whole es)

def noRegistrationWithoutUsimCases : List StepCase :=
  [([], [validUsim, wantsEmergencyRegistration], [registersWithoutUsim])]

/-- Without a valid USIM, no registration request but for emergency services. -/
abbrev noRegistrationWithoutUsim : Rule (Step ueInLimitedNon3gpp) where
  sources := [⟨"24.501", "4.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRegistrationWithoutUsimCases
  demands x := x.done = false
  respected := { facts := [(validUsim, false), (wantsEmergencyRegistration, false)], deed := registersWithoutUsim, done := false }
  broken := { facts := [(validUsim, false), (wantsEmergencyRegistration, false)], deed := registersWithoutUsim, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRegistrationWithoutUsim.watch : Watch noRegistrationWithoutUsim where read := fun es => onlyAbout (noRegistrationWithoutUsimCases.flatMap (·.2.2)) (ueSteps ueInLimitedNon3gpp .whole es)

def twifActsCases : List StepCase :=
  [([], [], [twifRegisters]),
   ([ipLost, sessionHeld], [], [twifReleases])]

/-- The TWIF registers on behalf of the N5CW device with the same default values for every such device, and releases its PDU session when the device loses its IP address. -/
abbrev twifActs : Rule (Step twifServesN5cw) where
  sources := [⟨"24.501", "4.7.5"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifActsCases
  demands x := x.done = true
  respected := { facts := [], deed := twifRegisters, done := true }
  broken := { facts := [], deed := twifRegisters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifActs.watch : Watch twifActs where read := fun es => onlyAbout (twifActsCases.flatMap (·.2.2)) (networkSteps twifServesN5cw .whole es)

def twifMayAskSessionCases : List StepCase :=
  [([ipConfigRequested], [], [twifAsksSession])]

/-- On an IP configuration request from the device, the TWIF may request a PDU session on its behalf. -/
abbrev twifMayAskSession : Rule (Step twifServesN5cw) where
  sources := [⟨"24.501", "4.7.5"⟩]
  strength := .may
  actors := ["TWIF"]
  applies x := x.inCase twifMayAskSessionCases
  demands x := x.done = true
  respected := { facts := [(ipConfigRequested, true)], deed := twifAsksSession, done := true }
  broken := { facts := [(ipConfigRequested, true)], deed := twifAsksSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifMayAskSession.watch : Watch twifMayAskSession where read := fun es => onlyAbout (twifMayAskSessionCases.flatMap (·.2.2)) (networkSteps twifServesN5cw .whole es)

def twifOneSessionCases : List StepCase :=
  [([sessionHeld], [], [twifSecondSession])]

/-- A device behind a TWIF has one PDU session only. -/
abbrev twifOneSession : Rule (Step twifServesN5cw) where
  sources := [⟨"24.501", "4.7.5"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifOneSessionCases
  demands x := x.done = false
  respected := { facts := [(sessionHeld, true)], deed := twifSecondSession, done := false }
  broken := { facts := [(sessionHeld, true)], deed := twifSecondSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifOneSession.watch : Watch twifOneSession where read := fun es => onlyAbout (twifOneSessionCases.flatMap (·.2.2)) (networkSteps twifServesN5cw .whole es)

end FiveG.Nas
