import FiveG.Nas.Mobility.Vocabulary

/-! Extended DRX cycle, service gap control and restriction on use of enhanced coverage (24.501 5.3.16, 5.3.17, 5.3.18). -/
namespace FiveG.Nas

def edrxWhenAcceptedCases : List StepCase :=
  [([edrxAccepted, inIdleOrInactive], [nbN1, hasEmergencySession, releasedEmergencyLocally], [usesEdrxCycle]),
   ([edrxAccepted, nbN1, gmmIdle], [hasEmergencySession, releasedEmergencyLocally], [usesEdrxCycle])]

/-- With eDRX requested and accepted, and no emergency PDU session, the UE uses eDRX in 5GMM-IDLE mode or in 5GMM-CONNECTED mode with RRC inactive indication, and in NB-N1 mode in 5GMM-IDLE mode only. -/
abbrev edrxWhenAccepted : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase edrxWhenAcceptedCases
  demands x := x.done = true
  respected := { facts := [(edrxAccepted, true), (inIdleOrInactive, true), (nbN1, false), (hasEmergencySession, false), (releasedEmergencyLocally, false)], deed := usesEdrxCycle, done := true }
  broken := { facts := [(edrxAccepted, true), (inIdleOrInactive, true), (nbN1, false), (hasEmergencySession, false), (releasedEmergencyLocally, false)], deed := usesEdrxCycle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def edrxWhenAccepted.watch : Watch edrxWhenAccepted where read := fun es => onlyAbout (edrxWhenAcceptedCases.flatMap (·.2.2)) (ueSteps drxMoment .whole es)

def edrxOnlyWhenNegotiatedCases : List StepCase :=
  [([], [edrxAccepted], [usesEdrxCycle]),
   ([hasEmergencySession], [], [usesEdrxCycle]),
   ([nbN1], [gmmIdle], [usesEdrxCycle]),
   ([releasedEmergencyLocally], [], [usesEdrxCycle])]

/-- The UE uses eDRX only if it received the Negotiated extended DRX parameters IE in the last registration procedure and has no emergency PDU session; nor in NB-N1 mode with RRC inactive indication; otherwise it uses the stored UE specific DRX parameter, if available. -/
abbrev edrxOnlyWhenNegotiated : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase edrxOnlyWhenNegotiatedCases
  demands x := x.done = false
  respected := { facts := [(edrxAccepted, false)], deed := usesEdrxCycle, done := false }
  broken := { facts := [(edrxAccepted, false)], deed := usesEdrxCycle, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def edrxOnlyWhenNegotiated.watch : Watch edrxOnlyWhenNegotiated where read := fun es => onlyAbout (edrxOnlyWhenNegotiatedCases.flatMap (·.2.2)) (ueSteps drxMoment .whole es ++ networkSteps drxMoment .whole es)

def storedDrxOtherwiseCases : List StepCase :=
  [([], [edrxAccepted], [usesStoredDrx]),
   ([hasEmergencySession], [], [usesStoredDrx])]

/-- Without negotiated eDRX, or with an emergency PDU session, the UE and the network use the stored UE specific DRX parameter, if available. -/
abbrev storedDrxOtherwise : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase storedDrxOtherwiseCases
  demands x := x.done = true
  respected := { facts := [(edrxAccepted, false)], deed := usesStoredDrx, done := true }
  broken := { facts := [(edrxAccepted, false)], deed := usesStoredDrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedDrxOtherwise.watch : Watch storedDrxOtherwise where read := fun es => onlyAbout (storedDrxOtherwiseCases.flatMap (·.2.2)) (ueSteps drxMoment .whole es ++ networkSteps drxMoment .whole es)

def mayAskEdrxCases : List StepCase :=
  [([], [forEmergencyRegistration], [asksEdrx]),
   ([askingEdrx], [], [usesUsimCycle])]

/-- The UE may request eDRX in a registration procedure, and may use the extended idle mode DRX cycle length stored in the USIM in this request. -/
abbrev mayAskEdrx : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskEdrxCases
  demands x := x.done = true
  respected := { facts := [(forEmergencyRegistration, false)], deed := asksEdrx, done := true }
  broken := { facts := [(forEmergencyRegistration, false)], deed := asksEdrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskEdrx.watch : Watch mayAskEdrx where read := fun es => onlyAbout (mayAskEdrxCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def noEdrxForEmergencyCases : List StepCase :=
  [([forEmergencyRegistration], [], [asksEdrx])]

/-- The UE does not request eDRX in a registration procedure for emergency services. -/
abbrev noEdrxForEmergency : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEdrxForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(forEmergencyRegistration, true)], deed := asksEdrx, done := false }
  broken := { facts := [(forEmergencyRegistration, true)], deed := asksEdrx, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEdrxForEmergency.watch : Watch noEdrxForEmergency where read := fun es => onlyAbout (noEdrxForEmergencyCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayNegotiateWithEmergencyCases : List StepCase :=
  [([negotiatingRegistration], [], [negotiatesWithEmergency])]

/-- The UE and the network may negotiate eDRX parameters in a registration procedure while the UE has an emergency PDU session. -/
abbrev mayNegotiateWithEmergency : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase mayNegotiateWithEmergencyCases
  demands x := x.done = true
  respected := { facts := [(negotiatingRegistration, true)], deed := negotiatesWithEmergency, done := true }
  broken := { facts := [(negotiatingRegistration, true)], deed := negotiatesWithEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNegotiateWithEmergency.watch : Watch mayNegotiateWithEmergency where read := fun es => onlyAbout (mayNegotiateWithEmergencyCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es ++ networkSteps fillsRegistrationRequest .whole es)

def negotiatedEdrxOnAcceptCases : List StepCase :=
  [([acceptsEdrx], [], [putsNegotiatedEdrx])]

/-- The network accepts eDRX by providing the Negotiated extended DRX parameters IE in its acceptance of the registration. -/
abbrev negotiatedEdrxOnAccept : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase negotiatedEdrxOnAcceptCases
  demands x := x.done = true
  respected := { facts := [(acceptsEdrx, true)], deed := putsNegotiatedEdrx, done := true }
  broken := { facts := [(acceptsEdrx, true)], deed := putsNegotiatedEdrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def negotiatedEdrxOnAccept.watch : Watch negotiatedEdrxOnAccept where read := fun es => onlyAbout (negotiatedEdrxOnAcceptCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def resumesEdrxAfterEmergencyCases : List StepCase :=
  [([edrxAccepted], [], [resumesEdrx])]

/-- When the release of the emergency PDU session completes, the UE and the network resume eDRX if it was negotiated in the last registration procedure. -/
abbrev resumesEdrxAfterEmergency : Rule (Step emergencyReleased) where
  sources := [⟨"24.501", "5.3.16"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase resumesEdrxAfterEmergencyCases
  demands x := x.done = true
  respected := { facts := [(edrxAccepted, true)], deed := resumesEdrx, done := true }
  broken := { facts := [(edrxAccepted, true)], deed := resumesEdrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumesEdrxAfterEmergency.watch : Watch resumesEdrxAfterEmergency where read := fun es => onlyAbout (resumesEdrxAfterEmergencyCases.flatMap (·.2.2)) (ueSteps emergencyReleased .whole es ++ networkSteps emergencyReleased .whole es)

def drxPerGutiCases : List StepCase :=
  [([newGutiWithEdrx, pagesOldGuti], [], [usesStoredDrx]),
   ([newGutiWithEdrx, pagesNewGuti, edrxAccepted, gmmIdle], [hasEmergencySession, releasedEmergencyLocally], [usesEdrxCycle])]

/-- Having provided eDRX and assigned a new 5G-GUTI in the last registration, the network uses the stored UE specific DRX parameter, if available, with the old 5G-GUTI and eDRX with the new one, until the old 5G-GUTI can be considered invalid. -/
abbrev drxPerGuti : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.16"⟩, ⟨"24.501", "5.4.4.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase drxPerGutiCases
  demands x := x.done = true
  respected := { facts := [(newGutiWithEdrx, true), (pagesOldGuti, true)], deed := usesStoredDrx, done := true }
  broken := { facts := [(newGutiWithEdrx, true), (pagesOldGuti, true)], deed := usesStoredDrx, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPerGuti.watch : Watch drxPerGuti where read := fun es => onlyAbout (drxPerGutiCases.flatMap (·.2.2)) (networkSteps drxMoment .whole es)

def sgcOnly3gppCases : List StepCase :=
  [([sgcOnNon3gpp], [], [appliesSgc])]

/-- Service gap control applies only to 3GPP access. -/
abbrev sgcOnly3gpp : Rule (Step sgcMoment) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase sgcOnly3gppCases
  demands x := x.done = false
  respected := { facts := [(sgcOnNon3gpp, true)], deed := appliesSgc, done := false }
  broken := { facts := [(sgcOnNon3gpp, true)], deed := appliesSgc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgcOnly3gpp.watch : Watch sgcOnly3gpp where read := fun es => onlyAbout (sgcOnly3gppCases.flatMap (·.2.2)) (ueSteps sgcMoment .whole es ++ networkSteps sgcMoment .whole es)

def sgcActiveWithValueCases : List StepCase :=
  [([sgcSupported, t3447InContext], [sgcOnNon3gpp], [considersSgcActive])]

/-- A network that supports SGC and has a T3447 value in the 5GMM context of the UE considers SGC active for it. -/
abbrev sgcActiveWithValue : Rule (Step sgcMoment) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sgcActiveWithValueCases
  demands x := x.done = true
  respected := { facts := [(sgcSupported, true), (t3447InContext, true), (sgcOnNon3gpp, false)], deed := considersSgcActive, done := true }
  broken := { facts := [(sgcSupported, true), (t3447InContext, true), (sgcOnNon3gpp, false)], deed := considersSgcActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgcActiveWithValue.watch : Watch sgcActiveWithValue where read := fun es => onlyAbout (sgcActiveWithValueCases.flatMap (·.2.2)) (networkSteps sgcMoment .whole es)

def indicatesSgcSupportCases : List StepCase :=
  [([sgcSupported], [], [indicatesSgc])]

/-- A UE supporting SGC indicates it in the REGISTRATION REQUEST of initial registration and of mobility and periodic registration update. -/
abbrev indicatesSgcSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesSgcSupportCases
  demands x := x.done = true
  respected := { facts := [(sgcSupported, true)], deed := indicatesSgc, done := true }
  broken := { facts := [(sgcSupported, true)], deed := indicatesSgc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSgcSupport.watch : Watch indicatesSgcSupport where read := fun es => onlyAbout (indicatesSgcSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def givesT3447Cases : List StepCase :=
  [([ueSupportsSgc, sgcActive], [], [putsT3447])]

/-- To a UE that supports SGC, with SGC active, the AMF includes the T3447 value IE in the REGISTRATION ACCEPT. -/
abbrev givesT3447 : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesT3447Cases
  demands x := x.done = true
  respected := { facts := [(ueSupportsSgc, true), (sgcActive, true)], deed := putsT3447, done := true }
  broken := { facts := [(ueSupportsSgc, true), (sgcActive, true)], deed := putsT3447, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesT3447.watch : Watch givesT3447 where read := fun es => onlyAbout (givesT3447Cases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def storesT3447ValueCases : List StepCase :=
  [([], [fromS1WithT3447], [storesT3447])]

/-- The UE stores the T3447 value received. -/
abbrev storesT3447Value : Rule (Step getsT3447) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesT3447ValueCases
  demands x := x.done = true
  respected := { facts := [(fromS1WithT3447, false)], deed := storesT3447, done := true }
  broken := { facts := [(fromS1WithT3447, false)], deed := storesT3447, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesT3447Value.watch : Watch storesT3447Value where read := fun es => onlyAbout (storesT3447ValueCases.flatMap (·.2.2)) (ueSteps getsT3447 .whole es)

def sgcRejectsAs539Cases : List StepCase :=
  [([], [], [congestionAs539])]

/-- For a UE without SGC support, when the network rejects its mobility management signalling because SGC is active, the general NAS level congestion control of 5.3.9 applies. -/
abbrev sgcRejectsAs539 : Rule (Step rejectsForSgc) where
  sources := [⟨"24.501", "5.3.17"⟩, ⟨"24.501", "5.3.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sgcRejectsAs539Cases
  demands x := x.done = true
  respected := { facts := [], deed := congestionAs539, done := true }
  broken := { facts := [], deed := congestionAs539, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sgcRejectsAs539.watch : Watch sgcRejectsAs539 where read := fun es => onlyAbout (sgcRejectsAs539Cases.flatMap (·.2.2)) (networkSteps rejectsForSgc .whole es)

def startsT3447OnReleaseUeCases : List StepCase :=
  [([sgcSupported, t3447NonZero], [connectionSpared, runs t3447], [starts t3447])]

/-- When lower layers say that the N1 NAS signalling connection is released, a UE supporting SGC with a non-zero T3447 value starts T3447 if it does not run, unless the connection was established for paging, an initial or mobility and periodic registration without follow-on request (the latter without Uplink data status IE), emergency services or exception data reporting. -/
abbrev startsT3447OnReleaseUe : Rule (Step asReleased) where
  sources := [⟨"24.501", "5.3.17"⟩, ⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3447OnReleaseUeCases
  demands x := x.done = true
  respected := { facts := [(sgcSupported, true), (t3447NonZero, true), (connectionSpared, false), ((runs t3447), false)], deed := starts t3447, done := true }
  broken := { facts := [(sgcSupported, true), (t3447NonZero, true), (connectionSpared, false), ((runs t3447), false)], deed := starts t3447, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3447OnReleaseUe.watch : Watch startsT3447OnReleaseUe where read := fun es => onlyAbout (startsT3447OnReleaseUeCases.flatMap (·.2.2)) (ueSteps asReleased .whole es)

def networkStartsT3447Cases : List StepCase :=
  [([sgcActive, ueSupportsSgc, sentT3447NonZero], [connectionSpared, runs t3447], [startsT3447Minus4]),
   ([sgcActive], [ueSupportsSgc, connectionSpared, runs t3447], [startsT3447Full])]

/-- With SGC active, when the UE goes from 5GMM-CONNECTED mode to 5GMM-IDLE mode, except after such a connection, the network starts T3447 if not running: with the value of the context minus 4 minutes when the UE supports SGC and was sent a non-zero value, with the value of the context when it does not support SGC. -/
abbrev networkStartsT3447 : Rule (Step toIdleFromConnected) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkStartsT3447Cases
  demands x := x.done = true
  respected := { facts := [(sgcActive, true), (ueSupportsSgc, true), (sentT3447NonZero, true), (connectionSpared, false), ((runs t3447), false)], deed := startsT3447Minus4, done := true }
  broken := { facts := [(sgcActive, true), (ueSupportsSgc, true), (sentT3447NonZero, true), (connectionSpared, false), ((runs t3447), false)], deed := startsT3447Minus4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkStartsT3447.watch : Watch networkStartsT3447 where read := fun es => onlyAbout (networkStartsT3447Cases.flatMap (·.2.2)) (networkSteps toIdleFromConnected .whole es)

def allowsDuringT3447Cases : List StepCase :=
  [([runs t3447, sgcAllowedRequest], [], [acceptsDuringSgc])]

/-- While T3447 runs, the network allows requests for emergency services, emergency services fallback, high priority access and exception data reporting, initial registrations without follow-on request, mobility and periodic registration updates without Uplink data status IE and without follow-on request, and service requests or mobility and periodic registration updates triggered by paging with what follows until 5GMM-IDLE mode. -/
abbrev allowsDuringT3447 : Rule (Step getsRequestDuringT3447) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase allowsDuringT3447Cases
  demands x := x.done = true
  respected := { facts := [((runs t3447), true), (sgcAllowedRequest, true)], deed := acceptsDuringSgc, done := true }
  broken := { facts := [((runs t3447), true), (sgcAllowedRequest, true)], deed := acceptsDuringSgc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsDuringT3447.watch : Watch allowsDuringT3447 where read := fun es => onlyAbout (allowsDuringT3447Cases.flatMap (·.2.2)) (networkSteps getsRequestDuringT3447 .whole es)

def t3447KeptWhenConnectedCases : List StepCase :=
  [([runs t3447], [], [stops t3447])]

/-- The UE or the network keeps a running T3447 running when the UE goes from 5GMM-IDLE mode to 5GMM-CONNECTED mode. -/
abbrev t3447KeptWhenConnected : Rule (Step toConnectedFromIdle) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase t3447KeptWhenConnectedCases
  demands x := x.done = false
  respected := { facts := [((runs t3447), true)], deed := stops t3447, done := false }
  broken := { facts := [((runs t3447), true)], deed := stops t3447, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3447KeptWhenConnected.watch : Watch t3447KeptWhenConnected where read := fun es => onlyAbout (t3447KeptWhenConnectedCases.flatMap (·.2.2)) (ueSteps toConnectedFromIdle .whole es ++ networkSteps toConnectedFromIdle .whole es)

/-- The cases of `t3447KeptOnPlmnChange`.
Differs: FiveG.Nas.t3447KeptWhenConnectedCases, the same cases for another rule -/
def t3447KeptOnPlmnChangeCases : List StepCase :=
  [([runs t3447], [], [stops t3447])]

/-- T3447 running when the UE changes PLMN or enters 5GMM-DEREGISTERED, staying switched on with the same USIM, keeps running until it expires. -/
abbrev t3447KeptOnPlmnChange : Rule (Step plmnChangeOrDeregistered) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3447KeptOnPlmnChangeCases
  demands x := x.done = false
  respected := { facts := [((runs t3447), true)], deed := stops t3447, done := false }
  broken := { facts := [((runs t3447), true)], deed := stops t3447, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3447KeptOnPlmnChange.watch : Watch t3447KeptOnPlmnChange where read := fun es => onlyAbout (t3447KeptOnPlmnChangeCases.flatMap (·.2.2)) (ueSteps plmnChangeOrDeregistered .whole es)

/-- The cases of `amfStopsT3447ToS1`.
Differs: FiveG.Nas.t3447KeptWhenConnectedCases, FiveG.Nas.t3447KeptOnPlmnChangeCases, the same cases for another rule -/
def amfStopsT3447ToS1Cases : List StepCase :=
  [([runs t3447], [], [stops t3447])]

/-- When the AMF determines that a UE in single-registration mode changed from N1 mode to S1 mode and T3447 runs in the AMF, it stops T3447. -/
abbrev amfStopsT3447ToS1 : Rule (Step s1ChangeSeen) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStopsT3447ToS1Cases
  demands x := x.done = true
  respected := { facts := [((runs t3447), true)], deed := stops t3447, done := true }
  broken := { facts := [((runs t3447), true)], deed := stops t3447, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStopsT3447ToS1.watch : Watch amfStopsT3447ToS1 where read := fun es => onlyAbout (amfStopsT3447ToS1Cases.flatMap (·.2.2)) (networkSteps s1ChangeSeen .whole es)

def keepsT3447FromS1Cases : List StepCase :=
  [([sgcSupported, fromS1WithT3447], [], [replacesT3447Value])]

/-- After inter-system change from S1 mode to N1 mode, a UE supporting SGC with T3447 running, given the T3447 value IE in the REGISTRATION ACCEPT, keeps T3447 running and stores the received value in place of the stored one, to use at the next start. -/
abbrev keepsT3447FromS1 : Rule (Step getsT3447) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsT3447FromS1Cases
  demands x := x.done = true
  respected := { facts := [(sgcSupported, true), (fromS1WithT3447, true)], deed := replacesT3447Value, done := true }
  broken := { facts := [(sgcSupported, true), (fromS1WithT3447, true)], deed := replacesT3447Value, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsT3447FromS1.watch : Watch keepsT3447FromS1 where read := fun es => onlyAbout (keepsT3447FromS1Cases.flatMap (·.2.2)) (ueSteps getsT3447 .whole es)

def keepsT3447RunningFromS1Cases : List StepCase :=
  [([sgcSupported, fromS1WithT3447], [], [stops t3447])]

/-- It does not stop T3447 then. -/
abbrev keepsT3447RunningFromS1 : Rule (Step getsT3447) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsT3447RunningFromS1Cases
  demands x := x.done = false
  respected := { facts := [(sgcSupported, true), (fromS1WithT3447, true)], deed := stops t3447, done := false }
  broken := { facts := [(sgcSupported, true), (fromS1WithT3447, true)], deed := stops t3447, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsT3447RunningFromS1.watch : Watch keepsT3447RunningFromS1 where read := fun es => onlyAbout (keepsT3447RunningFromS1Cases.flatMap (·.2.2)) (ueSteps getsT3447 .whole es)

def t3447AfterSwitchOnCases : List StepCase :=
  [([t3447Left, elapsedKnown], [], [restartsT3447Rest]),
   ([], [elapsedKnown], [restartsT3447Left])]

/-- Switched on again with the same USIM, the UE restarts T3447 with the time left minus the time elapsed when the former is greater, and with the time left when it cannot tell the time elapsed. -/
abbrev t3447AfterSwitchOn : Rule (Step switchedOnWithT3447) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3447AfterSwitchOnCases
  demands x := x.done = true
  respected := { facts := [(t3447Left, true), (elapsedKnown, true)], deed := restartsT3447Rest, done := true }
  broken := { facts := [(t3447Left, true), (elapsedKnown, true)], deed := restartsT3447Rest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3447AfterSwitchOn.watch : Watch t3447AfterSwitchOn where read := fun es => onlyAbout (t3447AfterSwitchOnCases.flatMap (·.2.2)) (ueSteps switchedOnWithT3447 .whole es)

def indicatesCeSupportCases : List StepCase :=
  [([nbN1], [], [indicatesCeRestriction]),
   ([wbN1CeCapable], [], [indicatesCeRestriction])]

/-- In NB-N1 mode, and in WB-N1 mode when it supports CE mode A or B, the UE indicates support for restriction on use of enhanced coverage in the REGISTRATION REQUEST. -/
abbrev indicatesCeSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.18"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesCeSupportCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true)], deed := indicatesCeRestriction, done := true }
  broken := { facts := [(nbN1, true)], deed := indicatesCeRestriction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesCeSupport.watch : Watch indicatesCeSupport where read := fun es => onlyAbout (indicatesCeSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def indicatesCeOutcomeCases : List StepCase :=
  [([ueSupportsCeRestriction, inWbN1], [], [indicatesCeModes]),
   ([ueSupportsCeRestriction], [inWbN1], [indicatesCeUse])]

/-- To a UE supporting restriction on use of enhanced coverage, the AMF indicates in the REGISTRATION ACCEPT, in WB-N1 mode, whether CE mode B, both CE modes or neither is restricted, and in NB-N1 mode whether enhanced coverage is restricted. -/
abbrev indicatesCeOutcome : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.18"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase indicatesCeOutcomeCases
  demands x := x.done = true
  respected := { facts := [(ueSupportsCeRestriction, true), (inWbN1, true)], deed := indicatesCeModes, done := true }
  broken := { facts := [(ueSupportsCeRestriction, true), (inWbN1, true)], deed := indicatesCeModes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesCeOutcome.watch : Watch indicatesCeOutcome where read := fun es => onlyAbout (indicatesCeOutcomeCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def noEnhancedCoverageWhenRestrictedCases : List StepCase :=
  [([ceRestricted], [], [usesEnhancedCoverage])]

/-- When the use of enhanced coverage, of CE mode B, or of CE modes A and B is restricted, the UE does not use enhanced coverage in the registered PLMN nor in an equivalent PLMN. -/
abbrev noEnhancedCoverageWhenRestricted : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.18"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEnhancedCoverageWhenRestrictedCases
  demands x := x.done = false
  respected := { facts := [(ceRestricted, true)], deed := usesEnhancedCoverage, done := false }
  broken := { facts := [(ceRestricted, true)], deed := usesEnhancedCoverage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEnhancedCoverageWhenRestricted.watch : Watch noEnhancedCoverageWhenRestricted where read := fun es => onlyAbout (noEnhancedCoverageWhenRestrictedCases.flatMap (·.2.2)) (ueSteps drxMoment .whole es)

def ceTimersAs419Cases : List StepCase :=
  [([ceModeBCapable], [], [computesTimersAs419])]

/-- For a UE supporting CE mode B, without restriction of enhanced coverage or of CE mode B, the network calculates the NAS timer values as 4.19 and 4.20 say. -/
abbrev ceTimersAs419 : Rule (Step drxMoment) where
  sources := [⟨"24.501", "5.3.18"⟩, ⟨"24.501", "4.19"⟩, ⟨"24.501", "4.20"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ceTimersAs419Cases
  demands x := x.done = true
  respected := { facts := [(ceModeBCapable, true)], deed := computesTimersAs419, done := true }
  broken := { facts := [(ceModeBCapable, true)], deed := computesTimersAs419, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceTimersAs419.watch : Watch ceTimersAs419 where read := fun es => onlyAbout (ceTimersAs419Cases.flatMap (·.2.2)) (networkSteps drxMoment .whole es)

def ceChangeAsksRegistrationCases : List StepCase :=
  [([noRegistrationOngoing], [], [asksRegistrationNoRelease])]

/-- To enforce a change of restriction on use of enhanced coverage or of CE mode B for a UE that supports it, in 5GMM-CONNECTED mode without ongoing registration, the AMF initiates the generic UE configuration update asking for registration without release of the N1 NAS signalling connection. -/
abbrev ceChangeAsksRegistration : Rule (Step ceRestrictionChanges) where
  sources := [⟨"24.501", "5.3.18"⟩, ⟨"24.501", "5.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ceChangeAsksRegistrationCases
  demands x := x.done = true
  respected := { facts := [(noRegistrationOngoing, true)], deed := asksRegistrationNoRelease, done := true }
  broken := { facts := [(noRegistrationOngoing, true)], deed := asksRegistrationNoRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceChangeAsksRegistration.watch : Watch ceChangeAsksRegistration where read := fun es => onlyAbout (ceChangeAsksRegistrationCases.flatMap (·.2.2)) (networkSteps ceRestrictionChanges .whole es)

def ceChangeUpdatesSmfCases : List StepCase :=
  [([], [], [updatesSmfTimers])]

/-- After the mobility registration update with the change, the AMF updates each SMF of an established PDU session with the indication on the use of extended NAS timer setting. -/
abbrev ceChangeUpdatesSmf : Rule (Step completesCeUpdate) where
  sources := [⟨"24.501", "5.3.18"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ceChangeUpdatesSmfCases
  demands x := x.done = true
  respected := { facts := [], deed := updatesSmfTimers, done := true }
  broken := { facts := [], deed := updatesSmfTimers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "the indication goes to the SMF, outside NAS"
def ceChangeUpdatesSmf.watch : Watch ceChangeUpdatesSmf where read := fun es => onlyAbout (ceChangeUpdatesSmfCases.flatMap (·.2.2)) (networkSteps completesCeUpdate .whole es)

end FiveG.Nas
