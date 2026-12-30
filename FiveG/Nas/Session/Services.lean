import FiveG.Nas.Session.Vocabulary

/-! Small data rate control, serving PLMN rate control, Reliable Data Service, header compression for control plane CIoT, edge computing, redundant PDU sessions, maximum group data rate and UL PDU set based handling (24.501 6.2.13 to 6.2.20). -/
namespace FiveG.Nas

def keepsSmallDataRateCases : List StepCase :=
  [([rateControlGiven, nbN1], [], [keepsRateLimit]),
   ([rateControlGiven, wbN1], [], [keepsRateLimit])]

/-- In NB-N1 or WB-N1 mode, the UE keeps the uplink user data messages of a PDU session, exception reports included, within the small data rate control that the last NAS procedure of the session gave, until a new one or the release. -/
abbrev keepsSmallDataRate : Rule (Step hasUplinkData) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsSmallDataRateCases
  demands x := x.done = true
  respected := { facts := [(rateControlGiven, true), (nbN1, true)], deed := keepsRateLimit, done := true }
  broken := { facts := [(rateControlGiven, true), (nbN1, true)], deed := keepsRateLimit, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsSmallDataRate.watch : Watch keepsSmallDataRate where read := fun es => onlyAbout (keepsSmallDataRateCases.flatMap (·.2.2)) (ueSteps hasUplinkData .whole es)

def givesSmallDataRatesUpCases : List StepCase :=
  [([], [], [givesRatesUp])]

/-- NAS gives the rates indicated to the upper layers, which enforce them. -/
abbrev givesSmallDataRatesUp : Rule (Step getsRateControl) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesSmallDataRatesUpCases
  demands x := x.done = true
  respected := { facts := [], deed := givesRatesUp, done := true }
  broken := { facts := [], deed := givesRatesUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSmallDataRatesUp.watch : Watch givesSmallDataRatesUp where read := fun es => onlyAbout (givesSmallDataRatesUpCases.flatMap (·.2.2)) (ueSteps getsRateControl .whole es)

def ratesHoldForTheirSessionCases : List StepCase :=
  [([], [], [appliesRatesToItsSession])]

/-- The small data rates that a NAS procedure indicates hold for the PDU session of that procedure, not for others, and stay in force until a new value comes or the session is released. -/
abbrev ratesHoldForTheirSession : Rule (Step getsRateControl) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ratesHoldForTheirSessionCases
  demands x := x.done = true
  respected := { facts := [], deed := appliesRatesToItsSession, done := true }
  broken := { facts := [], deed := appliesRatesToItsSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "which PDU session the rates bind shows only in the rate of later uplink messages"
def ratesHoldForTheirSession.watch : Watch ratesHoldForTheirSession where read := fun es => onlyAbout (ratesHoldForTheirSessionCases.flatMap (·.2.2)) (ueSteps getsRateControl .whole es)

def mayGiveSmallDataRateCases : List StepCase :=
  [([indicatedCiot], [], [givesRateControl]),
   ([indicatedCiot, alsoGivesRateControl], [], [givesExceptionRateControl])]

/-- For a UE that indicated support of CIoT 5GS optimizations, the network may give small data rate control parameters, and with them parameters for exception data. -/
abbrev mayGiveSmallDataRate : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveSmallDataRateCases
  demands x := x.done = true
  respected := { facts := [(indicatedCiot, true)], deed := givesRateControl, done := true }
  broken := { facts := [(indicatedCiot, true)], deed := givesRateControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSmallDataRate.watch : Watch mayGiveSmallDataRate where read := fun es => onlyAbout (mayGiveSmallDataRateCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def noSmallDataRateOtherwiseCases : List StepCase :=
  [([], [indicatedCiot], [givesRateControl, givesExceptionRateControl]),
   ([], [alsoGivesRateControl], [givesExceptionRateControl])]

/-- It gives none to another UE, and no parameters for exception data without the small data rate control parameters. -/
abbrev noSmallDataRateOtherwise : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSmallDataRateOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(indicatedCiot, false)], deed := givesRateControl, done := false }
  broken := { facts := [(indicatedCiot, false)], deed := givesRateControl, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSmallDataRateOtherwise.watch : Watch noSmallDataRateOtherwise where read := fun es => onlyAbout (noSmallDataRateOtherwiseCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def mayReportExceptionBeyondLimitCases : List StepCase :=
  [([rateLimitReached, additionalAllowed, additionalParameters], [additionalLimitReached], [sendsExceptionReport]),
   ([rateLimitReached, additionalAllowed], [additionalParameters], [sendsExceptionReport])]

/-- With the allowed indication of additional exception reports, the UE may send uplink exception reports beyond the limit of small data rate control, within the additional rate for exception data if one was given. -/
abbrev mayReportExceptionBeyondLimit : Rule (Step hasExceptionReport) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReportExceptionBeyondLimitCases
  demands x := x.done = true
  respected := { facts := [(rateLimitReached, true), (additionalAllowed, true), (additionalParameters, true), (additionalLimitReached, false)], deed := sendsExceptionReport, done := true }
  broken := { facts := [(rateLimitReached, true), (additionalAllowed, true), (additionalParameters, true), (additionalLimitReached, false)], deed := sendsExceptionReport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportExceptionBeyondLimit.watch : Watch mayReportExceptionBeyondLimit where read := fun es => onlyAbout (mayReportExceptionBeyondLimitCases.flatMap (·.2.2)) (ueSteps hasExceptionReport .whole es)

def noExceptionBeyondLimitOtherwiseCases : List StepCase :=
  [([rateLimitReached], [additionalAllowed], [sendsExceptionReport]),
   ([rateLimitReached, additionalAllowed, additionalParameters, additionalLimitReached], [], [sendsExceptionReport])]

/-- Without this indication, or at the limit of the additional rate, it sends no exception report beyond the limit. -/
abbrev noExceptionBeyondLimitOtherwise : Rule (Step hasExceptionReport) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noExceptionBeyondLimitOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(rateLimitReached, true), (additionalAllowed, false)], deed := sendsExceptionReport, done := false }
  broken := { facts := [(rateLimitReached, true), (additionalAllowed, false)], deed := sendsExceptionReport, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExceptionBeyondLimitOtherwise.watch : Watch noExceptionBeyondLimitOtherwise where read := fun es => onlyAbout (noExceptionBeyondLimitOtherwiseCases.flatMap (·.2.2)) (ueSteps hasExceptionReport .whole es)

def mayStoreRateStatusCases : List StepCase :=
  [([rateControlApplied], [], [storesRateStatus])]

/-- Releasing a PDU session that had small data rate control, the network may store its small data rate control status, as 23.501 says. -/
abbrev mayStoreRateStatus : Rule (Step releasesSession) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayStoreRateStatusCases
  demands x := x.done = true
  respected := { facts := [(rateControlApplied, true)], deed := storesRateStatus, done := true }
  broken := { facts := [(rateControlApplied, true)], deed := storesRateStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreRateStatus.watch : Watch mayStoreRateStatus where read := fun es => onlyAbout (mayStoreRateStatusCases.flatMap (·.2.2)) (networkSteps releasesSession .whole es)

def noRateStatusWithoutControlCases : List StepCase :=
  [([], [rateControlApplied], [storesRateStatus])]

/-- It stores none for a PDU session without it. -/
abbrev noRateStatusWithoutControl : Rule (Step releasesSession) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRateStatusWithoutControlCases
  demands x := x.done = false
  respected := { facts := [(rateControlApplied, false)], deed := storesRateStatus, done := false }
  broken := { facts := [(rateControlApplied, false)], deed := storesRateStatus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRateStatusWithoutControl.watch : Watch noRateStatusWithoutControl where read := fun es => onlyAbout (noRateStatusWithoutControlCases.flatMap (·.2.2)) (networkSteps releasesSession .whole es)

def mayGiveRemainingRatesCases : List StepCase :=
  [([indicatedCiot, rateStatusStored], [], [givesInitialRateControl])]

/-- For a UE that indicated support of CIoT 5GS optimizations, with a stored status still valid, the network may give the rest of it as initial small data rate control parameters, also for exception data, at a later establishment. -/
abbrev mayGiveRemainingRates : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveRemainingRatesCases
  demands x := x.done = true
  respected := { facts := [(indicatedCiot, true), (rateStatusStored, true)], deed := givesInitialRateControl, done := true }
  broken := { facts := [(indicatedCiot, true), (rateStatusStored, true)], deed := givesInitialRateControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRemainingRates.watch : Watch mayGiveRemainingRates where read := fun es => onlyAbout (mayGiveRemainingRatesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def noRemainingRatesOtherwiseCases : List StepCase :=
  [([], [indicatedCiot], [givesInitialRateControl]),
   ([], [rateStatusStored], [givesInitialRateControl])]

/-- It does not without both. -/
abbrev noRemainingRatesOtherwise : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRemainingRatesOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(indicatedCiot, false)], deed := givesInitialRateControl, done := false }
  broken := { facts := [(indicatedCiot, false)], deed := givesInitialRateControl, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRemainingRatesOtherwise.watch : Watch noRemainingRatesOtherwise where read := fun es => onlyAbout (noRemainingRatesOtherwiseCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def appliesInitialSmallDataRatesCases : List StepCase :=
  [([], [], [appliesInitialRates])]

/-- Initial parameters received at the establishment hold for their validity period. -/
abbrev appliesInitialSmallDataRates : Rule (Step getsInitialRateControl) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesInitialSmallDataRatesCases
  demands x := x.done = true
  respected := { facts := [], deed := appliesInitialRates, done := true }
  broken := { facts := [], deed := appliesInitialRates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesInitialSmallDataRates.watch : Watch appliesInitialSmallDataRates where read := fun es => onlyAbout (appliesInitialSmallDataRatesCases.flatMap (·.2.2)) (ueSteps getsInitialRateControl .whole es)

def appliesSmallDataRatesAfterValidityCases : List StepCase :=
  [([], [], [appliesRates])]

/-- When the validity period ends, the small data rate control parameters, also for exception data, apply. -/
abbrev appliesSmallDataRatesAfterValidity : Rule (Step rateValidityEnds) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesSmallDataRatesAfterValidityCases
  demands x := x.done = true
  respected := { facts := [], deed := appliesRates, done := true }
  broken := { facts := [], deed := appliesRates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesSmallDataRatesAfterValidity.watch : Watch appliesSmallDataRatesAfterValidity where read := fun es => onlyAbout (appliesSmallDataRatesAfterValidityCases.flatMap (·.2.2)) (ueSteps rateValidityEnds .whole es)

def keepsRateStatusForS1Cases : List StepCase :=
  [([toKeepInS1], [], [storesRateStatusForS1])]

/-- At a change from N1 mode to S1 mode, the UE stores the current small data rate control status of each PDU session that moves to S1 mode. -/
abbrev keepsRateStatusForS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsRateStatusForS1Cases
  demands x := x.done = true
  respected := { facts := [(toKeepInS1, true)], deed := storesRateStatusForS1, done := true }
  broken := { facts := [(toKeepInS1, true)], deed := storesRateStatusForS1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsRateStatusForS1.watch : Watch keepsRateStatusForS1 where read := fun es => onlyAbout (keepsRateStatusForS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def usesStoredRateStatusInN1Cases : List StepCase :=
  [([transferredFromS1, rateStatusStored], [], [usesStoredRateStatus])]

/-- At a change from S1 mode to N1 mode, it uses for a PDU session moved from S1 mode the status it stored, if still valid. -/
abbrev usesStoredRateStatusInN1 : Rule (Step changesToN1 .session) where
  sources := [⟨"24.501", "6.2.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesStoredRateStatusInN1Cases
  demands x := x.done = true
  respected := { facts := [(transferredFromS1, true), (rateStatusStored, true)], deed := usesStoredRateStatus, done := true }
  broken := { facts := [(transferredFromS1, true), (rateStatusStored, true)], deed := usesStoredRateStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesStoredRateStatusInN1.watch : Watch usesStoredRateStatusInN1 where read := fun es => onlyAbout (usesStoredRateStatusInN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .session es)

def startsServingRateControlCases : List StepCase :=
  [([servingRateEnabled, cpCiotSession], [], [startsServingRate])]

/-- With serving PLMN rate control enabled, the SMF starts it for a PDU session of control plane CIoT 5GS optimization at its first control plane user data. -/
abbrev startsServingRateControl : Rule (Step getsFirstCpData) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase startsServingRateControlCases
  demands x := x.done = true
  respected := { facts := [(servingRateEnabled, true), (cpCiotSession, true)], deed := startsServingRate, done := true }
  broken := { facts := [(servingRateEnabled, true), (cpCiotSession, true)], deed := startsServingRate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsServingRateControl.watch : Watch startsServingRateControl where read := fun es => onlyAbout (startsServingRateControlCases.flatMap (·.2.2)) (networkSteps getsFirstCpData .whole es)

def noServingRateOtherwiseCases : List StepCase :=
  [([], [cpCiotSession], [startsServingRate])]

/-- It does not for another PDU session. -/
abbrev noServingRateOtherwise : Rule (Step getsFirstCpData) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noServingRateOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(cpCiotSession, false)], deed := startsServingRate, done := false }
  broken := { facts := [(cpCiotSession, false)], deed := startsServingRate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServingRateOtherwise.watch : Watch noServingRateOtherwise where read := fun es => onlyAbout (noServingRateOtherwiseCases.flatMap (·.2.2)) (networkSteps getsFirstCpData .whole es)

def mayGiveServingRateCases : List StepCase :=
  [([cpCiotSession], [], [givesServingRate])]

/-- The SMF may give the UE its serving PLMN rate control at the establishment or a modification. -/
abbrev mayGiveServingRate : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveServingRateCases
  demands x := x.done = true
  respected := { facts := [(cpCiotSession, true)], deed := givesServingRate, done := true }
  broken := { facts := [(cpCiotSession, true)], deed := givesServingRate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveServingRate.watch : Watch mayGiveServingRate where read := fun es => onlyAbout (mayGiveServingRateCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def keepsServingRateLimitCases : List StepCase :=
  [([servingRateGiven], [], [keepsServingRate])]

/-- The UE keeps its uplink control plane user data of the PDU session within the serving PLMN rate control given, until the release. -/
abbrev keepsServingRateLimit : Rule (Step hasCpData) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsServingRateLimitCases
  demands x := x.done = true
  respected := { facts := [(servingRateGiven, true)], deed := keepsServingRate, done := true }
  broken := { facts := [(servingRateGiven, true)], deed := keepsServingRate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsServingRateLimit.watch : Watch keepsServingRateLimit where read := fun es => onlyAbout (keepsServingRateLimitCases.flatMap (·.2.2)) (ueSteps hasCpData .whole es)

def dropsServingRateElsewhereCases : List StepCase :=
  [([], [], [deletes servingRateInfo])]

/-- Serving PLMN rate control holds only in the PLMN that gave it: the UE discards it when it registers to another PLMN. -/
abbrev dropsServingRateElsewhere : Rule (Step registersElsewhere) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsServingRateElsewhereCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes servingRateInfo, done := true }
  broken := { facts := [], deed := deletes servingRateInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsServingRateElsewhere.watch : Watch dropsServingRateElsewhere where read := fun es => onlyAbout (dropsServingRateElsewhereCases.flatMap (·.2.2)) (ueSteps registersElsewhere .whole es)

def mayRequestRdsCases : List StepCase :=
  [([supportsRds, buildsEstablishment], [], [requestsRds])]

/-- A UE that supports Reliable Data Service may ask for it in the Extended protocol configuration options of the establishment request. -/
abbrev mayRequestRds : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestRdsCases
  demands x := x.done = true
  respected := { facts := [(supportsRds, true), (buildsEstablishment, true)], deed := requestsRds, done := true }
  broken := { facts := [(supportsRds, true), (buildsEstablishment, true)], deed := requestsRds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestRds.watch : Watch mayRequestRds where read := fun es => onlyAbout (mayRequestRdsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noRdsRequestWithoutSupportCases : List StepCase :=
  [([buildsEstablishment], [supportsRds], [requestsRds])]

/-- Another UE does not. -/
abbrev noRdsRequestWithoutSupport : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRdsRequestWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (supportsRds, false)], deed := requestsRds, done := false }
  broken := { facts := [(buildsEstablishment, true), (supportsRds, false)], deed := requestsRds, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRdsRequestWithoutSupport.watch : Watch noRdsRequestWithoutSupport where read := fun es => onlyAbout (noRdsRequestWithoutSupportCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def answersRdsRequestCases : List StepCase :=
  [([], [], [answersRds])]

/-- The network says in the Extended protocol configuration options of the establishment whether it accepts Reliable Data Service. -/
abbrev answersRdsRequest : Rule (Step getsRdsRequest) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersRdsRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := answersRds, done := true }
  broken := { facts := [], deed := answersRds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersRdsRequest.watch : Watch answersRdsRequest where read := fun es => onlyAbout (answersRdsRequestCases.flatMap (·.2.2)) (networkSteps getsRdsRequest .whole es)

def rdsOnlyOnControlPlaneCases : List StepCase :=
  [([rdsData], [cpNotMoved], [usesRds])]

/-- Reliable Data Service is used only on a PDU session of control plane CIoT 5GS optimization that the AMF does not move to the user plane. -/
abbrev rdsOnlyOnControlPlane : Rule (Step hasSessionData) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rdsOnlyOnControlPlaneCases
  demands x := x.done = false
  respected := { facts := [(rdsData, true), (cpNotMoved, false)], deed := usesRds, done := false }
  broken := { facts := [(rdsData, true), (cpNotMoved, false)], deed := usesRds, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rdsOnlyOnControlPlane.watch : Watch rdsOnlyOnControlPlane where read := fun es => onlyAbout (rdsOnlyOnControlPlaneCases.flatMap (·.2.2)) (ueSteps hasSessionData .whole es)

def rdsWhenAcceptedCases : List StepCase :=
  [([rdsAccepted], [rdsData], [sendsSessionData])]

/-- A PDU session for which the network accepted Reliable Data Service carries only data of this service. -/
abbrev rdsWhenAccepted : Rule (Step hasSessionData) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rdsWhenAcceptedCases
  demands x := x.done = false
  respected := { facts := [(rdsAccepted, true), (rdsData, false)], deed := sendsSessionData, done := false }
  broken := { facts := [(rdsAccepted, true), (rdsData, false)], deed := sendsSessionData, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rdsWhenAccepted.watch : Watch rdsWhenAccepted where read := fun es => onlyAbout (rdsWhenAcceptedCases.flatMap (·.2.2)) (ueSteps hasSessionData .whole es)

def noRdsWhenRefusedCases : List StepCase :=
  [([rdsData], [rdsAccepted], [usesRds])]

/-- One for which it did not carries none. -/
abbrev noRdsWhenRefused : Rule (Step hasSessionData) where
  sources := [⟨"24.501", "6.2.15"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRdsWhenRefusedCases
  demands x := x.done = false
  respected := { facts := [(rdsData, true), (rdsAccepted, false)], deed := usesRds, done := false }
  broken := { facts := [(rdsData, true), (rdsAccepted, false)], deed := usesRds, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRdsWhenRefused.watch : Watch noRdsWhenRefused where read := fun es => onlyAbout (noRdsWhenRefusedCases.flatMap (·.2.2)) (ueSteps hasSessionData .whole es)

def mayCompressHeadersCases : List StepCase :=
  [([ipSession], [], [compressesWith "IP header compression with ROHC"]),
   ([sessionType "Ethernet"], [ipSession], [compressesWith "Ethernet header compression with EHC of 38.323"])]

/-- The UE and the SMF may compress IP headers with ROHC in an IPv4, IPv6 or IPv4v6 PDU session, Ethernet headers with EHC of 38.323 in an Ethernet one. -/
abbrev mayCompressHeaders : Rule (Step compresses) where
  sources := [⟨"24.501", "6.2.16"⟩]
  strength := .may
  actors := ["UE", "SMF"]
  applies x := x.inCase mayCompressHeadersCases
  demands x := x.done = true
  respected := { facts := [(ipSession, true)], deed := compressesWith "IP header compression with ROHC", done := true }
  broken := { facts := [(ipSession, true)], deed := compressesWith "IP header compression with ROHC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCompressHeaders.watch : Watch mayCompressHeaders where read := fun es => onlyAbout (mayCompressHeadersCases.flatMap (·.2.2)) (ueSteps compresses .whole es ++ networkSteps compresses .whole es)

def noCompressionOfOtherKindCases : List StepCase :=
  [([], [ipSession], [compressesWith "IP header compression with ROHC"]),
   ([ipSession], [], [compressesWith "Ethernet header compression with EHC of 38.323"]),
   ([], [sessionType "Ethernet"], [compressesWith "Ethernet header compression with EHC of 38.323"])]

/-- No IP header compression in another PDU session, no Ethernet header compression in another than an Ethernet one. -/
abbrev noCompressionOfOtherKind : Rule (Step compresses) where
  sources := [⟨"24.501", "6.2.16"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase noCompressionOfOtherKindCases
  demands x := x.done = false
  respected := { facts := [(ipSession, false)], deed := compressesWith "IP header compression with ROHC", done := false }
  broken := { facts := [(ipSession, false)], deed := compressesWith "IP header compression with ROHC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCompressionOfOtherKind.watch : Watch noCompressionOfOtherKind where read := fun es => onlyAbout (noCompressionOfOtherKindCases.flatMap (·.2.2)) (ueSteps compresses .whole es ++ networkSteps compresses .whole es)

def negotiatesCompressionPerSessionCases : List StepCase :=
  [([bothSupportCompression], [], [negotiatesCompression])]

/-- When both support it, the configuration of each PDU session is negotiated in its establishment and modifications, as 6.3.2, 6.4.1 and 6.4.2 say. -/
abbrev negotiatesCompressionPerSession : Rule (Step compresses) where
  sources := [⟨"24.501", "6.2.16"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase negotiatesCompressionPerSessionCases
  demands x := x.done = true
  respected := { facts := [(bothSupportCompression, true)], deed := negotiatesCompression, done := true }
  broken := { facts := [(bothSupportCompression, true)], deed := negotiatesCompression, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def negotiatesCompressionPerSession.watch : Watch negotiatesCompressionPerSession where read := fun es => onlyAbout (negotiatesCompressionPerSessionCases.flatMap (·.2.2)) (ueSteps compresses .whole es ++ networkSteps compresses .whole es)

def givesEasdfAsDnsCases : List StepCase :=
  [([edgeAnchorModel, toEasdf], [], [givesEasdfDns])]

/-- Where an EASDF handles the DNS messages of the UE for EAS discovery in a network with the session breakout or distributed anchor model, the SMF gives its address as DNS server in the Extended protocol configuration options of the establishment. -/
abbrev givesEasdfAsDns : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesEasdfAsDnsCases
  demands x := x.done = true
  respected := { facts := [(edgeAnchorModel, true), (toEasdf, true)], deed := givesEasdfDns, done := true }
  broken := { facts := [(edgeAnchorModel, true), (toEasdf, true)], deed := givesEasdfDns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesEasdfAsDns.watch : Watch givesEasdfAsDns where read := fun es => onlyAbout (givesEasdfAsDnsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveLocalDnsCases : List StepCase :=
  [([breakoutModel, toLocalDns], [], [givesLocalDns])]

/-- Where a local DNS server handles them in a network with the session breakout model, the SMF may give its address as DNS server, at the establishment or in a modification by the network. -/
abbrev mayGiveLocalDns : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveLocalDnsCases
  demands x := x.done = true
  respected := { facts := [(breakoutModel, true), (toLocalDns, true)], deed := givesLocalDns, done := true }
  broken := { facts := [(breakoutModel, true), (toLocalDns, true)], deed := givesLocalDns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveLocalDns.watch : Watch mayGiveLocalDns where read := fun es => onlyAbout (mayGiveLocalDnsCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def startsRediscoveryCases : List StepCase :=
  [([ueSupportsRediscovery], [], [startsRediscoveryModification])]

/-- To trigger EAS rediscovery for a UE that supports it, the SMF starts a network-requested PDU session modification with the EAS rediscovery information. -/
abbrev startsRediscovery : Rule (Step easRediscovery) where
  sources := [⟨"24.501", "6.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase startsRediscoveryCases
  demands x := x.done = true
  respected := { facts := [(ueSupportsRediscovery, true)], deed := startsRediscoveryModification, done := true }
  broken := { facts := [(ueSupportsRediscovery, true)], deed := startsRediscoveryModification, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsRediscovery.watch : Watch startsRediscovery where read := fun es => onlyAbout (startsRediscoveryCases.flatMap (·.2.2)) (networkSteps easRediscovery .whole es)

def passesRediscoveryUpCases : List StepCase :=
  [([], [], [givesRediscoveryUp])]

/-- The UE gives the EAS rediscovery information to its upper layers. -/
abbrev passesRediscoveryUp : Rule (Step getsRediscovery) where
  sources := [⟨"24.501", "6.2.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesRediscoveryUpCases
  demands x := x.done = true
  respected := { facts := [], deed := givesRediscoveryUp, done := true }
  broken := { facts := [], deed := givesRediscoveryUp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesRediscoveryUp.watch : Watch passesRediscoveryUp where read := fun es => onlyAbout (passesRediscoveryUpCases.flatMap (·.2.2)) (ueSteps getsRediscovery .whole es)

def indicatesEdgeSupportCases : List StepCase :=
  [([supportsEcs, buildsEstablishment], [], [indicatesEcs]),
   ([supportsEdc], [], [indicatesEdc])]

/-- A UE that supports ECS address provisioning over NAS says so in the Extended protocol configuration options of the establishment; one that supports EDC, in those of the establishment or a modification. -/
abbrev indicatesEdgeSupport : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.17"⟩, ⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesEdgeSupportCases
  demands x := x.done = true
  respected := { facts := [(supportsEcs, true), (buildsEstablishment, true)], deed := indicatesEcs, done := true }
  broken := { facts := [(supportsEcs, true), (buildsEstablishment, true)], deed := indicatesEcs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesEdgeSupport.watch : Watch indicatesEdgeSupport where read := fun es => onlyAbout (indicatesEdgeSupportCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayGiveEdgeConfigurationCases : List StepCase :=
  [([indicatedEcs], [], [givesEcs]),
   ([indicatedEdc], [], [givesEdcUse])]

/-- To a UE that indicated it, the SMF may give ECS configuration information; to one that indicated EDC, whether EDC may be used for applications that ask for it or must be used by all those of the PDU session. -/
abbrev mayGiveEdgeConfiguration : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.17"⟩, ⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveEdgeConfigurationCases
  demands x := x.done = true
  respected := { facts := [(indicatedEcs, true)], deed := givesEcs, done := true }
  broken := { facts := [(indicatedEcs, true)], deed := givesEcs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveEdgeConfiguration.watch : Watch mayGiveEdgeConfiguration where read := fun es => onlyAbout (mayGiveEdgeConfigurationCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def noEdgeConfigurationOtherwiseCases : List StepCase :=
  [([], [indicatedEcs], [givesEcs]),
   ([], [indicatedEdc], [givesEdcUse])]

/-- It gives neither to a UE that did not indicate it. -/
abbrev noEdgeConfigurationOtherwise : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.17"⟩, ⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noEdgeConfigurationOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(indicatedEcs, false)], deed := givesEcs, done := false }
  broken := { facts := [(indicatedEcs, false)], deed := givesEcs, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEdgeConfigurationOtherwise.watch : Watch noEdgeConfigurationOtherwise where read := fun es => onlyAbout (noEdgeConfigurationOtherwiseCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def mayAskRedundancyCases : List StepCase :=
  [([buildsEstablishment, urspWanted], [], [includesRedundancyIds])]

/-- For two redundant PDU sessions, the UE may put a PDU session pair ID, an RSN or both in the establishment request of each, as the URSP or its configuration says. -/
abbrev mayAskRedundancy : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.18"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskRedundancyCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (urspWanted, true)], deed := includesRedundancyIds, done := true }
  broken := { facts := [(buildsEstablishment, true), (urspWanted, true)], deed := includesRedundancyIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskRedundancy.watch : Watch mayAskRedundancy where read := fun es => onlyAbout (mayAskRedundancyCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def handlesRedundancyAs23501Cases : List StepCase :=
  [([], [], [operatesAs23501])]

/-- An SMF that receives them acts as 23.501 5.33.2 says. -/
abbrev handlesRedundancyAs23501 : Rule (Step getsRedundancyIds) where
  sources := [⟨"24.501", "6.2.18"⟩, ⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase handlesRedundancyAs23501Cases
  demands x := x.done = true
  respected := { facts := [], deed := operatesAs23501, done := true }
  broken := { facts := [], deed := operatesAs23501, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesRedundancyAs23501.watch : Watch handlesRedundancyAs23501 where read := fun es => onlyAbout (handlesRedundancyAs23501Cases.flatMap (·.2.2)) (networkSteps getsRedundancyIds .whole es)

def mayTreatAsRedundantCases : List StepCase :=
  [([], [], [handlesAsRedundant])]

/-- It may handle two PDU sessions as redundant without them. -/
abbrev mayTreatAsRedundant : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.2.18"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayTreatAsRedundantCases
  demands x := x.done = true
  respected := { facts := [], deed := handlesAsRedundant, done := true }
  broken := { facts := [], deed := handlesAsRedundant, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTreatAsRedundant.watch : Watch mayTreatAsRedundant where read := fun es => onlyAbout (mayTreatAsRedundantCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def mayRejectForGroupRateCases : List StepCase :=
  [([groupRateExceeded], [], [rejectsForGroup])]

/-- When the 5G VN group of the request exceeds its maximum group data rate, the SMF may reject it with S-NSSAI based congestion control, as 6.2.8 and 6.4.1.4.2 say. -/
abbrev mayRejectForGroupRate : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.2.19"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayRejectForGroupRateCases
  demands x := x.done = true
  respected := { facts := [(groupRateExceeded, true)], deed := rejectsForGroup, done := true }
  broken := { facts := [(groupRateExceeded, true)], deed := rejectsForGroup, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectForGroupRate.watch : Watch mayRejectForGroupRate where read := fun es => onlyAbout (mayRejectForGroupRateCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def noGroupRejectOtherwiseCases : List StepCase :=
  [([], [groupRateExceeded], [rejectsForGroup])]

/-- It does not reject for this reason otherwise. -/
abbrev noGroupRejectOtherwise : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.2.19"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noGroupRejectOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(groupRateExceeded, false)], deed := rejectsForGroup, done := false }
  broken := { facts := [(groupRateExceeded, false)], deed := rejectsForGroup, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noGroupRejectOtherwise.watch : Watch noGroupRejectOtherwise where read := fun es => onlyAbout (noGroupRejectOtherwiseCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def mayGivePduSetDescriptionCases : List StepCase :=
  [([supportsPduSets], [], [givesProtocolDescription])]

/-- A network that supports PDU set based handling may give, by operator policy, the protocol description for UL PDU set based handling in the PDU SESSION ESTABLISHMENT ACCEPT or a PDU SESSION MODIFICATION COMMAND. -/
abbrev mayGivePduSetDescription : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.20"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGivePduSetDescriptionCases
  demands x := x.done = true
  respected := { facts := [(supportsPduSets, true)], deed := givesProtocolDescription, done := true }
  broken := { facts := [(supportsPduSets, true)], deed := givesProtocolDescription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePduSetDescription.watch : Watch mayGivePduSetDescription where read := fun es => onlyAbout (mayGivePduSetDescriptionCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def noPduSetDescriptionOtherwiseCases : List StepCase :=
  [([], [supportsPduSets], [givesProtocolDescription])]

/-- Another network does not. -/
abbrev noPduSetDescriptionOtherwise : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noPduSetDescriptionOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(supportsPduSets, false)], deed := givesProtocolDescription, done := false }
  broken := { facts := [(supportsPduSets, false)], deed := givesProtocolDescription, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPduSetDescriptionOtherwise.watch : Watch noPduSetDescriptionOtherwise where read := fun es => onlyAbout (noPduSetDescriptionOtherwiseCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def mayUsePduSetDescriptionCases : List StepCase :=
  [([], [], [storesProtocolDescription, usesProtocolDescription])]

/-- The UE may store the description and use it to find the PDUs of PDU sets in the uplink. -/
abbrev mayUsePduSetDescription : Rule (Step getsProtocolDescription) where
  sources := [⟨"24.501", "6.2.20"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUsePduSetDescriptionCases
  demands x := x.done = true
  respected := { facts := [], deed := storesProtocolDescription, done := true }
  broken := { facts := [], deed := storesProtocolDescription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUsePduSetDescription.watch : Watch mayUsePduSetDescription where read := fun es => onlyAbout (mayUsePduSetDescriptionCases.flatMap (·.2.2)) (ueSteps getsProtocolDescription .whole es)

end FiveG.Nas
