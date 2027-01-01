import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Messages.AmfContent
import FiveG.Nas.Messages.SessionContent
import FiveG.Nas.Session.EsmQos
import FiveG.Nas.Session.EstablishmentAbnormalUe
import FiveG.Nas.Session.EstablishmentVocabulary
import FiveG.Nas.Session.Interworking
import FiveG.Nas.Session.Qos
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.Story

/-! Rules on single sentences of 24.501 clauses 6 and 8 that the other files do not state: what is not repeated after the last expiry of a timer, what one modification may ask, the life of some values that the network gives, and the 5GSM causes that come without back-off timer. The words that they need beside those of `Vocabulary.lean` are first. -/
namespace FiveG.Nas

/-- The UE supports the PDU connectivity service; what it supports with it follows. -/
def supportsConnectivity := smCause "support of the PDU connectivity service"
def ssc1Supported := smDeed "SSC mode 1 supported"
/-- The UE applies a change or a deletion of a mapped EPS bearer context, whatever access it came over. -/
def appliesMappedChange := smDeed "modification or deletion of a mapped EPS bearer context applied"
def mappedChange := fact "given a modification or a deletion of a mapped EPS bearer context of the same PDU session"
/-- As `mayGiveRulesParameter`, for the QoS flow descriptions of the EPS bearer context concerned. -/
def mayGiveDescriptionsParameter := smDeed "QoS flow descriptions given in one parameter of either kind"
/-- The UE is to say whether a serving PLMN rate control that it was given holds for a PDU session. -/
def appliesServingRate := smCause "use of a serving PLMN rate control given in a NAS procedure"
def rateOfThisSession := fact "looking at the PDU session of the NAS procedure that gave the serving PLMN rate control"
def releasedSinceRate := fact "one whose PDU session was released since it was given the serving PLMN rate control"
def elsewhereSinceRate := fact "registered in another PLMN since it was given the serving PLMN rate control"
def takesRateAsValid := smDeed "serving PLMN rate control taken as valid for the PDU session"
/-- The UE takes a PDU SESSION MODIFICATION COMMAND with the RQ timer IE. -/
def getsRqTimer := smCause "RQ timer value in a PDU SESSION MODIFICATION COMMAND"
/-- After the accept of an establishment, the UE deletes the mapped EPS bearer contexts, QoS rules or QoS flow descriptions in which it found different errors with one request. -/
def asksOneDeletion := smCause "single PDU SESSION MODIFICATION REQUEST that deletes several erroneous items"
def oneSmCauseIe := smDeed "exactly one 5GSM cause IE in the PDU SESSION MODIFICATION REQUEST"
/-- The UE still has to give the network its 5GSM parameters and capabilities for a PDN connection made in S1 mode, by a UE-requested modification. -/
def capabilitiesToGive := smCause "5GSM parameters and capabilities still to give after the change to N1 mode"
def inNonAllowedService := fact "in 5GMM-REGISTERED.NON-ALLOWED-SERVICE"
/-- The UE writes what QoS handling it asks for in one UE-requested modification. -/
def asksForFlows := smCause "QoS flows to ask for in a UE-requested PDU session modification"
def asksSeveralNewFlows := smDeed "creation of more than one QoS flow requested"
/-- The SMF handles the QoS rules that the UE asks for. -/
def getsRequestedRules := smCause "Requested QoS rules IE in a PDU SESSION MODIFICATION REQUEST"
def severalNewRules := fact "asked for more than one QoS rule with the operation create new QoS rule"
def givesOneQfi := smDeed "one QFI assigned to all the QoS rules created"

def maChangeOverEitherAccessCases : List StepCase :=
  [([maSession, mappedChange], [], [appliesMappedChange])]

/-- In an MA PDU session, the UE takes the modification or the deletion of a mapped EPS bearer context over one access, whether the context was made over this access or over the other. -/
abbrev maChangeOverEitherAccess : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maChangeOverEitherAccessCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (mappedChange, true)], deed := appliesMappedChange, done := true }
  broken := { facts := [(maSession, true), (mappedChange, true)], deed := appliesMappedChange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maChangeOverEitherAccess.watch : Watch maChangeOverEitherAccess where read := fun es => onlyAbout (maChangeOverEitherAccessCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def mayGiveDescriptionsInEsmCases : List StepCase :=
  [([esmIs modifyBearerRequest], [], [mayGiveDescriptionsParameter]),
   ([esmIs activateDefaultRequest], [], [mayGiveDescriptionsParameter]),
   ([esmIs activateDedicatedRequest], [], [mayGiveDescriptionsParameter])]

/-- The network may give QoS flow descriptions of the EPS bearer context concerned in these three ESM messages, in one parameter of either length. `noTwoParametersInEsm` forbids both. -/
abbrev mayGiveDescriptionsInEsm : Rule (Step givesQosInEsm) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveDescriptionsInEsmCases
  demands x := x.done = true
  respected := { facts := [(esmIs modifyBearerRequest, true)], deed := mayGiveDescriptionsParameter, done := true }
  broken := { facts := [(esmIs modifyBearerRequest, true)], deed := mayGiveDescriptionsParameter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDescriptionsInEsm.watch : Watch mayGiveDescriptionsInEsm where read := fun es => onlyAbout (mayGiveDescriptionsInEsmCases.flatMap (·.2.2)) (networkSteps givesQosInEsm .whole es)

def servingRateLastsForItsSessionCases : List StepCase :=
  [([rateOfThisSession], [releasedSinceRate, elsewhereSinceRate], [takesRateAsValid])]

/-- A serving PLMN rate control holds for the PDU session of the NAS procedure that gave it, until this PDU session is released; in another PLMN it is dropped, as `dropsServingRateElsewhere` says. -/
abbrev servingRateLastsForItsSession : Rule (Step appliesServingRate) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase servingRateLastsForItsSessionCases
  demands x := x.done = true
  respected := { facts := [(rateOfThisSession, true), (releasedSinceRate, false), (elsewhereSinceRate, false)], deed := takesRateAsValid, done := true }
  broken := { facts := [(rateOfThisSession, true), (releasedSinceRate, false), (elsewhereSinceRate, false)], deed := takesRateAsValid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingRateLastsForItsSession.watch : Watch servingRateLastsForItsSession where read := fun es => onlyAbout (servingRateLastsForItsSessionCases.flatMap (·.2.2)) (ueSteps appliesServingRate .whole es)

def servingRateEndsWithItsSessionCases : List StepCase :=
  [([], [rateOfThisSession], [takesRateAsValid]),
   ([releasedSinceRate], [], [takesRateAsValid])]

/-- It does not hold for another PDU session, nor after the release. -/
abbrev servingRateEndsWithItsSession : Rule (Step appliesServingRate) where
  sources := [⟨"24.501", "6.2.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase servingRateEndsWithItsSessionCases
  demands x := x.done = false
  respected := { facts := [(rateOfThisSession, false)], deed := takesRateAsValid, done := false }
  broken := { facts := [(rateOfThisSession, false)], deed := takesRateAsValid, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingRateEndsWithItsSession.watch : Watch servingRateEndsWithItsSession where read := fun es => onlyAbout (servingRateEndsWithItsSessionCases.flatMap (·.2.2)) (ueSteps appliesServingRate .whole es)

def noRqosWithoutTimerCases : List StepCase :=
  [([rqTimerOff], [], [takesNoRqos, removesDerivedRules])]

/-- An RQ timer that is deactivated or zero means for the UE that reflective QoS is not applied for the PDU session; it removes the derived QoS rules of the PDU session, if it has any. -/
abbrev noRqosWithoutTimer : Rule (Step getsRqTimer) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRqosWithoutTimerCases
  demands x := x.done = true
  respected := { facts := [(rqTimerOff, true)], deed := takesNoRqos, done := true }
  broken := { facts := [(rqTimerOff, true)], deed := takesNoRqos, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRqosWithoutTimer.watch : Watch noRqosWithoutTimer where read := fun es => onlyAbout (noRqosWithoutTimerCases.flatMap (·.2.2)) (ueSteps getsRqTimer .whole es)

def supportsSsc1Cases : List StepCase :=
  [([], [], [ssc1Supported])]

/-- A UE with the PDU connectivity service supports SSC mode 1. The other two modes are optional. -/
abbrev supportsSsc1 : Rule (Step supportsConnectivity) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supportsSsc1Cases
  demands x := x.done = true
  respected := { facts := [], deed := ssc1Supported, done := true }
  broken := { facts := [], deed := ssc1Supported, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsSsc1.watch : Watch supportsSsc1 where read := fun es => onlyAbout (supportsSsc1Cases.flatMap (·.2.2)) (ueSteps supportsConnectivity .whole es)

def oneCauseInDeletionCases : List StepCase :=
  [([], [], [oneSmCauseIe])]

/-- The single request that deletes several erroneous mapped EPS bearer contexts, QoS rules or QoS flow descriptions has one 5GSM cause, and no more. -/
abbrev oneCauseInDeletion : Rule (Step asksOneDeletion) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneCauseInDeletionCases
  demands x := x.done = true
  respected := { facts := [], deed := oneSmCauseIe, done := true }
  broken := { facts := [], deed := oneSmCauseIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCauseInDeletion.watch : Watch oneCauseInDeletion where read := fun es => onlyAbout (oneCauseInDeletionCases.flatMap (·.2.2)) (ueSteps asksOneDeletion .whole es)

def noFifthEstablishmentRequestCases : List StepCase :=
  [([fifthT3580], [], [retransmitsRequest])]

/-- At the fifth expiry of T3580 the UE does not send the PDU SESSION ESTABLISHMENT REQUEST again: four repetitions are the most. -/
abbrev noFifthEstablishmentRequest : Rule (Step t3580Expires) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFifthEstablishmentRequestCases
  demands x := x.done = false
  respected := { facts := [(fifthT3580, true)], deed := retransmitsRequest, done := false }
  broken := { facts := [(fifthT3580, true)], deed := retransmitsRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFifthEstablishmentRequest.watch : Watch noFifthEstablishmentRequest where read := fun es => onlyAbout (noFifthEstablishmentRequestCases.flatMap (·.2.2)) (ueSteps t3580Expires .whole es)

def noEstablishmentResendOtherwiseCases : List StepCase :=
  [([], [establishmentOverExisting], [resendsSm establishmentRequestName]),
   ([lastSendAfterT3580], [], [resendsSm establishmentRequestName]),
   ([smAfterRequest], [], [resendsSm establishmentRequestName])]

/-- After the release of the N1 NAS signalling connection the UE does not send the request again at once when one of the three conditions of `mayRetransmitAfterCut` is missing: it went first over a new connection, its last sending came from an expiry of T3580, or a 5GSM message about the PDU session came after it. -/
abbrev noEstablishmentResendOtherwise : Rule (Step establishmentCut) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEstablishmentResendOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(establishmentOverExisting, false)], deed := resendsSm establishmentRequestName, done := false }
  broken := { facts := [(establishmentOverExisting, false)], deed := resendsSm establishmentRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEstablishmentResendOtherwise.watch : Watch noEstablishmentResendOtherwise where read := fun es => onlyAbout (noEstablishmentResendOtherwiseCases.flatMap (·.2.2)) (ueSteps establishmentCut .whole es)

def noCapabilitiesWhileNotAllowedCases : List StepCase :=
  [([inNonAllowedService], [highPriority], [initiates ueModificationProc])]

/-- The UE does not start this modification while it is in 5GMM-REGISTERED.NON-ALLOWED-SERVICE: it waits for 5GMM-REGISTERED.NORMAL-SERVICE, where `capabilitiesAfterNormalService` makes it start. A UE of high priority access, which 5.3.5 may exempt from the service area restrictions, is not judged. -/
abbrev noCapabilitiesWhileNotAllowed : Rule (Step capabilitiesToGive) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCapabilitiesWhileNotAllowedCases
  demands x := x.done = false
  respected := { facts := [(inNonAllowedService, true), (highPriority, false)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(inNonAllowedService, true), (highPriority, false)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCapabilitiesWhileNotAllowed.watch : Watch noCapabilitiesWhileNotAllowed where read := fun es => onlyAbout (noCapabilitiesWhileNotAllowedCases.flatMap (·.2.2)) (ueSteps capabilitiesToGive .whole es)

def oneNewFlowPerModificationCases : List StepCase :=
  [([], [], [asksSeveralNewFlows])]

/-- One UE-requested modification asks for one new QoS flow at most. -/
abbrev oneNewFlowPerModification : Rule (Step asksForFlows) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneNewFlowPerModificationCases
  demands x := x.done = false
  respected := { facts := [], deed := asksSeveralNewFlows, done := false }
  broken := { facts := [], deed := asksSeveralNewFlows, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneNewFlowPerModification.watch : Watch oneNewFlowPerModification where read := fun es => onlyAbout (oneNewFlowPerModificationCases.flatMap (·.2.2)) (ueSteps asksForFlows .whole es)

def newRulesShareTheirQfiCases : List StepCase :=
  [([severalNewRules], [], [givesOneQfi])]

/-- When the UE asks for several new QoS rules in one request, the SMF gives the same QFI to all those that it creates. -/
abbrev newRulesShareTheirQfi : Rule (Step getsRequestedRules) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase newRulesShareTheirQfiCases
  demands x := x.done = true
  respected := { facts := [(severalNewRules, true)], deed := givesOneQfi, done := true }
  broken := { facts := [(severalNewRules, true)], deed := givesOneQfi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newRulesShareTheirQfi.watch : Watch newRulesShareTheirQfi where read := fun es => onlyAbout (newRulesShareTheirQfiCases.flatMap (·.2.2)) (networkSteps getsRequestedRules .whole es)

def noFifthModificationRequestCases : List StepCase :=
  [([fifthExpiry], [], [resendsSm modificationRequestName])]

/-- At the fifth expiry of T3581 the UE does not send the PDU SESSION MODIFICATION REQUEST again. -/
abbrev noFifthModificationRequest : Rule (Step t3581Expires) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFifthModificationRequestCases
  demands x := x.done = false
  respected := { facts := [(fifthExpiry, true)], deed := resendsSm modificationRequestName, done := false }
  broken := { facts := [(fifthExpiry, true)], deed := resendsSm modificationRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFifthModificationRequest.watch : Watch noFifthModificationRequest where read := fun es => onlyAbout (noFifthModificationRequestCases.flatMap (·.2.2)) (ueSteps t3581Expires .whole es)

def noFifthReleaseRequestCases : List StepCase :=
  [([fifthExpiry], [], [resendsSm releaseRequestName])]

/-- At the fifth expiry of T3582 the UE does not send the PDU SESSION RELEASE REQUEST again. -/
abbrev noFifthReleaseRequest : Rule (Step t3582Expires) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFifthReleaseRequestCases
  demands x := x.done = false
  respected := { facts := [(fifthExpiry, true)], deed := resendsSm releaseRequestName, done := false }
  broken := { facts := [(fifthExpiry, true)], deed := resendsSm releaseRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFifthReleaseRequest.watch : Watch noFifthReleaseRequest where read := fun es => onlyAbout (noFifthReleaseRequestCases.flatMap (·.2.2)) (ueSteps t3582Expires .whole es)

def noThirdRemoteReportCases : List StepCase :=
  [([thirdExpiry], [], [resendsSm remoteReportName])]

/-- At the third expiry of T3586 the UE does not send the REMOTE UE REPORT again. -/
abbrev noThirdRemoteReport : Rule (Step t3586Expires) where
  sources := [⟨"24.501", "6.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noThirdRemoteReportCases
  demands x := x.done = false
  respected := { facts := [(thirdExpiry, true)], deed := resendsSm remoteReportName, done := false }
  broken := { facts := [(thirdExpiry, true)], deed := resendsSm remoteReportName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noThirdRemoteReport.watch : Watch noThirdRemoteReport where read := fun es => onlyAbout (noThirdRemoteReportCases.flatMap (·.2.2)) (ueSteps t3586Expires .whole es)

def noReportResendOtherwiseCases : List StepCase :=
  [([], [reportOverExisting], [resendsSm remoteReportName]),
   ([lastSendAfterExpiry], [], [resendsSm remoteReportName])]

/-- After the release of the N1 NAS signalling connection the UE does not send the report again at once if it went first over a new connection, or if its last sending came from an expiry of T3586. -/
abbrev noReportResendOtherwise : Rule (Step reportCut) where
  sources := [⟨"24.501", "6.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noReportResendOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(reportOverExisting, false)], deed := resendsSm remoteReportName, done := false }
  broken := { facts := [(reportOverExisting, false)], deed := resendsSm remoteReportName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReportResendOtherwise.watch : Watch noReportResendOtherwise where read := fun es => onlyAbout (noReportResendOtherwiseCases.flatMap (·.2.2)) (ueSteps reportCut .whole es)

def noBackOffWithTheseCausesCases : List StepCase :=
  [([writtenType 0xc3, writtenSmCause 28], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 39], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 46], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 50], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 51], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 54], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 57], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 58], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 61], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 68], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xc3, writtenSmCause 86], [], [putsIe 0xc3 0x37]),
   ([writtenType 0xca, writtenSmCause 26], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 37], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 44], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 45], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 46], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 59], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 67], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 69], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 83], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 84], [], [putsIe 0xca 0x37]),
   ([writtenType 0xca, writtenSmCause 87], [], [putsIe 0xca 0x37])]

/-- The network puts no Back-off timer value in a PDU SESSION ESTABLISHMENT REJECT or a PDU SESSION MODIFICATION REJECT with one of the 5GSM causes that the clause of the message excepts: a new attempt after some time would not help, or the cause has its own rules. -/
abbrev noBackOffWithTheseCauses : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.3.2"⟩, ⟨"24.501", "8.3.8.2"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.inCase noBackOffWithTheseCausesCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0xc3, true), (writtenSmCause 28, true)], deed := putsIe 0xc3 0x37, done := false }
  broken := { facts := [(writtenType 0xc3, true), (writtenSmCause 28, true)], deed := putsIe 0xc3 0x37, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffWithTheseCauses.watch : Watch noBackOffWithTheseCauses where read := fun es => onlyAbout (noBackOffWithTheseCausesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-! ## Pairs with the other rules on the same occasions -/

theorem mayDropUnwantedMapped_or_maChangeOverEitherAccess : Apart mayDropUnwantedMapped maChangeOverEitherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem oneMappedSetInMaSession_or_maChangeOverEitherAccess : Apart oneMappedSetInMaSession maChangeOverEitherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem oneQosSetInMaSession_or_maChangeOverEitherAccess : Apart oneQosSetInMaSession maChangeOverEitherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem changesQosOverEitherAccess_or_maChangeOverEitherAccess : Apart changesQosOverEitherAccess maChangeOverEitherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem twoQosSetsWithPdnLeg_or_maChangeOverEitherAccess : Apart twoQosSetsWithPdnLeg maChangeOverEitherAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveQosInEsm_or_mayGiveDescriptionsInEsm : Apart mayGiveQosInEsm mayGiveDescriptionsInEsm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noTwoParametersInEsm_or_mayGiveDescriptionsInEsm : Apart noTwoParametersInEsm mayGiveDescriptionsInEsm := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem servingRateLastsForItsSession_or_servingRateEndsWithItsSession : Apart servingRateLastsForItsSession servingRateEndsWithItsSession := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayActOnEmergencyExpiry_or_noFifthEstablishmentRequest : Apart mayActOnEmergencyExpiry noFifthEstablishmentRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retransmitsAtExpiry_or_noFifthEstablishmentRequest : Apart retransmitsAtExpiry noFifthEstablishmentRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem abortsAtFifthExpiry_or_noFifthEstablishmentRequest : Apart abortsAtFifthExpiry noFifthEstablishmentRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsSourceAccessAtExpiry_or_noFifthEstablishmentRequest : Apart keepsSourceAccessAtExpiry noFifthEstablishmentRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRetransmitAfterCut_or_noEstablishmentResendOtherwise : Apart mayRetransmitAfterCut noEstablishmentResendOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem repeatsModificationRequest_or_noFifthModificationRequest : Apart repeatsModificationRequest noFifthModificationRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem repeatsReleaseRequest_or_noFifthReleaseRequest : Apart repeatsReleaseRequest noFifthReleaseRequest := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem repeatsRemoteReport_or_noThirdRemoteReport : Apart repeatsRemoteReport noThirdRemoteReport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayResendAfterCut_or_noReportResendOtherwise : Apart mayResendAfterCut noReportResendOtherwise := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_noBackOffWithTheseCauses : Apart acceptSliceIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_noBackOffWithTheseCauses : Apart acceptAnswerIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_noBackOffWithTheseCauses : Apart acceptStateIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_noBackOffWithTheseCauses : Apart acceptShouldIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_noBackOffWithTheseCauses : Apart acceptMayAssign noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_noBackOffWithTheseCauses : Apart acceptMayInform noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_noBackOffWithTheseCauses : Apart acceptLeavesOut noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_noBackOffWithTheseCauses : Apart rejectMayIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_noBackOffWithTheseCauses : Apart rejectLeavesOut noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem relayKeyEap_or_noBackOffWithTheseCauses : Apart relayKeyEap noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_noBackOffWithTheseCauses : Apart establishmentAcceptIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sessionCommonIes_or_noBackOffWithTheseCauses : Apart sessionCommonIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sessionOutcomeIes_or_noBackOffWithTheseCauses : Apart sessionOutcomeIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sessionMayIes_or_noBackOffWithTheseCauses : Apart sessionMayIes noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sessionLeavesOut_or_noBackOffWithTheseCauses : Apart sessionLeavesOut noBackOffWithTheseCauses := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

def clauseSessionScenario : List Event :=
  story 1000 "X1000" (know [isUe, maSession, mappedChange] ++ lack [] ++ on getsSessionQos [appliesMappedChange] ++ ends)
  ++ story 2000 "X2000" (know [isNetwork, esmIs modifyBearerRequest] ++ lack [] ++ on givesQosInEsm [mayGiveDescriptionsParameter] ++ ends)
  ++ story 3000 "X3000" (know [isNetwork, esmIs activateDefaultRequest] ++ lack [] ++ on givesQosInEsm [mayGiveDescriptionsParameter] ++ ends)
  ++ story 4000 "X4000" (know [isNetwork, esmIs activateDedicatedRequest] ++ lack [] ++ on givesQosInEsm [mayGiveDescriptionsParameter] ++ ends)
  ++ story 5000 "X5000" (know [isUe, rateOfThisSession] ++ lack [releasedSinceRate, elsewhereSinceRate] ++ on appliesServingRate [takesRateAsValid] ++ ends)
  ++ story 6000 "X6000" (know [isUe] ++ lack [rateOfThisSession] ++ on appliesServingRate [] [takesRateAsValid] ++ ends)
  ++ story 7000 "X7000" (know [isUe, releasedSinceRate] ++ lack [] ++ on appliesServingRate [] [takesRateAsValid] ++ ends)
  ++ story 8000 "X8000" (know [isUe, rqTimerOff] ++ lack [] ++ on getsRqTimer [takesNoRqos, removesDerivedRules] ++ ends)
  ++ story 9000 "X9000" (know [isUe] ++ lack [] ++ on supportsConnectivity [ssc1Supported] ++ ends)
  ++ story 10000 "X10000" (know [isUe] ++ lack [] ++ on asksOneDeletion [oneSmCauseIe] ++ ends)
  ++ story 11000 "X11000" (know [isUe, fifthT3580] ++ lack [] ++ on t3580Expires [] [retransmitsRequest] ++ ends)
  ++ story 12000 "X12000" (know [isUe] ++ lack [establishmentOverExisting] ++ on establishmentCut [] [resendsSm establishmentRequestName] ++ ends)
  ++ story 13000 "X13000" (know [isUe, lastSendAfterT3580] ++ lack [] ++ on establishmentCut [] [resendsSm establishmentRequestName] ++ ends)
  ++ story 14000 "X14000" (know [isUe, smAfterRequest] ++ lack [] ++ on establishmentCut [] [resendsSm establishmentRequestName] ++ ends)
  ++ story 15000 "X15000" (know [isUe, inNonAllowedService] ++ lack [highPriority] ++ on capabilitiesToGive [] [initiates ueModificationProc] ++ ends)
  ++ story 16000 "X16000" (know [isUe] ++ lack [] ++ on asksForFlows [] [asksSeveralNewFlows] ++ ends)
  ++ story 17000 "X17000" (know [isNetwork, severalNewRules] ++ lack [] ++ on getsRequestedRules [givesOneQfi] ++ ends)
  ++ story 18000 "X18000" (know [isUe, fifthExpiry] ++ lack [] ++ on t3581Expires [] [resendsSm modificationRequestName] ++ ends)
  ++ story 19000 "X19000" (know [isUe, fifthExpiry] ++ lack [] ++ on t3582Expires [] [resendsSm releaseRequestName] ++ ends)
  ++ story 20000 "X20000" (know [isUe, thirdExpiry] ++ lack [] ++ on t3586Expires [] [resendsSm remoteReportName] ++ ends)
  ++ story 21000 "X21000" (know [isUe] ++ lack [reportOverExisting] ++ on reportCut [] [resendsSm remoteReportName] ++ ends)
  ++ story 22000 "X22000" (know [isUe, lastSendAfterExpiry] ++ lack [] ++ on reportCut [] [resendsSm remoteReportName] ++ ends)
  ++ story 23000 "X23000" (know [isNetwork] ++ [(.deed, sends .gpp (dlTransport [0x2e, 0x05, 0x01, 0xc3, 0x1c]))] ++ ends)
  ++ story 24000 "X24000" (know [isNetwork] ++ [(.deed, sends .gpp (dlTransport [0x2e, 0x05, 0x01, 0xca, 0x1a]))] ++ ends)

def clauseSessionSubject1 : Subject where
  title := "5GSM: what single sentences of clause 6 add on QoS, rates and modifications"
  members := [⟨maChangeOverEitherAccess.watch⟩, ⟨mayGiveDescriptionsInEsm.watch⟩, ⟨servingRateLastsForItsSession.watch⟩, ⟨servingRateEndsWithItsSession.watch⟩, ⟨noRqosWithoutTimer.watch⟩, ⟨supportsSsc1.watch⟩, ⟨oneCauseInDeletion.watch⟩, ⟨noCapabilitiesWhileNotAllowed.watch⟩, ⟨oneNewFlowPerModification.watch⟩, ⟨newRulesShareTheirQfi.watch⟩]
  scenario := clauseSessionScenario
  together := Or.inr (by decide +kernel)

def clauseSessionSubject2 : Subject where
  title := "5GSM: what is not sent again, and the causes without back-off timer"
  members := [⟨noFifthEstablishmentRequest.watch⟩, ⟨noEstablishmentResendOtherwise.watch⟩, ⟨noFifthModificationRequest.watch⟩, ⟨noFifthReleaseRequest.watch⟩, ⟨noThirdRemoteReport.watch⟩, ⟨noReportResendOtherwise.watch⟩, ⟨noBackOffWithTheseCauses.watch⟩]
  scenario := clauseSessionScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
