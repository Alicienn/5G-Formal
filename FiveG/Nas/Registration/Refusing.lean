import FiveG.Nas.Registration.Vocabulary

/-! How the network rejects an initial registration, and its abnormal cases (24.501 5.5.1.2.5, 5.5.1.2.8) -/
namespace FiveG.Nas

def rejectsInitialRequestCases : List StepCase :=
  [([], [], [sendsRejectWithCause])]

/-- The AMF answers an initial registration request that the network cannot accept with a REGISTRATION REJECT that has an appropriate 5GMM cause value. -/
abbrev rejectsInitialRequest : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsInitialRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsRejectWithCause, done := true }
  broken := { facts := [], deed := sendsRejectWithCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsInitialRequest.watch : Watch rejectsInitialRequest where read := fun es => onlyAbout (rejectsInitialRequestCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def choosesRejectCauseCases : List StepCase :=
  [([congestionControl], [forLocalizedSnpn], [rejectsWith 22, givesT3346InReject]),
   ([inNbN1, barredByOperator], [], [rejectsWith 22, givesT3346InReject]),
   ([redirectsCiot], [], [rejectsWith 31]),
   ([refusesAllRequested, registrationRequestHad "the NSSAA bit", defaultsNotAllowed], [forUpdate], [rejectsWith 62]),
   ([forUpdate, refusesAllRequested, registrationRequestHad "the NSSAA bit", defaultsNotAllowed], [hasEmergencySession], [rejectsWith 62]),
   ([refusesAllRequested, registrationRequestHad "the NSSAA bit", nssaaLostForDefaults], [forUpdate], [rejectsWith 62]),
   ([forUpdate, refusesAllRequested, registrationRequestHad "the NSSAA bit", nssaaLostForDefaults], [hasEmergencySession], [rejectsWith 62]),
   ([refusesAllRequested, defaultsNeedNssaa], [registrationRequestHad "the NSSAA bit", forUpdate], [rejectsWith 62]),
   ([forUpdate, refusesAllRequested, defaultsNeedNssaa], [registrationRequestHad "the NSSAA bit", hasEmergencySession], [rejectsWith 62]),
   ([authenticatedOverN2], [homeAuthNotNeeded], [rejectsWith 72]),
   ([aun3NotAllowed], [], [rejectsWith 72]),
   ([refusesForCag, registrationRequestHad "the CAG bit"], [], [rejectsWith 76]),
   ([fromSatelliteCell, mayNotOperateHere], [], [rejectsWith 78]),
   ([satelliteLikePlmn, registrationRequestHad "the NonSATLSP bit", mayNotOperateHere], [], [rejectsWith 78])]

/-- The network sets the 5GMM cause: #22, with a value for T3346, for NAS congestion control or, in NB-N1 mode, operator determined barring; #31 for a redirection to EPC for CIoT optimizations; #62 if all the S-NSSAIs requested are rejected and no default one can serve, NSSAA counted as the UE supports it; #72 for a request over non-3GPP access with the authenticated indication of N2 but without the one of N12 that spares the authentication by the home network, or for an AUN3 device that is not allowed; #76 for CAG restrictions of a UE that supports CAG; #78 for a satellite cell, or a cell with selected satellite features used by a UE that indicates its support, where the network is not allowed to operate. -/
abbrev choosesRejectCause : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase choosesRejectCauseCases
  demands x := x.done = true
  respected := { facts := [(congestionControl, true), (forLocalizedSnpn, false)], deed := rejectsWith 22, done := true }
  broken := { facts := [(congestionControl, true), (forLocalizedSnpn, false)], deed := rejectsWith 22, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesRejectCause.watch : Watch choosesRejectCause where read := fun es => onlyAbout (choosesRejectCauseCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def mayRejectLocalizedCases : List StepCase :=
  [([congestionControl, forLocalizedSnpn], [], [rejectsWithOtherThan22])]

/-- Under NAS congestion control, for an SNPN providing access for localized services, the network may set an appropriate cause other than #22, without a value for T3346. -/
abbrev mayRejectLocalized : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayRejectLocalizedCases
  demands x := x.done = true
  respected := { facts := [(congestionControl, true), (forLocalizedSnpn, true)], deed := rejectsWithOtherThan22, done := true }
  broken := { facts := [(congestionControl, true), (forLocalizedSnpn, true)], deed := rejectsWithOtherThan22, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectLocalized.watch : Watch mayRejectLocalized where read := fun es => onlyAbout (mayRejectLocalizedCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def noBackOffWithOtherCauseCases : List StepCase :=
  [([congestionControl, forLocalizedSnpn, rejectsOtherwise], [barredByOperator], [givesT3346InReject])]

/-- If, under NAS congestion control for an SNPN providing access for localized services, the network sets another cause than #22, it assigns no value for T3346; operator determined barring in NB-N1 mode is a case apart. -/
abbrev noBackOffWithOtherCause : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noBackOffWithOtherCauseCases
  demands x := x.done = false
  respected := { facts := [(congestionControl, true), (forLocalizedSnpn, true), (rejectsOtherwise, true), (barredByOperator, false)], deed := givesT3346InReject, done := false }
  broken := { facts := [(congestionControl, true), (forLocalizedSnpn, true), (rejectsOtherwise, true), (barredByOperator, false)], deed := givesT3346InReject, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffWithOtherCause.watch : Watch noBackOffWithOtherCause where read := fun es => onlyAbout (noBackOffWithOtherCauseCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def rejectsForServicesCases : List StepCase :=
  [([registrationRequestHad "the CAA-level UAV ID", noUasForUe], [], [rejectsWith 79]),
   ([disasterAsked, noDisasterForPlmn], [], [rejectsWith 80])]

/-- The AMF sets #79 for a UE that gave its CAA-level UAV ID and is not allowed to use UAS services, and #80 for a request for disaster roaming that it does not support for the PLMN with disaster condition. -/
abbrev rejectsForServices : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsForServicesCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (noUasForUe, true)], deed := rejectsWith 79, done := true }
  broken := { facts := [(registrationRequestHad "the CAA-level UAV ID", true), (noUasForUe, true)], deed := rejectsWith 79, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsForServices.watch : Watch rejectsForServices where read := fun es => onlyAbout (rejectsForServicesCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def rejectsForUtilizationCases : List StepCase :=
  [([registrationRequestHad "support of the access technology utilization control", over .gpp, controlsTechnologies, exchangesSecurely], [], [protectsReject, rejectsWith 15, givesControlOfPlmn, restrictsThisTechnology])]

/-- To apply the access technology utilization control to a UE that indicated its support over 3GPP access, once NAS messages are exchanged securely, the AMF sends an integrity protected REGISTRATION REJECT with #15 and the control information for the current PLMN, which says that the access technology of the cell of the request is restricted. -/
abbrev rejectsForUtilization : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsForUtilizationCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "support of the access technology utilization control", true), (over .gpp, true), (controlsTechnologies, true), (exchangesSecurely, true)], deed := protectsReject, done := true }
  broken := { facts := [(registrationRequestHad "support of the access technology utilization control", true), (over .gpp, true), (controlsTechnologies, true), (exchangesSecurely, true)], deed := protectsReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsForUtilization.watch : Watch rejectsForUtilization where read := fun es => onlyAbout (rejectsForUtilizationCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def mayRejectForGatewayCases : List StepCase :=
  [([over .non, n3iwfUnfit, registrationRequestHad "support of slice-based N3IWF selection"], [], [rejectsWith 81, givesSuitableN3iwf]),
   ([over .non, tngfUnfit, registrationRequestHad "support of slice-based TNGF selection"], [], [rejectsWith 82, givesSuitableTnan])]

/-- Over non-3GPP access, the AMF may reject with #81 or #82 a UE that supports the selection of its N3IWF or TNGF by slices and uses one not compatible with the allowed NSSAI, and may provide information for one compatible with the requested NSSAI. -/
abbrev mayRejectForGateway : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRejectForGatewayCases
  demands x := x.done = true
  respected := { facts := [(over .non, true), (n3iwfUnfit, true), (registrationRequestHad "support of slice-based N3IWF selection", true)], deed := rejectsWith 81, done := true }
  broken := { facts := [(over .non, true), (n3iwfUnfit, true), (registrationRequestHad "support of slice-based N3IWF selection", true)], deed := rejectsWith 81, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectForGateway.watch : Watch mayRejectForGateway where read := fun es => onlyAbout (mayRejectForGatewayCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def rejectsWithoutCagCases : List StepCase :=
  [([refusesForCag], [registrationRequestHad "the CAG bit"], [rejectsWithOtherThan76])]

/-- By operator policy, a UE that does not support CAG and is refused for CAG restrictions gets a 5GMM cause other than #76. -/
abbrev rejectsWithoutCag : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.5"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase rejectsWithoutCagCases
  demands x := x.done = true
  respected := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", false)], deed := rejectsWithOtherThan76, done := true }
  broken := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", false)], deed := rejectsWithOtherThan76, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsWithoutCag.watch : Watch rejectsWithoutCag where read := fun es => onlyAbout (rejectsWithoutCagCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def noCagCauseWithoutCagCases : List StepCase :=
  [([refusesForCag], [registrationRequestHad "the CAG bit"], [rejectsWith 76])]

/-- A UE that does not support CAG and is refused for CAG restrictions does not get #76. -/
abbrev noCagCauseWithoutCag : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noCagCauseWithoutCagCases
  demands x := x.done = false
  respected := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", false)], deed := rejectsWith 76, done := false }
  broken := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", false)], deed := rejectsWith 76, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagCauseWithoutCag.watch : Watch noCagCauseWithoutCag where read := fun es => onlyAbout (noCagCauseWithoutCagCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def rejectsBadRequestCases : List StepCase :=
  [([protocolErrorHere], [], [rejectsWithProtocolCause]),
   ([capabilitiesUnfit], [forUpdate], [sendsRejectHere])]

/-- A REGISTRATION REQUEST with a protocol error is rejected with one of the causes #96, #99, #100 and #111; one with invalid or unacceptable UE security capabilities is rejected, with a cause that the network chooses. -/
abbrev rejectsBadRequest : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsBadRequestCases
  demands x := x.done = true
  respected := { facts := [(protocolErrorHere, true)], deed := rejectsWithProtocolCause, done := true }
  broken := { facts := [(protocolErrorHere, true)], deed := rejectsWithProtocolCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsBadRequest.watch : Watch rejectsBadRequest where read := fun es => onlyAbout (rejectsBadRequestCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

def shouldGiveCagInRejectCases : List StepCase :=
  [([refusesForCag, registrationRequestHad "the CAG bit"], [], [givesCagInReject])]

/-- With #76, the network should include the CAG information list, in either IE. -/
abbrev shouldGiveCagInReject : Rule (Step fillsReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldGiveCagInRejectCases
  demands x := x.done = true
  respected := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", true)], deed := givesCagInReject, done := true }
  broken := { facts := [(refusesForCag, true), (registrationRequestHad "the CAG bit", true)], deed := givesCagInReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldGiveCagInReject.watch : Watch shouldGiveCagInReject where read := fun es => onlyAbout (shouldGiveCagInRejectCases.flatMap (·.2.2)) (networkSteps fillsReject .whole es)

def noExtendedCagUnsupportedCases : List StepCase :=
  [([], [registrationRequestHad "support of the extended CAG information list"], [putsCagInExtended])]

/-- The CAG information list does not go in the Extended CAG information list IE to a UE that does not support it. -/
abbrev noExtendedCagUnsupported : Rule (Step fillsReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noExtendedCagUnsupportedCases
  demands x := x.done = false
  respected := { facts := [(registrationRequestHad "support of the extended CAG information list", false)], deed := putsCagInExtended, done := false }
  broken := { facts := [(registrationRequestHad "support of the extended CAG information list", false)], deed := putsCagInExtended, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExtendedCagUnsupported.watch : Watch noExtendedCagUnsupported where read := fun es => onlyAbout (noExtendedCagUnsupportedCases.flatMap (·.2.2)) (networkSteps fillsReject .whole es)

def givesForbiddenTaisInRejectCases : List StepCase :=
  [([taisForbiddenRoaming], [], [givesRoamingTais]),
   ([taisForbiddenRegional], [], [givesRegionalTais])]

/-- If the satellite NG-RAN gave several TAIs and all are forbidden to the UE, the AMF includes them in the IE for the forbidden tracking areas for roaming, in the one for regional provision of service, or in both. -/
abbrev givesForbiddenTaisInReject : Rule (Step fillsReject) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesForbiddenTaisInRejectCases
  demands x := x.done = true
  respected := { facts := [(taisForbiddenRoaming, true)], deed := givesRoamingTais, done := true }
  broken := { facts := [(taisForbiddenRoaming, true)], deed := givesRoamingTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesForbiddenTaisInReject.watch : Watch givesForbiddenTaisInReject where read := fun es => onlyAbout (givesForbiddenTaisInRejectCases.flatMap (·.2.2)) (networkSteps fillsReject .whole es)

def fillsRejectedNssaiCases : List StepCase :=
  [([causeIs 62], [], [rejectsAllRequested]),
   ([registrationRequestHad "the ER-NSSAI bit"], [], [usesExtendedRejected]),
   ([], [registrationRequestHad "the ER-NSSAI bit"], [usesPlainRejected])]

/-- With #62, the rejected NSSAI has all the S-NSSAIs of the requested NSSAI. Rejected S-NSSAIs go in the Extended rejected NSSAI IE if the UE set the ER-NSSAI bit, and otherwise in the Rejected NSSAI IE. -/
abbrev fillsRejectedNssai : Rule (Step fillsRejectedSlices) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase fillsRejectedNssaiCases
  demands x := x.done = true
  respected := { facts := [(causeIs 62, true)], deed := rejectsAllRequested, done := true }
  broken := { facts := [(causeIs 62, true)], deed := rejectsAllRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsRejectedNssai.watch : Watch fillsRejectedNssai where read := fun es => onlyAbout (fillsRejectedNssaiCases.flatMap (·.2.2)) (networkSteps fillsRejectedSlices .whole es)

def fillsExtendedRejectedCases : List StepCase :=
  [([registrationRequestHad "the ER-NSSAI bit", owesMapped], [], [givesMappedRejected]),
   ([registrationRequestHad "the ER-NSSAI bit", roomExhausted], [], [rejectsForMaximumHere])]

/-- In the Extended rejected NSSAI IE, the AMF gives the mapped S-NSSAIs where 4.6.1 requires them, and the S-NSSAIs requested for which the maximum number of UEs is reached. -/
abbrev fillsExtendedRejected : Rule (Step fillsRejectedSlices) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase fillsExtendedRejectedCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "the ER-NSSAI bit", true), (owesMapped, true)], deed := givesMappedRejected, done := true }
  broken := { facts := [(registrationRequestHad "the ER-NSSAI bit", true), (owesMapped, true)], deed := givesMappedRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsExtendedRejected.watch : Watch fillsExtendedRejected where read := fun es => onlyAbout (fillsExtendedRejectedCases.flatMap (·.2.2)) (networkSteps fillsRejectedSlices .whole es)

def mayGiveBackOffPerSliceCases : List StepCase :=
  [([registrationRequestHad "the ER-NSSAI bit", roomExhausted], [], [givesBackOffPerSlice])]

/-- The AMF may add a back-off timer value for each S-NSSAI that it rejects in the Extended rejected NSSAI IE for the maximum number of UEs reached. -/
abbrev mayGiveBackOffPerSlice : Rule (Step fillsRejectedSlices) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveBackOffPerSliceCases
  demands x := x.done = true
  respected := { facts := [(registrationRequestHad "the ER-NSSAI bit", true), (roomExhausted, true)], deed := givesBackOffPerSlice, done := true }
  broken := { facts := [(registrationRequestHad "the ER-NSSAI bit", true), (roomExhausted, true)], deed := givesBackOffPerSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveBackOffPerSlice.watch : Watch mayGiveBackOffPerSlice where read := fun es => onlyAbout (mayGiveBackOffPerSliceCases.flatMap (·.2.2)) (networkSteps fillsRejectedSlices .whole es)

def endsOnLayerFailureCases : List StepCase :=
  [([], [forUpdate], [abortsHereLocally, amfEntersRegistered]),
   ([gaveNewGuti], [oldGutiFromOther, oldGutiInvalid, forUpdate], [holdsBothGutis])]

/-- On a lower layer failure before REGISTRATION COMPLETE while T3550 runs, the AMF aborts the registration locally and enters 5GMM-REGISTERED. It holds a new 5G-GUTI and the old one valid until it can consider the old one as invalid or the deregistered context is released, unless another AMF allocated the old one. -/
abbrev endsOnLayerFailure : Rule (Step layerFailsAtAmf) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase endsOnLayerFailureCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := abortsHereLocally, done := true }
  broken := { facts := [(forUpdate, false)], deed := abortsHereLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOnLayerFailure.watch : Watch endsOnLayerFailure where read := fun es => onlyAbout (endsOnLayerFailureCases.flatMap (·.2.2)) (networkSteps layerFailsAtAmf .whole es)

def noAcceptAfterFailureCases : List StepCase :=
  [([], [forUpdate], [resendsAccept])]

/-- After a lower layer failure before REGISTRATION COMPLETE while T3550 runs, the AMF does not send the REGISTRATION ACCEPT again. -/
abbrev noAcceptAfterFailure : Rule (Step layerFailsAtAmf) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noAcceptAfterFailureCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false)], deed := resendsAccept, done := false }
  broken := { facts := [(forUpdate, false)], deed := resendsAccept, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAcceptAfterFailure.watch : Watch noAcceptAfterFailure where read := fun es => onlyAbout (noAcceptAfterFailureCases.flatMap (·.2.2)) (networkSteps layerFailsAtAmf .whole es)

def handlesT3550ExpiryCases : List StepCase :=
  [([], [expiredFifth], [resendsAccept, restartsT3550Here]),
   ([expiredFifth], [forUpdate], [abortsInitialAtAmf, amfEntersRegistered]),
   ([expiredFifth, gaveNewGuti], [oldGutiFromOther, oldGutiInvalid, forUpdate], [holdsBothGutis])]

/-- At the first four expiries of T3550, the AMF sends the REGISTRATION ACCEPT again and restarts the timer; at the fifth, in an initial registration, it aborts the registration and enters 5GMM-REGISTERED, and holds both 5G-GUTIs valid as after a lower layer failure. -/
abbrev handlesT3550Expiry : Rule (Step t3550Expires) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesT3550ExpiryCases
  demands x := x.done = true
  respected := { facts := [(expiredFifth, false)], deed := resendsAccept, done := true }
  broken := { facts := [(expiredFifth, false)], deed := resendsAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesT3550Expiry.watch : Watch handlesT3550Expiry where read := fun es => onlyAbout (handlesT3550ExpiryCases.flatMap (·.2.2)) (networkSteps t3550Expires .whole es)

def stopsAtFifthExpiryCases : List StepCase :=
  [([expiredFifth], [], [resendsAccept, restartsT3550Here]),
   ([], [expiredFifth], [abortsInitialAtAmf])]

/-- At the fifth expiry of T3550, the AMF does not send the REGISTRATION ACCEPT again; at the ones before, it does not abort the registration. -/
abbrev stopsAtFifthExpiry : Rule (Step t3550Expires) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase stopsAtFifthExpiryCases
  demands x := x.done = false
  respected := { facts := [(expiredFifth, true)], deed := resendsAccept, done := false }
  broken := { facts := [(expiredFifth, true)], deed := resendsAccept, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsAtFifthExpiry.watch : Watch stopsAtFifthExpiry where read := fun es => onlyAbout (stopsAtFifthExpiryCases.flatMap (·.2.2)) (networkSteps t3550Expires .whole es)

def mayIdentifyOldGutiCases : List StepCase :=
  [([], [], [identifiesThenUpdates])]

/-- While the AMF holds both 5G-GUTIs valid after an acceptance that was not completed, if the UE uses the old one, the network may use the identification procedure followed by a generic UE configuration update procedure. -/
abbrev mayIdentifyOldGuti : Rule (Step oldGutiUsed) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩, ⟨"24.501", "5.5.1.3.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayIdentifyOldGutiCases
  demands x := x.done = true
  respected := { facts := [], deed := identifiesThenUpdates, done := true }
  broken := { facts := [], deed := identifiesThenUpdates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIdentifyOldGuti.watch : Watch mayIdentifyOldGuti where read := fun es => onlyAbout (mayIdentifyOldGutiCases.flatMap (·.2.2)) (networkSteps oldGutiUsed .whole es)

def handlesRequestAfterAcceptCases : List StepCase :=
  [([contentDiffers], [], [abortsInitialAtAmf, progressesNewInitial]),
   ([], [contentDiffers], [resendsAccept, restartsT3550Here])]

/-- Between REGISTRATION ACCEPT and the REGISTRATION COMPLETE expected, a request for initial registration with other information elements replaces the previous one, whose procedure is aborted; with the same ones, the REGISTRATION ACCEPT is sent again and T3550 restarted. -/
abbrev handlesRequestAfterAccept : Rule (Step requestAfterAccept) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesRequestAfterAcceptCases
  demands x := x.done = true
  respected := { facts := [(contentDiffers, true)], deed := abortsInitialAtAmf, done := true }
  broken := { facts := [(contentDiffers, true)], deed := abortsInitialAtAmf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesRequestAfterAccept.watch : Watch handlesRequestAfterAccept where read := fun es => onlyAbout (handlesRequestAfterAcceptCases.flatMap (·.2.2)) (networkSteps requestAfterAccept .whole es)

def countsNoRetransmissionCases : List StepCase :=
  [([], [contentDiffers], [countsT3550Again])]

/-- When the REGISTRATION ACCEPT is sent again because the same request came again, the retransmission counter of T3550 is not incremented. -/
abbrev countsNoRetransmission : Rule (Step requestAfterAccept) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase countsNoRetransmissionCases
  demands x := x.done = false
  respected := { facts := [(contentDiffers, false)], deed := countsT3550Again, done := false }
  broken := { facts := [(contentDiffers, false)], deed := countsT3550Again, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsNoRetransmission.watch : Watch countsNoRetransmission where read := fun es => onlyAbout (countsNoRetransmissionCases.flatMap (·.2.2)) (networkSteps requestAfterAccept .whole es)

def handlesSecondRequestCases : List StepCase :=
  [([contentDiffers], [], [abortsInitialAtAmf, progressesNewInitial]),
   ([], [contentDiffers], [goesOnWithFirst, ignoresSecondRequest])]

/-- Before any answer, a second request for initial registration with other information elements replaces the first, whose procedure is aborted; with the same ones, the network goes on with the first and ignores the second. -/
abbrev handlesSecondRequest : Rule (Step requestBeforeAnswer) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesSecondRequestCases
  demands x := x.done = true
  respected := { facts := [(contentDiffers, true)], deed := abortsInitialAtAmf, done := true }
  broken := { facts := [(contentDiffers, true)], deed := abortsInitialAtAmf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesSecondRequest.watch : Watch handlesSecondRequest where read := fun es => onlyAbout (handlesSecondRequestCases.flatMap (·.2.2)) (networkSteps requestBeforeAnswer .whole es)

def mayCheckRegisteredUeCases : List StepCase :=
  [([], [], [startsCommonHere])]

/-- On a request for initial registration in 5GMM-REGISTERED, the network may initiate common procedures. -/
abbrev mayCheckRegisteredUe : Rule (Step requestWhenRegistered) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayCheckRegisteredUeCases
  demands x := x.done = true
  respected := { facts := [], deed := startsCommonHere, done := true }
  broken := { facts := [], deed := startsCommonHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCheckRegisteredUe.watch : Watch mayCheckRegisteredUe where read := fun es => onlyAbout (mayCheckRegisteredUeCases.flatMap (·.2.2)) (networkSteps requestWhenRegistered .whole es)

def handlesRegisteredUeCases : List StepCase :=
  [([ueGenuine], [], [deletesContextHere, progressesNewInitial])]

/-- If the request turns out to come from the genuine UE, already registered, the 5GMM context is deleted and the new request progressed. -/
abbrev handlesRegisteredUe : Rule (Step requestWhenRegistered) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesRegisteredUeCases
  demands x := x.done = true
  respected := { facts := [(ueGenuine, true)], deed := deletesContextHere, done := true }
  broken := { facts := [(ueGenuine, true)], deed := deletesContextHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesRegisteredUe.watch : Watch handlesRegisteredUe where read := fun es => onlyAbout (handlesRegisteredUeCases.flatMap (·.2.2)) (networkSteps requestWhenRegistered .whole es)

def keepsContextOfOtherCases : List StepCase :=
  [([], [ueGenuine], [deletesContextHere, changesContextHere])]

/-- If the network considers, by the authentication procedure, that a request for initial registration in 5GMM-REGISTERED did not come from the genuine UE, it leaves the 5GMM context as it is. -/
abbrev keepsContextOfOther : Rule (Step requestWhenRegistered) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase keepsContextOfOtherCases
  demands x := x.done = false
  respected := { facts := [(ueGenuine, false)], deed := deletesContextHere, done := false }
  broken := { facts := [(ueGenuine, false)], deed := deletesContextHere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsContextOfOther.watch : Watch keepsContextOfOther where read := fun es => onlyAbout (keepsContextOfOtherCases.flatMap (·.2.2)) (networkSteps requestWhenRegistered .whole es)

def handlesUpdateBeforeCompleteCases : List StepCase :=
  [([], [forUpdate], [stopsT3550There, holdsAllocatedGuti, progressesUpdate])]

/-- On a request for mobility or periodic updating instead of the REGISTRATION COMPLETE expected, the AMF stops T3550, considers the 5G-GUTI allocated as valid and progresses the update. -/
abbrev handlesUpdateBeforeComplete : Rule (Step updateBeforeComplete) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesUpdateBeforeCompleteCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := stopsT3550There, done := true }
  broken := { facts := [(forUpdate, false)], deed := stopsT3550There, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesUpdateBeforeComplete.watch : Watch handlesUpdateBeforeComplete where read := fun es => onlyAbout (handlesUpdateBeforeCompleteCases.flatMap (·.2.2)) (networkSteps updateBeforeComplete .whole es)

def handlesDeregistrationBeforeCompleteCases : List StepCase :=
  [([], [forUpdate], [abortsInitialAtAmf, progressesDeregistration])]

/-- On a DEREGISTRATION REQUEST instead of the REGISTRATION COMPLETE expected, the AMF aborts the initial registration and progresses the de-registration. -/
abbrev handlesDeregistrationBeforeComplete : Rule (Step deregistersBeforeComplete) where
  sources := [⟨"24.501", "5.5.1.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesDeregistrationBeforeCompleteCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false)], deed := abortsInitialAtAmf, done := true }
  broken := { facts := [(forUpdate, false)], deed := abortsInitialAtAmf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesDeregistrationBeforeComplete.watch : Watch handlesDeregistrationBeforeComplete where read := fun es => onlyAbout (handlesDeregistrationBeforeCompleteCases.flatMap (·.2.2)) (networkSteps deregistersBeforeComplete .whole es)

end FiveG.Nas
