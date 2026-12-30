import FiveG.Nas.Session.Vocabulary

/-! Local area data networks: where the LADN information holds, what the UE may do inside and outside the LADN service area, and what the AMF and the SMF do (24.501 6.2.6). -/
namespace FiveG.Nas

def ladnHoldsInItsAreaCases : List StepCase :=
  [([hasLadnArea, taiInLadnArea, taiOfRegistered], [], [considersInsideLadn]),
   ([hasLadnArea, taiInLadnArea, taiOfEquivalent], [snpnMode], [considersInsideLadn])]

/-- The UE takes itself as inside the LADN service area in a TAI of its LADN service area information that belongs to the registered PLMN or SNPN, or, out of SNPN access operation mode, to an equivalent PLMN listed there. -/
abbrev ladnHoldsInItsArea : Rule (Step locatesForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ladnHoldsInItsAreaCases
  demands x := x.done = true
  respected := { facts := [(hasLadnArea, true), (taiInLadnArea, true), (taiOfRegistered, true)], deed := considersInsideLadn, done := true }
  broken := { facts := [(hasLadnArea, true), (taiInLadnArea, true), (taiOfRegistered, true)], deed := considersInsideLadn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnHoldsInItsArea.watch : Watch ladnHoldsInItsArea where read := fun es => onlyAbout (ladnHoldsInItsAreaCases.flatMap (·.2.2)) (ueSteps locatesForLadn .whole es)

def ladnHoldsNowhereElseCases : List StepCase :=
  [([], [hasLadnArea], [considersInsideLadn]),
   ([hasLadnArea], [taiInLadnArea], [considersInsideLadn]),
   ([hasLadnArea, taiInLadnArea, snpnMode], [taiOfRegistered], [considersInsideLadn]),
   ([hasLadnArea, taiInLadnArea], [taiOfRegistered, taiOfEquivalent], [considersInsideLadn])]

/-- It does not take itself as inside, and so is outside, without LADN service area information for the DNN, in a TAI out of it, and in a TAI of no PLMN or SNPN where this information holds. -/
abbrev ladnHoldsNowhereElse : Rule (Step locatesForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ladnHoldsNowhereElseCases
  demands x := x.done = false
  respected := { facts := [(hasLadnArea, false)], deed := considersInsideLadn, done := false }
  broken := { facts := [(hasLadnArea, false)], deed := considersInsideLadn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnHoldsNowhereElse.watch : Watch ladnHoldsNowhereElse where read := fun es => onlyAbout (ladnHoldsNowhereElseCases.flatMap (·.2.2)) (ueSteps locatesForLadn .whole es)

def ladnDnnInEquivalentPlmnsCases : List StepCase :=
  [([inEquivalentPlmn], [], [treatsAsLadnDnn])]

/-- An LADN DNN received is an LADN DNN in the equivalent PLMNs too. -/
abbrev ladnDnnInEquivalentPlmns : Rule (Step locatesForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ladnDnnInEquivalentPlmnsCases
  demands x := x.done = true
  respected := { facts := [(inEquivalentPlmn, true)], deed := treatsAsLadnDnn, done := true }
  broken := { facts := [(inEquivalentPlmn, true)], deed := treatsAsLadnDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnDnnInEquivalentPlmns.watch : Watch ladnDnnInEquivalentPlmns where read := fun es => onlyAbout (ladnDnnInEquivalentPlmnsCases.flatMap (·.2.2)) (ueSteps locatesForLadn .whole es)

def equivalentTaisInRegistrationAreaCases : List StepCase :=
  [([], [], [taisInRegistrationArea])]

/-- The AMF that gives LADN service area information with TAIs of equivalent PLMNs puts these TAIs in the registration area of the UE. -/
abbrev equivalentTaisInRegistrationArea : Rule (Step givesLadnWithEquivalents) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase equivalentTaisInRegistrationAreaCases
  demands x := x.done = true
  respected := { facts := [], deed := taisInRegistrationArea, done := true }
  broken := { facts := [], deed := taisInRegistrationArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentTaisInRegistrationArea.watch : Watch equivalentTaisInRegistrationArea where read := fun es => onlyAbout (equivalentTaisInRegistrationAreaCases.flatMap (·.2.2)) (networkSteps givesLadnWithEquivalents .whole es)

def mayUseLadnInsideCases : List StepCase :=
  [([insideLadn, inSubstate registeredNormal], [outsideLadn], [initiates establishmentProc, initiates ueModificationProc, initiates serviceProcedure, initiates ciotTransportProc]),
   ([insideLadn, inSubstate registeredNormal, extendedLadnKnown], [outsideLadn], [establishmentWithLadnSlice])]

/-- Inside the LADN service area and in 5GMM-REGISTERED.NORMAL-SERVICE, the UE may establish a PDU session for LADN with the LADN DNN, also with an S-NSSAI of the LADN when it has the extended LADN information, modify it, re-establish its user-plane resources by a service request, or send CIoT user data over the control plane for it. -/
abbrev mayUseLadnInside : Rule (Step startsForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseLadnInsideCases
  demands x := x.done = true
  respected := { facts := [(insideLadn, true), (inSubstate registeredNormal, true), (outsideLadn, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(insideLadn, true), (inSubstate registeredNormal, true), (outsideLadn, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseLadnInside.watch : Watch mayUseLadnInside where read := fun es => onlyAbout (mayUseLadnInsideCases.flatMap (·.2.2)) (ueSteps startsForLadn .whole es)

def mayReleaseOutsideCases : List StepCase :=
  [([outsideLadn], [], [initiates ueReleaseProc]),
   ([outsideLadn, dataOffChange], [], [initiates ueModificationProc])]

/-- Outside it, the UE may release the PDU session for LADN, or modify it to give a change of its 3GPP PS data off UE status. -/
abbrev mayReleaseOutside : Rule (Step startsForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩, ⟨"24.501", "6.4.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseOutsideCases
  demands x := x.done = true
  respected := { facts := [(outsideLadn, true)], deed := initiates ueReleaseProc, done := true }
  broken := { facts := [(outsideLadn, true)], deed := initiates ueReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseOutside.watch : Watch mayReleaseOutside where read := fun es => onlyAbout (mayReleaseOutsideCases.flatMap (·.2.2)) (ueSteps startsForLadn .whole es)

def nothingElseOutsideCases : List StepCase :=
  [([outsideLadn], [], [initiates establishmentProc, establishmentWithLadnSlice, initiates serviceProcedure, initiates ciotTransportProc]),
   ([outsideLadn], [dataOffChange], [initiates ueModificationProc])]

/-- Outside it, the UE starts no other procedure for the PDU session for LADN. -/
abbrev nothingElseOutside : Rule (Step startsForLadn) where
  sources := [⟨"24.501", "6.2.6"⟩, ⟨"24.501", "6.4.2.2"⟩, ⟨"24.501", "6.4.2.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nothingElseOutsideCases
  demands x := x.done = false
  respected := { facts := [(outsideLadn, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(outsideLadn, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingElseOutside.watch : Watch nothingElseOutside where read := fun es => onlyAbout (nothingElseOutsideCases.flatMap (·.2.2)) (ueSteps startsForLadn .whole es)

def findsUeOutOfLadnCases : List StepCase :=
  [([dnnInLadn, outsideLadnOfInfo], [], [findsOutOfLadn]),
   ([dnnSliceInExtended, outsideLadnOfExtended], [], [findsOutOfLadn]),
   ([dnnInExtended, noSliceForLadn], [], [findsOutOfLadn]),
   ([dnnInExtended, sliceNotOfLadn], [], [findsOutOfLadn])]

/-- The AMF finds the UE out of the LADN service area when it is outside the area of the LADN information for the DNN, or of the extended LADN information for the DNN and S-NSSAI, and when the DNN is in the extended LADN information but the UE gave no S-NSSAI or one that is not of this LADN. -/
abbrev findsUeOutOfLadn : Rule (Step determinesLadnPresence) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase findsUeOutOfLadnCases
  demands x := x.done = true
  respected := { facts := [(dnnInLadn, true), (outsideLadnOfInfo, true)], deed := findsOutOfLadn, done := true }
  broken := { facts := [(dnnInLadn, true), (outsideLadnOfInfo, true)], deed := findsOutOfLadn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def findsUeOutOfLadn.watch : Watch findsUeOutOfLadn where read := fun es => onlyAbout (findsUeOutOfLadnCases.flatMap (·.2.2)) (networkSteps determinesLadnPresence .whole es)

def asksReleaseOutsideExtendedCases : List StepCase :=
  [([ueSupportsLadnPerSlice, sessionOutsideExtended, outsideLadnOfExtended], [], [asksSmfToRelease])]

/-- For a UE that supports LADN per DNN and S-NSSAI, with a PDU session of a DNN and S-NSSAI with an area configured in the extended LADN information but none for the session, the AMF that finds the UE out of this area has the SMF release the session, as 23.502 says. -/
abbrev asksReleaseOutsideExtended : Rule (Step determinesLadnPresence) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase asksReleaseOutsideExtendedCases
  demands x := x.done = true
  respected := { facts := [(ueSupportsLadnPerSlice, true), (sessionOutsideExtended, true), (outsideLadnOfExtended, true)], deed := asksSmfToRelease, done := true }
  broken := { facts := [(ueSupportsLadnPerSlice, true), (sessionOutsideExtended, true), (outsideLadnOfExtended, true)], deed := asksSmfToRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksReleaseOutsideExtended.watch : Watch asksReleaseOutsideExtended where read := fun es => onlyAbout (asksReleaseOutsideExtendedCases.flatMap (·.2.2)) (networkSteps determinesLadnPresence .whole es)

def asksReleaseOfRemovedAreaCases : List StepCase :=
  [([ueSupportsLadnPerSlice, ladnSession], [], [asksSmfToRelease])]

/-- When the LADN service area of the DNN and S-NSSAI of a PDU session for LADN leaves the extended LADN information of such a UE, the AMF has the SMF release the session. -/
abbrev asksReleaseOfRemovedArea : Rule (Step ladnAreaRemoved) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase asksReleaseOfRemovedAreaCases
  demands x := x.done = true
  respected := { facts := [(ueSupportsLadnPerSlice, true), (ladnSession, true)], deed := asksSmfToRelease, done := true }
  broken := { facts := [(ueSupportsLadnPerSlice, true), (ladnSession, true)], deed := asksSmfToRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksReleaseOfRemovedArea.watch : Watch asksReleaseOfRemovedArea where read := fun es => onlyAbout (asksReleaseOfRemovedAreaCases.flatMap (·.2.2)) (networkSteps ladnAreaRemoved .whole es)

def ladnPolicyWhenOutCases : List StepCase :=
  [([], [], [appliesLadnPolicy])]

/-- When the UE has left the LADN service area, the SMF releases the PDU session for LADN, or releases its user-plane resources and keeps it, by operator policy. -/
abbrev ladnPolicyWhenOut : Rule (Step ueLeftLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ladnPolicyWhenOutCases
  demands x := x.done = true
  respected := { facts := [], deed := appliesLadnPolicy, done := true }
  broken := { facts := [], deed := appliesLadnPolicy, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnPolicyWhenOut.watch : Watch ladnPolicyWhenOut where read := fun es => onlyAbout (ladnPolicyWhenOutCases.flatMap (·.2.2)) (networkSteps ueLeftLadn .whole es)

def noCiotToUeOutOfLadnCases : List StepCase :=
  [([knownOutOfLadn], [], [sendsCiotToUe])]

/-- While the UE is out of the area, the SMF does not start sending it CIoT user data over the control plane for the PDU session for LADN. -/
abbrev noCiotToUeOutOfLadn : Rule (Step hasDlCiot) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noCiotToUeOutOfLadnCases
  demands x := x.done = false
  respected := { facts := [(knownOutOfLadn, true)], deed := sendsCiotToUe, done := false }
  broken := { facts := [(knownOutOfLadn, true)], deed := sendsCiotToUe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCiotToUeOutOfLadn.watch : Watch noCiotToUeOutOfLadn where read := fun es => onlyAbout (noCiotToUeOutOfLadnCases.flatMap (·.2.2)) (networkSteps hasDlCiot .whole es)

def resumesWhenBackCases : List StepCase :=
  [([withinPeriod, userPlaneKept, dlDataPending], [], [reestablishesForLadn]),
   ([withinPeriod, userPlaneKept, dlCiotPending], [], [sendsCiotToUe])]

/-- When the UE comes back in time, as the operator's policy counts it, to a PDU session for LADN that was kept, the network re-establishes its user-plane resources for pending downlink user data, and the SMF sends pending downlink CIoT user data over the control plane. -/
abbrev resumesWhenBack : Rule (Step ueBackInLadn) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase resumesWhenBackCases
  demands x := x.done = true
  respected := { facts := [(withinPeriod, true), (userPlaneKept, true), (dlDataPending, true)], deed := reestablishesForLadn, done := true }
  broken := { facts := [(withinPeriod, true), (userPlaneKept, true), (dlDataPending, true)], deed := reestablishesForLadn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumesWhenBack.watch : Watch resumesWhenBack where read := fun es => onlyAbout (resumesWhenBackCases.flatMap (·.2.2)) (networkSteps ueBackInLadn .whole es)

def mayReleaseAfterPeriodCases : List StepCase :=
  [([userPlaneKept], [], [initiates nwReleaseProc])]

/-- If the UE has not come back after that time, the SMF may release the PDU session for LADN. -/
abbrev mayReleaseAfterPeriod : Rule (Step ladnPeriodOver) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayReleaseAfterPeriodCases
  demands x := x.done = true
  respected := { facts := [(userPlaneKept, true)], deed := initiates nwReleaseProc, done := true }
  broken := { facts := [(userPlaneKept, true)], deed := initiates nwReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseAfterPeriod.watch : Watch mayReleaseAfterPeriod where read := fun es => onlyAbout (mayReleaseAfterPeriodCases.flatMap (·.2.2)) (networkSteps ladnPeriodOver .whole es)

def deletesLadnWhenDeregisteredCases : List StepCase :=
  [([], [], [deletes ladnInformation, deletes extendedLadn])]

/-- Entering 5GMM-DEREGISTERED, the UE deletes the LADN information and the extended LADN information it has. -/
abbrev deletesLadnWhenDeregistered : Rule (Step movesToDeregistered) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesLadnWhenDeregisteredCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes ladnInformation, done := true }
  broken := { facts := [], deed := deletes ladnInformation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesLadnWhenDeregistered.watch : Watch deletesLadnWhenDeregistered where read := fun es => onlyAbout (deletesLadnWhenDeregisteredCases.flatMap (·.2.2)) (ueSteps movesToDeregistered .whole es)

def noLadnSessionToEpsInIdleCases : List StepCase :=
  [([emmIdle, ladnSession], [], [transfersToEps])]

/-- A change from N1 mode to S1 mode in EMM-IDLE mode moves no PDU session for LADN to EPS. -/
abbrev noLadnSessionToEpsInIdle : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noLadnSessionToEpsInIdleCases
  demands x := x.done = false
  respected := { facts := [(emmIdle, true), (ladnSession, true)], deed := transfersToEps, done := false }
  broken := { facts := [(emmIdle, true), (ladnSession, true)], deed := transfersToEps, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLadnSessionToEpsInIdle.watch : Watch noLadnSessionToEpsInIdle where read := fun es => onlyAbout (noLadnSessionToEpsInIdleCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

end FiveG.Nas
