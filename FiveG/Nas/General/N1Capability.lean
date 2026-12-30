import FiveG.Nas.General.Vocabulary

/-! Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG (24.501 4.9, 4.10) -/
namespace FiveG.Nas

def reenablesOnResetCases : List StepCase :=
  [([], [], [reenablesN1]),
   ([switchOffOrUsimGone], [], [reenablesSatellite])]

/-- Power off and on, USIM removal, or an update of the entry of the list of subscriber data of the SNPN re-enable the N1 mode capability; switch-off or USIM removal re-enable the satellite NG-RAN capability. -/
abbrev reenablesOnReset : Rule (Step ueResetsN1) where
  sources := [⟨"24.501", "4.9.1"⟩, ⟨"24.501", "4.9.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reenablesOnResetCases
  demands x := x.done = true
  respected := { facts := [], deed := reenablesN1, done := true }
  broken := { facts := [], deed := reenablesN1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reenablesOnReset.watch : Watch reenablesOnReset where read := fun es => onlyAbout (reenablesOnResetCases.flatMap (·.2.2)) (ueSteps ueResetsN1 .whole es)

def disablesOnlyInIdleCases : List StepCase :=
  [([], [idleMode3gpp], [disablesN1Gpp])]

/-- The UE disables its N1 mode capability for 3GPP access only in 5GMM-IDLE mode. -/
abbrev disablesOnlyInIdle : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disablesOnlyInIdleCases
  demands x := x.done = false
  respected := { facts := [(idleMode3gpp, false)], deed := disablesN1Gpp, done := false }
  broken := { facts := [(idleMode3gpp, false)], deed := disablesN1Gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesOnlyInIdle.watch : Watch disablesOnlyInIdle where read := fun es => onlyAbout (disablesOnlyInIdleCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def afterDisablingForPlmnCases : List StepCase :=
  [([forPlmnNotRedirect, epcCellFound], [], [picksEpcCell]),
   ([forPlmnNotRedirect], [epcCellFound, otherRatFound, nothingElse], [searchesPlmn])]

/-- Disabling for a PLMN other than by redirection, the UE should select an allowed E-UTRA cell connected to EPC of the registered or an equivalent PLMN, else search a PLMN when no other access technology is found. -/
abbrev afterDisablingForPlmn : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase afterDisablingForPlmnCases
  demands x := x.done = true
  respected := { facts := [(forPlmnNotRedirect, true), (epcCellFound, true)], deed := picksEpcCell, done := true }
  broken := { facts := [(forPlmnNotRedirect, true), (epcCellFound, true)], deed := picksEpcCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterDisablingForPlmn.watch : Watch afterDisablingForPlmn where read := fun es => onlyAbout (afterDisablingForPlmnCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def mayAfterDisablingForPlmnCases : List StepCase :=
  [([forPlmnNotRedirect], [epcCellFound], [picksOtherRat]),
   ([forPlmnNotRedirect, notByDeregistration], [epcCellFound, otherRatFound], [reenablesForSelection]),
   ([forPlmnNotRedirect, withoutRplmn], [], [selectsOtherRatOfPlmn]),
   ([forPlmnNotRedirect, nothingElse], [byImsVoice], [reenablesAndCamps]),
   ([forSnpn, notByDeregistration], [], [reenablesForSelection]),
   ([forSnpn], [otherSnpnFree], [reenablesAndCamps])]

/-- Then the UE may select another access technology, re-enable N1 for the PLMN or SNPN selection unless it disabled it by its own de-registration, select another RAT of a chosen PLMN without registered PLMN, and, with nothing else available or no other SNPN, re-enable N1 and stay camped on NG-RAN. -/
abbrev mayAfterDisablingForPlmn : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAfterDisablingForPlmnCases
  demands x := x.done = true
  respected := { facts := [(forPlmnNotRedirect, true), (epcCellFound, false)], deed := picksOtherRat, done := true }
  broken := { facts := [(forPlmnNotRedirect, true), (epcCellFound, false)], deed := picksOtherRat, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAfterDisablingForPlmn.watch : Watch mayAfterDisablingForPlmn where read := fun es => onlyAbout (mayAfterDisablingForPlmnCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def lastResortForVoiceCases : List StepCase :=
  [([forPlmnNotRedirect, nothingElse, byImsVoice, euTraDisabled], [], [reenablesBoth]),
   ([forPlmnNotRedirect, nothingElse, byImsVoice], [supportsS1], [reenablesN1Stays])]

/-- With no other combination available after disabling for want of IMS voice, the UE re-enables N1 and E-UTRA if it disabled E-UTRA, or re-enables N1 and stays in NG-RAN if it does not support S1 mode. -/
abbrev lastResortForVoice : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lastResortForVoiceCases
  demands x := x.done = true
  respected := { facts := [(forPlmnNotRedirect, true), (nothingElse, true), (byImsVoice, true), (euTraDisabled, true)], deed := reenablesBoth, done := true }
  broken := { facts := [(forPlmnNotRedirect, true), (nothingElse, true), (byImsVoice, true), (euTraDisabled, true)], deed := reenablesBoth, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastResortForVoice.watch : Watch lastResortForVoice where read := fun es => onlyAbout (lastResortForVoiceCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def mayScanAfterReenablingCases : List StepCase :=
  [([forPlmnNotRedirect, nothingElse], [], [scansPeriodically])]

/-- Having re-enabled N1, the UE may scan periodically for another combination giving EPS or non-EPS services. -/
abbrev mayScanAfterReenabling : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayScanAfterReenablingCases
  demands x := x.done = true
  respected := { facts := [(forPlmnNotRedirect, true), (nothingElse, true)], deed := scansPeriodically, done := true }
  broken := { facts := [(forPlmnNotRedirect, true), (nothingElse, true)], deed := scansPeriodically, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayScanAfterReenabling.watch : Watch mayScanAfterReenabling where read := fun es => onlyAbout (mayScanAfterReenablingCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def afterDisablingForSnpnCases : List StepCase :=
  [([forSnpn, otherSnpnFree], [], [searchesSnpn])]

/-- Disabling for an SNPN, the UE should search and select an SNPN. -/
abbrev afterDisablingForSnpn : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase afterDisablingForSnpnCases
  demands x := x.done = true
  respected := { facts := [(forSnpn, true), (otherSnpnFree, true)], deed := searchesSnpn, done := true }
  broken := { facts := [(forSnpn, true), (otherSnpnFree, true)], deed := searchesSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterDisablingForSnpn.watch : Watch afterDisablingForSnpn where read := fun es => onlyAbout (afterDisablingForSnpnCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def afterRedirectCases : List StepCase :=
  [([forRedirect31], [epcCellUsable, noEpcCellAround], [searchesEpcCell]),
   ([forRedirect31, epcCellUsable], [], [selectsEpcCore])]

/-- Disabling on cause #31, in NB-N1 or WB-N1 mode, the UE should search a suitable cell connected to EPC unless the current one is connected to EPC with its CIoT optimizations, then select EPC by core network selection. -/
abbrev afterRedirect : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase afterRedirectCases
  demands x := x.done = true
  respected := { facts := [(forRedirect31, true), (epcCellUsable, false), (noEpcCellAround, false)], deed := searchesEpcCell, done := true }
  broken := { facts := [(forRedirect31, true), (epcCellUsable, false), (noEpcCellAround, false)], deed := searchesEpcCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterRedirect.watch : Watch afterRedirect where read := fun es => onlyAbout (afterRedirectCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def mayStayAfterRedirectCases : List StepCase :=
  [([forRedirect31, noEpcCellAround], [], [campsLimitedWithTimer])]

/-- Finding no suitable cell connected to EPC, it may stay on the cell connected to 5GCN with an implementation-specific timer in 5GMM-REGISTERED.LIMITED-SERVICE, and re-enable N1 at its expiry. -/
abbrev mayStayAfterRedirect : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStayAfterRedirectCases
  demands x := x.done = true
  respected := { facts := [(forRedirect31, true), (noEpcCellAround, true)], deed := campsLimitedWithTimer, done := true }
  broken := { facts := [(forRedirect31, true), (noEpcCellAround, true)], deed := campsLimitedWithTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStayAfterRedirect.watch : Watch mayStayAfterRedirect where read := fun es => onlyAbout (mayStayAfterRedirectCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def leavesConnectedFirstCases : List StepCase :=
  [([toSelectOtherRat, connectedAtDisabling, persistentSession], [], [waitsPersistentRelease, entersIdleBeforeRat]),
   ([toSelectOtherRat, connectedAtDisabling], [persistentSession], [releasesNasLocally, entersIdleBeforeRat])]

/-- In 5GMM-CONNECTED mode, the UE waits for the release of the radio bearer of a persistent PDU session, or releases its NAS signalling connection locally, and enters 5GMM-IDLE before selecting another access technology. -/
abbrev leavesConnectedFirst : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesConnectedFirstCases
  demands x := x.done = true
  respected := { facts := [(toSelectOtherRat, true), (connectedAtDisabling, true), (persistentSession, true)], deed := waitsPersistentRelease, done := true }
  broken := { facts := [(toSelectOtherRat, true), (connectedAtDisabling, true), (persistentSession, true)], deed := waitsPersistentRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesConnectedFirst.watch : Watch leavesConnectedFirst where read := fun es => onlyAbout (leavesConnectedFirstCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def noDeregistrationOnDisablingCases : List StepCase :=
  [([toSelectOtherRat], [], [deregistersBeforeRat])]

/-- Disabling N1 before selecting another access technology, the UE does not de-register. -/
abbrev noDeregistrationOnDisabling : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noDeregistrationOnDisablingCases
  demands x := x.done = false
  respected := { facts := [(toSelectOtherRat, true)], deed := deregistersBeforeRat, done := false }
  broken := { facts := [(toSelectOtherRat, true)], deed := deregistersBeforeRat, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDeregistrationOnDisabling.watch : Watch noDeregistrationOnDisabling where read := fun es => onlyAbout (noDeregistrationOnDisablingCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def memorizesDisabledNetworkCases : List StepCase :=
  [([], [], [memorizesN1Network])]

/-- The UE should memorize where it disabled N1 mode and use it in later selections. -/
abbrev memorizesDisabledNetwork : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase memorizesDisabledNetworkCases
  demands x := x.done = true
  respected := { facts := [], deed := memorizesN1Network, done := true }
  broken := { facts := [], deed := memorizesN1Network, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memorizesDisabledNetwork.watch : Watch memorizesDisabledNetwork where read := fun es => onlyAbout (memorizesDisabledNetworkCases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def mayTimeN1Cases : List StepCase :=
  [([], [], [startsN1Timer])]

/-- The UE may start a timer for enabling N1 mode again. -/
abbrev mayTimeN1 : Rule (Step ueDisablesN1Gpp) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTimeN1Cases
  demands x := x.done = true
  respected := { facts := [], deed := startsN1Timer, done := true }
  broken := { facts := [], deed := startsN1Timer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTimeN1.watch : Watch mayTimeN1 where read := fun es => onlyAbout (mayTimeN1Cases.flatMap (·.2.2)) (ueSteps ueDisablesN1Gpp .whole es)

def staysInEpcCases : List StepCase :=
  [([], [], [disablesN1Gpp, n1BitNotSupported, tellsAsN1Disabled])]

/-- To stay in E-UTRA connected to EPC, the UE in single-registration mode disables N1 mode for 3GPP access, signals it in the UE network capability IE, and tells the access stratum. -/
abbrev staysInEpc : Rule (Step ueStaysInEpc) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysInEpcCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1Gpp, done := true }
  broken := { facts := [], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInEpc.watch : Watch staysInEpc where read := fun es => onlyAbout (staysInEpcCases.flatMap (·.2.2)) (ueSteps ueStaysInEpc .whole es)

def reenablesAtSelectionCases : List StepCase :=
  [([], [byDeregistration, alreadyReenabled, byCase57], [reenablesN1])]

/-- PLMN or SNPN selection over 3GPP access re-enables N1 mode, unless it was disabled by the UE's own de-registration or the cases of 5.5.1.2.7 and 5.5.1.3.7, or is already re-enabled. -/
abbrev reenablesAtSelection : Rule (Step ueSelectsNetworkN1) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reenablesAtSelectionCases
  demands x := x.done = true
  respected := { facts := [(byDeregistration, false), (alreadyReenabled, false), (byCase57, false)], deed := reenablesN1, done := true }
  broken := { facts := [(byDeregistration, false), (alreadyReenabled, false), (byCase57, false)], deed := reenablesN1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reenablesAtSelection.watch : Watch reenablesAtSelection where read := fun es => onlyAbout (reenablesAtSelectionCases.flatMap (·.2.2)) (ueSteps ueSelectsNetworkN1 .whole es)

def reenablesWhenDataCentricCases : List StepCase :=
  [([n1OffForVoice], [], [reenablesN1]),
   ([non3gppOffForVoice], [], [reenablesN1Non3gpp]),
   ([satelliteOffForVoice], [], [reenablesSatellite])]

/-- Going from voice centric to data centric re-enables what was disabled for want of IMS voice: N1 mode for 3GPP or non-3GPP access, or the satellite NG-RAN capability. -/
abbrev reenablesWhenDataCentric : Rule (Step ueGoesDataCentric) where
  sources := [⟨"24.501", "4.9.2"⟩, ⟨"24.501", "4.9.3"⟩, ⟨"24.501", "4.9.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reenablesWhenDataCentricCases
  demands x := x.done = true
  respected := { facts := [(n1OffForVoice, true)], deed := reenablesN1, done := true }
  broken := { facts := [(n1OffForVoice, true)], deed := reenablesN1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reenablesWhenDataCentric.watch : Watch reenablesWhenDataCentric where read := fun es => onlyAbout (reenablesWhenDataCentricCases.flatMap (·.2.2)) (ueSteps ueGoesDataCentric .whole es)

def disablesOnUpperRequestCases : List StepCase :=
  [([], [], [disablesN1Gpp])]

/-- The UE disables N1 mode for 3GPP access when the upper layers ask. -/
abbrev disablesOnUpperRequest : Rule (Step ueUpperAsksDisable) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disablesOnUpperRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1Gpp, done := true }
  broken := { facts := [], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesOnUpperRequest.watch : Watch disablesOnUpperRequest where read := fun es => onlyAbout (disablesOnUpperRequestCases.flatMap (·.2.2)) (ueSteps ueUpperAsksDisable .whole es)

def enablesToReregisterCases : List StepCase :=
  [([], [], [enablesN1Gpp])]

/-- After disabling N1 mode by its own de-registration in single-registration mode, the UE enables it again when the upper layers ask to re-register or it leaves an unavailability period. -/
abbrev enablesToReregister : Rule (Step ueWantsBackIn5gs) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase enablesToReregisterCases
  demands x := x.done = true
  respected := { facts := [], deed := enablesN1Gpp, done := true }
  broken := { facts := [], deed := enablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enablesToReregister.watch : Watch enablesToReregister where read := fun es => onlyAbout (enablesToReregisterCases.flatMap (·.2.2)) (ueSteps ueWantsBackIn5gs .whole es)

def onN1TimerExpiryCases : List StepCase :=
  [([iuOrGbIdle], [], [enablesN1Gpp]),
   ([s1Idle], [], [enablesN1Gpp]),
   ([rrOrS1Connected], [], [delaysEnablingN1])]

/-- At expiry of that timer, the UE should enable N1 mode when idle in Iu, A/Gb or S1 mode, and delay it while an RR or S1 NAS signalling connection exists. -/
abbrev onN1TimerExpiry : Rule (Step ueN1TimerExpires) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase onN1TimerExpiryCases
  demands x := x.done = true
  respected := { facts := [(iuOrGbIdle, true)], deed := enablesN1Gpp, done := true }
  broken := { facts := [(iuOrGbIdle, true)], deed := enablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onN1TimerExpiry.watch : Watch onN1TimerExpiry where read := fun es => onlyAbout (onN1TimerExpiryCases.flatMap (·.2.2)) (ueSteps ueN1TimerExpires .whole es)

def mayAbortPsOnExpiryCases : List StepCase :=
  [([iuPsNoRr], [], [abortsPsBeforeEnabling])]

/-- In Iu mode with a PS signalling connection and no RR connection, it may abort the PS signalling connection first. -/
abbrev mayAbortPsOnExpiry : Rule (Step ueN1TimerExpires) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAbortPsOnExpiryCases
  demands x := x.done = true
  respected := { facts := [(iuPsNoRr, true)], deed := abortsPsBeforeEnabling, done := true }
  broken := { facts := [(iuPsNoRr, true)], deed := abortsPsBeforeEnabling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAbortPsOnExpiry.watch : Watch mayAbortPsOnExpiry where read := fun es => onlyAbout (mayAbortPsOnExpiryCases.flatMap (·.2.2)) (ueSteps ueN1TimerExpires .whole es)

def forgetsOnEnablingCases : List StepCase :=
  [([], [], [forgetsN1Network])]

/-- Enabling N1 mode removes the network from the memorized ones. -/
abbrev forgetsOnEnabling : Rule (Step ueEnablesN1) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgetsOnEnablingCases
  demands x := x.done = true
  respected := { facts := [], deed := forgetsN1Network, done := true }
  broken := { facts := [], deed := forgetsN1Network, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsOnEnabling.watch : Watch forgetsOnEnabling where read := fun es => onlyAbout (forgetsOnEnablingCases.flatMap (·.2.2)) (ueSteps ueEnablesN1 .whole es)

def mayReenableForSliceCases : List StepCase :=
  [([], [], [reenablesForSlice])]

/-- When T3526 expires where N1 was disabled for want of slices, the UE may re-enable N1 there and register with the S-NSSAI. -/
abbrev mayReenableForSlice : Rule (Step ueSliceBackAfterN1Off) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReenableForSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := reenablesForSlice, done := true }
  broken := { facts := [], deed := reenablesForSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReenableForSlice.watch : Watch mayReenableForSlice where read := fun es => onlyAbout (mayReenableForSliceCases.flatMap (·.2.2)) (ueSteps ueSliceBackAfterN1Off .whole es)

def cleansAfterSliceReenableCases : List StepCase :=
  [([tnsuRuns], [], [stopsTnsu]),
   ([], [], [forgetsNoSliceNetwork])]

/-- Then it stops TNSU and forgets the network as disabled for want of slices. -/
abbrev cleansAfterSliceReenable : Rule (Step ueReenablesForSlice) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase cleansAfterSliceReenableCases
  demands x := x.done = true
  respected := { facts := [(tnsuRuns, true)], deed := stopsTnsu, done := true }
  broken := { facts := [(tnsuRuns, true)], deed := stopsTnsu, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cleansAfterSliceReenable.watch : Watch cleansAfterSliceReenable where read := fun es => onlyAbout (cleansAfterSliceReenableCases.flatMap (·.2.2)) (ueSteps ueReenablesForSlice .whole es)

def mayDisableForSlicesCases : List StepCase :=
  [([], [], [disablesN1ForSlices]),
   ([], [], [disablesN1Non3gppForSlices])]

/-- Without network slice for the current network, the UE may disable N1 mode for it over 3GPP or non-3GPP access. -/
abbrev mayDisableForSlices : Rule (Step ueHasNoSlice) where
  sources := [⟨"24.501", "4.9.2"⟩, ⟨"24.501", "4.9.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDisableForSlicesCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1ForSlices, done := true }
  broken := { facts := [], deed := disablesN1ForSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDisableForSlices.watch : Watch mayDisableForSlices where read := fun es => onlyAbout (mayDisableForSlicesCases.flatMap (·.2.2)) (ueSteps ueHasNoSlice .whole es)

def memorizesNoSliceCases : List StepCase :=
  [([], [], [memorizesNoSliceNetwork])]

/-- The UE should memorize the network where it disabled N1 for want of slices. -/
abbrev memorizesNoSlice : Rule (Step ueDisabledForSlices) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase memorizesNoSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := memorizesNoSliceNetwork, done := true }
  broken := { facts := [], deed := memorizesNoSliceNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memorizesNoSlice.watch : Watch memorizesNoSlice where read := fun es => onlyAbout (memorizesNoSliceCases.flatMap (·.2.2)) (ueSteps ueDisabledForSlices .whole es)

def mayStartTnsuCases : List StepCase :=
  [([], [], [startsTnsu])]

/-- It may start TNSU. -/
abbrev mayStartTnsu : Rule (Step ueDisabledForSlices) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStartTnsuCases
  demands x := x.done = true
  respected := { facts := [], deed := startsTnsu, done := true }
  broken := { facts := [], deed := startsTnsu, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartTnsu.watch : Watch mayStartTnsu where read := fun es => onlyAbout (mayStartTnsuCases.flatMap (·.2.2)) (ueSteps ueDisabledForSlices .whole es)

def forgetsNoSliceMemoryCases : List StepCase :=
  [([], [], [forgetsNoSliceNetwork])]

/-- TNSU expiry, or a change of the network slicing subscription, should make the UE forget these networks. -/
abbrev forgetsNoSliceMemory : Rule (Step ueNoSliceMemoryEnds) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase forgetsNoSliceMemoryCases
  demands x := x.done = true
  respected := { facts := [], deed := forgetsNoSliceNetwork, done := true }
  broken := { facts := [], deed := forgetsNoSliceNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsNoSliceMemory.watch : Watch forgetsNoSliceMemory where read := fun es => onlyAbout (forgetsNoSliceMemoryCases.flatMap (·.2.2)) (ueSteps ueNoSliceMemoryEnds .whole es)

def mayEnableOnEpsSliceCases : List StepCase :=
  [([n1OffForSlices], [], [enablesN1ForPlmnId])]

/-- An EPS default bearer with an S-NSSAI and PLMN ID lets the UE forget that PLMN and enable N1 mode for it. -/
abbrev mayEnableOnEpsSlice : Rule (Step ueGetsEpsSliceBearer) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayEnableOnEpsSliceCases
  demands x := x.done = true
  respected := { facts := [(n1OffForSlices, true)], deed := enablesN1ForPlmnId, done := true }
  broken := { facts := [(n1OffForSlices, true)], deed := enablesN1ForPlmnId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEnableOnEpsSlice.watch : Watch mayEnableOnEpsSlice where read := fun es => onlyAbout (mayEnableOnEpsSliceCases.flatMap (·.2.2)) (ueSteps ueGetsEpsSliceBearer .whole es)

def stopsTnsuOnEpsSliceCases : List StepCase :=
  [([n1OffForSlices, tnsuRuns], [], [stopsTnsu])]

/-- It stops TNSU. -/
abbrev stopsTnsuOnEpsSlice : Rule (Step ueGetsEpsSliceBearer) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsTnsuOnEpsSliceCases
  demands x := x.done = true
  respected := { facts := [(n1OffForSlices, true), (tnsuRuns, true)], deed := stopsTnsu, done := true }
  broken := { facts := [(n1OffForSlices, true), (tnsuRuns, true)], deed := stopsTnsu, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsTnsuOnEpsSlice.watch : Watch stopsTnsuOnEpsSlice where read := fun es => onlyAbout (stopsTnsuOnEpsSliceCases.flatMap (·.2.2)) (ueSteps ueGetsEpsSliceBearer .whole es)

def mayEnableForEmergencyCases : List StepCase :=
  [([], [], [enablesN1ForEmergency])]

/-- For an emergency PDU session where N1 was disabled after five registration attempts, the UE may enable N1 mode. -/
abbrev mayEnableForEmergency : Rule (Step ueEmergencyWhereN1Off) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayEnableForEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := enablesN1ForEmergency, done := true }
  broken := { facts := [], deed := enablesN1ForEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEnableForEmergency.watch : Watch mayEnableForEmergency where read := fun es => onlyAbout (mayEnableForEmergencyCases.flatMap (·.2.2)) (ueSteps ueEmergencyWhereN1Off .whole es)

def mayReenableLocalizedCases : List StepCase :=
  [([], [disabledBy27], [reenablesForLocalized])]

/-- When the validity of a localized-services SNPN or GIN becomes met, the UE may re-enable N1 mode for that SNPN; after cause #27 it need not. -/
abbrev mayReenableLocalized : Rule (Step ueLocalizedSnpnValid) where
  sources := [⟨"24.501", "4.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReenableLocalizedCases
  demands x := x.done = true
  respected := { facts := [(disabledBy27, false)], deed := reenablesForLocalized, done := true }
  broken := { facts := [(disabledBy27, false)], deed := reenablesForLocalized, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReenableLocalized.watch : Watch mayReenableLocalized where read := fun es => onlyAbout (mayReenableLocalizedCases.flatMap (·.2.2)) (ueSteps ueLocalizedSnpnValid .whole es)

def quietWhenNon3gppOffCases : List StepCase :=
  [([non3gppN1Off], [], [nasOverNon3gppN1]),
   ([staysNon3gppEpc], [], [movesPdnToN3gpp5gc])]

/-- With N1 mode for non-3GPP access disabled, the UE starts no 5GS NAS procedure there; staying in non-3GPP access connected to EPC in single-registration mode, it moves no PDN connection to a non-3GPP network connected to 5GCN. -/
abbrev quietWhenNon3gppOff : Rule (Step ueNon3gppN1) where
  sources := [⟨"24.501", "4.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase quietWhenNon3gppOffCases
  demands x := x.done = false
  respected := { facts := [(non3gppN1Off, true)], deed := nasOverNon3gppN1, done := false }
  broken := { facts := [(non3gppN1Off, true)], deed := nasOverNon3gppN1, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quietWhenNon3gppOff.watch : Watch quietWhenNon3gppOff where read := fun es => onlyAbout (quietWhenNon3gppOffCases.flatMap (·.2.2)) (ueSteps ueNon3gppN1 .whole es)

def reenablesNon3gppOnNewNetworkCases : List StepCase :=
  [([], [], [reenablesN1Non3gpp])]

/-- A new PLMN or SNPN over non-3GPP access re-enables N1 mode there. -/
abbrev reenablesNon3gppOnNewNetwork : Rule (Step ueNewNon3gppNetwork) where
  sources := [⟨"24.501", "4.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reenablesNon3gppOnNewNetworkCases
  demands x := x.done = true
  respected := { facts := [], deed := reenablesN1Non3gpp, done := true }
  broken := { facts := [], deed := reenablesN1Non3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reenablesNon3gppOnNewNetwork.watch : Watch reenablesNon3gppOnNewNetwork where read := fun es => onlyAbout (reenablesNon3gppOnNewNetworkCases.flatMap (·.2.2)) (ueSteps ueNewNon3gppNetwork .whole es)

def mayTimeNon3gppCases : List StepCase :=
  [([], [], [startsNon3gppTimer])]

/-- The UE may start a timer for re-enabling N1 mode for non-3GPP access. -/
abbrev mayTimeNon3gpp : Rule (Step ueDisablesNon3gpp) where
  sources := [⟨"24.501", "4.9.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTimeNon3gppCases
  demands x := x.done = true
  respected := { facts := [], deed := startsNon3gppTimer, done := true }
  broken := { facts := [], deed := startsNon3gppTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTimeNon3gpp.watch : Watch mayTimeNon3gpp where read := fun es => onlyAbout (mayTimeNon3gppCases.flatMap (·.2.2)) (ueSteps ueDisablesNon3gpp .whole es)

/-- The cases of `onNon3gppTimerExpiry`.
Differs: FiveG.Nas.reenablesNon3gppOnNewNetworkCases, the same deed at another moment, the expiry of the UE's own timer -/
def onNon3gppTimerExpiryCases : List StepCase :=
  [([], [], [reenablesN1Non3gpp])]

/-- At its expiry the UE should re-enable it. -/
abbrev onNon3gppTimerExpiry : Rule (Step ueNon3gppTimerExpires) where
  sources := [⟨"24.501", "4.9.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase onNon3gppTimerExpiryCases
  demands x := x.done = true
  respected := { facts := [], deed := reenablesN1Non3gpp, done := true }
  broken := { facts := [], deed := reenablesN1Non3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onNon3gppTimerExpiry.watch : Watch onNon3gppTimerExpiry where read := fun es => onlyAbout (onNon3gppTimerExpiryCases.flatMap (·.2.2)) (ueSteps ueNon3gppTimerExpires .whole es)

def disablesSatelliteProperlyCases : List StepCase :=
  [([], [], [memorizesSatellitePlmn])]

/-- Disabling the satellite NG-RAN capability, the UE memorizes the PLMN and uses it in later selections. -/
abbrev disablesSatelliteProperly : Rule (Step ueDisablesSatellite) where
  sources := [⟨"24.501", "4.9.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase disablesSatelliteProperlyCases
  demands x := x.done = true
  respected := { facts := [], deed := memorizesSatellitePlmn, done := true }
  broken := { facts := [], deed := memorizesSatellitePlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesSatelliteProperly.watch : Watch disablesSatelliteProperly where read := fun es => onlyAbout (disablesSatelliteProperlyCases.flatMap (·.2.2)) (ueSteps ueDisablesSatellite .whole es)

def satelliteOnlyInIdleCases : List StepCase :=
  [([], [idleMode3gpp], [disablesSatellite])]

/-- The satellite NG-RAN capability is disabled only in 5GMM-IDLE mode. -/
abbrev satelliteOnlyInIdle : Rule (Step ueDisablesSatellite) where
  sources := [⟨"24.501", "4.9.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase satelliteOnlyInIdleCases
  demands x := x.done = false
  respected := { facts := [(idleMode3gpp, false)], deed := disablesSatellite, done := false }
  broken := { facts := [(idleMode3gpp, false)], deed := disablesSatellite, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteOnlyInIdle.watch : Watch satelliteOnlyInIdle where read := fun es => onlyAbout (satelliteOnlyInIdleCases.flatMap (·.2.2)) (ueSteps ueDisablesSatellite .whole es)

def mayWithSatelliteCases : List StepCase :=
  [([], [], [disablesNtn]),
   ([], [], [startsSatelliteTimer])]

/-- It may disable its NR NTN access capability and start a timer for enabling the capability. -/
abbrev mayWithSatellite : Rule (Step ueDisablesSatellite) where
  sources := [⟨"24.501", "4.9.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayWithSatelliteCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesNtn, done := true }
  broken := { facts := [], deed := disablesNtn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayWithSatellite.watch : Watch mayWithSatellite where read := fun es => onlyAbout (mayWithSatelliteCases.flatMap (·.2.2)) (ueSteps ueDisablesSatellite .whole es)

def onSatelliteTimerExpiryCases : List StepCase :=
  [([idleAtExpiry], [], [enablesSatellite]),
   ([], [idleAtExpiry], [delaysSatellite])]

/-- At expiry the UE should enable it when idle, and delay it until the NAS signalling connection is released when connected. -/
abbrev onSatelliteTimerExpiry : Rule (Step ueSatelliteTimerExpires) where
  sources := [⟨"24.501", "4.9.4"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase onSatelliteTimerExpiryCases
  demands x := x.done = true
  respected := { facts := [(idleAtExpiry, true)], deed := enablesSatellite, done := true }
  broken := { facts := [(idleAtExpiry, true)], deed := enablesSatellite, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onSatelliteTimerExpiry.watch : Watch onSatelliteTimerExpiry where read := fun es => onlyAbout (onSatelliteTimerExpiryCases.flatMap (·.2.2)) (ueSteps ueSatelliteTimerExpires .whole es)

def forgetsSatellitePlmnOnEnableCases : List StepCase :=
  [([], [], [forgetsSatellitePlmn])]

/-- Enabling it removes the PLMN from the memorized ones. -/
abbrev forgetsSatellitePlmnOnEnable : Rule (Step ueEnablesSatellite) where
  sources := [⟨"24.501", "4.9.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgetsSatellitePlmnOnEnableCases
  demands x := x.done = true
  respected := { facts := [], deed := forgetsSatellitePlmn, done := true }
  broken := { facts := [], deed := forgetsSatellitePlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsSatellitePlmnOnEnable.watch : Watch forgetsSatellitePlmnOnEnable where read := fun es => onlyAbout (forgetsSatellitePlmnOnEnableCases.flatMap (·.2.2)) (ueSteps ueEnablesSatellite .whole es)

def epdgInterworkingCases : List StepCase :=
  [([], [], [followsSingleOrDual])]

/-- With an ePDG connected to EPC, the UE follows 4.8.2.3 or 4.8.3 at its choice. -/
abbrev epdgInterworking : Rule (Step ueToEpdg) where
  sources := [⟨"24.501", "4.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgInterworkingCases
  demands x := x.done = true
  respected := { facts := [], deed := followsSingleOrDual, done := true }
  broken := { facts := [], deed := followsSingleOrDual, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgInterworking.watch : Watch epdgInterworking where read := fun es => onlyAbout (epdgInterworkingCases.flatMap (·.2.2)) (ueSteps ueToEpdg .whole es)

def noTransferToEpdgCases : List StepCase :=
  [([ethOrUnstructured], [], [movesToEpdg]),
   ([ssc2or3], [], [movesToEpdg])]

/-- The UE does not try to move to the ePDG PDU sessions of type Ethernet or Unstructured, or of SSC mode 2 or 3. -/
abbrev noTransferToEpdg : Rule (Step ueToEpdg) where
  sources := [⟨"24.501", "4.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTransferToEpdgCases
  demands x := x.done = false
  respected := { facts := [(ethOrUnstructured, true)], deed := movesToEpdg, done := false }
  broken := { facts := [(ethOrUnstructured, true)], deed := movesToEpdg, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTransferToEpdg.watch : Watch noTransferToEpdg where read := fun es => onlyAbout (noTransferToEpdgCases.flatMap (·.2.2)) (ueSteps ueToEpdg .whole es)

end FiveG.Nas
