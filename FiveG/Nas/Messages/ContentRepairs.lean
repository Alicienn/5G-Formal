import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.Reading

/-! More demands on the contents of messages (24.501 8.2) -/
namespace FiveG.Nas

def composesRequestForPaths := genCause "the UE composes a REGISTRATION REQUEST, as far as path switching is concerned"
def composesMobilityUpdate := fact "composing the REGISTRATION REQUEST of a mobility registration update"
def wantsOldNon3gppKept := fact "asking the network to keep the user-plane resources of the old non-3GPP access during the switch to the new one"
def putsPathSwitching := genDeed "includes the Non-3GPP path switching information IE"
def composesAcceptForNumbers := genCause "the AMF composes a REGISTRATION ACCEPT, as far as emergency numbers are concerned"
def mustTellNon3gppNumbers := fact "in need of saying whether emergency numbers given over non-3GPP access serve for emergency calls that the UE detects"
def putsNon3gppPolicies := genDeed "includes the Non-3GPP NW policies IE"
def putsSorInComplete := genCause "the UE puts a SOR transparent container in its REGISTRATION COMPLETE"
def sorSaysReceived := genDeed "makes it the acknowledgement that the SOR transparent container of the REGISTRATION ACCEPT was received successfully"
def ueTellsSessionStatus := genCause "the UE fills the PDU session status IE of a SERVICE REQUEST for a PDU session"
def networkTellsSessionStatus := genCause "the AMF fills the PDU session status IE of a SERVICE ACCEPT or SERVICE REJECT for a PDU session"
def sessionActiveNowhere := fact "about a PDU session that is active in the node on no access"
def marksSessionActive := genDeed "indicates this PDU session as active"
def composesServiceRequest := genCause "the UE composes a SERVICE REQUEST, as far as its containers are concerned"
def requestIsInitial := fact "sending this SERVICE REQUEST as an initial NAS message"
def putsNasContainer := genDeed "includes the NAS message container IE"
def asksReleaseOrRejects := genCause "the UE composes a SERVICE REQUEST to have the NAS signalling connection released or to reject a paging"
def asksToRestrictPaging := fact "asking the network to restrict paging"
def composesReactivationCause := genCause "the AMF composes a SERVICE ACCEPT, as far as the PDU session reactivation result error cause is concerned"
def putsReactivationCause := genDeed "includes the PDU session reactivation result error cause IE"
def rejectsSliceByCommand := genCause "the AMF considers an S-NSSAI for the rejected NSSAI of a CONFIGURATION UPDATE COMMAND"
def sliceWasAllowed := fact "about an S-NSSAI that it sent to the UE before in the allowed NSSAI"
def sliceWasPending := fact "about an S-NSSAI that it sent to the UE before in the pending NSSAI"
def sliceWasPartlyAllowed := fact "about an S-NSSAI that it sent to the UE before in the partially allowed NSSAI"
def putsInRejected := genDeed "includes it in the Rejected NSSAI IE"
def putsInExtendedRejected := genDeed "includes it in the Extended rejected NSSAI IE"
def composesControlPlaneRequest := genCause "the UE composes a CONTROL PLANE SERVICE REQUEST, as far as the Additional information IE is concerned"
def containerIsLocation := fact "giving in the Payload container type IE the value location services message container"
def putsAdditionalInformation := genDeed "includes the Additional information IE"

def pathSwitchingOnlyThenCases : List StepCase :=
  [([], [composesMobilityUpdate], [putsPathSwitching]),
   ([], [wantsOldNon3gppKept], [putsPathSwitching])]

/-- The UE includes the Non-3GPP path switching information IE only in a mobility registration update, and only to have the old user-plane resources kept during the switch. -/
abbrev pathSwitchingOnlyThen : Rule (Step composesRequestForPaths) where
  sources := [⟨"24.501", "8.2.6.41"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pathSwitchingOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(composesMobilityUpdate, false)], deed := putsPathSwitching, done := false }
  broken := { facts := [(composesMobilityUpdate, false)], deed := putsPathSwitching, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSwitchingOnlyThen.watch : Watch pathSwitchingOnlyThen where read := fun es => onlyAbout (pathSwitchingOnlyThenCases.flatMap (·.2.2)) (ueSteps composesRequestForPaths .whole es)

def non3gppPoliciesWhenNeededCases : List StepCase :=
  [([mustTellNon3gppNumbers], [(over .non)], [putsNon3gppPolicies])]

/-- Except over non-3GPP access, the network that has to tell the UE whether emergency numbers received over non-3GPP access can be used for UE detected emergency calls includes the Non-3GPP NW policies IE. -/
abbrev non3gppPoliciesWhenNeeded : Rule (Step composesAcceptForNumbers) where
  sources := [⟨"24.501", "8.2.7.26"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase non3gppPoliciesWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(mustTellNon3gppNumbers, true), ((over .non), false)], deed := putsNon3gppPolicies, done := true }
  broken := { facts := [(mustTellNon3gppNumbers, true), ((over .non), false)], deed := putsNon3gppPolicies, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppPoliciesWhenNeeded.watch : Watch non3gppPoliciesWhenNeeded where read := fun es => onlyAbout (non3gppPoliciesWhenNeededCases.flatMap (·.2.2)) (networkSteps composesAcceptForNumbers .whole es)

def sorInCompleteAcknowledgesCases : List StepCase :=
  [([], [], [sorSaysReceived])]

/-- The SOR transparent container of a REGISTRATION COMPLETE serves for nothing but to acknowledge the one of the REGISTRATION ACCEPT. -/
abbrev sorInCompleteAcknowledges : Rule (Step putsSorInComplete) where
  sources := [⟨"24.501", "8.2.8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sorInCompleteAcknowledgesCases
  demands x := x.done = true
  respected := { facts := [], deed := sorSaysReceived, done := true }
  broken := { facts := [], deed := sorSaysReceived, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorInCompleteAcknowledges.watch : Watch sorInCompleteAcknowledges where read := fun es => onlyAbout (sorInCompleteAcknowledgesCases.flatMap (·.2.2)) (ueSteps putsSorInComplete .whole es)

def ueMarksNoInactiveSessionCases : List StepCase :=
  [([sessionActiveNowhere], [], [marksSessionActive])]

/-- The UE does not give as active a PDU session that is active on neither access. -/
abbrev ueMarksNoInactiveSession : Rule (Step ueTellsSessionStatus) where
  sources := [⟨"24.501", "8.2.16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMarksNoInactiveSessionCases
  demands x := x.done = false
  respected := { facts := [(sessionActiveNowhere, true)], deed := marksSessionActive, done := false }
  broken := { facts := [(sessionActiveNowhere, true)], deed := marksSessionActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMarksNoInactiveSession.watch : Watch ueMarksNoInactiveSession where read := fun es => onlyAbout (ueMarksNoInactiveSessionCases.flatMap (·.2.2)) (ueSteps ueTellsSessionStatus .whole es)

/-- The cases of `networkMarksNoInactiveSession`.
Differs: FiveG.Nas.ueMarksNoInactiveSessionCases, the other node fills the element. -/
def networkMarksNoInactiveSessionCases : List StepCase :=
  [([sessionActiveNowhere], [], [marksSessionActive])]

/-- The network does not give as active, in its answer, a PDU session that is active in it on neither access. -/
abbrev networkMarksNoInactiveSession : Rule (Step networkTellsSessionStatus) where
  sources := [⟨"24.501", "8.2.17.2"⟩, ⟨"24.501", "8.2.18.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkMarksNoInactiveSessionCases
  demands x := x.done = false
  respected := { facts := [(sessionActiveNowhere, true)], deed := marksSessionActive, done := false }
  broken := { facts := [(sessionActiveNowhere, true)], deed := marksSessionActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMarksNoInactiveSession.watch : Watch networkMarksNoInactiveSession where read := fun es => onlyAbout (networkMarksNoInactiveSessionCases.flatMap (·.2.2)) (networkSteps networkTellsSessionStatus .whole es)

def containerOnlyForNonCleartextCases : List StepCase :=
  [([], [needsNonCleartext], [putsNasContainer]),
   ([], [requestIsInitial], [putsNasContainer])]

/-- A SERVICE REQUEST has the NAS message container IE only if it is an initial NAS message with non-cleartext IEs to send. -/
abbrev containerOnlyForNonCleartext : Rule (Step composesServiceRequest) where
  sources := [⟨"24.501", "8.2.16.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase containerOnlyForNonCleartextCases
  demands x := x.done = false
  respected := { facts := [(needsNonCleartext, false)], deed := putsNasContainer, done := false }
  broken := { facts := [(needsNonCleartext, false)], deed := putsNasContainer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerOnlyForNonCleartext.watch : Watch containerOnlyForNonCleartext where read := fun es => onlyAbout (containerOnlyForNonCleartextCases.flatMap (·.2.2)) (ueSteps composesServiceRequest .whole es)

def restrictionOnlyWhenAskedCases : List StepCase :=
  [([], [asksToRestrictPaging], [givesPagingRestrictionIe])]

/-- Without a wish of the UE to have paging restricted, such a request has no Paging restriction IE. -/
abbrev restrictionOnlyWhenAsked : Rule (Step asksReleaseOrRejects) where
  sources := [⟨"24.501", "8.2.16.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restrictionOnlyWhenAskedCases
  demands x := x.done = false
  respected := { facts := [(asksToRestrictPaging, false)], deed := givesPagingRestrictionIe, done := false }
  broken := { facts := [(asksToRestrictPaging, false)], deed := givesPagingRestrictionIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionOnlyWhenAsked.watch : Watch restrictionOnlyWhenAsked where read := fun es => onlyAbout (restrictionOnlyWhenAskedCases.flatMap (·.2.2)) (ueSteps asksReleaseOrRejects .whole es)

def noCauseWhenAllRestoredCases : List StepCase :=
  [([], [someResourcesNotBack], [putsReactivationCause])]

/-- When the user-plane resources of every PDU session asked for could be re-established, the PDU session reactivation result error cause IE is left out. -/
abbrev noCauseWhenAllRestored : Rule (Step composesReactivationCause) where
  sources := [⟨"24.501", "8.2.17.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noCauseWhenAllRestoredCases
  demands x := x.done = false
  respected := { facts := [(someResourcesNotBack, false)], deed := putsReactivationCause, done := false }
  broken := { facts := [(someResourcesNotBack, false)], deed := putsReactivationCause, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCauseWhenAllRestored.watch : Watch noCauseWhenAllRestored where read := fun es => onlyAbout (noCauseWhenAllRestoredCases.flatMap (·.2.2)) (networkSteps composesReactivationCause .whole es)

def rejectsOnlyWhatWasSentCases : List StepCase :=
  [([], [sliceWasAllowed, sliceWasPending, sliceWasPartlyAllowed], [putsInRejected])]

/-- The Rejected NSSAI IE of a CONFIGURATION UPDATE COMMAND is for S-NSSAIs that the UE got before as allowed or pending. Left out: one that it got as partially allowed, of which this clause does not speak. -/
abbrev rejectsOnlyWhatWasSent : Rule (Step rejectsSliceByCommand) where
  sources := [⟨"24.501", "8.2.19.16"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsOnlyWhatWasSentCases
  demands x := x.done = false
  respected := { facts := [(sliceWasAllowed, false), (sliceWasPending, false), (sliceWasPartlyAllowed, false)], deed := putsInRejected, done := false }
  broken := { facts := [(sliceWasAllowed, false), (sliceWasPending, false), (sliceWasPartlyAllowed, false)], deed := putsInRejected, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsOnlyWhatWasSent.watch : Watch rejectsOnlyWhatWasSent where read := fun es => onlyAbout (rejectsOnlyWhatWasSentCases.flatMap (·.2.2)) (networkSteps rejectsSliceByCommand .whole es)

def extendedRejectsOnlyWhatWasSentCases : List StepCase :=
  [([], [sliceWasAllowed, sliceWasPending, sliceWasPartlyAllowed], [putsInExtendedRejected])]

/-- The Extended rejected NSSAI IE of this command never has an S-NSSAI that the UE did not get before as allowed or pending, with the same exception. -/
abbrev extendedRejectsOnlyWhatWasSent : Rule (Step rejectsSliceByCommand) where
  sources := [⟨"24.501", "8.2.19.26"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase extendedRejectsOnlyWhatWasSentCases
  demands x := x.done = false
  respected := { facts := [(sliceWasAllowed, false), (sliceWasPending, false), (sliceWasPartlyAllowed, false)], deed := putsInExtendedRejected, done := false }
  broken := { facts := [(sliceWasAllowed, false), (sliceWasPending, false), (sliceWasPartlyAllowed, false)], deed := putsInExtendedRejected, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedRejectsOnlyWhatWasSent.watch : Watch extendedRejectsOnlyWhatWasSent where read := fun es => onlyAbout (extendedRejectsOnlyWhatWasSentCases.flatMap (·.2.2)) (networkSteps rejectsSliceByCommand .whole es)

def additionalOnlyForLocationCases : List StepCase :=
  [([], [containerIsLocation], [putsAdditionalInformation])]

/-- Without a Payload container type IE that says location services message container, whether it says something else or is missing, the UE leaves the Additional information IE out. -/
abbrev additionalOnlyForLocation : Rule (Step composesControlPlaneRequest) where
  sources := [⟨"24.501", "8.2.30.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase additionalOnlyForLocationCases
  demands x := x.done = false
  respected := { facts := [(containerIsLocation, false)], deed := putsAdditionalInformation, done := false }
  broken := { facts := [(containerIsLocation, false)], deed := putsAdditionalInformation, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalOnlyForLocation.watch : Watch additionalOnlyForLocation where read := fun es => onlyAbout (additionalOnlyForLocationCases.flatMap (·.2.2)) (ueSteps composesControlPlaneRequest .whole es)

end FiveG.Nas
