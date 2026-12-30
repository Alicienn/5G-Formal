import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.ModificationAccepted
import FiveG.Nas.Session.Release
import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.Session.UeRelease
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem releaseCollisionAtUe_or_replacesStoredQos : Apart releaseCollisionAtUe replacesStoredQos := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def releaseCollisionAtUe_with_reportYieldsToRelease : Agree releaseCollisionAtUe reportYieldsToRelease := ⟨{ facts := [(smMessageIs releaseCommandName, true), (releasingIt, true), (noPtiGiven, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnBoth, true), (reportingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := continues nwReleaseProc, done := true }, by decide +kernel⟩
theorem releaseCollisionAtUe_or_shouldCopySsc3Session : Apart releaseCollisionAtUe shouldCopySsc3Session := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_shouldKeepPti : Apart releaseCollisionAtUe shouldKeepPti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_shouldReestablishAfterRelease : Apart releaseCollisionAtUe shouldReestablishAfterRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_shouldReestablishSsc3 : Apart releaseCollisionAtUe shouldReestablishSsc3 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_ssc3SliceOfNewSession : Apart releaseCollisionAtUe ssc3SliceOfNewSession := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_startsSliceTimerAtRelease : Apart releaseCollisionAtUe startsSliceTimerAtRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_stopsBackOffOnCommand : Apart releaseCollisionAtUe stopsBackOffOnCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_storesRateControlOfCommand : Apart releaseCollisionAtUe storesRateControlOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesAlternativeSlice : Apart releaseCollisionAtUe takesAlternativeSlice := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesAlwaysOnOfCommand : Apart releaseCollisionAtUe takesAlwaysOnOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesAuthBackOff : Apart releaseCollisionAtUe takesAuthBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesL4sIndication : Apart releaseCollisionAtUe takesL4sIndication := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesMbsDecision : Apart releaseCollisionAtUe takesMbsDecision := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesProtocolDescriptions : Apart releaseCollisionAtUe takesProtocolDescriptions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_takesReleaseBackOff : Apart releaseCollisionAtUe takesReleaseBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCollisionAtUe_or_updatesEbiAssociation : Apart releaseCollisionAtUe updatesEbiAssociation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_releasesAtCommand : Apart releaseCommandWinsOverModification releasesAtCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_releasesOnOtherAccessAnyway : Apart releaseCommandWinsOverModification releasesOnOtherAccessAnyway := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_replacesStoredQos : Apart releaseCommandWinsOverModification replacesStoredQos := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def releaseCommandWinsOverModification_with_reportYieldsToRelease : Agree releaseCommandWinsOverModification reportYieldsToRelease := ⟨{ facts := [(smMessageIs releaseCommandName, true), (modifyingOwnIt, true), (reportingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := continues nwReleaseProc, done := true }, by decide +kernel⟩
theorem releaseCommandWinsOverModification_or_shouldCopySsc3Session : Apart releaseCommandWinsOverModification shouldCopySsc3Session := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_shouldKeepPti : Apart releaseCommandWinsOverModification shouldKeepPti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_shouldReestablishAfterRelease : Apart releaseCommandWinsOverModification shouldReestablishAfterRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_shouldReestablishSsc3 : Apart releaseCommandWinsOverModification shouldReestablishSsc3 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_ssc3SliceOfNewSession : Apart releaseCommandWinsOverModification ssc3SliceOfNewSession := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_startsSliceTimerAtRelease : Apart releaseCommandWinsOverModification startsSliceTimerAtRelease := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_stopsBackOffOnCommand : Apart releaseCommandWinsOverModification stopsBackOffOnCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_storesRateControlOfCommand : Apart releaseCommandWinsOverModification storesRateControlOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesAlternativeSlice : Apart releaseCommandWinsOverModification takesAlternativeSlice := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesAlwaysOnOfCommand : Apart releaseCommandWinsOverModification takesAlwaysOnOfCommand := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesAuthBackOff : Apart releaseCommandWinsOverModification takesAuthBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesL4sIndication : Apart releaseCommandWinsOverModification takesL4sIndication := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesMbsDecision : Apart releaseCommandWinsOverModification takesMbsDecision := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesProtocolDescriptions : Apart releaseCommandWinsOverModification takesProtocolDescriptions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_takesReleaseBackOff : Apart releaseCommandWinsOverModification takesReleaseBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem releaseCommandWinsOverModification_or_updatesEbiAssociation : Apart releaseCommandWinsOverModification updatesEbiAssociation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem requestsQosHandling_or_rqosBitAfterS1 : Apart requestsQosHandling rqosBitAfterS1 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem requestsQosHandling_or_rqosBitAtRevocation : Apart requestsQosHandling rqosBitAtRevocation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem requestsQosHandling_or_sessionTypeFromStack : Apart requestsQosHandling sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem requestsQosHandling_or_urspReportsInModification : Apart requestsQosHandling urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retryTimerFor32And33_or_stopsTimerAt31 : Apart retryTimerFor32And33 stopsTimerAt31 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retryTimerFor32And33_or_takesCongestionBackOff : Apart retryTimerFor32And33 takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retryTimerFor32And33_or_takesRejectBackOff : Apart retryTimerFor32And33 takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def rqosBitAfterS1_with_rqosBitAtRevocation : Agree rqosBitAfterS1 rqosBitAtRevocation := ⟨{ facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (ipOrEthernet, true), (givesRqosNoSupport, true), (revokingRqos, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "RQoS", false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported", done := true }, by decide +kernel⟩
theorem rqosBitAfterS1_or_sessionTypeFromStack : Apart rqosBitAfterS1 sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rqosBitAfterS1_or_urspReportsInModification : Apart rqosBitAfterS1 urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rqosBitAtRevocation_or_sessionTypeFromStack : Apart rqosBitAtRevocation sessionTypeFromStack := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rqosBitAtRevocation_or_urspReportsInModification : Apart rqosBitAtRevocation urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
