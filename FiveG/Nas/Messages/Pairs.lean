import FiveG.Nas.Messages.UeContent
import FiveG.Nas.Messages.AmfContent
import FiveG.Nas.Messages.SessionContent
import FiveG.Nas.ConfigurationPairs

/-! Pairs of rules on what the messages of 24.501 8.2.6 to 8.2.9, 8.2.30, 8.2.35 and 8.3 contain that no known situation brings together: they never meet (`Apart`), because what one asks to be so the other asks not to be so or they are about different IEs, or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Nas

theorem requestInterworkingIes_or_requestSecurityIes : Apart requestInterworkingIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestSecurityIes_or_requestSessionIes : Apart requestSecurityIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestConnectionIes_or_requestSecurityIes : Apart requestConnectionIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestSecurityIes_or_requestUseIes : Apart requestSecurityIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestPayloadIes_or_requestSecurityIes : Apart requestPayloadIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestMayIes_or_requestSecurityIes : Apart requestMayIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestLeavesOut_or_requestSecurityIes : Apart requestLeavesOut requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestSecurityIes : Apart completeSorSupport requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestSecurityIes : Apart completeSorNoSupport requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestSecurityIes : Apart completeMaySor requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestSecurityIes : Apart establishmentRequestIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestSecurityIes : Apart modificationRequestIes requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestSecurityIes : Apart interfaceIdentifierOnlyWagf requestSecurityIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestSecurityIes : Apart controlPlaneRequestWhenUsing requestSecurityIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem requestInterworkingIes_or_requestSessionIes : Apart requestInterworkingIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestConnectionIes_or_requestInterworkingIes : Apart requestConnectionIes requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestInterworkingIes_or_requestUseIes : Apart requestInterworkingIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestInterworkingIes_or_requestPayloadIes : Apart requestInterworkingIes requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestInterworkingIes_or_requestMayIes : Apart requestInterworkingIes requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestInterworkingIes_or_requestLeavesOut : Apart requestInterworkingIes requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestInterworkingIes : Apart completeSorSupport requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestInterworkingIes : Apart completeSorNoSupport requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestInterworkingIes : Apart completeMaySor requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestInterworkingIes : Apart establishmentRequestIes requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestInterworkingIes : Apart modificationRequestIes requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestInterworkingIes : Apart interfaceIdentifierOnlyWagf requestInterworkingIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestInterworkingIes : Apart controlPlaneRequestWhenUsing requestInterworkingIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem requestConnectionIes_or_requestSessionIes : Apart requestConnectionIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestSessionIes_or_requestUseIes : Apart requestSessionIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestPayloadIes_or_requestSessionIes : Apart requestPayloadIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestMayIes_or_requestSessionIes : Apart requestMayIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestLeavesOut_or_requestSessionIes : Apart requestLeavesOut requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestSessionIes : Apart completeSorSupport requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestSessionIes : Apart completeSorNoSupport requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestSessionIes : Apart completeMaySor requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestSessionIes : Apart establishmentRequestIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestSessionIes : Apart modificationRequestIes requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestSessionIes : Apart interfaceIdentifierOnlyWagf requestSessionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestSessionIes : Apart controlPlaneRequestWhenUsing requestSessionIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem requestConnectionIes_or_requestUseIes : Apart requestConnectionIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestConnectionIes_or_requestPayloadIes : Apart requestConnectionIes requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestConnectionIes_or_requestMayIes : Apart requestConnectionIes requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestConnectionIes_or_requestLeavesOut : Apart requestConnectionIes requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestConnectionIes : Apart completeSorSupport requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestConnectionIes : Apart completeSorNoSupport requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestConnectionIes : Apart completeMaySor requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestConnectionIes : Apart establishmentRequestIes requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestConnectionIes : Apart modificationRequestIes requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestConnectionIes : Apart interfaceIdentifierOnlyWagf requestConnectionIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
def controlPlaneRequestWhenUsing_with_requestConnectionIes : Agree controlPlaneRequestWhenUsing requestConnectionIes := ⟨{ facts := [(writtenType 0x4f, true), (sendsAsInitial, true), (needsNonCleartext, true), (onlySmallData, false), (usesControlPlane, true)], deed := putsIe 0x4f 0x71, done := true }, by decide +kernel⟩
theorem requestPayloadIes_or_requestUseIes : Apart requestPayloadIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestMayIes_or_requestUseIes : Apart requestMayIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestLeavesOut_or_requestUseIes : Apart requestLeavesOut requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestUseIes : Apart completeSorSupport requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestUseIes : Apart completeSorNoSupport requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestUseIes : Apart completeMaySor requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestUseIes : Apart establishmentRequestIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestUseIes : Apart modificationRequestIes requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestUseIes : Apart interfaceIdentifierOnlyWagf requestUseIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestUseIes : Apart controlPlaneRequestWhenUsing requestUseIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem requestMayIes_or_requestPayloadIes : Apart requestMayIes requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestLeavesOut_or_requestPayloadIes : Apart requestLeavesOut requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestPayloadIes : Apart completeSorSupport requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestPayloadIes : Apart completeSorNoSupport requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestPayloadIes : Apart completeMaySor requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestPayloadIes : Apart establishmentRequestIes requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestPayloadIes : Apart modificationRequestIes requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestPayloadIes : Apart interfaceIdentifierOnlyWagf requestPayloadIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestPayloadIes : Apart controlPlaneRequestWhenUsing requestPayloadIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem interfaceIdentifierMay_or_requestOnBehalfIes : Apart interfaceIdentifierMay requestOnBehalfIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem requestLeavesOut_or_requestMayIes : Apart requestLeavesOut requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_requestMayIes : Apart completeSorSupport requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestMayIes : Apart completeSorNoSupport requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestMayIes : Apart completeMaySor requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestMayIes : Apart establishmentRequestIes requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestMayIes : Apart modificationRequestIes requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestMayIes : Apart interfaceIdentifierOnlyWagf requestMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestMayIes : Apart controlPlaneRequestWhenUsing requestMayIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completeSorSupport_or_requestLeavesOut : Apart completeSorSupport requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_requestLeavesOut : Apart completeSorNoSupport requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_requestLeavesOut : Apart completeMaySor requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_requestLeavesOut : Apart establishmentRequestIes requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem modificationRequestIes_or_requestLeavesOut : Apart modificationRequestIes requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem interfaceIdentifierOnlyWagf_or_requestLeavesOut : Apart interfaceIdentifierOnlyWagf requestLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_requestLeavesOut : Apart controlPlaneRequestWhenUsing requestLeavesOut := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem completeSorNoSupport_or_completeSorSupport : Apart completeSorNoSupport completeSorSupport := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_completeSorSupport : Apart completeMaySor completeSorSupport := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_establishmentRequestIes : Apart completeSorSupport establishmentRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_modificationRequestIes : Apart completeSorSupport modificationRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_interfaceIdentifierOnlyWagf : Apart completeSorSupport interfaceIdentifierOnlyWagf := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorSupport_or_controlPlaneRequestWhenUsing : Apart completeSorSupport controlPlaneRequestWhenUsing := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem completeMaySor_or_completeSorNoSupport : Apart completeMaySor completeSorNoSupport := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_establishmentRequestIes : Apart completeSorNoSupport establishmentRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_modificationRequestIes : Apart completeSorNoSupport modificationRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_interfaceIdentifierOnlyWagf : Apart completeSorNoSupport interfaceIdentifierOnlyWagf := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeSorNoSupport_or_controlPlaneRequestWhenUsing : Apart completeSorNoSupport controlPlaneRequestWhenUsing := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem completeMaySor_or_establishmentRequestIes : Apart completeMaySor establishmentRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_modificationRequestIes : Apart completeMaySor modificationRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_interfaceIdentifierOnlyWagf : Apart completeMaySor interfaceIdentifierOnlyWagf := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem completeMaySor_or_controlPlaneRequestWhenUsing : Apart completeMaySor controlPlaneRequestWhenUsing := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem acceptAbsentAsZero_or_acceptUnknownInContainer : Apart acceptAbsentAsZero acceptUnknownInContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_acceptSliceIes : Apart acceptAnswerIes acceptSliceIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_acceptStateIes : Apart acceptSliceIes acceptStateIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_acceptSliceIes : Apart acceptShouldIes acceptSliceIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_acceptSliceIes : Apart acceptMayAssign acceptSliceIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_acceptSliceIes : Apart acceptMayInform acceptSliceIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_acceptSliceIes : Apart acceptLeavesOut acceptSliceIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_rejectMayIes : Apart acceptSliceIes rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_rejectLeavesOut : Apart acceptSliceIes rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_relayKeyEap : Apart acceptSliceIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_establishmentAcceptIes : Apart acceptSliceIes establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_sessionCommonIes : Apart acceptSliceIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_sessionOutcomeIes : Apart acceptSliceIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_sessionMayIes : Apart acceptSliceIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptSliceIes_or_sessionLeavesOut : Apart acceptSliceIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_acceptStateIes : Apart acceptAnswerIes acceptStateIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_acceptShouldIes : Apart acceptAnswerIes acceptShouldIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_acceptMayAssign : Apart acceptAnswerIes acceptMayAssign := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
def acceptAnswerIes_with_acceptMayInform : Agree acceptAnswerIes acceptMayInform := ⟨{ facts := [(writtenType 0x42, true), (uuaaTriggered, true), (supportsUas, true), (uuaaAlreadyGood, true), (requestsUas, true)], deed := putsIe 0x42 0x7b, done := true }, by decide +kernel⟩
theorem acceptAnswerIes_or_acceptLeavesOut : Apart acceptAnswerIes acceptLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_rejectMayIes : Apart acceptAnswerIes rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_rejectLeavesOut : Apart acceptAnswerIes rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_relayKeyEap : Apart acceptAnswerIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_establishmentAcceptIes : Apart acceptAnswerIes establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_sessionCommonIes : Apart acceptAnswerIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_sessionOutcomeIes : Apart acceptAnswerIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_sessionMayIes : Apart acceptAnswerIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptAnswerIes_or_sessionLeavesOut : Apart acceptAnswerIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_acceptStateIes : Apart acceptShouldIes acceptStateIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_acceptStateIes : Apart acceptMayAssign acceptStateIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
def acceptMayInform_with_acceptStateIes : Agree acceptMayInform acceptStateIes := ⟨{ facts := [(writtenType 0x42, true), (knowsType6Understood, true), (supportsLadnPerSlice, true), (extendedLadnAreasHere, true)], deed := putsIe 0x42 0x7d, done := true }, by decide +kernel⟩
/-- A UE that supports LADN per DNN and S-NSSAI, with valid LADN service areas for its subscribed DNNs and S-NSSAIs in the registration area, is to get the Extended LADN information, which only the Registration accept type 6 IE container carries (8.2.7.54.2); the network that does not know whether the UE understands this container is not to send it (8.2.7.54.1). Nothing says that the support of LADN per DNN and S-NSSAI tells the network so. -/
def acceptLeavesOut_against_acceptStateIes : Clash acceptLeavesOut acceptStateIes where
  situation := { facts := [(writtenType 0x42, true), (supportsLadnPerSlice, true), (extendedLadnAreasHere, true), (knowsType6Understood, false)], deed := putsIe 0x42 0x7d, done := true }
  meet := by decide +kernel
  never := fun _ _ _ h => Bool.noConfusion (h.1.symm.trans h.2)
theorem acceptStateIes_or_rejectMayIes : Apart acceptStateIes rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_rejectLeavesOut : Apart acceptStateIes rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_relayKeyEap : Apart acceptStateIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_establishmentAcceptIes : Apart acceptStateIes establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_sessionCommonIes : Apart acceptStateIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_sessionOutcomeIes : Apart acceptStateIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_sessionMayIes : Apart acceptStateIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptStateIes_or_sessionLeavesOut : Apart acceptStateIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_acceptShouldIes : Apart acceptMayAssign acceptShouldIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_acceptShouldIes : Apart acceptMayInform acceptShouldIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_acceptShouldIes : Apart acceptLeavesOut acceptShouldIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_rejectMayIes : Apart acceptShouldIes rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_rejectLeavesOut : Apart acceptShouldIes rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_relayKeyEap : Apart acceptShouldIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_establishmentAcceptIes : Apart acceptShouldIes establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_sessionCommonIes : Apart acceptShouldIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_sessionOutcomeIes : Apart acceptShouldIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_sessionMayIes : Apart acceptShouldIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptShouldIes_or_sessionLeavesOut : Apart acceptShouldIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_acceptMayInform : Apart acceptMayAssign acceptMayInform := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_acceptMayAssign : Apart acceptLeavesOut acceptMayAssign := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_rejectMayIes : Apart acceptMayAssign rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_rejectLeavesOut : Apart acceptMayAssign rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_relayKeyEap : Apart acceptMayAssign relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_establishmentAcceptIes : Apart acceptMayAssign establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_sessionCommonIes : Apart acceptMayAssign sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_sessionOutcomeIes : Apart acceptMayAssign sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_sessionMayIes : Apart acceptMayAssign sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayAssign_or_sessionLeavesOut : Apart acceptMayAssign sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_acceptMayInform : Apart acceptLeavesOut acceptMayInform := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_rejectMayIes : Apart acceptMayInform rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_rejectLeavesOut : Apart acceptMayInform rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_relayKeyEap : Apart acceptMayInform relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_establishmentAcceptIes : Apart acceptMayInform establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_sessionCommonIes : Apart acceptMayInform sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_sessionOutcomeIes : Apart acceptMayInform sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_sessionMayIes : Apart acceptMayInform sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptMayInform_or_sessionLeavesOut : Apart acceptMayInform sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_rejectMayIes : Apart acceptLeavesOut rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_rejectLeavesOut : Apart acceptLeavesOut rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_relayKeyEap : Apart acceptLeavesOut relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_establishmentAcceptIes : Apart acceptLeavesOut establishmentAcceptIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_sessionCommonIes : Apart acceptLeavesOut sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_sessionOutcomeIes : Apart acceptLeavesOut sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_sessionMayIes : Apart acceptLeavesOut sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem acceptLeavesOut_or_sessionLeavesOut : Apart acceptLeavesOut sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_rejectMayIes : Apart rejectLeavesOut rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_relayKeyEap : Apart rejectMayIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_rejectMayIes : Apart establishmentAcceptIes rejectMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_sessionCommonIes : Apart rejectMayIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_sessionOutcomeIes : Apart rejectMayIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_sessionMayIes : Apart rejectMayIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectMayIes_or_sessionLeavesOut : Apart rejectMayIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_relayKeyEap : Apart rejectLeavesOut relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_rejectLeavesOut : Apart establishmentAcceptIes rejectLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_sessionCommonIes : Apart rejectLeavesOut sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_sessionOutcomeIes : Apart rejectLeavesOut sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_sessionMayIes : Apart rejectLeavesOut sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem rejectLeavesOut_or_sessionLeavesOut : Apart rejectLeavesOut sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_relayKeyEap : Apart establishmentAcceptIes relayKeyEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem relayKeyEap_or_sessionCommonIes : Apart relayKeyEap sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem relayKeyEap_or_sessionOutcomeIes : Apart relayKeyEap sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem relayKeyEap_or_sessionMayIes : Apart relayKeyEap sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem relayKeyEap_or_sessionLeavesOut : Apart relayKeyEap sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_modificationRequestIes : Apart establishmentRequestIes modificationRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentRequestIes_or_interfaceIdentifierOnlyWagf : Apart establishmentRequestIes interfaceIdentifierOnlyWagf := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_establishmentRequestIes : Apart controlPlaneRequestWhenUsing establishmentRequestIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem interfaceIdentifierOnlyWagf_or_modificationRequestIes : Apart interfaceIdentifierOnlyWagf modificationRequestIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem controlPlaneRequestWhenUsing_or_modificationRequestIes : Apart controlPlaneRequestWhenUsing modificationRequestIes := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem controlPlaneRequestWhenUsing_or_interfaceIdentifierOnlyWagf : Apart controlPlaneRequestWhenUsing interfaceIdentifierOnlyWagf := ⟨fun x h k => Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem establishmentAcceptIes_or_sessionCommonIes : Apart establishmentAcceptIes sessionCommonIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_sessionOutcomeIes : Apart establishmentAcceptIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_sessionMayIes : Apart establishmentAcceptIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem establishmentAcceptIes_or_sessionLeavesOut : Apart establishmentAcceptIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionCommonIes_or_sessionOutcomeIes : Apart sessionCommonIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionCommonIes_or_sessionMayIes : Apart sessionCommonIes sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionCommonIes_or_sessionLeavesOut : Apart sessionCommonIes sessionLeavesOut := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionMayIes_or_sessionOutcomeIes : Apart sessionMayIes sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionLeavesOut_or_sessionOutcomeIes : Apart sessionLeavesOut sessionOutcomeIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem sessionLeavesOut_or_sessionMayIes : Apart sessionLeavesOut sessionMayIes := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
