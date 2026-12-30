import FiveG.Nas.Session.EstablishmentReject
import FiveG.Nas.Story

/-! The subjects of EstablishmentReject.lean: 5GSM: the PDU SESSION ESTABLISHMENT REJECT at the SMF (24.501 6.4.1.4.1). -/
namespace FiveG.Nas

def establishmentReject1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isNetwork] ++ lack [] ++ on rejectsEstablishment [sendsReject, rejSets smCauseIe "the reason of the rejection"] ++ ends)
  ++ story 1100 "Est1r1x0" (know [isNetwork, typeAsked "IPv6", limitedToIpv4] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#50"] ++ ends)
  ++ story 1200 "Est1r1x1" (know [isNetwork, typeAsked "IPv6", noIpTypeForDnn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1300 "Est1r1x2" (know [isNetwork, typeAsked "IPv4", limitedToIpv6] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#51"] ++ ends)
  ++ story 1400 "Est1r1x3" (know [isNetwork, typeAsked "IPv4", noIpTypeForDnn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1500 "Est1r1x4" (know [isNetwork, typeAsked "IPv4v6", noIpv4v6TypeForDnn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1600 "Est1r1x5" (know [isNetwork, typeAsked "Unstructured", typeUnsupportedForDnn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1700 "Est1r1x6" (know [isNetwork, typeAsked "Ethernet", typeUnsupportedForDnn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1800 "Est1r1x7" (know [isNetwork, maRequested, typeAsked "Unstructured", maTypeUnsupported] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#28"] ++ ends)
  ++ story 1900 "Est1r2x0" (know [isNetwork, sscUnsupported] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#68", rejSets "Allowed SSC mode" "the SSC modes allowed by the SMF"] ++ ends)
  ++ story 2000 "Est1r2x1" (know [isNetwork, maRequested, maNotAllowed] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#33"] ++ ends)
  ++ story 2100 "Est1r2x2" (know [isNetwork, requestOver3gpp, integrityRequired, ratesTooLow] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#82"] ++ ends)
  ++ story 2200 "Est1r2x3" (know [isNetwork, outsideLadn] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#46"] ++ ends)
  ++ story 2300 "Est1r2x4" (know [isNetwork, upfShortage] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#26"] ++ ends)
  ++ story 2400 "Est1r3x0" (know [isNetwork, eapAuthFailed] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#29", rejSets "EAP message" "EAP-failure given by the DN"] ++ ends)
  ++ story 2500 "Est1r3x1" (know [isNetwork, slaAuthFailed] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#29", rejSets "Service-level-AA container" "service-level-AA response given by the DN"] ++ ends)
  ++ story 2600 "Est1r4x0" (know [isNetwork, uuaaNeeded, lacksUavId] ++ lack [] ++ on rejectsEstablishment [rejSets smCauseIe "#86"] ++ ends)
  ++ story 2700 "Est1r5x0" (know [isNetwork, forC2Request, lacksUavId] ++ lack [] ++ on getsEstablishmentRequest [rejectsWithCause 86] ++ ends)
  ++ story 2800 "Est1r5x1" (know [isNetwork, forC2Request, lacksC2Payload] ++ lack [] ++ on getsEstablishmentRequest [rejectsWithCause 86] ++ ends)
  ++ story 2900 "Est1r5x2" (know [isNetwork, forC2Request, uasRefusedByUasNf] ++ lack [] ++ on getsEstablishmentRequest [rejectsWithCause 86] ++ ends)
  ++ story 3000 "Est1r6x0" (know [isNetwork, estRequestTypeIs existingSession, movedNbWb] ++ lack [] ++ on getsEstablishmentRequest [refusesForReactivation] ++ ends)

def establishmentReject1Subject : Subject where
  title := "5GSM: the PDU SESSION ESTABLISHMENT REJECT at the SMF, part 1"
  members := [⟨sendsTheReject.watch⟩, ⟨rejectCauseForType.watch⟩, ⟨rejectCauseForService.watch⟩, ⟨rejectCauseForAuthentication.watch⟩, ⟨rejectCauseForUuaa.watch⟩, ⟨rejectsUnauthorizedC2.watch⟩, ⟨mayRejectAfterNbWbMove.watch⟩]
  scenario := establishmentReject1Scenario
  together := Or.inr (by decide +kernel)

def establishmentReject2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isNetwork] ++ lack [highPriority, emergencyRequest] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1100 "Est2r0x1" (know [isNetwork, emergencyRequest] ++ lack [highPriority, smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1200 "Est2r0x2" (know [isNetwork, highPriority, smCauseIs 28] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1300 "Est2r0x3" (know [isNetwork, highPriority, smCauseIs 39] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1400 "Est2r0x4" (know [isNetwork, highPriority, smCauseIs 46] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1500 "Est2r0x5" (know [isNetwork, highPriority, smCauseIs 50] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1600 "Est2r0x6" (know [isNetwork, highPriority, smCauseIs 51] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1700 "Est2r0x7" (know [isNetwork, highPriority, smCauseIs 54] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1800 "Est2r0x8" (know [isNetwork, highPriority, smCauseIs 57] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 1900 "Est2r0x9" (know [isNetwork, highPriority, smCauseIs 58] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 2000 "Est2r0x10" (know [isNetwork, highPriority, smCauseIs 61] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 2100 "Est2r0x11" (know [isNetwork, highPriority, smCauseIs 68] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 2200 "Est2r0x12" (know [isNetwork, highPriority, smCauseIs 86] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 2300 "Est2r0x13" (know [isNetwork, highPriority, smCauseIs 33] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 2400 "Est2r1x0" (know [isNetwork, smCauseIs 26, highPriority] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 2500 "Est2r1x1" (know [isNetwork, smCauseIs 67, highPriority] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 2600 "Est2r1x2" (know [isNetwork, smCauseIs 69, highPriority] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 2700 "Est2r1x3" (know [isNetwork, smCauseIs 26, emergencyRequest] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 2800 "Est2r1x4" (know [isNetwork, smCauseIs 67, emergencyRequest] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 2900 "Est2r1x5" (know [isNetwork, smCauseIs 69, emergencyRequest] ++ lack [] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)
  ++ story 3000 "Est2r2x0" (know [isNetwork, smCauseIs 29] ++ lack [highPriority, smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsEstablishment [includesBackOff] ++ ends)
  ++ story 3100 "Est2r3x0" (know [isNetwork, highPriority] ++ lack [smCauseIs 26, smCauseIs 67, smCauseIs 69, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 68, smCauseIs 86, smCauseIs 33] ++ on rejectsEstablishment [] [includesBackOff] ++ ends)

def establishmentReject2Subject : Subject where
  title := "5GSM: the PDU SESSION ESTABLISHMENT REJECT at the SMF, part 2"
  members := [⟨mayGiveBackOffInReject.watch⟩, ⟨noBackOffForPriorityCongestion.watch⟩, ⟨shouldBackOffAfterAuthFailure.watch⟩, ⟨noBackOffForPriority.watch⟩]
  scenario := establishmentReject2Scenario
  together := Or.inr (by decide +kernel)

def establishmentReject3Scenario : List Event :=
  story 1000 "Est3r0x0" (know [isNetwork, backOffInMessage] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69] ++ on rejectsEstablishment [includesReattempt] ++ ends)
  ++ story 1100 "Est3r0x1" (know [isNetwork, smCauseIs 50] ++ lack [] ++ on rejectsEstablishment [includesReattemptAlone] ++ ends)
  ++ story 1200 "Est3r0x2" (know [isNetwork, smCauseIs 51] ++ lack [] ++ on rejectsEstablishment [includesReattemptAlone] ++ ends)
  ++ story 1300 "Est3r0x3" (know [isNetwork, smCauseIs 57] ++ lack [] ++ on rejectsEstablishment [includesReattemptAlone] ++ ends)
  ++ story 1400 "Est3r0x4" (know [isNetwork, smCauseIs 58] ++ lack [] ++ on rejectsEstablishment [includesReattemptAlone] ++ ends)
  ++ story 1500 "Est3r0x5" (know [isNetwork, smCauseIs 61] ++ lack [] ++ on rejectsEstablishment [includesReattemptAlone] ++ ends)

def establishmentReject3Subject : Subject where
  title := "5GSM: the PDU SESSION ESTABLISHMENT REJECT at the SMF, part 3"
  members := [⟨mayGiveReattemptInReject.watch⟩]
  scenario := establishmentReject3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
