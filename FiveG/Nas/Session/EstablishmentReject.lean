import FiveG.Nas.Session.EstablishmentVocabulary

/-! Why and how the SMF rejects a PDU session establishment: the 5GSM cause, the back-off timer and the re-attempt indicator (24.501 6.4.1.4.1). -/
namespace FiveG.Nas

def sendsTheRejectCases : List StepCase :=
  [([], [], [sendsReject, rejSets smCauseIe "the reason of the rejection"])]

/-- When the network rejects the connectivity with the DN, the SMF creates a PDU SESSION ESTABLISHMENT REJECT whose 5GSM cause IE gives the reason, and sends it. -/
abbrev sendsTheReject : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsTheRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsReject, done := true }
  broken := { facts := [], deed := sendsReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsTheReject.watch : Watch sendsTheReject where read := fun es => onlyAbout (sendsTheRejectCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def rejectCauseForTypeCases : List StepCase :=
  [([typeAsked "IPv6", limitedToIpv4], [], [rejSets smCauseIe "#50"]),
   ([typeAsked "IPv6", noIpTypeForDnn], [], [rejSets smCauseIe "#28"]),
   ([typeAsked "IPv4", limitedToIpv6], [], [rejSets smCauseIe "#51"]),
   ([typeAsked "IPv4", noIpTypeForDnn], [], [rejSets smCauseIe "#28"]),
   ([typeAsked "IPv4v6", noIpv4v6TypeForDnn], [], [rejSets smCauseIe "#28"]),
   ([typeAsked "Unstructured", typeUnsupportedForDnn], [], [rejSets smCauseIe "#28"]),
   ([typeAsked "Ethernet", typeUnsupportedForDnn], [], [rejSets smCauseIe "#28"]),
   ([maRequested, typeAsked "Unstructured", maTypeUnsupported], [], [rejSets smCauseIe "#28"])]

/-- For the PDU session type: #50 for IPv6 asked when the DNN is limited to IPv4 only, #51 for IPv4 asked when it is limited to IPv6 only; #28 for IPv4 or IPv6 asked when neither is supported for the DNN, for IPv4v6 when none of IPv4v6, IPv4 and IPv6 is, for Unstructured or Ethernet when the type is not supported for the DNN, and for an MA PDU session of type Unstructured that the SMF configuration does not support. -/
abbrev rejectCauseForType : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectCauseForTypeCases
  demands x := x.done = true
  respected := { facts := [(typeAsked "IPv6", true), (limitedToIpv4, true)], deed := rejSets smCauseIe "#50", done := true }
  broken := { facts := [(typeAsked "IPv6", true), (limitedToIpv4, true)], deed := rejSets smCauseIe "#50", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectCauseForType.watch : Watch rejectCauseForType where read := fun es => onlyAbout (rejectCauseForTypeCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def rejectCauseForServiceCases : List StepCase :=
  [([sscUnsupported], [], [rejSets smCauseIe "#68", rejSets "Allowed SSC mode" "the SSC modes allowed by the SMF"]),
   ([maRequested, maNotAllowed], [], [rejSets smCauseIe "#33"]),
   ([requestOver3gpp, integrityRequired, ratesTooLow], [], [rejSets smCauseIe "#82"]),
   ([outsideLadn], [], [rejSets smCauseIe "#46"]),
   ([upfShortage], [], [rejSets smCauseIe "#26"])]

/-- #68 with the SSC modes allowed in the Allowed SSC mode IE for an SSC mode not supported; #33 for an MA PDU session not allowed by operator policy and subscription; #82 in 3GPP access when user-plane integrity protection is required and the maximum data rates of the UE are too low; #46 for an LADN outside its service area; #26 when the UPF lacks resources. -/
abbrev rejectCauseForService : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectCauseForServiceCases
  demands x := x.done = true
  respected := { facts := [(sscUnsupported, true)], deed := rejSets smCauseIe "#68", done := true }
  broken := { facts := [(sscUnsupported, true)], deed := rejSets smCauseIe "#68", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectCauseForService.watch : Watch rejectCauseForService where read := fun es => onlyAbout (rejectCauseForServiceCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def rejectCauseForAuthenticationCases : List StepCase :=
  [([eapAuthFailed], [], [rejSets smCauseIe "#29", rejSets "EAP message" "EAP-failure given by the DN"]),
   ([slaAuthFailed], [], [rejSets smCauseIe "#29", rejSets "Service-level-AA container" "service-level-AA response given by the DN"])]

/-- After a failed PDU session authentication and authorization, #29 with an EAP-failure message given by the DN in the EAP message IE; after a failed service-level authentication and authorization, #29 with the service-level-AA response of the DN in the Service-level-AA container IE. -/
abbrev rejectCauseForAuthentication : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectCauseForAuthenticationCases
  demands x := x.done = true
  respected := { facts := [(eapAuthFailed, true)], deed := rejSets smCauseIe "#29", done := true }
  broken := { facts := [(eapAuthFailed, true)], deed := rejSets smCauseIe "#29", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectCauseForAuthentication.watch : Watch rejectCauseForAuthentication where read := fun es => onlyAbout (rejectCauseForAuthenticationCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def rejectCauseForUuaaCases : List StepCase :=
  [([uuaaNeeded, lacksUavId], [], [rejSets smCauseIe "#86"])]

/-- When the UUAA-SM procedure is needed and the request has no CAA-level UAV ID as service-level device ID, the cause is #86. -/
abbrev rejectCauseForUuaa : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectCauseForUuaaCases
  demands x := x.done = true
  respected := { facts := [(uuaaNeeded, true), (lacksUavId, true)], deed := rejSets smCauseIe "#86", done := true }
  broken := { facts := [(uuaaNeeded, true), (lacksUavId, true)], deed := rejSets smCauseIe "#86", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectCauseForUuaa.watch : Watch rejectCauseForUuaa where read := fun es => onlyAbout (rejectCauseForUuaaCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def rejectsUnauthorizedC2Cases : List StepCase :=
  [([forC2Request, lacksUavId], [], [rejectsWithCause 86]),
   ([forC2Request, lacksC2Payload], [], [rejectsWithCause 86]),
   ([forC2Request, uasRefusedByUasNf], [], [rejectsWithCause 86])]

/-- A request for C2 communication without the CAA-level UAV ID as service-level device ID, or without the service-level-AA payload and its type, or one whose UAS service the UAS-NF does not allow, is rejected with #86. -/
abbrev rejectsUnauthorizedC2 : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsUnauthorizedC2Cases
  demands x := x.done = true
  respected := { facts := [(forC2Request, true), (lacksUavId, true)], deed := rejectsWithCause 86, done := true }
  broken := { facts := [(forC2Request, true), (lacksUavId, true)], deed := rejectsWithCause 86, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsUnauthorizedC2.watch : Watch rejectsUnauthorizedC2 where read := fun es => onlyAbout (rejectsUnauthorizedC2Cases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def mayRejectAfterNbWbMoveCases : List StepCase :=
  [([estRequestTypeIs existingSession, movedNbWb], [], [refusesForReactivation])]

/-- For a request of type existing PDU session from a UE that moved between NB and WB tracking areas as the clause lists, the SMF may reject it, with #39 or another cause. -/
abbrev mayRejectAfterNbWbMove : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayRejectAfterNbWbMoveCases
  demands x := x.done = true
  respected := { facts := [(estRequestTypeIs existingSession, true), (movedNbWb, true)], deed := refusesForReactivation, done := true }
  broken := { facts := [(estRequestTypeIs existingSession, true), (movedNbWb, true)], deed := refusesForReactivation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectAfterNbWbMove.watch : Watch mayRejectAfterNbWbMove where read := fun es => onlyAbout (mayRejectAfterNbWbMoveCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def mayGiveBackOffInRejectCases : List StepCase :=
  [([], [highPriority, emergencyRequest], [includesBackOff]),
   ([emergencyRequest], [highPriority, smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 28], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 39], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 46], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 50], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 51], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 54], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 57], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 58], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 61], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 68], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 86], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff]),
   ([highPriority, smCauseIs 33], [smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff])]

/-- The network may give a Back-off timer value IE, within the limits that follow. -/
abbrev mayGiveBackOffInReject : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveBackOffInRejectCases
  demands x := x.done = true
  respected := { facts := [(highPriority, false), (emergencyRequest, false)], deed := includesBackOff, done := true }
  broken := { facts := [(highPriority, false), (emergencyRequest, false)], deed := includesBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveBackOffInReject.watch : Watch mayGiveBackOffInReject where read := fun es => onlyAbout (mayGiveBackOffInRejectCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def noBackOffForPriorityCongestionCases : List StepCase :=
  [([smCauseIs 26, highPriority], [], [includesBackOff]),
   ([smCauseIs 67, highPriority], [], [includesBackOff]),
   ([smCauseIs 69, highPriority], [], [includesBackOff]),
   ([smCauseIs 26, emergencyRequest], [], [includesBackOff]),
   ([smCauseIs 67, emergencyRequest], [], [includesBackOff]),
   ([smCauseIs 69, emergencyRequest], [], [includesBackOff])]

/-- With #26, #67 or #69 there is none for a UE of high priority access, nor for the request types initial emergency request and existing emergency PDU session. -/
abbrev noBackOffForPriorityCongestion : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noBackOffForPriorityCongestionCases
  demands x := x.done = false
  respected := { facts := [(smCauseIs 26, true), (highPriority, true)], deed := includesBackOff, done := false }
  broken := { facts := [(smCauseIs 26, true), (highPriority, true)], deed := includesBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffForPriorityCongestion.watch : Watch noBackOffForPriorityCongestion where read := fun es => onlyAbout (noBackOffForPriorityCongestionCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def shouldBackOffAfterAuthFailureCases : List StepCase :=
  [([smCauseIs 29], [highPriority, smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff])]

/-- With #29 the network should give one, except to a UE of high priority access. -/
abbrev shouldBackOffAfterAuthFailure : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.inCase shouldBackOffAfterAuthFailureCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 29, true), (highPriority, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false)], deed := includesBackOff, done := true }
  broken := { facts := [(smCauseIs 29, true), (highPriority, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false)], deed := includesBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldBackOffAfterAuthFailure.watch : Watch shouldBackOffAfterAuthFailure where read := fun es => onlyAbout (shouldBackOffAfterAuthFailureCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def noBackOffForPriorityCases : List StepCase :=
  [([highPriority], [smCauseIs 26, smCauseIs 67, smCauseIs 69, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 68, smCauseIs 86, smCauseIs 33], [includesBackOff])]

/-- To a UE of high priority access it gives none for causes other than #26, #28, #39, #46, #50, #51, #54, #57, #58, #61, #67, #68, #69, #86 and #33. -/
abbrev noBackOffForPriority : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noBackOffForPriorityCases
  demands x := x.done = false
  respected := { facts := [(highPriority, true), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 68, false), (smCauseIs 86, false), (smCauseIs 33, false)], deed := includesBackOff, done := false }
  broken := { facts := [(highPriority, true), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 68, false), (smCauseIs 86, false), (smCauseIs 33, false)], deed := includesBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffForPriority.watch : Watch noBackOffForPriority where read := fun es => onlyAbout (noBackOffForPriorityCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

def mayGiveReattemptInRejectCases : List StepCase :=
  [([backOffInMessage], [smCauseIs 26, smCauseIs 28, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69], [includesReattempt]),
   ([smCauseIs 50], [], [includesReattemptAlone]),
   ([smCauseIs 51], [], [includesReattemptAlone]),
   ([smCauseIs 57], [], [includesReattemptAlone]),
   ([smCauseIs 58], [], [includesReattemptAlone]),
   ([smCauseIs 61], [], [includesReattemptAlone])]

/-- With a Back-off timer value IE and a cause other than #26, #28, #46, #50, #51, #54, #57, #58, #61, #67, #68 and #69, the network may give the Re-attempt indicator IE; with #50, #51, #57, #58 or #61 it may give it without Back-off timer value IE. -/
abbrev mayGiveReattemptInReject : Rule (Step rejectsEstablishment) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveReattemptInRejectCases
  demands x := x.done = true
  respected := { facts := [(backOffInMessage, true), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false)], deed := includesReattempt, done := true }
  broken := { facts := [(backOffInMessage, true), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false)], deed := includesReattempt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveReattemptInReject.watch : Watch mayGiveReattemptInReject where read := fun es => onlyAbout (mayGiveReattemptInRejectCases.flatMap (·.2.2)) (networkSteps rejectsEstablishment .whole es)

end FiveG.Nas
