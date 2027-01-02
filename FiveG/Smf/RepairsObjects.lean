import FiveG.Smf.Objects
import FiveG.Smf.ObjectNotes
import FiveG.SmPolicy.DecisionDataTypes
import FiveG.Sbi.Headers

/-! What the first readings found missing in the data types of the PDU session service of the SMF: attributes that may also be there outside the case that calls for them, flags that have to say true, the cause within an error, and values that a description or a note asks for (29.502 6.1.6.2, 6.1.6.3). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (feature has notSo neededIn holdsIn valuesAlong upperHex)
open FiveG.Nrf (entriesOf)
open FiveG.Amf (homeRouted)

/-! ## Attributes that may be there in other cases too -/

def epsProtectionSupported : String := "the UE and the AMF support the integrity protection of the user plane with EPS"
def flowModified : String := "the QoS flow is being modified"
/-- The conditional attributes that a sender may also give when nothing calls for them: the type, the attribute, and the cases in which it is free to do so.
From: 29.502 6.1.6.2 -/
def freeOtherwise : List (String × String × List (List String)) := [
  ("SmContextCreateData", "requestType", [[notSo wantsMa, notSo typeFromUe], [notSo wantsMa, notSo singleAccess], [notSo wantsMa, notSo existingSession]]),
  ("PduSessionCreateData", "requestType", [[notSo wantsMa, notSo typeFromUe], [notSo wantsMa, notSo singleAccess], [notSo wantsMa, notSo existingSession]]),
  ("SmContextCreateData", "upipSupported", [[feature "UPIPE", notSo establishes], [feature "UPIPE", notSo epsProtectionSupported]]),
  ("PduSessionCreateData", "upipSupported", [[feature "UPIPE", notSo establishes], [feature "UPIPE", notSo epsProtectionSupported]]),
  ("SmContextUpdateData", "smContextStatusUri", [[notSo (has "servingNfId")]]),
  ("SmContextUpdateData", "qosMonitoringPdSupported", [[feature "QME", notSo (smfHas "QME")], [feature "QME", notSo amfChange, notSo (changedSince "qosMonitoringPdSupported")]]),
  ("SmContextUpdateData", "availBitRateMonSupported", [[feature "AVABIT", notSo (smfHas "AVABIT")], [feature "AVABIT", notSo amfChange, notSo (changedSince "availBitRateMonSupported")]]),
  ("MmeCapabilities", "nonIpSupported", [[notSo "the MME supports the non-IP PDN type"]]), ("MmeCapabilities", "ethernetSupported", [[notSo "the MME supports the Ethernet PDN type"]]),
  ("MmeCapabilities", "upipSupported", [[notSo "the MME supports the integrity protection of the user plane with EPS"]]), ("AnchorSmfFeatures", "psetrSupportInd", [[notSo "the anchor SMF supports PSETR"]]),
  ("QosFlowProfile", "arp", [[flowModified]]), ("HsmfUpdatedData", "upSecurity", [[to3gpp], [ueModification, askedHas "the maximum data rate of the UE for integrity protection"]])]
/-- The attributes that the sender of this value is free to give, in the case that is there. -/
def freeNow {a : String} (x : CommonValue a) : List String := (freeOtherwise.filter fun (t, _, l) => t == x.type && l.any (holdsIn x)).map (·.2.1)

/-- A sender may give these conditional attributes outside the cases that call for them (`freeOtherwise`): the request type of a PDU session with a single access; the support of integrity protection with EPS when no PDU session is being established or when it is not supported; where the status of an SM context is notified, without the identity of a new AMF; what the NG-RAN can monitor, when nothing changed; a capability that is not supported, to say so; the priority of a QoS flow that is modified; and the security policy in the answer of the anchor SMF, for a handover to 3GPP access and for a modification for which the UE gave its data rate for integrity protection. -/
abbrev attributesMayBeThereOtherwise : Rule (CommonValue "attributes may be there otherwise") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.38"⟩, ⟨"29.502", "6.1.6.2.71"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := !(freeNow x).isEmpty
  demands x := (freeNow x).any x.value.has
  respected := { type := "MmeCapabilities", value := readJson "{\"nonIpSupported\":false}", told := [("the MME supports the non-IP PDN type", false)] }
  broken := { type := "MmeCapabilities", value := readJson "{}", told := [("the MME supports the non-IP PDN type", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesMayBeThereOtherwise.watch : Watch attributesMayBeThereOtherwise where read := sessionValues "attributes may be there otherwise"

/-- A tunnel endpoint may be given with its IPv4 address and its IPv6 address together. -/
abbrev tunnelMayHaveBothAddresses : Rule (CommonValue "tunnel may have both addresses") where
  sources := [⟨"29.502", "6.1.6.2.28"⟩, ⟨"29.502", "6.1.6.2.44"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["TunnelInfo", "IndirectDataForwardingTunnelInfo"].contains x.type && x.holds ["the tunnel endpoint has an IPv4 address and an IPv6 address"]
  demands x := x.value.has "ipv4Addr" && x.value.has "ipv6Addr"
  respected := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"ipv6Addr\":\"2001:db8::1\",\"gtpTeid\":\"5BD60076\"}", told := [("the tunnel endpoint has an IPv4 address and an IPv6 address", true)] }
  broken := { type := "TunnelInfo", value := readJson "{\"ipv4Addr\":\"198.51.100.1\",\"gtpTeid\":\"5BD60076\"}", told := [("the tunnel endpoint has an IPv4 address and an IPv6 address", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelMayHaveBothAddresses.watch : Watch tunnelMayHaveBothAddresses where read := sessionValues "tunnel may have both addresses"

/-- When a PGW-C+SMF is selected for a PDU session that is being established, and this PDU session cannot move to EPS, the AMF may say so with the value NONE of `epsInterworkingInd`. -/
abbrev amfMayTellThatEpsIsNotPossible : Rule (CommonValue "amf may tell that eps is not possible") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && holdsIn x [establishes, combinedSmf, notSo "EPS interworking is possible"]
  demands x := x.text "epsInterworkingInd" == "NONE"
  respected := { type := "SmContextCreateData", value := readJson "{\"epsInterworkingInd\":\"NONE\"}", told := [(establishes, true), (combinedSmf, true), ("EPS interworking is possible", false)] }
  broken := { type := "SmContextCreateData", value := readJson "{}", told := [(establishes, true), (combinedSmf, true), ("EPS interworking is possible", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayTellThatEpsIsNotPossible.watch : Watch amfMayTellThatEpsIsNotPossible where read := sessionValues "amf may tell that eps is not possible"

/-! ## Flags and causes that have to say something -/

/-- Flags that `trueWhenNeeded` does not have and that have to be true in the cases that call for them. TransferMtDataError and ExtProblemDetails have `remoteError` from ProblemDetailsAddInfo, and the case is one of this type.
From: 29.502 6.1.6.2.10, 29.502 6.1.6.2.39, 29.502 6.1.6.2.52, 29.502 6.1.6.2.63 -/
def furtherTrueFlags : List (String × String) := [("PduSessionCreatedData", "nefExtBufSupportInd"), ("SmContext", "nefExtBufSupportInd"), ("TransferMtDataError", "remoteError"), ("ExtProblemDetails", "remoteError")]
/-- The cases in which an error comes from the remote entity. -/
def remoteCases : List (List String) := [[homeRouted, remoteToAmf], [withIsmf, remoteToAmf], [homeRouted, remoteToSmf], [withIsmf, remoteToSmf]]
/-- The flags of this value that the case calls for. -/
def trueFlagsDue {a : String} (x : CommonValue a) : List String := (furtherTrueFlags.filter fun (t, f) => t == x.type && ((neededIn sessionObjects x).any (·.name == f) || (f == "remoteError" && remoteCases.any x.holds))).map (·.2)

/-- `nefExtBufSupportInd` is there and true when the NEF said that it supports extended buffering, in the answer to a creation and in an SM context that is transferred; `remoteError` is there and true in an error of a transfer of data to the UE, and in Problem Details with more attributes, when the V-SMF or the I-SMF gives on an error of the other side (`furtherTrueFlags`). -/
abbrev furtherNeededFlagsSayTrue : Rule (CommonValue "further needed flags say true") where
  sources := [⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.52"⟩, ⟨"29.502", "6.1.6.2.63"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(trueFlagsDue x).isEmpty
  demands x := (trueFlagsDue x).all fun f => x.text f == "true"
  respected := { type := "ExtProblemDetails", value := readJson "{\"cause\":\"DNN_DENIED\",\"remoteError\":true}", told := [(homeRouted, true), (remoteToAmf, true)] }
  broken := { type := "ExtProblemDetails", value := readJson "{\"cause\":\"DNN_DENIED\"}", told := [(homeRouted, true), (remoteToAmf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherNeededFlagsSayTrue.watch : Watch furtherNeededFlagsSayTrue where read := sessionValues "further needed flags say true"

/-- The error types of the service that hold Problem Details in `error` give there a `cause`, which says more on what went wrong. -/
abbrev sessionErrorsGiveACause : Rule (CommonValue "session errors give a cause") where
  sources := [⟨"29.502", "6.1.6.2.14"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.35"⟩, ⟨"29.502", "6.1.6.2.36"⟩, ⟨"29.502", "6.1.6.2.37"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["HsmfUpdateError", "VsmfUpdateError", "SmContextCreateError", "SmContextUpdateError", "PduSessionCreateError"].contains x.type && x.value.has "error"
  demands x := (valuesAlong ["error", "cause"] x.value).any fun c => plainText c != ""
  respected := { type := "HsmfUpdateError", value := readJson "{\"error\":{\"status\":403,\"cause\":\"DNN_DENIED\"}}" }
  broken := { type := "HsmfUpdateError", value := readJson "{\"error\":{\"status\":403}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionErrorsGiveACause.watch : Watch sessionErrorsGiveACause where read := sessionValues "session errors give a cause"

/-- `NotifyList` in an update to the anchor SMF has an entry with UP_SEC_NOT_FULFILLED when the integrity protection or the ciphering that the policy wants for the user plane is not there. -/
abbrev missedSecurityIsNamed : Rule (CommonValue "missed security is named") where
  sources := [⟨"29.502", "6.1.6.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "HsmfUpdateData" && x.value.has "NotifyList" && x.holds ["the integrity protection or the ciphering that the policy wants for the user plane is not there"]
  demands x := ((valuesAlong ["NotifyList", "notificationCause"] x.value).map plainText).contains "UP_SEC_NOT_FULFILLED"
  respected := { type := "HsmfUpdateData", value := readJson "{\"NotifyList\":[{\"notificationCause\":\"UP_SEC_NOT_FULFILLED\"}]}", told := [("the integrity protection or the ciphering that the policy wants for the user plane is not there", true)] }
  broken := { type := "HsmfUpdateData", value := readJson "{\"NotifyList\":[{\"notificationCause\":\"UP_SEC_FULFILLED\"}]}", told := [("the integrity protection or the ciphering that the policy wants for the user plane is not there", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missedSecurityIsNamed.watch : Watch missedSecurityIsNamed where read := sessionValues "missed security is named"

/-- In an update to the anchor SMF, `presenceInLadn` says that the UE is in the service area of the LADN or out of it, and nothing else. The text writes the two values without the rest of their names in PresenceState. -/
abbrev ladnPresenceIsInOrOut : Rule (CommonValue "ladn presence is in or out") where
  sources := [⟨"29.502", "6.1.6.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "HsmfUpdateData" && x.value.has "presenceInLadn"
  demands x := ["IN_AREA", "OUT_OF_AREA"].contains (x.text "presenceInLadn")
  respected := { type := "HsmfUpdateData", value := readJson "{\"presenceInLadn\":\"IN_AREA\"}" }
  broken := { type := "HsmfUpdateData", value := readJson "{\"presenceInLadn\":\"UNKNOWN\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnPresenceIsInOrOut.watch : Watch ladnPresenceIsInOrOut where read := sessionValues "ladn presence is in or out"

/-! ## How texts are written -/

/-- `n1smCause` in an update from the anchor SMF is the number of the 5GSM cause in two hexadecimal digits, with capital letters. -/
abbrev causeForTheUeIsTwoDigits : Rule (CommonValue "cause for the ue is two digits") where
  sources := [⟨"29.502", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "VsmfUpdateData" && x.value.has "n1smCause"
  demands x := upperHex 2 (x.text "n1smCause")
  respected := { type := "VsmfUpdateData", value := readJson "{\"n1smCause\":\"1A\"}" }
  broken := { type := "VsmfUpdateData", value := readJson "{\"n1smCause\":\"1a\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeForTheUeIsTwoDigits.watch : Watch causeForTheUeIsTwoDigits where read := sessionValues "cause for the ue is two digits"

/-- `smfBindingInfo` of an SM context that is transferred has the value of the header 3gpp-Sbi-Binding of 29.500, without the name of the header. -/
abbrev smfBindingIsWrittenAsInItsHeader : Rule (CommonValue "smf binding is written as in its header") where
  sources := [⟨"29.502", "6.1.6.2.39"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmContext" && x.value.has "smfBindingInfo"
  demands x := bindingIndications.accepts (x.text "smfBindingInfo")
  respected := { type := "SmContext", value := readJson "{\"smfBindingInfo\":\"bl=nf-set; nfset=set1.smfset.5gc.mnc045.mcc123\"}" }
  broken := { type := "SmContext", value := readJson "{\"smfBindingInfo\":\"3gpp-Sbi-Binding: bl=nf-set; nfset=set1.smfset.5gc.mnc045.mcc123\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfBindingIsWrittenAsInItsHeader.watch : Watch smfBindingIsWrittenAsInItsHeader where read := sessionValues "smf binding is written as in its header"

/-- The key of an entry of `additionalSmfSetIdList` is the instance identity of one of the further anchor SMFs, as `additionalSmfId` lists them. -/
abbrev furtherAnchorsHaveTheirSets : Rule (CommonValue "further anchors have their sets") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && x.value.has "additionalSmfSetIdList" && x.value.has "additionalSmfId"
  demands x := ((x.value.values "additionalSmfSetIdList").flatMap entriesOf).all fun e => ((valuesAlong ["additionalSmfId"] x.value).map plainText).contains e.1
  respected := { type := "SmContextCreateData", value := readJson "{\"additionalSmfId\":[\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"],\"additionalSmfSetIdList\":{\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\":\"set1.smfset.5gc.mnc045.mcc123\"}}" }
  broken := { type := "SmContextCreateData", value := readJson "{\"additionalSmfId\":[\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a02\"],\"additionalSmfSetIdList\":{\"6d4e2d1c-1111-4bc1-b9da-47c9c5d14a03\":\"set1.smfset.5gc.mnc045.mcc123\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherAnchorsHaveTheirSets.watch : Watch furtherAnchorsHaveTheirSets where read := sessionValues "further anchors have their sets"

/-! ## Values for a case -/

/-- What the visited network accepts or asks for has `5qiPL` when a priority level is required that is not the default one which 23.501 gives for the 5QI. -/
abbrev otherPriorityLevelIsGiven : Rule (CommonValue "other priority level is given") where
  sources := [⟨"29.502", "6.1.6.2.54"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "VplmnQos" && x.holds ["a priority level other than the default one of the 5QI is required"]
  demands x := x.value.has "5qiPL"
  respected := { type := "VplmnQos", value := readJson "{\"5qi\":9,\"5qiPL\":70}", told := [("a priority level other than the default one of the 5QI is required", true)] }
  broken := { type := "VplmnQos", value := readJson "{\"5qi\":9}", told := [("a priority level other than the default one of the 5QI is required", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPriorityLevelIsGiven.watch : Watch otherPriorityLevelIsGiven where read := sessionValues "other priority level is given"

/-- The NAS request type with which the UE asks for a multi-access PDU session has no value in RequestType: in a request to create or update an SM context or a PDU session it becomes `maRequestInd` with the value true. -/
abbrev requestForMultiAccessBecomesAFlag : Rule (CommonValue "request for multi access becomes a flag") where
  sources := [⟨"29.502", "6.1.6.3.5"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["SmContextCreateData", "SmContextUpdateData", "PduSessionCreateData", "HsmfUpdateData"].contains x.type && x.holds ["the UE asked with the NAS request type for a multi-access PDU session"]
  demands x := x.text "maRequestInd" == "true"
  respected := { type := "SmContextCreateData", value := readJson "{\"maRequestInd\":true}", told := [("the UE asked with the NAS request type for a multi-access PDU session", true)] }
  broken := { type := "SmContextCreateData", value := readJson "{\"requestType\":\"INITIAL_REQUEST\"}", told := [("the UE asked with the NAS request type for a multi-access PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestForMultiAccessBecomesAFlag.watch : Watch requestForMultiAccessBecomesAFlag where read := sessionValues "request for multi access becomes a flag"

/-- When the UE gave the identity of a pair of PDU sessions and no RSN, the request to create the PDU session gives NONE as the RSN. -/
abbrev pairWithoutRsnGivesNone : Rule (CommonValue "pair without rsn gives none") where
  sources := [⟨"29.502", "6.1.6.3.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "PduSessionCreateData" && x.value.has "redundantPduSessionInfo" && holdsIn x [fromUe "PDU session pair ID", notSo (fromUe "RSN")]
  demands x := (valuesAlong ["redundantPduSessionInfo", "rsn"] x.value).any (plainText · == "NONE")
  respected := { type := "PduSessionCreateData", value := readJson "{\"redundantPduSessionInfo\":{\"rsn\":\"NONE\",\"pduSessionPairId\":7}}", told := [(fromUe "PDU session pair ID", true), (fromUe "RSN", false)] }
  broken := { type := "PduSessionCreateData", value := readJson "{\"redundantPduSessionInfo\":{\"rsn\":\"V1\",\"pduSessionPairId\":7}}", told := [(fromUe "PDU session pair ID", true), (fromUe "RSN", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pairWithoutRsnGivesNone.watch : Watch pairWithoutRsnGivesNone where read := sessionValues "pair without rsn gives none"

/-- An AMF does not say UNKNOWN to an SMF for the support of the monitoring of the packet delay, of congestion or of the available bit rate: this value is for the interfaces between two SMFs. -/
abbrev unknownSupportStaysBetweenSmfs : Rule (CommonValue "unknown support stays between smfs") where
  sources := [⟨"29.502", "6.1.6.3.30"⟩, ⟨"29.502", "6.1.6.3.31"⟩, ⟨"29.502", "6.1.6.3.33"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["SmContextCreateData", "SmContextUpdateData"].contains x.type && ["qosMonitoringPdSupported", "qosMonitoringCongestionSupported", "availBitRateMonSupported"].any x.value.has
  demands x := (["qosMonitoringPdSupported", "qosMonitoringCongestionSupported", "availBitRateMonSupported"].any fun f => x.text f == "UNKNOWN") == false
  respected := { type := "SmContextUpdateData", value := readJson "{\"qosMonitoringPdSupported\":\"NOT_SUPPORTED\"}" }
  broken := { type := "SmContextUpdateData", value := readJson "{\"qosMonitoringPdSupported\":\"UNKNOWN\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownSupportStaysBetweenSmfs.watch : Watch unknownSupportStaysBetweenSmfs where read := sessionValues "unknown support stays between smfs"

/-- What UPDATED can tell, with the feature of the consumer that it needs.
From: 29.502 6.1.6.3.9 -/
def updatesAndFeatures : List (String × String) := [("the anchor or the intermediate SMF changed within its set", "ES3XX"), ("the SM context with the I-SMF in the source access has to be released, and the PDU session stays", "DTSSA")]
/-- The consumer does not have the feature for what there is to tell, or none of the three that UPDATED can rest on. -/
def cannotHearUpdated {a : String} (x : CommonValue a) : Bool := (updatesAndFeatures.any fun (c, f) => holdsIn x [c, notSo (feature f)]) || holdsIn x [notSo (feature "HOFAIL"), notSo (feature "ES3XX"), notSo (feature "DTSSA")]

/-- The resource status UPDATED is not sent to a consumer without the feature that it needs: ES3XX when an SMF changed within its set, DTSSA when the SM context with the I-SMF in the source access has to be released and the PDU session stays; and never to a consumer that has none of HOFAIL, ES3XX and DTSSA. -/
abbrev updatedNeedsAFeature : Rule (CommonValue "updated needs a feature") where
  sources := [⟨"29.502", "6.1.6.3.9"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SmContextStatusNotification", "StatusNotification"].contains x.type && cannotHearUpdated x
  demands x := ((valuesAlong ["statusInfo", "resourceStatus"] x.value).any (plainText · == "UPDATED")) == false
  respected := { type := "StatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"UNCHANGED\"}}", told := [("the anchor or the intermediate SMF changed within its set", true), (feature "ES3XX", false)] }
  broken := { type := "StatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"UPDATED\"}}", told := [("the anchor or the intermediate SMF changed within its set", true), (feature "ES3XX", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedNeedsAFeature.watch : Watch updatedNeedsAFeature where read := sessionValues "updated needs a feature"

/-- The attributes of TrafficControlData in 29.512 that are not for this case: session breakout of a home-routed PDU session, or local offloading managed by an I-SMF. -/
def otherDecisionAttributes (kept : List String) : List String := (SmPolicy.rowsIn SmPolicy.decisionDataTypes "TrafficControlData").map (·.name) |>.filter fun n => n != "tcId" && !kept.contains n

/-- A traffic control decision for session breakout of a home-routed PDU session, or for local offloading managed by an I-SMF, has none of the attributes that 29.512 gives to TrafficControlData and that the table does not name for the case. An attribute that 29.512 does not have either is left aside. -/
abbrev decisionsStayWithinTheirCase : Rule (CommonValue "decisions stay within their case") where
  sources := [⟨"29.502", "6.1.6.2.79"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "TrafficInfluenceInfo" && (x.holds [homeRouted] || x.holds [withIsmf]) && !(decisionsIn x).isEmpty
  demands x := ((otherDecisionAttributes (if x.holds [withIsmf] then decisionsForLocalOffloading else decisionsForBreakout)).any fun f => (decisionsIn x).any (·.has f)) == false
  respected := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\",\"simConnInd\":true}}}", told := [(homeRouted, true)] }
  broken := { type := "TrafficInfluenceInfo", value := readJson "{\"traffContDecs\":{\"tc1\":{\"tcId\":\"tc1\",\"muteNotif\":true}}}", told := [(homeRouted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsStayWithinTheirCase.watch : Watch decisionsStayWithinTheirCase where read := sessionValues "decisions stay within their case"

/-! ## What a receiver concludes -/

/-- When a QoS flow is modified and its profile has no `ulBitrateAdaptInd`, the receiver takes it that this attribute stays as it was. -/
abbrev silenceOnBitRateChangesNothing : Rule (CommonConclusion "silence on bit rate changes nothing") where
  sources := [⟨"29.502", "6.1.6.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "QosFlowProfile" && x.field == "ulBitrateAdaptInd" && !x.value.has x.field && x.beside.contains (flowModified, "true")
  demands x := x.result == "the attribute stays as it was"
  respected := { type := "QosFlowProfile", value := readJson "{\"5qi\":9}", field := "ulBitrateAdaptInd", beside := [(flowModified, "true")], result := "the attribute stays as it was" }
  broken := { type := "QosFlowProfile", value := readJson "{\"5qi\":9}", field := "ulBitrateAdaptInd", beside := [(flowModified, "true")], result := "false" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceOnBitRateChangesNothing.watch : Watch silenceOnBitRateChangesNothing where read := commonConclusions "silence on bit rate changes nothing"

end FiveG.Smf
