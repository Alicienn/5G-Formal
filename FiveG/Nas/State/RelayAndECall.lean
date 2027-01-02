import FiveG.Nas.General.Vocabulary
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Mobility.Vocabulary
import FiveG.Nas.Registration.Vocabulary

/-! The eCall inactivity procedure and the authentication and key agreement for 5G ProSe relays (24.501 5.5.3, 5.5.4). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## eCall inactivity -/

def eCallTimerEnds := genCause "T3444 or T3445 of the UE expires, or is found to have expired"
def eCallInactivityRuns := genCause "the UE performs the eCall inactivity procedure"
def fromGeranToNgran := genCause "the UE moves from GERAN or UTRAN to NG-RAN"
def toNetworkRelay := fact "running the authentication and key agreement of a 5G ProSe UE-to-network relay, and not that of a UE-to-UE relay"
def forECallOnly := fact "configured for eCall only mode, over 3GPP access"
def inServedSubstate := fact "in a substate of 5GMM-REGISTERED other than PLMN-SEARCH and NO-CELL-AVAILABLE"
def idleOrInactive := fact "in 5GMM-IDLE, or in 5GMM-CONNECTED with RRC inactive indication"
def t3444Ended := fact "with T3444 expired"
def t3445Ended := fact "with T3445 expired"
def registered5gs := fact "registered to the network for 5GS services"
def t3242Runs := fact "with T3242 running"
def t3243Runs := fact "with T3243 running"
def startsECallInactivity := genDeed "starts the eCall inactivity procedure"
def stopsNasTimers := genDeed "stops all its NAS timers but T3245, TF, TG and the instances of its lists of PLMNs not allowed at its location, and aborts the procedures of those it stops"
def stopsExemptTimers := genDeed "stops T3245, TF, TG, or a timer instance of an entry of its lists of PLMNs and LSP PLMNs not allowed to operate at its location"
def resetsBothCounters := genDeed "resets the registration attempt counter and the service request attempt counter"
def deregistersForECall := genDeed "performs a de-registration procedure"
def deletesIdentityData := genDeed "deletes its 5G-GUTI, TAI list, last visited registered TAI, equivalent PLMN list and ngKSI"
def handlesEmmForECall := genDeed "handles its EMM parameters and state, EPS update status, 4G-GUTI, TAIs, eKSI and EMM attempt counters as 24.301 says for the eCall inactivity procedure"
def startsT3444Rest := genDeed "starts T3444 with the time left on T3242, which it stops"
def startsT3445Rest := genDeed "starts T3445 with the time left on T3243, which it stops"
def registersAfterGeran := genDeed "performs an initial registration procedure for 5GS services"
/-! ## Relay authentication -/

def directLinkRequest := genCause "the relay UE receives a ProSe direct link establishment request of a 5G ProSe remote UE or end UE for a secure PC5 unicast link"
def relayProcedureEnds := genCause "the authentication and key agreement procedure of the relay UE completes or is aborted"
def relayAuthStarts := genCause "after a RELAY KEY REQUEST the AMF learns from the AUSF an EAP request message for the remote UE or end UE"
def relayAuthRequestComes := genCause "the relay UE receives a RELAY AUTHENTICATION REQUEST"
def eapAnswerComes := genCause "the relay UE receives the EAP response message of the remote UE or end UE"
def relayAnswerComes := genCause "the AMF has received a RELAY AUTHENTICATION RESPONSE"
def relaySucceeds := genCause "the AMF learns from the AUSF that the authentication of the remote UE or end UE succeeded"
def relayAcceptComes := genCause "the relay UE receives a RELAY KEY ACCEPT"
def relayRefused := genCause "the network does not accept the authentication and key agreement procedure of the relay UE"
def relayRejectComes := genCause "the relay UE receives a RELAY KEY REJECT"
def relayLowerFailure := genCause "the lower layers tell the relay UE that its RELAY KEY REQUEST or RELAY AUTHENTICATION RESPONSE was not transmitted"
def t3527Expires := genCause "T3527 of the relay UE expires"
def relayMeetsDereg := genCause "the authentication and key agreement procedure of the relay UE and a de-registration collide"
def relayLowerFailureNw := genCause "a lower layer failure reaches the AMF during the authentication and key agreement procedure of the relay UE"
def relayMeetsOther := genCause "the authentication and key agreement procedure of the relay UE and another 5GMM procedure than the de-registration collide at the network"
def withSuciOrPruk := fact "given the SUCI or the CP-PRUK ID of the remote UE or end UE"
def relaySecuredByControlPlane := fact "securing the relay communication over the control plane as 33.503 says"
def moreEap := fact "given a further EAP request message by the AUSF"
def eapSuccessGiven := fact "given an EAP-success message"
def refusesRelayRequest := fact "refusing the RELAY KEY REQUEST itself"
def eapFailureGiven := fact "given an EAP-failure message by the AUSF"
def upToFourth := fact "at the first, second, third or fourth expiry"
def atFifthExpiry := fact "at the fifth expiry"
def beforeRelayAnswer := fact "before the RELAY AUTHENTICATION RESPONSE is received"
def allocatesPrti := genDeed "allocates an available PRTI value and associates it with the remote UE or end UE"
def releasesPrti := genDeed "releases the PRTI value of the procedure"
def sendsRelayRequest := genDeed "creates and sends a RELAY KEY REQUEST"
def putsAllocatedPrti := genDeed "sets the PRTI IE of the RELAY KEY REQUEST to the allocated value"
def putsRelayParameters := genDeed "sets the relay key request parameters IE to the SUCI or CP-PRUK ID, the relay service code and the nonce_1 received"
def startsT3527 := genDeed "starts T3527 when it sends the message"
def stopsT3527 := genDeed "stops T3527"
def sendsRelayAuthRequest := genDeed "creates and sends a RELAY AUTHENTICATION REQUEST"
def copiesRequestPrti := genDeed "sets the PRTI IE to that of the RELAY KEY REQUEST"
def putsAusfEap := genDeed "sets the EAP message IE to the EAP message of the AUSF"
def forwardsEap := genDeed "forwards the EAP message to the remote UE or end UE as 24.554 says"
def sendsRelayAnswer := genDeed "creates a RELAY AUTHENTICATION RESPONSE and sends it to the AMF"
def copiesAuthPrti := genDeed "sets the PRTI IE to that of the RELAY AUTHENTICATION REQUEST"
def putsAnswerEap := genDeed "sets the EAP message IE to the EAP response message received"
def sendsRelayAccept := genDeed "creates and sends a RELAY KEY ACCEPT"
def putsSuccessEap := genDeed "includes the EAP message IE with the EAP-success message"
def putsKeyAndNonce := genDeed "includes the relay key response parameters IE with KNR_ProSe and nonce_2 of the AUSF"
def putsPrukId := genDeed "includes the CP-PRUK ID in the relay key response parameters IE"
def forwardsSuccess := genDeed "forwards the EAP-success message to the remote UE or end UE"
def forwardsNonce := genDeed "forwards nonce_2 to the remote UE or end UE"
def deemsRelaySuccess := genDeed "considers the authentication as completed successfully"
def storesPrukId := genDeed "stores the CP-PRUK ID for the remote UE report procedure"
def sendsRelayReject := genDeed "creates and sends a RELAY KEY REJECT"
def copiesAnswerPrti := genDeed "sets the PRTI IE to that of the RELAY AUTHENTICATION RESPONSE"
def putsFailureEap := genDeed "includes the EAP message IE with the EAP-failure message"
def deemsRelayFailed := genDeed "considers that the authentication failed"
def performsPc5Procedure := genDeed "performs the PC5 signalling protocol procedure of 24.554 7.2.2.5"
def abortsRelay := genDeed "aborts the authentication and key agreement procedure for the relay"
def resendsRelay := genDeed "retransmits the RELAY KEY REQUEST or the RELAY AUTHENTICATION RESPONSE"
def restartsT3527 := genDeed "resets and starts T3527"
def proceedsDereg := genDeed "proceeds with the de-registration procedure of the other side"
def progressesBothProcedures := genDeed "progresses both procedures"

def eCallInactivityStartsCases : List StepCase :=
  [([forECallOnly, inServedSubstate, idleOrInactive, t3444Ended], [runs "T3445"], [startsECallInactivity]),
   ([forECallOnly, inServedSubstate, idleOrInactive, t3445Ended], [runs "T3444"], [startsECallInactivity]),
   ([forECallOnly, inServedSubstate, idleOrInactive, t3444Ended, t3445Ended], [], [startsECallInactivity])]

/-- A UE configured for eCall only mode starts the eCall inactivity procedure, over 3GPP access, in a substate of 5GMM-REGISTERED other than PLMN-SEARCH and NO-CELL-AVAILABLE, in 5GMM-IDLE or with RRC inactive indication, when T3444 or T3445 expires, or expired before, and the other one does not run. -/
abbrev eCallInactivityStarts : Rule (Step eCallTimerEnds) where
  sources := [⟨"24.501", "5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactivityStartsCases
  demands x := x.done = true
  respected := { facts := [(forECallOnly, true), (inServedSubstate, true), (idleOrInactive, true), (t3444Ended, true), (runs "T3445", false)], deed := startsECallInactivity, done := true }
  broken := { facts := [(forECallOnly, true), (inServedSubstate, true), (idleOrInactive, true), (t3444Ended, true), (runs "T3445", false)], deed := startsECallInactivity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactivityStarts.watch : Watch eCallInactivityStarts where read := fun es => onlyAbout (eCallInactivityStartsCases.flatMap (·.2.2)) (ueSteps eCallTimerEnds .whole es)

def eCallInactivityOnlyCases : List StepCase :=
  [([], [forECallOnly], [startsECallInactivity])]

/-- A UE that is not configured for eCall only mode over 3GPP access does not start the eCall inactivity procedure, which applies to no other UE and no other access. -/
abbrev eCallInactivityOnly : Rule (Step eCallTimerEnds) where
  sources := [⟨"24.501", "5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactivityOnlyCases
  demands x := x.done = false
  respected := { facts := [(forECallOnly, false)], deed := startsECallInactivity, done := false }
  broken := { facts := [(forECallOnly, false)], deed := startsECallInactivity, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactivityOnly.watch : Watch eCallInactivityOnly where read := fun es => onlyAbout (eCallInactivityOnlyCases.flatMap (·.2.2)) (ueSteps eCallTimerEnds .whole es)

def eCallInactivityActsCases : List StepCase :=
  [([], [], [stopsNasTimers, resetsBothCounters, deletesIdentityData]),
   ([registered5gs], [], [deregistersForECall]),
   ([singleRegistration], [], [handlesEmmForECall]),
   ([], [], [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"])]

/-- In the eCall inactivity procedure the UE stops its NAS timers and aborts their procedures, but for the timers that the clause spares, resets the registration and the service request attempt counters, de-registers if it is registered for 5GS, deletes its identity and area data, handles its EMM data as 24.301 says in single-registration mode, and enters eCALL-INACTIVE. -/
abbrev eCallInactivityActs : Rule (Step eCallInactivityRuns) where
  sources := [⟨"24.501", "5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactivityActsCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsNasTimers, done := true }
  broken := { facts := [], deed := stopsNasTimers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactivityActs.watch : Watch eCallInactivityActs where read := fun es => onlyAbout (eCallInactivityActsCases.flatMap (·.2.2)) (ueSteps eCallInactivityRuns .whole es)

def eCallInactivitySparesCases : List StepCase :=
  [([], [], [stopsExemptTimers])]

/-- In the eCall inactivity procedure the UE does not stop T3245, TF, TG, and the timer instances of its lists of PLMNs and LSP PLMNs not allowed to operate at its location. -/
abbrev eCallInactivitySpares : Rule (Step eCallInactivityRuns) where
  sources := [⟨"24.501", "5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallInactivitySparesCases
  demands x := x.done = false
  respected := { facts := [], deed := stopsExemptTimers, done := false }
  broken := { facts := [], deed := stopsExemptTimers, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactivitySpares.watch : Watch eCallInactivitySpares where read := fun es => onlyAbout (eCallInactivitySparesCases.flatMap (·.2.2)) (ueSteps eCallInactivityRuns .whole es)

def eCallFromGeranCases : List StepCase :=
  [([forECallOnly, t3242Runs], [], [startsT3444Rest, registersAfterGeran]),
   ([forECallOnly, t3243Runs], [], [startsT3445Rest, registersAfterGeran])]

/-- A UE configured for eCall only mode that moves from GERAN or UTRAN to NG-RAN continues T3242 as T3444 and T3243 as T3445, with the time left, and performs an initial registration when one of them runs. -/
abbrev eCallFromGeran : Rule (Step fromGeranToNgran) where
  sources := [⟨"24.501", "5.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase eCallFromGeranCases
  demands x := x.done = true
  respected := { facts := [(forECallOnly, true), (t3242Runs, true)], deed := startsT3444Rest, done := true }
  broken := { facts := [(forECallOnly, true), (t3242Runs, true)], deed := startsT3444Rest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallFromGeran.watch : Watch eCallFromGeran where read := fun es => onlyAbout (eCallFromGeranCases.flatMap (·.2.2)) (ueSteps fromGeranToNgran .whole es)

def prtiAllocatedCases : List StepCase :=
  [([], [], [allocatesPrti])]

/-- On a ProSe direct link establishment request for a secure PC5 unicast link the relay UE allocates an available PRTI value and associates it with the remote UE or end UE. -/
abbrev prtiAllocated : Rule (Step directLinkRequest) where
  sources := [⟨"24.501", "5.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase prtiAllocatedCases
  demands x := x.done = true
  respected := { facts := [], deed := allocatesPrti, done := true }
  broken := { facts := [], deed := allocatesPrti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prtiAllocated.watch : Watch prtiAllocated where read := fun es => onlyAbout (prtiAllocatedCases.flatMap (·.2.2)) (ueSteps directLinkRequest .whole es)

def relayRequestSentCases : List StepCase :=
  [([withSuciOrPruk, relaySecuredByControlPlane], [], [allocatesPrti, sendsRelayRequest, putsAllocatedPrti, putsRelayParameters, startsT3527])]

/-- When that request has the SUCI or the CP-PRUK ID and the security runs over the control plane, the UE allocates a PRTI, sends a RELAY KEY REQUEST with this PRTI and with the identity, the relay service code and the nonce_1 received, and starts T3527 when it sends it. -/
abbrev relayRequestSent : Rule (Step directLinkRequest) where
  sources := [⟨"24.501", "5.5.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayRequestSentCases
  demands x := x.done = true
  respected := { facts := [(withSuciOrPruk, true), (relaySecuredByControlPlane, true)], deed := allocatesPrti, done := true }
  broken := { facts := [(withSuciOrPruk, true), (relaySecuredByControlPlane, true)], deed := allocatesPrti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRequestSent.watch : Watch relayRequestSent where read := fun es => onlyAbout (relayRequestSentCases.flatMap (·.2.2)) (ueSteps directLinkRequest .whole es)

def prtiReleasedCases : List StepCase :=
  [([], [], [releasesPrti])]

/-- The relay UE releases the PRTI value when the procedure completes or is aborted. -/
abbrev prtiReleased : Rule (Step relayProcedureEnds) where
  sources := [⟨"24.501", "5.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase prtiReleasedCases
  demands x := x.done = true
  respected := { facts := [], deed := releasesPrti, done := true }
  broken := { facts := [], deed := releasesPrti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prtiReleased.watch : Watch prtiReleased where read := fun es => onlyAbout (prtiReleasedCases.flatMap (·.2.2)) (ueSteps relayProcedureEnds .whole es)

def relayAuthRequestedCases : List StepCase :=
  [([], [], [sendsRelayAuthRequest, copiesRequestPrti, putsAusfEap])]

/-- When the network initiates the EAP-AKA' authentication the AMF sends to the relay UE a RELAY AUTHENTICATION REQUEST with the PRTI of the RELAY KEY REQUEST and the EAP request message of the AUSF. -/
abbrev relayAuthRequested : Rule (Step relayAuthStarts) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayAuthRequestedCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsRelayAuthRequest, done := true }
  broken := { facts := [], deed := sendsRelayAuthRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAuthRequested.watch : Watch relayAuthRequested where read := fun es => onlyAbout (relayAuthRequestedCases.flatMap (·.2.2)) (networkSteps relayAuthStarts .whole es)

def relayAuthForwardedCases : List StepCase :=
  [([], [], [stopsT3527, forwardsEap])]

/-- On a RELAY AUTHENTICATION REQUEST, each time one comes, the relay UE stops T3527 and forwards the EAP message to the remote UE or end UE. -/
abbrev relayAuthForwarded : Rule (Step relayAuthRequestComes) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayAuthForwardedCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsT3527, done := true }
  broken := { facts := [], deed := stopsT3527, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAuthForwarded.watch : Watch relayAuthForwarded where read := fun es => onlyAbout (relayAuthForwardedCases.flatMap (·.2.2)) (ueSteps relayAuthRequestComes .whole es)

def relayAnswerSentCases : List StepCase :=
  [([], [], [sendsRelayAnswer, copiesAuthPrti, putsAnswerEap, startsT3527])]

/-- On the EAP response message the relay UE sends a RELAY AUTHENTICATION RESPONSE with the PRTI of the RELAY AUTHENTICATION REQUEST and that message, and starts T3527 when it sends it. -/
abbrev relayAnswerSent : Rule (Step eapAnswerComes) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayAnswerSentCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsRelayAnswer, done := true }
  broken := { facts := [], deed := sendsRelayAnswer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAnswerSent.watch : Watch relayAnswerSent where read := fun es => onlyAbout (relayAnswerSentCases.flatMap (·.2.2)) (ueSteps eapAnswerComes .whole es)

def relayAuthAgainCases : List StepCase :=
  [([moreEap], [], [sendsRelayAuthRequest])]

/-- After a RELAY AUTHENTICATION RESPONSE the AMF may send a new RELAY AUTHENTICATION REQUEST with the next EAP request message of the AUSF. -/
abbrev relayAuthAgain : Rule (Step relayAnswerComes) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase relayAuthAgainCases
  demands x := x.done = true
  respected := { facts := [(moreEap, true)], deed := sendsRelayAuthRequest, done := true }
  broken := { facts := [(moreEap, true)], deed := sendsRelayAuthRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAuthAgain.watch : Watch relayAuthAgain where read := fun es => onlyAbout (relayAuthAgainCases.flatMap (·.2.2)) (networkSteps relayAnswerComes .whole es)

def relayAcceptedCases : List StepCase :=
  [([], [], [sendsRelayAccept, copiesRequestPrti, putsKeyAndNonce, putsPrukId]),
   ([eapSuccessGiven], [], [putsSuccessEap])]

/-- When the AUSF tells that the authentication succeeded the AMF creates a RELAY KEY ACCEPT for the relay UE with the PRTI of the RELAY KEY REQUEST, the EAP-success message if there is one, KNR_ProSe and nonce_2, and the CP-PRUK ID. -/
abbrev relayAccepted : Rule (Step relaySucceeds) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayAcceptedCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsRelayAccept, done := true }
  broken := { facts := [], deed := sendsRelayAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAccepted.watch : Watch relayAccepted where read := fun es => onlyAbout (relayAcceptedCases.flatMap (·.2.2)) (networkSteps relaySucceeds .whole es)

def relayAcceptUsedCases : List StepCase :=
  [([], [], [forwardsNonce, deemsRelaySuccess, storesPrukId]),
   ([eapSuccessGiven], [], [forwardsSuccess])]

/-- On a RELAY KEY ACCEPT the relay UE forwards nonce_2 and the EAP-success message, if any, to the remote UE or end UE, considers the authentication successful, and stores the CP-PRUK ID for the remote UE report. -/
abbrev relayAcceptUsed : Rule (Step relayAcceptComes) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayAcceptUsedCases
  demands x := x.done = true
  respected := { facts := [], deed := forwardsNonce, done := true }
  broken := { facts := [], deed := forwardsNonce, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAcceptUsed.watch : Watch relayAcceptUsed where read := fun es => onlyAbout (relayAcceptUsedCases.flatMap (·.2.2)) (ueSteps relayAcceptComes .whole es)

def relayRejectedCases : List StepCase :=
  [([], [], [sendsRelayReject]),
   ([refusesRelayRequest], [], [copiesRequestPrti]),
   ([eapFailureGiven], [], [copiesAnswerPrti, putsFailureEap])]

/-- When the network does not accept the procedure the AMF sends a RELAY KEY REJECT, with the PRTI of the RELAY KEY REQUEST when it refuses that request, or with the PRTI of the RELAY AUTHENTICATION RESPONSE and the EAP-failure message when the AUSF gives one. -/
abbrev relayRejected : Rule (Step relayRefused) where
  sources := [⟨"24.501", "5.5.4.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayRejectedCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsRelayReject, done := true }
  broken := { facts := [], deed := sendsRelayReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRejected.watch : Watch relayRejected where read := fun es => onlyAbout (relayRejectedCases.flatMap (·.2.2)) (networkSteps relayRefused .whole es)

def relayRejectUsedCases : List StepCase :=
  [([], [], [deemsRelayFailed, performsPc5Procedure])]

/-- On a RELAY KEY REJECT the relay UE considers that the authentication failed and performs the PC5 signalling procedure of 24.554 7.2.2.5. -/
abbrev relayRejectUsed : Rule (Step relayRejectComes) where
  sources := [⟨"24.501", "5.5.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayRejectUsedCases
  demands x := x.done = true
  respected := { facts := [], deed := deemsRelayFailed, done := true }
  broken := { facts := [], deed := deemsRelayFailed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRejectUsed.watch : Watch relayRejectUsed where read := fun es => onlyAbout (relayRejectUsedCases.flatMap (·.2.2)) (ueSteps relayRejectComes .whole es)

def relayAbortsOnFailureCases : List StepCase :=
  [([toNetworkRelay], [], [abortsRelay, performsPc5Procedure])]

/-- When the lower layers tell that its message was not transmitted the UE aborts the procedure for a UE-to-network relay and performs the PC5 signalling procedure of 24.554 7.2.2.5. -/
abbrev relayAbortsOnFailure : Rule (Step relayLowerFailure) where
  sources := [⟨"24.501", "5.5.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayAbortsOnFailureCases
  demands x := x.done = true
  respected := { facts := [(toNetworkRelay, true)], deed := abortsRelay, done := true }
  broken := { facts := [(toNetworkRelay, true)], deed := abortsRelay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayAbortsOnFailure.watch : Watch relayAbortsOnFailure where read := fun es => onlyAbout (relayAbortsOnFailureCases.flatMap (·.2.2)) (ueSteps relayLowerFailure .whole es)

def relayRepeatsCases : List StepCase :=
  [([upToFourth], [atFifthExpiry], [resendsRelay, restartsT3527]),
   ([atFifthExpiry], [], [abortsRelay])]

/-- At each of the first four expiries of T3527 the relay UE retransmits its message and resets and starts T3527; at the fifth it aborts the procedure. -/
abbrev relayRepeats : Rule (Step t3527Expires) where
  sources := [⟨"24.501", "5.5.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayRepeatsCases
  demands x := x.done = true
  respected := { facts := [(upToFourth, true), (atFifthExpiry, false)], deed := resendsRelay, done := true }
  broken := { facts := [(upToFourth, true), (atFifthExpiry, false)], deed := resendsRelay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRepeats.watch : Watch relayRepeats where read := fun es => onlyAbout (relayRepeatsCases.flatMap (·.2.2)) (ueSteps t3527Expires .whole es)

def relayRepeatsNoMoreCases : List StepCase :=
  [([atFifthExpiry], [], [resendsRelay]),
   ([upToFourth], [atFifthExpiry], [abortsRelay])]

/-- At the fifth expiry of T3527 the relay UE does not retransmit its message again, and it does not abort the procedure at an earlier one. -/
abbrev relayRepeatsNoMore : Rule (Step t3527Expires) where
  sources := [⟨"24.501", "5.5.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayRepeatsNoMoreCases
  demands x := x.done = false
  respected := { facts := [(atFifthExpiry, true)], deed := resendsRelay, done := false }
  broken := { facts := [(atFifthExpiry, true)], deed := resendsRelay, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayRepeatsNoMore.watch : Watch relayRepeatsNoMore where read := fun es => onlyAbout (relayRepeatsNoMoreCases.flatMap (·.2.2)) (ueSteps t3527Expires .whole es)

def relayYieldsToDeregCases : List StepCase :=
  [([], [], [abortsRelay, proceedsDereg, performsPc5Procedure])]

/-- When a network-initiated de-registration collides with the procedure the relay UE aborts the procedure, proceeds with the de-registration, and performs the PC5 signalling procedure of 24.554 7.2.2.5. -/
abbrev relayYieldsToDereg : Rule (Step relayMeetsDereg) where
  sources := [⟨"24.501", "5.5.4.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase relayYieldsToDeregCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsRelay, done := true }
  broken := { facts := [], deed := abortsRelay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayYieldsToDereg.watch : Watch relayYieldsToDereg where read := fun es => onlyAbout (relayYieldsToDeregCases.flatMap (·.2.2)) (ueSteps relayMeetsDereg .whole es)

def relayFailsAtNetworkCases : List StepCase :=
  [([beforeRelayAnswer], [], [abortsRelay])]

/-- On a lower layer failure before the RELAY AUTHENTICATION RESPONSE is received the network aborts the procedure. -/
abbrev relayFailsAtNetwork : Rule (Step relayLowerFailureNw) where
  sources := [⟨"24.501", "5.5.4.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayFailsAtNetworkCases
  demands x := x.done = true
  respected := { facts := [(beforeRelayAnswer, true)], deed := abortsRelay, done := true }
  broken := { facts := [(beforeRelayAnswer, true)], deed := abortsRelay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayFailsAtNetwork.watch : Watch relayFailsAtNetwork where read := fun es => onlyAbout (relayFailsAtNetworkCases.flatMap (·.2.2)) (networkSteps relayLowerFailureNw .whole es)

def relayYieldsAtNetworkCases : List StepCase :=
  [([], [], [abortsRelay, proceedsDereg])]

/-- When a UE-initiated de-registration collides with the procedure the network aborts the procedure and proceeds with the de-registration. -/
abbrev relayYieldsAtNetwork : Rule (Step relayMeetsDereg) where
  sources := [⟨"24.501", "5.5.4.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayYieldsAtNetworkCases
  demands x := x.done = true
  respected := { facts := [], deed := abortsRelay, done := true }
  broken := { facts := [], deed := abortsRelay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayYieldsAtNetwork.watch : Watch relayYieldsAtNetwork where read := fun es => onlyAbout (relayYieldsAtNetworkCases.flatMap (·.2.2)) (networkSteps relayMeetsDereg .whole es)

def relayBesidesOthersCases : List StepCase :=
  [([], [], [progressesBothProcedures])]

/-- When another 5GMM procedure than the de-registration collides with the procedure the network progresses both. -/
abbrev relayBesidesOthers : Rule (Step relayMeetsOther) where
  sources := [⟨"24.501", "5.5.4.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase relayBesidesOthersCases
  demands x := x.done = true
  respected := { facts := [], deed := progressesBothProcedures, done := true }
  broken := { facts := [], deed := progressesBothProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayBesidesOthers.watch : Watch relayBesidesOthers where read := fun es => onlyAbout (relayBesidesOthersCases.flatMap (·.2.2)) (networkSteps relayMeetsOther .whole es)

end FiveG.Nas
