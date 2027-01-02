import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.Session.Further
import FiveG.Nas.Messages.Vocabulary
import FiveG.Nas.Mobility.Vocabulary

/-! The start, the stop and the expiry of the timers (24.501 10.2, 10.3) -/
namespace FiveG.Nas

/-- A row of the timer tables, as what happens to the node. The tables summarise the procedures: where a procedure narrows a cell, the words of the row say so. -/
def timerRow (what : String) : Act := { verb := "is at this row of the timer tables:", name := what }
/-- What a row of the timer tables asks for at expiry. -/
def timerAction (what : String) : Act := { verb := "takes the action of the timer tables:", name := what }
def timerResends (message : String) : Act := { verb := "sends again, on expiry of its timer,", name := message }
def mmUeTimerStartPoint := genCause "the UE meets a cause of start of a timer of table 10.2.1"
def mmUeTimerStopPoint := genCause "the UE meets a normal stop of a timer that runs of table 10.2.1"
def mmUeTimerExpiryPoint := genCause "the UE sees a timer expire of table 10.2.1"
def t3525Over := genCause "T3525 of the UE expires"
def servesAgain := genDeed "initiates the service request procedure once T3525 is over"
def t3520OverOnce := genCause "T3520 of the UE expires for the first time in a primary authentication and key agreement procedure"
def t3520InEmergency := fact "registering or registered for emergency services, or with an emergency PDU session"
def distrustsNetwork := genDeed "considers the network as false and follows the item of 5.4.1.3.7 or 5.4.1.2.4.5 for this"
def mmAmfTimerStartPoint := genCause "the AMF meets a cause of start of a timer of table 10.2.2"
def mmAmfTimerStopPoint := genCause "the AMF meets a normal stop of a timer that runs of table 10.2.2"
def mmAmfTimerExpiryPoint := genCause "the AMF sees a timer expire of table 10.2.2"
def smUeTimerStartPoint := genCause "the UE meets a cause of start of a timer of table 10.3.1"
def smUeTimerStopPoint := genCause "the UE meets a normal stop of a timer that runs of table 10.3.1"
def smUeTimerExpiryPoint := genCause "the UE sees a timer expire of table 10.3.1"
def smSmfTimerStartPoint := genCause "the SMF meets a cause of start of a timer of table 10.3.2"
def smSmfTimerStopPoint := genCause "the SMF meets a normal stop of a timer that runs of table 10.3.2"
def smSmfTimerExpiryPoint := genCause "the SMF sees a timer expire of table 10.3.2"

def mmUeTimerStartsCases : List StepCase :=
  [([(timerRow "a registration fails with the registration attempt counter at 5, and the T3502 value is not zero")], [], [(starts t3502)]),
   ([(timerRow "it sends a REGISTRATION REQUEST")], [], [(starts t3510)]),
   ([(timerRow "a registration that is not for emergency fails with the counter below 5: failure of the lower layers, expiry of T3510, or a cause value that the registration clauses do not treat")], [], [(starts "T3511")]),
   ([(timerRow "registered, without strictly periodic timer and with T3512 not deactivated, it leaves 5GMM-CONNECTED mode over 3GPP access")], [], [(starts t3512)]),
   ([(timerRow "with the strictly periodic timer, its registration is completed over 3GPP access")], [], [(starts t3512)]),
   ([(timerRow "it stores RAND and RES* after a 5G authentication challenge")], [], [(starts t3516)]),
   ([(timerRow "it sends a SERVICE REQUEST or a CONTROL PLANE SERVICE REQUEST")], [], [(starts t3517)]),
   ([(timerRow "it sends an IDENTITY RESPONSE, a REGISTRATION REQUEST or a DEREGISTRATION REQUEST with a SUCI that it has just generated")], [], [(starts t3519)]),
   ([(timerRow "it sends an AUTHENTICATION FAILURE with cause #20, #21, #26 or #71, or an AUTHENTICATION RESPONSE with an EAP-response after it found an error")], [], [(starts t3520)]),
   ([(timerRow "it sends a DEREGISTRATION REQUEST that is not due to a switch off")], [], [(starts t3521)]),
   ([(timerRow "T3517 expires with the service request attempt counter at 5 or more, out of emergency")], [], [(starts t3525)]),
   ([(timerRow "it receives a message after which 5.3.1.3 has T3540 started without leaving it the choice")], [], [(starts t3540)]),
   ([(timerRow "registered, it enters 5GMM-IDLE mode over non-3GPP access")], [], [(starts non3gppDeregTimer)]),
   ([(timerRow "it receives an S-NSSAI rejected because the maximum number of UEs is reached, with a back-off timer value that is not zero")], [], [(starts t3526)]),
   ([(timerRow "it sends a RELAY KEY REQUEST or a RELAY AUTHENTICATION RESPONSE")], [], [(starts "T3527")])]

/-- The UE starts each timer of 5GS mobility management at the cause of start of its row in table 10.2.1. The causes for which 5.3.1.3 only allows T3540 are left out. -/
abbrev mmUeTimerStarts : Rule (Step mmUeTimerStartPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mmUeTimerStartsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "a registration fails with the registration attempt counter at 5, and the T3502 value is not zero"), true)], deed := (starts t3502), done := true }
  broken := { facts := [((timerRow "a registration fails with the registration attempt counter at 5, and the T3502 value is not zero"), true)], deed := (starts t3502), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmUeTimerStarts.watch : Watch mmUeTimerStarts where read := fun es => onlyAbout (mmUeTimerStartsCases.flatMap (·.2.2)) (ueSteps mmUeTimerStartPoint .whole es)

def mmUeTimerStopsCases : List StepCase :=
  [([(timerRow "T3502 runs and it sends a REGISTRATION REQUEST")], [], [(stops t3502)]),
   ([(timerRow "T3510 runs and it receives the REGISTRATION ACCEPT or REGISTRATION REJECT")], [], [(stops t3510)]),
   ([(timerRow "T3511 runs and it sends a REGISTRATION REQUEST")], [], [(stops "T3511")]),
   ([(timerRow "T3511 runs and it enters 5GMM-CONNECTED mode in the conditions of 5.5.1.3.7")], [], [(stops "T3511")]),
   ([(timerRow "T3512 runs and it enters 5GMM-DEREGISTERED over 3GPP access")], [], [(stops t3512)]),
   ([(timerRow "T3512 runs and, without strictly periodic timer, it enters 5GMM-CONNECTED mode over 3GPP access")], [], [(stops t3512)]),
   ([(timerRow "T3516 runs and it receives a SECURITY MODE COMMAND, SERVICE REJECT, REGISTRATION ACCEPT or AUTHENTICATION REJECT")], [], [(stops t3516)]),
   ([(timerRow "T3516 runs and it sends an AUTHENTICATION FAILURE")], [], [(stops t3516)]),
   ([(timerRow "T3516 runs and it enters 5GMM-DEREGISTERED, 5GMM-NULL or 5GMM-IDLE mode")], [], [(stops t3516)]),
   ([(timerRow "T3517 runs for a service request that is not of case h) and it receives the SERVICE ACCEPT or SERVICE REJECT")], [], [(stops t3517)]),
   ([(timerRow "T3517 runs for a service request of case h) and the lower layers say that it changed to S1 mode or to E-UTRA connected to 5GCN")], [], [(stops t3517)]),
   ([(timerRow "T3519 runs and it receives a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND with a new 5G-GUTI, or the DEREGISTRATION ACCEPT")], [], [(stops t3519)]),
   ([(timerRow "T3520 runs and it receives an AUTHENTICATION REQUEST, AUTHENTICATION REJECT or SECURITY MODE COMMAND")], [], [(stops t3520)]),
   ([(timerRow "T3520 runs and it enters 5GMM-IDLE mode, or the lower layers say that the AUTHENTICATION FAILURE was not transmitted")], [], [(stops t3520)]),
   ([(timerRow "T3521 runs and it receives the DEREGISTRATION ACCEPT")], [], [(stops t3521)]),
   ([(timerRow "T3525 runs and it enters a state other than 5GMM-REGISTERED.NORMAL-SERVICE and 5GMM-REGISTERED.NON-ALLOWED-SERVICE")], [], [(stops t3525)]),
   ([(timerRow "T3525 runs and it camps on another PLMN or SNPN than the one where T3525 started")], [], [(stops t3525)]),
   ([(timerRow "T3525 runs and user-plane resources are established with the network")], [], [(stops t3525)]),
   ([(timerRow "T3540 runs and the N1 NAS signalling connection is released")], [], [(stops t3540)]),
   ([(timerRow "the non-3GPP de-registration timer runs and the N1 NAS signalling connection over non-3GPP access is established")], [], [(stops non3gppDeregTimer)]),
   ([(timerRow "the non-3GPP de-registration timer runs and it enters 5GMM-DEREGISTERED over non-3GPP access")], [], [(stops non3gppDeregTimer)]),
   ([(timerRow "T3526 runs for an S-NSSAI and this S-NSSAI is deleted from the rejected NSSAI for the maximum number of UEs reached")], [], [(stops t3526)]),
   ([(timerRow "T3527 runs and it receives a RELAY KEY ACCEPT, RELAY KEY REJECT or RELAY AUTHENTICATION REQUEST")], [], [(stops "T3527")])]

/-- The UE stops a timer of 5GS mobility management that runs when what its row in table 10.2.1 gives as normal stop happens. -/
abbrev mmUeTimerStops : Rule (Step mmUeTimerStopPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mmUeTimerStopsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3502 runs and it sends a REGISTRATION REQUEST"), true)], deed := (stops t3502), done := true }
  broken := { facts := [((timerRow "T3502 runs and it sends a REGISTRATION REQUEST"), true)], deed := (stops t3502), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmUeTimerStops.watch : Watch mmUeTimerStops where read := fun es => onlyAbout (mmUeTimerStopsCases.flatMap (·.2.2)) (ueSteps mmUeTimerStopPoint .whole es)

def mmUeTimerExpireCases : List StepCase :=
  [([(timerRow "T3502 expired and the registration is still required")], [], [(timerAction "initiates the registration")]),
   ([(timerRow "T3510 expired in a registration that is not for emergency, with the registration attempt counter now below 5")], [], [(starts "T3511")]),
   ([(timerRow "T3510 expired in a registration, with the registration attempt counter now at 5 and a T3502 value other than zero")], [], [(starts t3502)]),
   ([(timerRow "T3511 expired and the registration is still required")], [], [(timerResends "REGISTRATION REQUEST")]),
   ([(timerRow "T3512 expired in 5GMM-IDLE mode, out of an emergency registration")], [], [(timerAction "initiates the periodic registration update")]),
   ([(timerRow "T3512 expired in 5GMM-CONNECTED mode")], [], [(timerAction "starts T3512 again")]),
   ([(timerRow "T3512 expired during a registration for emergency services")], [], [(timerAction "de-registers locally")]),
   ([(timerRow "T3516 expired")], [], [(timerAction "deletes the stored RAND and RES*")]),
   ([(timerRow "T3517 expired")], [], [(timerAction "aborts the service request procedure")]),
   ([(timerRow "T3519 expired")], [], [(timerAction "deletes the stored SUCI")]),
   ([(timerRow "T3520 expired for the first time, in an emergency registration or with an emergency PDU session")], [], [(timerAction "does what 5.4.1.2.4.5 and 5.4.1.3.7 have for the items of this failure in case of emergency")]),
   ([(timerRow "T3521 expired, and not for the fifth time")], [], [(timerResends "DEREGISTRATION REQUEST")]),
   ([(timerRow "T3540 expired")], [], [(timerAction "releases the N1 NAS signalling connection")]),
   ([(timerRow "T3540 of case c), d) or e) of 5.3.1.3 expired")], [], [(timerAction "initiates the registration that this case asks for")]),
   ([(timerRow "the non-3GPP de-registration timer expired")], [], [(timerAction "de-registers implicitly for non-3GPP access")]),
   ([(timerRow "T3526 of an S-NSSAI expired")], [], [(timerAction "removes this S-NSSAI from the rejected NSSAI for the maximum number of UEs reached")]),
   ([(timerRow "T3527 of a RELAY KEY REQUEST expired, and the procedure is not yet to be aborted")], [], [(timerResends "RELAY KEY REQUEST")])]

/-- At the expiry of a timer of 5GS mobility management the UE does what its row in table 10.2.1 says. The service request that the UE may start after T3525 is in `mayServeAfterT3525`, and what it should think of the network after T3520 in `distrustsAfterT3520`. -/
abbrev mmUeTimerExpire : Rule (Step mmUeTimerExpiryPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mmUeTimerExpireCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3502 expired and the registration is still required"), true)], deed := (timerAction "initiates the registration"), done := true }
  broken := { facts := [((timerRow "T3502 expired and the registration is still required"), true)], deed := (timerAction "initiates the registration"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmUeTimerExpire.watch : Watch mmUeTimerExpire where read := fun es => onlyAbout (mmUeTimerExpireCases.flatMap (·.2.2)) (ueSteps mmUeTimerExpiryPoint .whole es)

def mayServeAfterT3525Cases : List StepCase :=
  [([], [], [servesAgain])]

/-- After the expiry of T3525 the UE may initiate a service request again. -/
abbrev mayServeAfterT3525 : Rule (Step t3525Over) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayServeAfterT3525Cases
  demands x := x.done = true
  respected := { facts := [], deed := servesAgain, done := true }
  broken := { facts := [], deed := servesAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayServeAfterT3525.watch : Watch mayServeAfterT3525 where read := fun es => onlyAbout (mayServeAfterT3525Cases.flatMap (·.2.2)) (ueSteps t3525Over .whole es)

def distrustsAfterT3520Cases : List StepCase :=
  [([], [t3520InEmergency], [distrustsNetwork])]

/-- Out of emergency, the first expiry of T3520 should make the UE take the network for a false one. -/
abbrev distrustsAfterT3520 : Rule (Step t3520OverOnce) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase distrustsAfterT3520Cases
  demands x := x.done = true
  respected := { facts := [(t3520InEmergency, false)], deed := distrustsNetwork, done := true }
  broken := { facts := [(t3520InEmergency, false)], deed := distrustsNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def distrustsAfterT3520.watch : Watch distrustsAfterT3520 where read := fun es => onlyAbout (distrustsAfterT3520Cases.flatMap (·.2.2)) (ueSteps t3520OverOnce .whole es)

def mmAmfTimerStartsCases : List StepCase :=
  [([(timerRow "it initiates a paging")], [], [(starts t3513)]),
   ([(timerRow "it sends a DEREGISTRATION REQUEST")], [], [(starts t3522)]),
   ([(timerRow "it sends a REGISTRATION ACCEPT that has to be answered by a REGISTRATION COMPLETE")], [], [(starts "T3550")]),
   ([(timerRow "it sends a CONFIGURATION UPDATE COMMAND that asks for an acknowledgement")], [], [(starts t3555)]),
   ([(timerRow "it sends an AUTHENTICATION REQUEST or a SECURITY MODE COMMAND")], [], [(starts t3560)]),
   ([(timerRow "it sends a NOTIFICATION")], [], [(starts t3565)]),
   ([(timerRow "it sends an IDENTITY REQUEST")], [], [(starts t3570)]),
   ([(timerRow "it sends a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND")], [], [(starts t3575)]),
   ([(timerRow "a UE to which it gave MICO mode with an active time value enters 5GMM-IDLE mode over 3GPP access")], [], [(starts activeTimer)]),
   ([(timerRow "the mobile reachable timer of a UE not registered for emergency services expires in 5GMM-IDLE mode")], [], [(starts implicitTimer)]),
   ([(timerRow "a UE in MICO mode enters 5GMM-IDLE mode over 3GPP access and the strictly periodic monitoring timer does not run")], [], [(starts implicitTimer)]),
   ([(timerRow "the strictly periodic monitoring timer expires in 5GMM-IDLE mode")], [], [(starts implicitTimer)]),
   ([(timerRow "a UE that is not in MICO mode enters 5GMM-IDLE mode over 3GPP access")], [], [(starts reachableTimer)]),
   ([(timerRow "a UE enters 5GMM-IDLE mode over non-3GPP access")], [], [(starts non3gppImplicitTimer)]),
   ([(timerRow "a registration is completed over 3GPP access for a UE told that the strictly periodic registration timer is supported")], [], [(starts strictTimer)])]

/-- The AMF starts each timer of 5GS mobility management at the cause of start of its row in table 10.2.2. The timer for onboarding services is left out: 5.5.1.2.4 and 5.5.1.3.4 leave its start to the AMF. -/
abbrev mmAmfTimerStarts : Rule (Step mmAmfTimerStartPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mmAmfTimerStartsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "it initiates a paging"), true)], deed := (starts t3513), done := true }
  broken := { facts := [((timerRow "it initiates a paging"), true)], deed := (starts t3513), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmAmfTimerStarts.watch : Watch mmAmfTimerStarts where read := fun es => onlyAbout (mmAmfTimerStartsCases.flatMap (·.2.2)) (networkSteps mmAmfTimerStartPoint .whole es)

def mmAmfTimerStopsCases : List StepCase :=
  [([(timerRow "T3513 runs and the paging is completed as 5.6.2.2.1 says")], [], [(stops t3513)]),
   ([(timerRow "T3522 runs and it receives the DEREGISTRATION ACCEPT")], [], [(stops t3522)]),
   ([(timerRow "T3550 runs and it receives the REGISTRATION COMPLETE")], [], [(stops "T3550")]),
   ([(timerRow "T3555 runs and it receives the CONFIGURATION UPDATE COMPLETE")], [], [(stops t3555)]),
   ([(timerRow "T3560 runs for an authentication and it receives the AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE")], [], [(stops t3560)]),
   ([(timerRow "T3560 runs for a security mode control and it receives the SECURITY MODE COMPLETE or SECURITY MODE REJECT")], [], [(stops t3560)]),
   ([(timerRow "T3565 runs and it receives a SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, NOTIFICATION RESPONSE, REGISTRATION REQUEST or DEREGISTRATION REQUEST")], [], [(stops t3565)]),
   ([(timerRow "T3565 runs and it receives an NGAP UE context resume request")], [], [(stops t3565)]),
   ([(timerRow "T3570 runs and it receives the IDENTITY RESPONSE")], [], [(stops t3570)]),
   ([(timerRow "T3575 runs and it receives the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE")], [], [(stops t3575)]),
   ([(timerRow "the active timer runs and an N1 NAS signalling connection is established")], [], [(stops activeTimer)]),
   ([(timerRow "the implicit de-registration timer runs and an N1 NAS signalling connection over 3GPP access is established")], [], [(stops implicitTimer)]),
   ([(timerRow "the mobile reachable timer runs and an N1 NAS signalling connection over 3GPP access is established")], [], [(stops reachableTimer)]),
   ([(timerRow "the non-3GPP implicit de-registration timer runs and an N1 NAS signalling connection over non-3GPP access is established")], [], [(stops non3gppImplicitTimer)]),
   ([(timerRow "the strictly periodic monitoring timer runs and the UE enters 5GMM-DEREGISTERED")], [], [(stops strictTimer)])]

/-- The AMF stops a timer of 5GS mobility management that runs when what its row in table 10.2.2 gives as normal stop happens. -/
abbrev mmAmfTimerStops : Rule (Step mmAmfTimerStopPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mmAmfTimerStopsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3513 runs and the paging is completed as 5.6.2.2.1 says"), true)], deed := (stops t3513), done := true }
  broken := { facts := [((timerRow "T3513 runs and the paging is completed as 5.6.2.2.1 says"), true)], deed := (stops t3513), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmAmfTimerStops.watch : Watch mmAmfTimerStops where read := fun es => onlyAbout (mmAmfTimerStopsCases.flatMap (·.2.2)) (networkSteps mmAmfTimerStopPoint .whole es)

def mmAmfTimerExpireCases : List StepCase :=
  [([(timerRow "T3522 expired, and not for the fifth time")], [], [(timerResends "DEREGISTRATION REQUEST")]),
   ([(timerRow "T3550 expired, and not for the fifth time")], [], [(timerResends "REGISTRATION ACCEPT")]),
   ([(timerRow "T3555 expired, and not for the fifth time")], [], [(timerResends "CONFIGURATION UPDATE COMMAND")]),
   ([(timerRow "T3560 of an authentication expired, and not for the fifth time")], [], [(timerResends "AUTHENTICATION REQUEST")]),
   ([(timerRow "T3560 of a security mode control expired, and not for the fifth time")], [], [(timerResends "SECURITY MODE COMMAND")]),
   ([(timerRow "T3565 expired, and not for the fifth time")], [], [(timerResends "NOTIFICATION")]),
   ([(timerRow "T3570 expired, and not for the fifth time")], [], [(timerResends "IDENTITY REQUEST")]),
   ([(timerRow "T3575 expired, and not for the fifth time")], [], [(timerResends "NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND")]),
   ([(timerRow "the active timer expired")], [], [(timerAction "activates MICO mode for the UE")]),
   ([(timerRow "the implicit de-registration timer expired")], [], [(timerAction "de-registers the UE implicitly")]),
   ([(timerRow "the mobile reachable timer of a UE registered for emergency services expired")], [], [(timerAction "de-registers the UE implicitly")]),
   ([(timerRow "the non-3GPP implicit de-registration timer expired")], [], [(timerAction "de-registers the UE implicitly for non-3GPP access")]),
   ([(timerRow "the strictly periodic monitoring timer expired in 5GMM-IDLE mode")], [], [(starts implicitTimer)]),
   ([(timerRow "the strictly periodic monitoring timer expired in 5GMM-CONNECTED mode")], [], [(starts strictTimer)])]

/-- At the expiry of a timer of 5GS mobility management the AMF does what its row in table 10.2.2 says. Left out: T3513, and the mobile reachable timer out of emergency, where the table leaves the action to the network, and the timer for onboarding services, whose notes in 5.5.1.2.4 and 5.5.1.3.4 only say what the AMF can do. -/
abbrev mmAmfTimerExpire : Rule (Step mmAmfTimerExpiryPoint) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mmAmfTimerExpireCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3522 expired, and not for the fifth time"), true)], deed := (timerResends "DEREGISTRATION REQUEST"), done := true }
  broken := { facts := [((timerRow "T3522 expired, and not for the fifth time"), true)], deed := (timerResends "DEREGISTRATION REQUEST"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmAmfTimerExpire.watch : Watch mmAmfTimerExpire where read := fun es => onlyAbout (mmAmfTimerExpireCases.flatMap (·.2.2)) (networkSteps mmAmfTimerExpiryPoint .whole es)

def smUeTimerStartsCases : List StepCase :=
  [([(timerRow "it sends a PDU SESSION ESTABLISHMENT REQUEST")], [], [(starts t3580)]),
   ([(timerRow "it sends a PDU SESSION MODIFICATION REQUEST")], [], [(starts t3581)]),
   ([(timerRow "it sends a PDU SESSION RELEASE REQUEST")], [], [(starts t3582)]),
   ([(timerRow "it creates or updates a derived QoS rule")], [], [(starts t3583)]),
   ([(timerRow "it receives a PDU SESSION ESTABLISHMENT REJECT, PDU SESSION MODIFICATION REJECT or PDU SESSION RELEASE COMMAND with 5GSM cause #67 and a T3584 value that is neither zero nor deactivated")], [], [(starts t3584)]),
   ([(timerRow "its 5GSM request comes back in a DL NAS TRANSPORT with 5GMM cause #67 and a T3584 value that is neither zero nor deactivated")], [], [(starts t3584)]),
   ([(timerRow "it receives a PDU SESSION ESTABLISHMENT REJECT, PDU SESSION MODIFICATION REJECT or PDU SESSION RELEASE COMMAND with 5GSM cause #69 and a T3585 value that is neither zero nor deactivated")], [], [(starts t3585)]),
   ([(timerRow "its 5GSM request comes back in a DL NAS TRANSPORT with 5GMM cause #69 and a T3585 value that is neither zero nor deactivated")], [], [(starts t3585)]),
   ([(timerRow "it sends a REMOTE UE REPORT")], [], [(starts t3586)]),
   ([(timerRow "a PDU SESSION MODIFICATION COMMAND or PDU SESSION ESTABLISHMENT ACCEPT rejects its MBS join because the multicast MBS session has not started or will not start soon, with an MBS back-off timer value")], [], [(starts t3587)])]

/-- The UE starts each timer of 5GS session management at the cause of start of its row in table 10.3.1. -/
abbrev smUeTimerStarts : Rule (Step smUeTimerStartPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smUeTimerStartsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "it sends a PDU SESSION ESTABLISHMENT REQUEST"), true)], deed := (starts t3580), done := true }
  broken := { facts := [((timerRow "it sends a PDU SESSION ESTABLISHMENT REQUEST"), true)], deed := (starts t3580), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUeTimerStarts.watch : Watch smUeTimerStarts where read := fun es => onlyAbout (smUeTimerStartsCases.flatMap (·.2.2)) (ueSteps smUeTimerStartPoint .whole es)

def smUeTimerStopsCases : List StepCase :=
  [([(timerRow "T3580 runs and it receives the PDU SESSION ESTABLISHMENT ACCEPT or PDU SESSION ESTABLISHMENT REJECT of its request")], [], [(stops t3580)]),
   ([(timerRow "T3580 runs and its PDU SESSION ESTABLISHMENT REQUEST comes back in a DL NAS TRANSPORT with 5GMM cause #22, #28, #65, #67, #69, #90, #91 or #92")], [], [(stops t3580)]),
   ([(timerRow "T3581 runs and it receives the PDU SESSION MODIFICATION COMMAND with the same PTI, or the PDU SESSION MODIFICATION REJECT")], [], [(stops t3581)]),
   ([(timerRow "T3581 runs and its PDU SESSION MODIFICATION REQUEST comes back in a DL NAS TRANSPORT with 5GMM cause #22, #28, #67, #69 or #90")], [], [(stops t3581)]),
   ([(timerRow "T3582 runs and it receives the PDU SESSION RELEASE COMMAND with the same PTI, or the PDU SESSION RELEASE REJECT")], [], [(stops t3582)]),
   ([(timerRow "T3583 runs and it deletes the derived QoS rule")], [], [(stops t3583)]),
   ([(timerRow "T3584 runs and, for what it bars, it receives a PDU SESSION RELEASE COMMAND, PDU SESSION MODIFICATION COMMAND or PDU SESSION AUTHENTICATION COMMAND")], [], [(stops t3584)]),
   ([(timerRow "T3584 runs and it receives a DEREGISTRATION REQUEST that asks for a re-registration")], [], [(stops t3584)]),
   ([(timerRow "T3584 runs and it receives a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND by which 4.6.2.2 ends it")], [], [(stops t3584)]),
   ([(timerRow "T3584 runs and, for what it bars, CIoT user data comes in a DL NAS TRANSPORT without a 5GMM cause")], [], [(stops t3584)]),
   ([(timerRow "T3585 runs and, for what it bars, it receives a PDU SESSION RELEASE COMMAND, PDU SESSION MODIFICATION COMMAND or PDU SESSION AUTHENTICATION COMMAND")], [], [(stops t3585)]),
   ([(timerRow "T3585 runs and it receives a DEREGISTRATION REQUEST that asks for a re-registration")], [], [(stops t3585)]),
   ([(timerRow "T3585 runs and it receives a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND by which 4.6.2.2 ends it")], [], [(stops t3585)]),
   ([(timerRow "T3585 runs and, for what it bars, CIoT user data comes in a DL NAS TRANSPORT without a 5GMM cause")], [], [(stops t3585)]),
   ([(timerRow "T3586 runs and it receives the REMOTE UE REPORT RESPONSE")], [], [(stops t3586)])]

/-- The UE stops a timer of 5GS session management that runs when what its row in table 10.3.1 gives as normal stop happens. T3587 has no normal stop. -/
abbrev smUeTimerStops : Rule (Step smUeTimerStopPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smUeTimerStopsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3580 runs and it receives the PDU SESSION ESTABLISHMENT ACCEPT or PDU SESSION ESTABLISHMENT REJECT of its request"), true)], deed := (stops t3580), done := true }
  broken := { facts := [((timerRow "T3580 runs and it receives the PDU SESSION ESTABLISHMENT ACCEPT or PDU SESSION ESTABLISHMENT REJECT of its request"), true)], deed := (stops t3580), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUeTimerStops.watch : Watch smUeTimerStops where read := fun es => onlyAbout (smUeTimerStopsCases.flatMap (·.2.2)) (ueSteps smUeTimerStopPoint .whole es)

def smUeTimerExpireCases : List StepCase :=
  [([(timerRow "T3580 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION ESTABLISHMENT REQUEST")]),
   ([(timerRow "T3581 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION MODIFICATION REQUEST")]),
   ([(timerRow "T3582 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION RELEASE REQUEST")]),
   ([(timerRow "T3583 of a derived QoS rule expired")], [], [(timerAction "deletes this derived QoS rule")]),
   ([(timerRow "T3586 expired for the first or the second time")], [], [(timerResends "REMOTE UE REPORT")]),
   ([(timerRow "T3586 expired for the third time")], [], [(timerAction "aborts the remote UE report procedure")]),
   ([(timerRow "T3587 expired and it still needs the multicast MBS session")], [], [(timerAction "asks to join this multicast MBS session")])]

/-- At the expiry of a timer of 5GS session management the UE does what its row in table 10.3.1 says. The table has no action for T3584 and T3585. -/
abbrev smUeTimerExpire : Rule (Step smUeTimerExpiryPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smUeTimerExpireCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3580 expired, and not for the fifth time"), true)], deed := (timerResends "PDU SESSION ESTABLISHMENT REQUEST"), done := true }
  broken := { facts := [((timerRow "T3580 expired, and not for the fifth time"), true)], deed := (timerResends "PDU SESSION ESTABLISHMENT REQUEST"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUeTimerExpire.watch : Watch smUeTimerExpire where read := fun es => onlyAbout (smUeTimerExpireCases.flatMap (·.2.2)) (ueSteps smUeTimerExpiryPoint .whole es)

def smSmfTimerStartsCases : List StepCase :=
  [([(timerRow "it sends a PDU SESSION AUTHENTICATION COMMAND")], [], [(starts t3590)]),
   ([(timerRow "it sends a PDU SESSION MODIFICATION COMMAND")], [], [(starts t3591)]),
   ([(timerRow "it sends a PDU SESSION RELEASE COMMAND")], [], [(starts t3592)]),
   ([(timerRow "it receives the PDU SESSION MODIFICATION COMPLETE of a PDU SESSION MODIFICATION COMMAND with 5GSM cause #39")], [], [(starts t3593)]),
   ([(timerRow "it sends a SERVICE-LEVEL AUTHENTICATION COMMAND")], [], [(starts t3594)])]

/-- The SMF starts each timer of 5GS session management at the cause of start of its row in table 10.3.2. -/
abbrev smSmfTimerStarts : Rule (Step smSmfTimerStartPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smSmfTimerStartsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "it sends a PDU SESSION AUTHENTICATION COMMAND"), true)], deed := (starts t3590), done := true }
  broken := { facts := [((timerRow "it sends a PDU SESSION AUTHENTICATION COMMAND"), true)], deed := (starts t3590), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smSmfTimerStarts.watch : Watch smSmfTimerStarts where read := fun es => onlyAbout (smSmfTimerStartsCases.flatMap (·.2.2)) (networkSteps smSmfTimerStartPoint .whole es)

def smSmfTimerStopsCases : List StepCase :=
  [([(timerRow "T3590 runs and it receives the PDU SESSION AUTHENTICATION COMPLETE")], [], [(stops t3590)]),
   ([(timerRow "T3591 runs and it receives the PDU SESSION MODIFICATION COMPLETE or PDU SESSION MODIFICATION COMMAND REJECT")], [], [(stops t3591)]),
   ([(timerRow "T3592 runs and it receives the PDU SESSION RELEASE COMPLETE or learns that the delivery of the N1 SM message was skipped")], [], [(stops t3592)]),
   ([(timerRow "T3593 runs and it receives a PDU SESSION RELEASE REQUEST for this PDU session")], [], [(stops t3593)]),
   ([(timerRow "T3594 runs and it receives the SERVICE-LEVEL AUTHENTICATION COMPLETE")], [], [(stops t3594)])]

/-- The SMF stops a timer of 5GS session management that runs when what its row in table 10.3.2 gives as normal stop happens. -/
abbrev smSmfTimerStops : Rule (Step smSmfTimerStopPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smSmfTimerStopsCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3590 runs and it receives the PDU SESSION AUTHENTICATION COMPLETE"), true)], deed := (stops t3590), done := true }
  broken := { facts := [((timerRow "T3590 runs and it receives the PDU SESSION AUTHENTICATION COMPLETE"), true)], deed := (stops t3590), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smSmfTimerStops.watch : Watch smSmfTimerStops where read := fun es => onlyAbout (smSmfTimerStopsCases.flatMap (·.2.2)) (networkSteps smSmfTimerStopPoint .whole es)

def smSmfTimerExpireCases : List StepCase :=
  [([(timerRow "T3590 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION AUTHENTICATION COMMAND")]),
   ([(timerRow "T3591 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION MODIFICATION COMMAND")]),
   ([(timerRow "T3592 expired, and not for the fifth time")], [], [(timerResends "PDU SESSION RELEASE COMMAND")]),
   ([(timerRow "T3593 expired")], [], [(timerAction "performs the network-requested release of the PDU session")]),
   ([(timerRow "T3594 expired, and not for the fifth time")], [], [(timerResends "SERVICE-LEVEL AUTHENTICATION COMMAND")])]

/-- At the expiry of a timer of 5GS session management the SMF does what its row in table 10.3.2 says. -/
abbrev smSmfTimerExpire : Rule (Step smSmfTimerExpiryPoint) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smSmfTimerExpireCases
  demands x := x.done = true
  respected := { facts := [((timerRow "T3590 expired, and not for the fifth time"), true)], deed := (timerResends "PDU SESSION AUTHENTICATION COMMAND"), done := true }
  broken := { facts := [((timerRow "T3590 expired, and not for the fifth time"), true)], deed := (timerResends "PDU SESSION AUTHENTICATION COMMAND"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smSmfTimerExpire.watch : Watch smSmfTimerExpire where read := fun es => onlyAbout (smSmfTimerExpireCases.flatMap (·.2.2)) (networkSteps smSmfTimerExpiryPoint .whole es)

end FiveG.Nas
