import FiveG.Nas.State.TimerTables
import FiveG.Nas.Story

/-! The subjects of: The start, the stop and the expiry of the timers (24.501 10.2, 10.3) -/
namespace FiveG.Nas

def timerTables0Scenario : List Event :=
  story 1000 "timerTables0r0c0" (know [isUe, (timerRow "a registration fails with the registration attempt counter at 5, and the T3502 value is not zero")] ++ on mmUeTimerStartPoint [(starts t3502)] ++ ends)
  ++ story 1100 "timerTables0r0c1" (know [isUe, (timerRow "it sends a REGISTRATION REQUEST")] ++ on mmUeTimerStartPoint [(starts t3510)] ++ ends)
  ++ story 1200 "timerTables0r0c2" (know [isUe, (timerRow "a registration that is not for emergency fails with the counter below 5: failure of the lower layers, expiry of T3510, or a cause value that the registration clauses do not treat")] ++ on mmUeTimerStartPoint [(starts "T3511")] ++ ends)
  ++ story 1300 "timerTables0r0c3" (know [isUe, (timerRow "registered, without strictly periodic timer and with T3512 not deactivated, it leaves 5GMM-CONNECTED mode over 3GPP access")] ++ on mmUeTimerStartPoint [(starts t3512)] ++ ends)
  ++ story 1400 "timerTables0r0c4" (know [isUe, (timerRow "with the strictly periodic timer, its registration is completed over 3GPP access")] ++ on mmUeTimerStartPoint [(starts t3512)] ++ ends)
  ++ story 1500 "timerTables0r0c5" (know [isUe, (timerRow "it stores RAND and RES* after a 5G authentication challenge")] ++ on mmUeTimerStartPoint [(starts t3516)] ++ ends)
  ++ story 1600 "timerTables0r0c6" (know [isUe, (timerRow "it sends a SERVICE REQUEST or a CONTROL PLANE SERVICE REQUEST")] ++ on mmUeTimerStartPoint [(starts t3517)] ++ ends)
  ++ story 1700 "timerTables0r0c7" (know [isUe, (timerRow "it sends an IDENTITY RESPONSE, a REGISTRATION REQUEST or a DEREGISTRATION REQUEST with a SUCI that it has just generated")] ++ on mmUeTimerStartPoint [(starts t3519)] ++ ends)
  ++ story 1800 "timerTables0r0c8" (know [isUe, (timerRow "it sends an AUTHENTICATION FAILURE with cause #20, #21, #26 or #71, or an AUTHENTICATION RESPONSE with an EAP-response after it found an error")] ++ on mmUeTimerStartPoint [(starts t3520)] ++ ends)
  ++ story 1900 "timerTables0r0c9" (know [isUe, (timerRow "it sends a DEREGISTRATION REQUEST that is not due to a switch off")] ++ on mmUeTimerStartPoint [(starts t3521)] ++ ends)
  ++ story 2000 "timerTables0r0c10" (know [isUe, (timerRow "T3517 expires with the service request attempt counter at 5 or more, out of emergency")] ++ on mmUeTimerStartPoint [(starts t3525)] ++ ends)
  ++ story 2100 "timerTables0r0c11" (know [isUe, (timerRow "it receives a message after which 5.3.1.3 has T3540 started without leaving it the choice")] ++ on mmUeTimerStartPoint [(starts t3540)] ++ ends)
  ++ story 2200 "timerTables0r0c12" (know [isUe, (timerRow "registered, it enters 5GMM-IDLE mode over non-3GPP access")] ++ on mmUeTimerStartPoint [(starts non3gppDeregTimer)] ++ ends)
  ++ story 2300 "timerTables0r0c13" (know [isUe, (timerRow "it receives an S-NSSAI rejected because the maximum number of UEs is reached, with a back-off timer value that is not zero")] ++ on mmUeTimerStartPoint [(starts t3526)] ++ ends)
  ++ story 2400 "timerTables0r0c14" (know [isUe, (timerRow "it sends a RELAY KEY REQUEST or a RELAY AUTHENTICATION RESPONSE")] ++ on mmUeTimerStartPoint [(starts "T3527")] ++ ends)

def timerTables0Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 1"
  members := [⟨mmUeTimerStarts.watch⟩]
  scenario := timerTables0Scenario
  together := Or.inr (by decide +kernel)

def timerTables1Scenario : List Event :=
  story 1000 "timerTables1r0c0" (know [isUe, (timerRow "T3502 runs and it sends a REGISTRATION REQUEST")] ++ on mmUeTimerStopPoint [(stops t3502)] ++ ends)
  ++ story 1100 "timerTables1r0c1" (know [isUe, (timerRow "T3510 runs and it receives the REGISTRATION ACCEPT or REGISTRATION REJECT")] ++ on mmUeTimerStopPoint [(stops t3510)] ++ ends)
  ++ story 1200 "timerTables1r0c2" (know [isUe, (timerRow "T3511 runs and it sends a REGISTRATION REQUEST")] ++ on mmUeTimerStopPoint [(stops "T3511")] ++ ends)
  ++ story 1300 "timerTables1r0c3" (know [isUe, (timerRow "T3511 runs and it enters 5GMM-CONNECTED mode in the conditions of 5.5.1.3.7")] ++ on mmUeTimerStopPoint [(stops "T3511")] ++ ends)
  ++ story 1400 "timerTables1r0c4" (know [isUe, (timerRow "T3512 runs and it enters 5GMM-DEREGISTERED over 3GPP access")] ++ on mmUeTimerStopPoint [(stops t3512)] ++ ends)
  ++ story 1500 "timerTables1r0c5" (know [isUe, (timerRow "T3512 runs and, without strictly periodic timer, it enters 5GMM-CONNECTED mode over 3GPP access")] ++ on mmUeTimerStopPoint [(stops t3512)] ++ ends)
  ++ story 1600 "timerTables1r0c6" (know [isUe, (timerRow "T3516 runs and it receives a SECURITY MODE COMMAND, SERVICE REJECT, REGISTRATION ACCEPT or AUTHENTICATION REJECT")] ++ on mmUeTimerStopPoint [(stops t3516)] ++ ends)
  ++ story 1700 "timerTables1r0c7" (know [isUe, (timerRow "T3516 runs and it sends an AUTHENTICATION FAILURE")] ++ on mmUeTimerStopPoint [(stops t3516)] ++ ends)
  ++ story 1800 "timerTables1r0c8" (know [isUe, (timerRow "T3516 runs and it enters 5GMM-DEREGISTERED, 5GMM-NULL or 5GMM-IDLE mode")] ++ on mmUeTimerStopPoint [(stops t3516)] ++ ends)
  ++ story 1900 "timerTables1r0c9" (know [isUe, (timerRow "T3517 runs for a service request that is not of case h) and it receives the SERVICE ACCEPT or SERVICE REJECT")] ++ on mmUeTimerStopPoint [(stops t3517)] ++ ends)
  ++ story 2000 "timerTables1r0c10" (know [isUe, (timerRow "T3517 runs for a service request of case h) and the lower layers say that it changed to S1 mode or to E-UTRA connected to 5GCN")] ++ on mmUeTimerStopPoint [(stops t3517)] ++ ends)
  ++ story 2100 "timerTables1r0c11" (know [isUe, (timerRow "T3519 runs and it receives a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND with a new 5G-GUTI, or the DEREGISTRATION ACCEPT")] ++ on mmUeTimerStopPoint [(stops t3519)] ++ ends)
  ++ story 2200 "timerTables1r0c12" (know [isUe, (timerRow "T3520 runs and it receives an AUTHENTICATION REQUEST, AUTHENTICATION REJECT or SECURITY MODE COMMAND")] ++ on mmUeTimerStopPoint [(stops t3520)] ++ ends)
  ++ story 2300 "timerTables1r0c13" (know [isUe, (timerRow "T3520 runs and it enters 5GMM-IDLE mode, or the lower layers say that the AUTHENTICATION FAILURE was not transmitted")] ++ on mmUeTimerStopPoint [(stops t3520)] ++ ends)
  ++ story 2400 "timerTables1r0c14" (know [isUe, (timerRow "T3521 runs and it receives the DEREGISTRATION ACCEPT")] ++ on mmUeTimerStopPoint [(stops t3521)] ++ ends)
  ++ story 2500 "timerTables1r0c15" (know [isUe, (timerRow "T3525 runs and it enters a state other than 5GMM-REGISTERED.NORMAL-SERVICE and 5GMM-REGISTERED.NON-ALLOWED-SERVICE")] ++ on mmUeTimerStopPoint [(stops t3525)] ++ ends)
  ++ story 2600 "timerTables1r0c16" (know [isUe, (timerRow "T3525 runs and it camps on another PLMN or SNPN than the one where T3525 started")] ++ on mmUeTimerStopPoint [(stops t3525)] ++ ends)
  ++ story 2700 "timerTables1r0c17" (know [isUe, (timerRow "T3525 runs and user-plane resources are established with the network")] ++ on mmUeTimerStopPoint [(stops t3525)] ++ ends)
  ++ story 2800 "timerTables1r0c18" (know [isUe, (timerRow "T3540 runs and the N1 NAS signalling connection is released")] ++ on mmUeTimerStopPoint [(stops t3540)] ++ ends)
  ++ story 2900 "timerTables1r0c19" (know [isUe, (timerRow "the non-3GPP de-registration timer runs and the N1 NAS signalling connection over non-3GPP access is established")] ++ on mmUeTimerStopPoint [(stops non3gppDeregTimer)] ++ ends)
  ++ story 3000 "timerTables1r0c20" (know [isUe, (timerRow "the non-3GPP de-registration timer runs and it enters 5GMM-DEREGISTERED over non-3GPP access")] ++ on mmUeTimerStopPoint [(stops non3gppDeregTimer)] ++ ends)
  ++ story 3100 "timerTables1r0c21" (know [isUe, (timerRow "T3526 runs for an S-NSSAI and this S-NSSAI is deleted from the rejected NSSAI for the maximum number of UEs reached")] ++ on mmUeTimerStopPoint [(stops t3526)] ++ ends)
  ++ story 3200 "timerTables1r0c22" (know [isUe, (timerRow "T3527 runs and it receives a RELAY KEY ACCEPT, RELAY KEY REJECT or RELAY AUTHENTICATION REQUEST")] ++ on mmUeTimerStopPoint [(stops "T3527")] ++ ends)

def timerTables1Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 2"
  members := [⟨mmUeTimerStops.watch⟩]
  scenario := timerTables1Scenario
  together := Or.inr (by decide +kernel)

def timerTables2Scenario : List Event :=
  story 1000 "timerTables2r0c0" (know [isUe, (timerRow "T3502 expired and the registration is still required")] ++ on mmUeTimerExpiryPoint [(timerAction "initiates the registration")] ++ ends)
  ++ story 1100 "timerTables2r0c1" (know [isUe, (timerRow "T3510 expired in a registration that is not for emergency, with the registration attempt counter now below 5")] ++ on mmUeTimerExpiryPoint [(starts "T3511")] ++ ends)
  ++ story 1200 "timerTables2r0c2" (know [isUe, (timerRow "T3510 expired in a registration, with the registration attempt counter now at 5 and a T3502 value other than zero")] ++ on mmUeTimerExpiryPoint [(starts t3502)] ++ ends)
  ++ story 1300 "timerTables2r0c3" (know [isUe, (timerRow "T3511 expired and the registration is still required")] ++ on mmUeTimerExpiryPoint [(timerResends "REGISTRATION REQUEST")] ++ ends)
  ++ story 1400 "timerTables2r0c4" (know [isUe, (timerRow "T3512 expired in 5GMM-IDLE mode, out of an emergency registration")] ++ on mmUeTimerExpiryPoint [(timerAction "initiates the periodic registration update")] ++ ends)
  ++ story 1500 "timerTables2r0c5" (know [isUe, (timerRow "T3512 expired in 5GMM-CONNECTED mode")] ++ on mmUeTimerExpiryPoint [(timerAction "starts T3512 again")] ++ ends)
  ++ story 1600 "timerTables2r0c6" (know [isUe, (timerRow "T3512 expired during a registration for emergency services")] ++ on mmUeTimerExpiryPoint [(timerAction "de-registers locally")] ++ ends)
  ++ story 1700 "timerTables2r0c7" (know [isUe, (timerRow "T3516 expired")] ++ on mmUeTimerExpiryPoint [(timerAction "deletes the stored RAND and RES*")] ++ ends)
  ++ story 1800 "timerTables2r0c8" (know [isUe, (timerRow "T3517 expired")] ++ on mmUeTimerExpiryPoint [(timerAction "aborts the service request procedure")] ++ ends)
  ++ story 1900 "timerTables2r0c9" (know [isUe, (timerRow "T3519 expired")] ++ on mmUeTimerExpiryPoint [(timerAction "deletes the stored SUCI")] ++ ends)
  ++ story 2000 "timerTables2r0c10" (know [isUe, (timerRow "T3520 expired for the first time, in an emergency registration or with an emergency PDU session")] ++ on mmUeTimerExpiryPoint [(timerAction "does what 5.4.1.2.4.5 and 5.4.1.3.7 have for the items of this failure in case of emergency")] ++ ends)
  ++ story 2100 "timerTables2r0c11" (know [isUe, (timerRow "T3521 expired, and not for the fifth time")] ++ on mmUeTimerExpiryPoint [(timerResends "DEREGISTRATION REQUEST")] ++ ends)
  ++ story 2200 "timerTables2r0c12" (know [isUe, (timerRow "T3540 expired")] ++ on mmUeTimerExpiryPoint [(timerAction "releases the N1 NAS signalling connection")] ++ ends)
  ++ story 2300 "timerTables2r0c13" (know [isUe, (timerRow "T3540 of case c), d) or e) of 5.3.1.3 expired")] ++ on mmUeTimerExpiryPoint [(timerAction "initiates the registration that this case asks for")] ++ ends)
  ++ story 2400 "timerTables2r0c14" (know [isUe, (timerRow "the non-3GPP de-registration timer expired")] ++ on mmUeTimerExpiryPoint [(timerAction "de-registers implicitly for non-3GPP access")] ++ ends)
  ++ story 2500 "timerTables2r0c15" (know [isUe, (timerRow "T3526 of an S-NSSAI expired")] ++ on mmUeTimerExpiryPoint [(timerAction "removes this S-NSSAI from the rejected NSSAI for the maximum number of UEs reached")] ++ ends)
  ++ story 2600 "timerTables2r0c16" (know [isUe, (timerRow "T3527 of a RELAY KEY REQUEST expired, and the procedure is not yet to be aborted")] ++ on mmUeTimerExpiryPoint [(timerResends "RELAY KEY REQUEST")] ++ ends)
  ++ story 2700 "timerTables2r1c0" (know [isUe] ++ on t3525Over [servesAgain] ++ ends)
  ++ story 2800 "timerTables2r2c0" (know [isUe] ++ lack [t3520InEmergency] ++ on t3520OverOnce [distrustsNetwork] ++ ends)
  ++ story 2900 "timerTables2r3c0" (know [isNetwork, (timerRow "it initiates a paging")] ++ on mmAmfTimerStartPoint [(starts t3513)] ++ ends)
  ++ story 3000 "timerTables2r3c1" (know [isNetwork, (timerRow "it sends a DEREGISTRATION REQUEST")] ++ on mmAmfTimerStartPoint [(starts t3522)] ++ ends)
  ++ story 3100 "timerTables2r3c2" (know [isNetwork, (timerRow "it sends a REGISTRATION ACCEPT that has to be answered by a REGISTRATION COMPLETE")] ++ on mmAmfTimerStartPoint [(starts "T3550")] ++ ends)
  ++ story 3200 "timerTables2r3c3" (know [isNetwork, (timerRow "it sends a CONFIGURATION UPDATE COMMAND that asks for an acknowledgement")] ++ on mmAmfTimerStartPoint [(starts t3555)] ++ ends)
  ++ story 3300 "timerTables2r3c4" (know [isNetwork, (timerRow "it sends an AUTHENTICATION REQUEST or a SECURITY MODE COMMAND")] ++ on mmAmfTimerStartPoint [(starts t3560)] ++ ends)
  ++ story 3400 "timerTables2r3c5" (know [isNetwork, (timerRow "it sends a NOTIFICATION")] ++ on mmAmfTimerStartPoint [(starts t3565)] ++ ends)
  ++ story 3500 "timerTables2r3c6" (know [isNetwork, (timerRow "it sends an IDENTITY REQUEST")] ++ on mmAmfTimerStartPoint [(starts t3570)] ++ ends)
  ++ story 3600 "timerTables2r3c7" (know [isNetwork, (timerRow "it sends a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND")] ++ on mmAmfTimerStartPoint [(starts t3575)] ++ ends)
  ++ story 3700 "timerTables2r3c8" (know [isNetwork, (timerRow "a UE to which it gave MICO mode with an active time value enters 5GMM-IDLE mode over 3GPP access")] ++ on mmAmfTimerStartPoint [(starts activeTimer)] ++ ends)
  ++ story 3800 "timerTables2r3c9" (know [isNetwork, (timerRow "the mobile reachable timer of a UE not registered for emergency services expires in 5GMM-IDLE mode")] ++ on mmAmfTimerStartPoint [(starts implicitTimer)] ++ ends)
  ++ story 3900 "timerTables2r3c10" (know [isNetwork, (timerRow "a UE in MICO mode enters 5GMM-IDLE mode over 3GPP access and the strictly periodic monitoring timer does not run")] ++ on mmAmfTimerStartPoint [(starts implicitTimer)] ++ ends)
  ++ story 4000 "timerTables2r3c11" (know [isNetwork, (timerRow "the strictly periodic monitoring timer expires in 5GMM-IDLE mode")] ++ on mmAmfTimerStartPoint [(starts implicitTimer)] ++ ends)
  ++ story 4100 "timerTables2r3c12" (know [isNetwork, (timerRow "a UE that is not in MICO mode enters 5GMM-IDLE mode over 3GPP access")] ++ on mmAmfTimerStartPoint [(starts reachableTimer)] ++ ends)
  ++ story 4200 "timerTables2r3c13" (know [isNetwork, (timerRow "a UE enters 5GMM-IDLE mode over non-3GPP access")] ++ on mmAmfTimerStartPoint [(starts non3gppImplicitTimer)] ++ ends)
  ++ story 4300 "timerTables2r3c14" (know [isNetwork, (timerRow "a registration is completed over 3GPP access for a UE told that the strictly periodic registration timer is supported")] ++ on mmAmfTimerStartPoint [(starts strictTimer)] ++ ends)

def timerTables2Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 3"
  members := [⟨mmUeTimerExpire.watch⟩, ⟨mayServeAfterT3525.watch⟩, ⟨distrustsAfterT3520.watch⟩, ⟨mmAmfTimerStarts.watch⟩]
  scenario := timerTables2Scenario
  together := Or.inr (by decide +kernel)

def timerTables3Scenario : List Event :=
  story 1000 "timerTables3r0c0" (know [isNetwork, (timerRow "T3513 runs and the paging is completed as 5.6.2.2.1 says")] ++ on mmAmfTimerStopPoint [(stops t3513)] ++ ends)
  ++ story 1100 "timerTables3r0c1" (know [isNetwork, (timerRow "T3522 runs and it receives the DEREGISTRATION ACCEPT")] ++ on mmAmfTimerStopPoint [(stops t3522)] ++ ends)
  ++ story 1200 "timerTables3r0c2" (know [isNetwork, (timerRow "T3550 runs and it receives the REGISTRATION COMPLETE")] ++ on mmAmfTimerStopPoint [(stops "T3550")] ++ ends)
  ++ story 1300 "timerTables3r0c3" (know [isNetwork, (timerRow "T3555 runs and it receives the CONFIGURATION UPDATE COMPLETE")] ++ on mmAmfTimerStopPoint [(stops t3555)] ++ ends)
  ++ story 1400 "timerTables3r0c4" (know [isNetwork, (timerRow "T3560 runs for an authentication and it receives the AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE")] ++ on mmAmfTimerStopPoint [(stops t3560)] ++ ends)
  ++ story 1500 "timerTables3r0c5" (know [isNetwork, (timerRow "T3560 runs for a security mode control and it receives the SECURITY MODE COMPLETE or SECURITY MODE REJECT")] ++ on mmAmfTimerStopPoint [(stops t3560)] ++ ends)
  ++ story 1600 "timerTables3r0c6" (know [isNetwork, (timerRow "T3565 runs and it receives a SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, NOTIFICATION RESPONSE, REGISTRATION REQUEST or DEREGISTRATION REQUEST")] ++ on mmAmfTimerStopPoint [(stops t3565)] ++ ends)
  ++ story 1700 "timerTables3r0c7" (know [isNetwork, (timerRow "T3565 runs and it receives an NGAP UE context resume request")] ++ on mmAmfTimerStopPoint [(stops t3565)] ++ ends)
  ++ story 1800 "timerTables3r0c8" (know [isNetwork, (timerRow "T3570 runs and it receives the IDENTITY RESPONSE")] ++ on mmAmfTimerStopPoint [(stops t3570)] ++ ends)
  ++ story 1900 "timerTables3r0c9" (know [isNetwork, (timerRow "T3575 runs and it receives the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE")] ++ on mmAmfTimerStopPoint [(stops t3575)] ++ ends)
  ++ story 2000 "timerTables3r0c10" (know [isNetwork, (timerRow "the active timer runs and an N1 NAS signalling connection is established")] ++ on mmAmfTimerStopPoint [(stops activeTimer)] ++ ends)
  ++ story 2100 "timerTables3r0c11" (know [isNetwork, (timerRow "the implicit de-registration timer runs and an N1 NAS signalling connection over 3GPP access is established")] ++ on mmAmfTimerStopPoint [(stops implicitTimer)] ++ ends)
  ++ story 2200 "timerTables3r0c12" (know [isNetwork, (timerRow "the mobile reachable timer runs and an N1 NAS signalling connection over 3GPP access is established")] ++ on mmAmfTimerStopPoint [(stops reachableTimer)] ++ ends)
  ++ story 2300 "timerTables3r0c13" (know [isNetwork, (timerRow "the non-3GPP implicit de-registration timer runs and an N1 NAS signalling connection over non-3GPP access is established")] ++ on mmAmfTimerStopPoint [(stops non3gppImplicitTimer)] ++ ends)
  ++ story 2400 "timerTables3r0c14" (know [isNetwork, (timerRow "the strictly periodic monitoring timer runs and the UE enters 5GMM-DEREGISTERED")] ++ on mmAmfTimerStopPoint [(stops strictTimer)] ++ ends)
  ++ story 2500 "timerTables3r1c0" (know [isNetwork, (timerRow "T3522 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "DEREGISTRATION REQUEST")] ++ ends)
  ++ story 2600 "timerTables3r1c1" (know [isNetwork, (timerRow "T3550 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "REGISTRATION ACCEPT")] ++ ends)
  ++ story 2700 "timerTables3r1c2" (know [isNetwork, (timerRow "T3555 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "CONFIGURATION UPDATE COMMAND")] ++ ends)
  ++ story 2800 "timerTables3r1c3" (know [isNetwork, (timerRow "T3560 of an authentication expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "AUTHENTICATION REQUEST")] ++ ends)
  ++ story 2900 "timerTables3r1c4" (know [isNetwork, (timerRow "T3560 of a security mode control expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "SECURITY MODE COMMAND")] ++ ends)
  ++ story 3000 "timerTables3r1c5" (know [isNetwork, (timerRow "T3565 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "NOTIFICATION")] ++ ends)
  ++ story 3100 "timerTables3r1c6" (know [isNetwork, (timerRow "T3570 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "IDENTITY REQUEST")] ++ ends)
  ++ story 3200 "timerTables3r1c7" (know [isNetwork, (timerRow "T3575 expired, and not for the fifth time")] ++ on mmAmfTimerExpiryPoint [(timerResends "NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND")] ++ ends)
  ++ story 3300 "timerTables3r1c8" (know [isNetwork, (timerRow "the active timer expired")] ++ on mmAmfTimerExpiryPoint [(timerAction "activates MICO mode for the UE")] ++ ends)
  ++ story 3400 "timerTables3r1c9" (know [isNetwork, (timerRow "the implicit de-registration timer expired")] ++ on mmAmfTimerExpiryPoint [(timerAction "de-registers the UE implicitly")] ++ ends)
  ++ story 3500 "timerTables3r1c10" (know [isNetwork, (timerRow "the mobile reachable timer of a UE registered for emergency services expired")] ++ on mmAmfTimerExpiryPoint [(timerAction "de-registers the UE implicitly")] ++ ends)
  ++ story 3600 "timerTables3r1c11" (know [isNetwork, (timerRow "the non-3GPP implicit de-registration timer expired")] ++ on mmAmfTimerExpiryPoint [(timerAction "de-registers the UE implicitly for non-3GPP access")] ++ ends)
  ++ story 3700 "timerTables3r1c12" (know [isNetwork, (timerRow "the strictly periodic monitoring timer expired in 5GMM-IDLE mode")] ++ on mmAmfTimerExpiryPoint [(starts implicitTimer)] ++ ends)
  ++ story 3800 "timerTables3r1c13" (know [isNetwork, (timerRow "the strictly periodic monitoring timer expired in 5GMM-CONNECTED mode")] ++ on mmAmfTimerExpiryPoint [(starts strictTimer)] ++ ends)

def timerTables3Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 4"
  members := [⟨mmAmfTimerStops.watch⟩, ⟨mmAmfTimerExpire.watch⟩]
  scenario := timerTables3Scenario
  together := Or.inr (by decide +kernel)

def timerTables4Scenario : List Event :=
  story 1000 "timerTables4r0c0" (know [isUe, (timerRow "it sends a PDU SESSION ESTABLISHMENT REQUEST")] ++ on smUeTimerStartPoint [(starts t3580)] ++ ends)
  ++ story 1100 "timerTables4r0c1" (know [isUe, (timerRow "it sends a PDU SESSION MODIFICATION REQUEST")] ++ on smUeTimerStartPoint [(starts t3581)] ++ ends)
  ++ story 1200 "timerTables4r0c2" (know [isUe, (timerRow "it sends a PDU SESSION RELEASE REQUEST")] ++ on smUeTimerStartPoint [(starts t3582)] ++ ends)
  ++ story 1300 "timerTables4r0c3" (know [isUe, (timerRow "it creates or updates a derived QoS rule")] ++ on smUeTimerStartPoint [(starts t3583)] ++ ends)
  ++ story 1400 "timerTables4r0c4" (know [isUe, (timerRow "it receives a PDU SESSION ESTABLISHMENT REJECT, PDU SESSION MODIFICATION REJECT or PDU SESSION RELEASE COMMAND with 5GSM cause #67 and a T3584 value that is neither zero nor deactivated")] ++ on smUeTimerStartPoint [(starts t3584)] ++ ends)
  ++ story 1500 "timerTables4r0c5" (know [isUe, (timerRow "its 5GSM request comes back in a DL NAS TRANSPORT with 5GMM cause #67 and a T3584 value that is neither zero nor deactivated")] ++ on smUeTimerStartPoint [(starts t3584)] ++ ends)
  ++ story 1600 "timerTables4r0c6" (know [isUe, (timerRow "it receives a PDU SESSION ESTABLISHMENT REJECT, PDU SESSION MODIFICATION REJECT or PDU SESSION RELEASE COMMAND with 5GSM cause #69 and a T3585 value that is neither zero nor deactivated")] ++ on smUeTimerStartPoint [(starts t3585)] ++ ends)
  ++ story 1700 "timerTables4r0c7" (know [isUe, (timerRow "its 5GSM request comes back in a DL NAS TRANSPORT with 5GMM cause #69 and a T3585 value that is neither zero nor deactivated")] ++ on smUeTimerStartPoint [(starts t3585)] ++ ends)
  ++ story 1800 "timerTables4r0c8" (know [isUe, (timerRow "it sends a REMOTE UE REPORT")] ++ on smUeTimerStartPoint [(starts t3586)] ++ ends)
  ++ story 1900 "timerTables4r0c9" (know [isUe, (timerRow "a PDU SESSION MODIFICATION COMMAND or PDU SESSION ESTABLISHMENT ACCEPT rejects its MBS join because the multicast MBS session has not started or will not start soon, with an MBS back-off timer value")] ++ on smUeTimerStartPoint [(starts t3587)] ++ ends)
  ++ story 2000 "timerTables4r1c0" (know [isUe, (timerRow "T3580 runs and it receives the PDU SESSION ESTABLISHMENT ACCEPT or PDU SESSION ESTABLISHMENT REJECT of its request")] ++ on smUeTimerStopPoint [(stops t3580)] ++ ends)
  ++ story 2100 "timerTables4r1c1" (know [isUe, (timerRow "T3580 runs and its PDU SESSION ESTABLISHMENT REQUEST comes back in a DL NAS TRANSPORT with 5GMM cause #22, #28, #65, #67, #69, #90, #91 or #92")] ++ on smUeTimerStopPoint [(stops t3580)] ++ ends)
  ++ story 2200 "timerTables4r1c2" (know [isUe, (timerRow "T3581 runs and it receives the PDU SESSION MODIFICATION COMMAND with the same PTI, or the PDU SESSION MODIFICATION REJECT")] ++ on smUeTimerStopPoint [(stops t3581)] ++ ends)
  ++ story 2300 "timerTables4r1c3" (know [isUe, (timerRow "T3581 runs and its PDU SESSION MODIFICATION REQUEST comes back in a DL NAS TRANSPORT with 5GMM cause #22, #28, #67, #69 or #90")] ++ on smUeTimerStopPoint [(stops t3581)] ++ ends)
  ++ story 2400 "timerTables4r1c4" (know [isUe, (timerRow "T3582 runs and it receives the PDU SESSION RELEASE COMMAND with the same PTI, or the PDU SESSION RELEASE REJECT")] ++ on smUeTimerStopPoint [(stops t3582)] ++ ends)
  ++ story 2500 "timerTables4r1c5" (know [isUe, (timerRow "T3583 runs and it deletes the derived QoS rule")] ++ on smUeTimerStopPoint [(stops t3583)] ++ ends)
  ++ story 2600 "timerTables4r1c6" (know [isUe, (timerRow "T3584 runs and, for what it bars, it receives a PDU SESSION RELEASE COMMAND, PDU SESSION MODIFICATION COMMAND or PDU SESSION AUTHENTICATION COMMAND")] ++ on smUeTimerStopPoint [(stops t3584)] ++ ends)
  ++ story 2700 "timerTables4r1c7" (know [isUe, (timerRow "T3584 runs and it receives a DEREGISTRATION REQUEST that asks for a re-registration")] ++ on smUeTimerStopPoint [(stops t3584)] ++ ends)
  ++ story 2800 "timerTables4r1c8" (know [isUe, (timerRow "T3584 runs and it receives a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND by which 4.6.2.2 ends it")] ++ on smUeTimerStopPoint [(stops t3584)] ++ ends)
  ++ story 2900 "timerTables4r1c9" (know [isUe, (timerRow "T3584 runs and, for what it bars, CIoT user data comes in a DL NAS TRANSPORT without a 5GMM cause")] ++ on smUeTimerStopPoint [(stops t3584)] ++ ends)
  ++ story 3000 "timerTables4r1c10" (know [isUe, (timerRow "T3585 runs and, for what it bars, it receives a PDU SESSION RELEASE COMMAND, PDU SESSION MODIFICATION COMMAND or PDU SESSION AUTHENTICATION COMMAND")] ++ on smUeTimerStopPoint [(stops t3585)] ++ ends)
  ++ story 3100 "timerTables4r1c11" (know [isUe, (timerRow "T3585 runs and it receives a DEREGISTRATION REQUEST that asks for a re-registration")] ++ on smUeTimerStopPoint [(stops t3585)] ++ ends)
  ++ story 3200 "timerTables4r1c12" (know [isUe, (timerRow "T3585 runs and it receives a REGISTRATION ACCEPT or CONFIGURATION UPDATE COMMAND by which 4.6.2.2 ends it")] ++ on smUeTimerStopPoint [(stops t3585)] ++ ends)
  ++ story 3300 "timerTables4r1c13" (know [isUe, (timerRow "T3585 runs and, for what it bars, CIoT user data comes in a DL NAS TRANSPORT without a 5GMM cause")] ++ on smUeTimerStopPoint [(stops t3585)] ++ ends)
  ++ story 3400 "timerTables4r1c14" (know [isUe, (timerRow "T3586 runs and it receives the REMOTE UE REPORT RESPONSE")] ++ on smUeTimerStopPoint [(stops t3586)] ++ ends)
  ++ story 3500 "timerTables4r2c0" (know [isUe, (timerRow "T3580 expired, and not for the fifth time")] ++ on smUeTimerExpiryPoint [(timerResends "PDU SESSION ESTABLISHMENT REQUEST")] ++ ends)
  ++ story 3600 "timerTables4r2c1" (know [isUe, (timerRow "T3581 expired, and not for the fifth time")] ++ on smUeTimerExpiryPoint [(timerResends "PDU SESSION MODIFICATION REQUEST")] ++ ends)
  ++ story 3700 "timerTables4r2c2" (know [isUe, (timerRow "T3582 expired, and not for the fifth time")] ++ on smUeTimerExpiryPoint [(timerResends "PDU SESSION RELEASE REQUEST")] ++ ends)
  ++ story 3800 "timerTables4r2c3" (know [isUe, (timerRow "T3583 of a derived QoS rule expired")] ++ on smUeTimerExpiryPoint [(timerAction "deletes this derived QoS rule")] ++ ends)
  ++ story 3900 "timerTables4r2c4" (know [isUe, (timerRow "T3586 expired for the first or the second time")] ++ on smUeTimerExpiryPoint [(timerResends "REMOTE UE REPORT")] ++ ends)
  ++ story 4000 "timerTables4r2c5" (know [isUe, (timerRow "T3586 expired for the third time")] ++ on smUeTimerExpiryPoint [(timerAction "aborts the remote UE report procedure")] ++ ends)
  ++ story 4100 "timerTables4r2c6" (know [isUe, (timerRow "T3587 expired and it still needs the multicast MBS session")] ++ on smUeTimerExpiryPoint [(timerAction "asks to join this multicast MBS session")] ++ ends)

def timerTables4Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 5"
  members := [⟨smUeTimerStarts.watch⟩, ⟨smUeTimerStops.watch⟩, ⟨smUeTimerExpire.watch⟩]
  scenario := timerTables4Scenario
  together := Or.inr (by decide +kernel)

def timerTables5Scenario : List Event :=
  story 1000 "timerTables5r0c0" (know [isNetwork, (timerRow "it sends a PDU SESSION AUTHENTICATION COMMAND")] ++ on smSmfTimerStartPoint [(starts t3590)] ++ ends)
  ++ story 1100 "timerTables5r0c1" (know [isNetwork, (timerRow "it sends a PDU SESSION MODIFICATION COMMAND")] ++ on smSmfTimerStartPoint [(starts t3591)] ++ ends)
  ++ story 1200 "timerTables5r0c2" (know [isNetwork, (timerRow "it sends a PDU SESSION RELEASE COMMAND")] ++ on smSmfTimerStartPoint [(starts t3592)] ++ ends)
  ++ story 1300 "timerTables5r0c3" (know [isNetwork, (timerRow "it receives the PDU SESSION MODIFICATION COMPLETE of a PDU SESSION MODIFICATION COMMAND with 5GSM cause #39")] ++ on smSmfTimerStartPoint [(starts t3593)] ++ ends)
  ++ story 1400 "timerTables5r0c4" (know [isNetwork, (timerRow "it sends a SERVICE-LEVEL AUTHENTICATION COMMAND")] ++ on smSmfTimerStartPoint [(starts t3594)] ++ ends)
  ++ story 1500 "timerTables5r1c0" (know [isNetwork, (timerRow "T3590 runs and it receives the PDU SESSION AUTHENTICATION COMPLETE")] ++ on smSmfTimerStopPoint [(stops t3590)] ++ ends)
  ++ story 1600 "timerTables5r1c1" (know [isNetwork, (timerRow "T3591 runs and it receives the PDU SESSION MODIFICATION COMPLETE or PDU SESSION MODIFICATION COMMAND REJECT")] ++ on smSmfTimerStopPoint [(stops t3591)] ++ ends)
  ++ story 1700 "timerTables5r1c2" (know [isNetwork, (timerRow "T3592 runs and it receives the PDU SESSION RELEASE COMPLETE or learns that the delivery of the N1 SM message was skipped")] ++ on smSmfTimerStopPoint [(stops t3592)] ++ ends)
  ++ story 1800 "timerTables5r1c3" (know [isNetwork, (timerRow "T3593 runs and it receives a PDU SESSION RELEASE REQUEST for this PDU session")] ++ on smSmfTimerStopPoint [(stops t3593)] ++ ends)
  ++ story 1900 "timerTables5r1c4" (know [isNetwork, (timerRow "T3594 runs and it receives the SERVICE-LEVEL AUTHENTICATION COMPLETE")] ++ on smSmfTimerStopPoint [(stops t3594)] ++ ends)
  ++ story 2000 "timerTables5r2c0" (know [isNetwork, (timerRow "T3590 expired, and not for the fifth time")] ++ on smSmfTimerExpiryPoint [(timerResends "PDU SESSION AUTHENTICATION COMMAND")] ++ ends)
  ++ story 2100 "timerTables5r2c1" (know [isNetwork, (timerRow "T3591 expired, and not for the fifth time")] ++ on smSmfTimerExpiryPoint [(timerResends "PDU SESSION MODIFICATION COMMAND")] ++ ends)
  ++ story 2200 "timerTables5r2c2" (know [isNetwork, (timerRow "T3592 expired, and not for the fifth time")] ++ on smSmfTimerExpiryPoint [(timerResends "PDU SESSION RELEASE COMMAND")] ++ ends)
  ++ story 2300 "timerTables5r2c3" (know [isNetwork, (timerRow "T3593 expired")] ++ on smSmfTimerExpiryPoint [(timerAction "performs the network-requested release of the PDU session")] ++ ends)
  ++ story 2400 "timerTables5r2c4" (know [isNetwork, (timerRow "T3594 expired, and not for the fifth time")] ++ on smSmfTimerExpiryPoint [(timerResends "SERVICE-LEVEL AUTHENTICATION COMMAND")] ++ ends)

def timerTables5Subject : Subject where
  title := "The start, the stop and the expiry of the timers (24.501 10.2, 10.3), part 6"
  members := [⟨smSmfTimerStarts.watch⟩, ⟨smSmfTimerStops.watch⟩, ⟨smSmfTimerExpire.watch⟩]
  scenario := timerTables5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
