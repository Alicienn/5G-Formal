import FiveG.Nas.General.Vocabulary
import FiveG.Nas.Mobility.Vocabulary

/-! What the UE-requested PDU session establishment of 24.501 6.4.1 adds to the vocabulary of `FiveG/Nas/Session/Vocabulary.lean`. It only adds: nothing here changes a word that exists.

## Writing a course of events

The forms are those of the session vocabulary: causes `smCause`, deeds `smDeed`, `setsSm field value` and `initiates proc`, facts `fact`. Each cause below says when it comes, and each deed what it changes in the state the node had.

* **At the UE.** `wantsEstablishment`: the UE is about to send a PDU SESSION ESTABLISHMENT REQUEST, because upper layers ask connectivity or for a handover or a transfer; the facts before it describe the request and the UE. `buildsSmRequest` with the fact `buildsEstablishment` (session vocabulary): it fills the request, and each deed is something the request carries or a value it gets; `transportsSm` sends it. `getsEstablishmentAccept`, `getsEstablishmentReject`: the answer of the network arrives for the request under way; the facts describe the request, the answer and the PDU session. `establishmentNotForwarded`: the 5GMM sublayer tells the 5GSM sublayer that the request was not forwarded, with `notForwardedFor reason`. `t3580Expires`: T3580 expires while the procedure is under way, with `fifthT3580` on its fifth expiry. `getsNetworkSm` with `establishingIt`: a release or modification command comes while the request waits for its answer. `notifiedNon3gpp`, `establishmentCut`: a NOTIFICATION, or the release of the N1 NAS signalling connection, during the procedure.
* **At the network.** `getsEstablishmentRequest` of the session vocabulary is the request itself, before any decision; `acceptsSession`: the SMF has accepted the connectivity and builds the PDU SESSION ESTABLISHMENT ACCEPT; `rejectsEstablishment`: it rejects it and builds the PDU SESSION ESTABLISHMENT REJECT; `acceptNotForwarded`: it learns that the accept did not reach the UE.
* **Back-off and retry.** `getsEstablishmentReject` with `smCauseIs n` is the reject with this 5GSM cause; `backOffInMessage`, `backOffValueIs` and `withIe` say what it has. `wantsSm` with `blockedBy timer` is a new 5GSM procedure while this timer runs or is deactivated for what it is for; `leftNetworkOnly timer`, when the timer holds only in the network left. `changesNetwork` is a change of PLMN or SNPN, an inter-system change or a registration over the other access.
* **A deed changes the state as its words say.** `stops t3580` leaves T3580 stopped; `releasesPti` makes the PTI free again; `considersSessionEstablished`, `considersNotEstablished` give the PDU session its state at the UE; `startsAsReceived`, `deactivates` and `stops` act on the back-off timer named. A deed omitted means that the node does not do it. -/
namespace FiveG.Nas

/-! ## Timers and procedures -/

/-- The timer of the UE that guards the PDU SESSION ESTABLISHMENT REQUEST (24.501 10.3). -/
def t3580 := "T3580"
/-- The UE-requested PDU session establishment, to transfer or hand over a PDU session from one access to the other. -/
def establishmentTransfer := initiates "UE-requested PDU session establishment for a handover or transfer between accesses"

/-! ## Causes at the UE -/

/-- The UE is about to send a PDU SESSION ESTABLISHMENT REQUEST. The deed is `initiates establishmentProc`, or `establishmentTransfer` for a handover between accesses, omitted when the UE refrains. -/
def wantsEstablishment := smCause "PDU session establishment about to be requested by the UE"
/-- The 5GMM sublayer tells the 5GSM sublayer that the PDU SESSION ESTABLISHMENT REQUEST was not forwarded, with the reason given by `notForwardedFor`. -/
def establishmentNotForwarded := smCause "indication that the PDU SESSION ESTABLISHMENT REQUEST was not forwarded"
/-- The reason of the indication: one of the reasons of `notForwarded` (`maxSessions`, `dnnCongestion`, ...), or `snpnMaxSessions`. -/
def notForwardedFor (reason : String) : Act := { verb := "is", name := "told that the 5GSM message was not forwarded because of", value := reason }
def snpnMaxSessions := "maximum number of PDU sessions of the SNPN"
/-- The UE is switched off; the USIM is removed; the entry of the list of subscriber data is updated. Each clears what the UE had determined. -/
def estSwitchedOff := smCause "switch off of the UE"
def estUsimRemoved := smCause "removal of the USIM"
def estEntryUpdated := smCause "update of the entry of the list of subscriber data"
/-- The UE registered successfully with a new PLMN or SNPN. -/
def estNewNetwork := smCause "successful registration with a new PLMN or SNPN"
/-- Upper layers want user-plane resources in NB-N1 mode, while the maximum number of active user-plane resources is reached. -/
def wantsUserPlaneAtMax := smCause "user-plane resources wanted at the maximum number of active user-plane resources"
/-- The UE releases a PDU session for room: the deeds are how. -/
def releasesForRoom := smCause "PDU session to release to make room"

/-! ## Facts at the UE -/

/-- The PDU session to release is the emergency PDU session; one used for exception data reporting; with active user-plane resources. -/
def estEmergencyOne := fact "the emergency PDU session"
def exceptionReportingSession := fact "a PDU session with active user-plane resources used for exception data reporting"
/-- The PLMN's or SNPN's maximum number of PDU sessions, or the UE's own, is reached. -/
def atMaxSessions := fact "at the maximum number of established PDU sessions"
/-- Upper layers ask connectivity to a DNN; ask user-plane resources for exception data reporting. -/
def connectivityAsked := fact "asked by upper layers for connectivity to a DNN"
def exceptionReportingAsked := fact "asked by upper layers for user-plane resources for exception data reporting"
/-- The release is to make room for an emergency PDU session. -/
def forEmergencyRoom := fact "releasing to request an emergency PDU session"
/-- The release is to cater for a request of user-plane resources in NB-N1 mode. -/
def forUserPlaneRoom := fact "releasing to cater for a request of user-plane resources"
def releasesLocallyChosen := fact "releasing the PDU session locally"
/-- The PDU session to release is an MA PDU session; with a PDN connection as user-plane resource. -/
def estPdnAsResource := fact "a PDU session with a PDN connection established as user-plane resource"
/-- The previous PLMN or SNPN is registered over both accesses. -/
def previousOnBoth := fact "with the previous PLMN or SNPN registered over both 3GPP access and non-3GPP access"
/-- The UE controls CIoT 5GS optimization: preference for control plane CIoT indicated, and accepted. -/
def prefersControlPlaneCiot := fact "one that indicated preference for control plane CIoT 5GS optimization"
def controlPlaneCiotAccepted := fact "one whose use of control plane CIoT 5GS optimization was accepted"
/-- Which entry the update or removal is about. -/
def entryOfCurrentSnpn := fact "the entry of the list of subscriber data for the current SNPN"
def selectedEntry := fact "the selected entry of the list of subscriber data"
def selectedPlmnUsim := fact "the USIM of the selected PLMN subscription"

/-! ## Deeds at the UE -/

/-- The UE takes the maximum number of PDU sessions of the PLMN, or of the SNPN for this entry, as the number of its active PDU sessions. -/
def determinesMax (scope : String) : Act := { verb := "takes as the maximum number of PDU sessions the number of its active PDU sessions", name := scope }
def plmnScope := "of the PLMN"
def snpnEntryScope := "of the SNPN, for the entry of the list of subscriber data for the current SNPN"
def snpnSelectedScope := "of the SNPN, with the entry of the list of subscriber data, or the PLMN subscription, that is selected"
/-- The UE clears what it had determined as maximum numbers of PDU sessions. -/
def clearsMax (scope : String) : Act := { verb := "clears the maximum numbers of PDU sessions it determined", name := scope }
def allPlmnScope := "of every PLMN"
def allSnpnScope := "of every SNPN"
def entrySnpnScope := "of the SNPN, associated with the entry for the current SNPN"
def selectedSnpnScope := "of the SNPN, associated with the selected entry"
def subscriptionSnpnScope := "of the SNPN, associated with the selected PLMN subscription"
def anyScope := "of any PLMN or SNPN"
/-- The UE releases a PDU session; locally or by the UE-requested PDU session release. -/
def releasesOne := smDeed "release of a PDU session with active user-plane resources"
def releasesThisOne := smDeed "release of this PDU session"
def releasesBySignalling := initiates ueReleaseProc
/-- After a local release, the UE tells the network: by a registration for mobility and periodic registration update over each access with user-plane resources, or over the access of the PDU session; by a normal and periodic tracking area updating. -/
def registersOverEach := initiates "registration for mobility and periodic registration update over each access with user-plane resources"
def registersOverItsAccess := initiates "registration for mobility and periodic registration update over the access of the PDU session"
def updatesTrackingArea := initiates "normal and periodic tracking area updating of 24.301 5.5.3.2.2"

/-! ## The request: what the UE asks -/

/-- What the request is for. A new PDU session (`newSession`), emergency ones and MA PDU sessions included; a new emergency PDU session; a new MA PDU session. -/
def newSession := fact "requesting to establish a new PDU session"
def newEmergency := fact "requesting to establish a new emergency PDU session"
def newMa := fact "requesting to establish a new MA PDU session"
/-- A handover of a PDU session between 3GPP access and non-3GPP access, in either direction (`forTransferTo3gpp` and `movesToNon3gpp` say which); a transfer of a PDN connection of the EPS, or of an untrusted non-3GPP access connected to the EPC, to the 5GS. -/
def asksHandover := fact "requesting a handover of a PDU session between 3GPP access and non-3GPP access"
def asksEpsTransfer := fact "requesting the transfer of a PDN connection of the EPS to the 5GS"
def asksUntrustedTransfer := fact "requesting the transfer of a PDN connection of an untrusted non-3GPP access connected to the EPC to the 5GS"
/-- The request is about an emergency PDU session or a PDN connection for emergency bearer services, new or existing. -/
def forEmergencySession := fact "requesting for an emergency PDU session or a PDN connection for emergency bearer services"
/-- Registered for emergency services over the access of the request; over the other access only. -/
def emergencyRegisteredHere := fact "registered for emergency services over the access of the request"
def emergencyRegisteredOther := fact "registered for emergency services over the access other than that of the request"
/-- The request goes over 3GPP access. -/
def requestOver3gpp := fact "requesting over 3GPP access"
/-- The UE requests an SSC mode, and which one it may set. -/
def asksSscMode := fact "requesting an SSC mode"
/-- The UE intends to join multicast MBS sessions associated with the PDU session; it puts a Requested MBS container IE in the request; the multicast MBS session ID it has is a TMGI, or a source specific IP multicast address. -/
def intendsMbsJoin := fact "intending to join multicast MBS sessions associated with the PDU session"
def mbsContainerPut := fact "putting a Requested MBS container IE in the request"
def tmgiAvailable := fact "having a TMGI as multicast MBS session ID"
def sourceIpAvailable := fact "having a source specific IP multicast address as multicast MBS session ID"
/-- A multicast MBS session for local MBS service, with valid information of its MBS service areas, none of which has the current TAI or the CGI of the current cell. -/
def localMbsOutside := fact "about a multicast MBS session for local MBS service whose valid MBS service areas have neither the current TAI nor the current cell"
def supportsE8 := fact "supporting the extended 802.1Q C-TAG/S-TAG PCP/DEI packet filter component type"
def wantsAlwaysOnSession := fact "requesting the new PDU session as an always-on PDU session"
/-- The network of registration supports ATSSS; the UE has an MA PDU session over one access only, whose S-NSSAI is in the allowed NSSAI of the other access. -/
def networkSupportsAtsss := fact "registered to a network that supports ATSSS"
def hasMaOnOneAccess := fact "having an MA PDU session established over one access"
def maSliceAllowedOther := fact "having the S-NSSAI of the MA PDU session in the allowed NSSAI of the other access"
def allowingUpgrade := fact "allowing the network to upgrade the requested PDU session to an MA PDU session"
/-- Registered over both accesses in the same PLMN; the S-NSSAI is in the allowed NSSAIs of both. -/
def onBothSamePlmn := fact "registered over both 3GPP access and non-3GPP access in the same PLMN"
def sliceInBothAllowed := fact "having the S-NSSAI in the allowed NSSAIs of both accesses"
def supportsPdnAsMaResource := fact "supporting a PDN connection as user-plane resource of an MA PDU session"
def supportsDnsTls := fact "supporting DNS over (D)TLS"
/-- Control plane CIoT 5GS optimization and IP, or Ethernet, header compression for it, indicated as supported by the UE at registration and by the network in the REGISTRATION ACCEPT. -/
def ipCompressionNegotiated := fact "with control plane CIoT 5GS optimization and IP header compression for it supported on both sides"
def ethernetCompressionNegotiated := fact "with control plane CIoT 5GS optimization and Ethernet header compression for it supported on both sides"
def residenceTimeAvailable := fact "having the UE-DS-TT residence time"
def portContainerFromDsTt := fact "given a Port management information container by the DS-TT"
def supportsSdnaEpc := fact "supporting secondary DN authentication and authorization over EPC"
def supportsRtpMmii := fact "supporting (S)RTP multiplexed media identification information"
def twoOctetRulesInEpco := fact "supporting QoS rules of two octets of length in the ePCO"
def twoOctetDescriptionsInEpco := fact "supporting QoS flow descriptions of two octets of length in the ePCO"
def supportsUrspInEps := fact "supporting URSP provisioning in EPS"
def supportsLocalAddressTft := fact "supporting local IP address in traffic flow aggregate description and TFT filter in S1 mode"
def forC2 := fact "requesting a PDU session for C2 communication"
def supportsRediscoveryUe := fact "supporting EAS rediscovery"
def needsPairId := fact "needing a PDU session pair ID by the matching URSP rule or local configuration"
def needsRsn := fact "needing an RSN by the matching URSP rule or local configuration"
def needsPvs := fact "needing PVS information"
def supportsMacRanges := fact "supporting the destination and source MAC address range type packet filter components"
def enforcementReportAsked := fact "told by the matching URSP rule to report its enforcement"
/-- A request for UAS services asked by upper layers, which may give the USS address and a UUAA payload. -/
def forUasServices := fact "requesting a PDU session for UAS services"
def uuaaPayloadGiven := fact "given a UUAA payload by upper layers"
def sameAsOngoingSla := fact "requesting for the DNN and S-NSSAI, or their absence, of an ongoing service-level authentication and authorization"
/-- How the UE chose the S-NSSAI and the DNN of a request of type "initial request" or "MA PDU request": by a URSP rule or local configuration (4.2.2 of 24.526); by the PDU session parameters of a 5G ProSe layer-3 UE-to-network relay UE (24.555); with the partially allowed NSSAI. `noSliceToGive`: the matching URSP rule has no S-NSSAI, or no rule matches and neither the local configuration nor the default URSP rule has one; likewise for the relay parameters. -/
def chosenByUrsp := fact "choosing the S-NSSAI and DNN by a URSP rule or local configuration"
def chosenForRelay := fact "choosing the S-NSSAI and DNN by the PDU session parameters of a 5G ProSe layer-3 UE-to-network relay UE"
def withPartiallyAllowed := fact "having the partially allowed NSSAI, with the current TA in the list of TAs of the S-NSSAI"
def noSliceToGive := fact "having no S-NSSAI in the matching rule, the local configuration or the default URSP rule"
def noRelaySlice := fact "having no S-NSSAI in the selected relay parameters"
def noRelayDnn := fact "having no DNN in the selected relay parameters"
/-- Where the UE is: in the PLMN of the PLMN code of its IMSI, or its subscribed SNPN; in a non-subscribed SNPN, with a rule of the non-subscribed SNPN signalled URSP; in another PLMN. -/
def inHomeOrSubscribed := fact "in the PLMN of the PLMN code derived from the IMSI or in the subscribed SNPN"
def inNonSubscribedSnpnWithUrsp := fact "in a non-subscribed SNPN, with a rule of the non-subscribed SNPN signalled URSP"
def inOtherPlmn := fact "in a PLMN whose PLMN code is not the one derived from the IMSI"
def alternativeExists := fact "having an alternative S-NSSAI for the S-NSSAI or its mapped S-NSSAI"
def sliceNotProvidedByNetwork := fact "having a PDU session whose S-NSSAI the network did not provide, as 4.6.1 or 6.1.4.2 say"
/-- About the DNN: the matching rule is a non-default URSP rule and has no DNN; no non-default rule matches; the connectivity needs PAP/CHAP; a default DNN, or a DNN, is configured for the S-NSSAI; the application gives a DNN; the default URSP rule has one. -/
def ruleWithoutDnn := fact "matching a non-default URSP rule without DNN"
def noRuleMatches := fact "matching no non-default URSP rule"
def needsPapChap := fact "requesting a connectivity that needs PAP/CHAP"
def defaultDnnConfigured := fact "configured with the default DNN for the S-NSSAI"
def dnnConfigured := fact "configured with the DNN for the S-NSSAI"
def appGivesDnn := fact "given the DNN by the application"
def defaultRuleHasDnn := fact "having a DNN in the default URSP rule"
/-- What steering functionalities the UE indicates, read in the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits if one of them is set, otherwise in the ATSSS-ST bits; and what the DNN configuration allows. -/
def ueSteering (what : String) : Act := { verb := "is", name := "given in the request support for the steering functionalities", value := what }
def dnnSteering (what : String) : Act := { verb := "is", name := "allowed by the DNN configuration the steering functionalities", value := what }
def othersWithLlActiveStandby := "other steering functionalities and ATSSS-LL with only active-standby steering mode"
def llAnyMode := "ATSSS-LL with any steering mode allowed for ATSSS-LL"
def othersWithLlAnyMode := "other steering functionalities and ATSSS-LL with any steering mode allowed for ATSSS-LL"
def othersWithLlAtLeastActiveStandby := "other steering functionalities and at least ATSSS-LL with only active-standby steering mode"
def onlyMpquicIp := "only MPQUIC-IP with any steering mode"
def indicatedAndLlAnyNoRtt := "the functionalities indicated and ATSSS-LL with any steering mode, without RTT measurement without PMF"
def indicatedAndLlAnyRtt := "the functionalities indicated and ATSSS-LL with any steering mode, with RTT measurement without PMF"
def indicatedAndLlActiveStandby := "the functionalities indicated and ATSSS-LL with only active-standby steering mode"
def notIndicatedButLlAny := "not the functionalities indicated, but ATSSS-LL with any steering mode"
def notIndicatedButLlActiveStandby := "not the functionalities indicated, but at least ATSSS-LL with only active-standby steering mode"
def mpquicIpAny := "MPQUIC-IP with any steering mode"

/-! ## The request: what the UE does -/

/-- Something the UE puts in the PDU SESSION ESTABLISHMENT REQUEST; in its Extended protocol configuration options IE; a bit of its 5GSM capability IE and the value; a field of the request and its value. -/
def estIncludes (item : String) : Act := { verb := "includes in the PDU SESSION ESTABLISHMENT REQUEST", name := item }
def estEpco (item : String) : Act := { verb := "includes in the Extended protocol configuration options IE of the PDU SESSION ESTABLISHMENT REQUEST", name := item }
def estCapability (bit value : String) : Act := { verb := "sets in the 5GSM capability IE of the PDU SESSION ESTABLISHMENT REQUEST", name := bit, value := value }
def estSets (field value : String) : Act := setsSm (fieldOf establishmentRequestName field) value
/-- Something the UE transports with the request by the NAS transport procedure of 5.4.5, in the UL NAS TRANSPORT. -/
def estTransports (item : String) : Act := { verb := "transports with the PDU SESSION ESTABLISHMENT REQUEST", name := item }
def estRequestType (t : String) : Act := { verb := "transports with the PDU SESSION ESTABLISHMENT REQUEST the request type", value := t }
def allocatesUnusedId := smDeed "allocation of a PDU session ID used by no other PDU session over either access"
def allocatesUnusedPti := smDeed "allocation of a PTI value not in use, set in the PTI IE of the request"
def usesStoredId := smDeed "stored PDU session ID of the PDU session or PDN connection set in the request and the UL NAS TRANSPORT"
def usesStoredSlice := smDeed "stored S-NSSAI of the PDU session ID set in the UL NAS TRANSPORT"
def checksEmergencyCell := smDeed "check that the NG-RAN cell where it camps supports emergency services"
/-- Initiations at the UE: an MA PDU session; user-plane resources over the other access for its MA PDU session. -/
def initiatesMaSession := initiates "UE-requested PDU session establishment of an MA PDU session"
/-- A request that transfers an emergency PDU session, or a PDN connection for emergency services, to the other access or to the 5GS. -/
def transfersEmergency := initiates "UE-requested PDU session establishment to transfer an emergency PDU session or PDN connection"
def asksMaOtherAccess := initiates "UE-requested PDU session establishment of user-plane resources over the other access of the MA PDU session"

/-- The request type the UE gives, one of `requestTypes`. -/
def estRequestTypeIs (t : String) : Act := { verb := "is", name := "requesting with the request type", value := t }
/-- The S-NSSAI of the PDU session to hand over is not in the allowed NSSAI of the target access; not in the partially allowed NSSAI for 3GPP access. -/
def sliceNotAllowedForTarget := fact "having the S-NSSAI of the PDU session outside the allowed NSSAI of the target access"
def sliceNotPartiallyAllowed := fact "having the S-NSSAI of the PDU session outside the partially allowed NSSAI for 3GPP access"

/-! ## The request at the SMF -/

/-- What the SMF knows of the request and its policies. The PDU session is an emergency one with `emergencySession`; the request type with `estRequestTypeIs`; an MA PDU session is requested with `maRequested`. -/
def maRequested := fact "given a request for an MA PDU session"
def dnAuthByPolicy := fact "required by local policy to have the PDU session authenticated and authorized by the external DN"
def dnAuthBySubscription := fact "required by local policy and subscription data to have the PDU session authenticated and authorized by the external DN"
def dnContainerIncluded := fact "given an SM PDU DN request container IE"
def dnContainerCompliant := fact "given an SM PDU DN request container compliant with local policy and subscription data"
def oldIdGiven := fact "given an old PDU session ID by the AMF"
def oldSessionExists := fact "having a PDU session for the old PDU session ID"
def onboardingIndicated := fact "given the onboarding indication by the AMF"
def portContainerIncluded := fact "given a Port management information container IE"
def macAddressIncluded := fact "given a DS-TT Ethernet port MAC address IE"
def slaContainerIncluded := fact "given a Service-level-AA container IE"
def slaByPolicy := fact "required by local policy to have service-level authentication and authorization by the external DN"
def uasSubscriptionValid := fact "having a valid subscription for the requested DNN, or DNN and S-NSSAI"
def containerHasUavId := fact "given the CAA-level UAV ID in the Service-level-AA container"
/-- Deeds of the SMF on the request. `holdsUntilEap`, `holdsUntilUuaa`: it neither accepts nor rejects the request before the end of the procedure. -/
def usesDefaultDnnDeed := smDeed "use of the default DNN"
def checksDnContainers := smDeed "check for an SM PDU DN request container IE or a Service-level-AA container IE"
def proceedsEap := performs "EAP authentication of 33.501"
def holdsUntilEap := smDeed "neither acceptance nor rejection until the EAP authentication finalizes"
def treatsAsAbnormal := smDeed "handling as an abnormal case of 6.4.1.7"
def takesRelocationAccepted := smDeed "relocation of the SSC mode 3 PDU session anchor with multiple PDU sessions taken as accepted by the UE"
def takesForOnboarding := smDeed "PDU session taken as established for onboarding services in SNPN"
def operatesAs23502Ports := performs "handling of 23.502 4.3.2.2.1"
def proceedsUuaa := performs "UUAA-SM of 23.256"
def holdsUntilUuaa := smDeed "neither acceptance nor rejection until the service-level authentication and authorization completes"
/-- The SMF gives the MA PDU session being established the capability of these steering functionalities and modes. -/
def ensuresNewSessionCapability (what : String) : Act := { verb := "gives the MA PDU session the capability", value := what }

/-! ## The accept at the SMF

The cause is `acceptsSession` of the session vocabulary: the network has accepted the connectivity and builds the PDU SESSION ESTABLISHMENT ACCEPT. The facts say what the request had (`requestHas`, `capabilityIs`, `estRequestTypeIs`) and what the SMF decided. -/

/-- Something the PDU SESSION ESTABLISHMENT REQUEST had; the PDU session type it asked. -/
def requestHas (item : String) : Act := { verb := "is", name := "given in the PDU SESSION ESTABLISHMENT REQUEST", value := item }
def typeAsked (t : String) : Act := { verb := "is", name := "given in the request the PDU session type", value := t }
/-- Something the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT; in its Extended protocol configuration options IE; a field of the accept and its value. -/
def accIncludes (item : String) : Act := { verb := "includes in the PDU SESSION ESTABLISHMENT ACCEPT", name := item }
def accEpco (item : String) : Act := { verb := "includes in the Extended protocol configuration options IE of the PDU SESSION ESTABLISHMENT ACCEPT", name := item }
def accSets (field value : String) : Act := setsSm (fieldOf establishmentAcceptName field) value
def sendsAccept := smDeed "PDU SESSION ESTABLISHMENT ACCEPT created and sent"
/-- The cases a) to d) where the SMF gives the authorized QoS flow descriptions: a GBR QoS flow in the Authorized QoS rules IE; a QFI that is not the 5QI of its QoS flow; a QoS flow that can be mapped to an EPS bearer (23.502 4.11.1); a QoS flow of a PDU session used for relaying (23.304 5.6.2.1). -/
def gbrInRules := fact "having a GBR QoS flow in the authorized QoS rules"
def flowMappable := fact "having a QoS flow that can be mapped to an EPS bearer"
def relayFlow := fact "having a QoS flow of a PDU session used for relaying"
def sscAsked := fact "given an SSC mode IE in the request"
def alternativeFromAmf := fact "given an alternative S-NSSAI by the AMF"
def mappedSlicesProvided := fact "providing mapped S-NSSAIs as 4.6.1 says"
/-- The subscription or SMF configuration for the DNN allow IPv4 only; IPv6 only. -/
def limitedToIpv4 := fact "limited to IPv4 only for the DNN by subscription or configuration"
def limitedToIpv6 := fact "limited to IPv6 only for the DNN by subscription or configuration"
/-- The AMF said that the UE supports non-3GPP access path switching; the SMF supports it. -/
def ueNapsByAmf := fact "told by the AMF that the UE supports non-3GPP access path switching"
def smfSupportsNaps := fact "supporting non-3GPP access path switching"
/-- The UE asks user-plane resources over the second access of an MA PDU session, whose ATSSS parameters are not to be updated. -/
def secondAccessNoAtsssUpdate := fact "establishing over the second access of an MA PDU session without update of the ATSSS parameters"
def upgradeAllowedAsked := fact "given MA PDU session network upgrade is allowed in a request for a single access PDU session"
def choosesSingleAccess := fact "deciding to establish a single access PDU session"
def choosesMaSession := fact "deciding to establish an MA PDU session"
def controlPlaneOnlyDecided := fact "deciding the PDU session is only for control plane CIoT 5GS optimization"
/-- MBS at the SMF: the request had the Requested MBS container with MBS operation join; some of the multicast MBS sessions may be joined, some not; security protection with the control plane security procedure of 33.501 W.4.1.2; no QoS flows dedicated to multicast yet, or new ones wanted; a refusal because the session has not started or will not start soon; the UE gave source specific IP multicast addresses. -/
def mbsJoinAsked := fact "given a Requested MBS container with the MBS operation join"
def someJoinAllowed := fact "allowing the UE to join some of the multicast MBS sessions"
def someJoinRefused := fact "refusing the UE to join some of the multicast MBS sessions"
def multicastFlowsNeeded := fact "having no QoS flow dedicated to multicast, or wanting new ones"
def sourceIpAsked := fact "given source specific IP multicast addresses as multicast MBS session IDs"
/-- Network slice admission control: EPS counting is required for the S-NSSAI. -/
def epsCountingNeeded := fact "requiring EPS counting for the S-NSSAI for network slice admission control"
def checksRestrictions := smDeed "check of service area restrictions or subscription restrictions"
/-- UAS at the SMF: the UAS-NF gave a successful UUAA-SM result and the CAA-level UAV ID, with a payload, with its type; a C2 request accepted, with payload, type or UAV ID from the UAS-NF. -/
def uuaaSucceededByUasNf := fact "given a successful UUAA-SM result and the CAA-level UAV ID by the UAS-NF"
def payloadTypeFromUasNf := fact "given a payload type with the payload by the UAS-NF"
def c2Accepted := fact "accepting a PDU session for C2 communication"
/-- PVS: what the PDU session serves: onboarding in an SNPN; provisioning SNPN subscription parameters through the user plane of a PLMN; provisioning credentials, of PDU session authentication and authorization or of NSSAA, through the user plane. -/
def isOnboardingSession := fact "a PDU session established for onboarding services in SNPN"
def forSnpnConfiguration := fact "a PDU session for configuration of SNPN subscription parameters in PLMN via the user plane"
def forAuthCredentials := fact "a PDU session for configuration of credentials for PDU session authentication and authorization via the user plane"
def forNssaaCredentials := fact "a PDU session for configuration of credentials for NSSAA via the user plane"
def needsDnsServers := fact "needing to provide DNS server addresses"
def enforcesDnsTls := fact "wanting to enforce DNS over (D)TLS"
def smfSupportsMacRanges := fact "supporting the MAC address range type packet filter components, and letting the UE request QoS rules with them"
def includingDescriptions := fact "including the authorized QoS flow descriptions in the accept"
def decidesN3qai := fact "deciding to provide the N3QAI"
def protocolDescriptionDecided := fact "deciding by operator policy to provide the protocol description for UL PDU set based handling for a single access IP PDU session"
def l4sDecided := fact "deciding by operator policy the ECN marking for L4S for a single access IP PDU session over wireline access"
/-- SMF deeds of the accept that are not fields. -/
def keepsFilterMaximum := smDeed "number of packet filters of the authorized QoS rules within the maximum of the UE"
def storesFlowAssociations := smDeed "association of each QoS flow transferable to EPS with its mapped EPS bearer context stored"
def selectsIpVersion := smDeed "IPv4, IPv6 or IPv4v6 selected as selected PDU session type"
def takesRqos := smDeed "reflective QoS taken as supported for the QoS flows of the PDU session"
def takesFilterNumber := smDeed "number of the request taken as the maximum number of packet filters of the UE"
def takes16Filters := smDeed "16 packet filters taken as the maximum of the UE"
def takesRatesForLifetime := smDeed "integrity protection maximum data rates of the UE taken as valid for the lifetime of the PDU session"
def takesMultiHomed := smDeed "PDU session taken as allowed to use multiple IPv6 prefixes"
def takesRemovedFromMbs := smDeed "UE taken as removed from the multicast MBS sessions"
def storesUuaaResult := smDeed "successful UUAA-SM result stored with the authorized CAA-level UAV ID"
def takesMacRanges := smDeed "UE taken as supporting the MAC address range type packet filter components"

/-! ## The accept at the UE -/

/-- The UE receives the PDU SESSION ESTABLISHMENT ACCEPT, with a PDU session ID, by the NAS transport procedure; the facts say what it has (`withIe`, `ieValue`) and what the UE asked. -/
def getsEstablishmentAccept := smCause "PDU SESSION ESTABLISHMENT ACCEPT received"
def releasesPti := smDeed "allocated PTI value released"
def considersSessionEstablished := smDeed "PDU session considered established"
/-- The accept answers a handover between accesses; arrives over the other access of an MA PDU session established over one access. -/
def overOtherAccessOfMa := fact "receiving it over the other access of an MA PDU session established on one access"
def deletesStored (what : String) : Act := { verb := "deletes locally the stored", name := what }
def oldParameters := "authorized QoS rules, QoS flow descriptions, session-AMBR and PCO or ePCO parameters of the PDU session, before processing the new ones"
/-- Network slice usage control: the UE supports it, the S-NSSAI is on-demand, its slice deregistration inactivity timer runs. -/
def onDemandSlice := fact "establishing for an on-demand S-NSSAI"
def sliceTimerRunning := fact "running the slice deregistration inactivity timer of the on-demand S-NSSAI"
def resetsSliceTimer (where_ : String) : Act := { verb := "stops and resets the slice deregistration inactivity timer of the on-demand S-NSSAI", name := where_ }
def qosAtUeMaximum := fact "at the maximum number of QoS rules, packet filters or QoS flow descriptions it supports for the PDU session"
/-- The kinds of errors that the UE finds in the accept, numbered as in the lists of 6.4.1.3, written with `detects`. -/
def acceptSemanticQos := "semantic error in the QoS operations of the accept"
def acceptSyntacticQos := "syntactical error in the QoS operations of the accept"
def acceptSemanticFilter := "semantic error in the packet filters of the accept"
def acceptSyntacticFilter := "syntactical error in the packet filters of the accept"
def acceptMappedSemantic := "semantic error in the mapped EPS bearer operation of the accept"
def acceptTftSemantic := "semantic error in the TFT operations of the accept"
def acceptTftSyntactic := "syntactical error in the TFT operations of the accept"
def acceptTftFilterSemantic := "semantic error in the packet filters of a TFT of the accept"
def acceptTftFilterSyntactic := "syntactical error in the packet filters of a TFT of the accept"
/-- Case 8a of the semantic errors of the accept, which `detects` cannot number. -/
def detectsAccept8a : Act := { verb := "is", name := "finding in the QoS operations the case", value := acceptSemanticQos ++ " 8a" }
/-- About the case found: the QoS rule is the default one (`ruleIsDefault`); the QoS flow description lacking parameters is that of the default QoS rule. -/
def defaultFlowLacking := fact "about a QoS flow description lacking parameters that is associated with the default QoS rule"
/-- A deed: the UE sends a PDU SESSION MODIFICATION REQUEST to delete this, with this 5GSM cause. -/
def estAsksDeletion (what : String) (n : Nat) : Act := { verb := "sends a PDU SESSION MODIFICATION REQUEST to delete, with the 5GSM cause", name := what, value := "#" ++ toString n }
def asksLonelyMappedDeletion := smDeed "PDU SESSION MODIFICATION REQUEST with a Mapped EPS bearer contexts IE deleting the mapped EPS bearer context"
def deletesOldBearer := smDeed "old mapped EPS bearer context deleted once the request is processed"
def singleDeletionRequest := smDeed "one PDU SESSION MODIFICATION REQUEST with one 5GSM cause to delete all that is wrong"
def ebiWithoutMapped := fact "given an EPS bearer identity with a create operation of a QoS flow description, without the mapped EPS bearer context"
def keepsEbiAssociation := smDeed "no error diagnosed, the association of the QoS flow with the EPS bearer identity kept"
def removesEbis := smDeed "EPS bearer identities removed locally from the authorized QoS flow descriptions received"
def deletesMappedReceived := smDeed "contents of the Mapped EPS bearer contexts IE received deleted locally"
def usesControlPlaneCiotForIt := smDeed "control plane CIoT 5GS optimization used for this PDU session"
def takesAlwaysOn := smDeed "PDU session considered always-on"
def supportsChangeToS1 := fact "supporting inter-system change from N1 mode to S1 mode"
def ethernetS1Missing := fact "with the UE or the network not supporting Ethernet PDN type in S1 mode"
def storesAndUses (what : String) : Act := { verb := "stores and uses as limit", name := what }
def usesInitialRates := smDeed "initial small data rate control parameters used for the new PDU session"
def replacesApnRates := smDeed "APN rate control parameters stored, replacing the previous ones of the PDN connection"
def replacesApnStatus := smDeed "APN rate control status stored, replacing the previous one of the PDN connection"
def usesDnsTls := smDeed "DNS over (D)TLS sent with the DNS server security information"
def associatesPairId := smDeed "PDU session associated with the PDU session pair ID"
def associatesRsn := smDeed "PDU session associated with the RSN"
def takesAlternative := smDeed "S-NSSAI to replace and alternative S-NSSAI taken as the S-NSSAI of the PDU session"
def takesNetworkMacRanges := smDeed "network taken as supporting the MAC address range type packet filter components"
def storesProtocolDescriptions := smDeed "protocol description of each existing QoS rule stored"
def mayUseProtocolDescriptions := smDeed "protocol descriptions used to identify PDUs of PDU sets in uplink"
def storesL4s := smDeed "ECN marking for L4S indication of each existing QoS rule stored"
def marksL4s := smDeed "ECN marking for L4S of the QoS flows"
def takesNoRqos := smDeed "reflective QoS taken as not applied for the PDU session"
def mbsStartGiven := fact "given an MBS start time"
/-- The UE asked IPv4v6 and got IPv4, or IPv6, without #50, or #51. -/
def singleWithoutCause := fact "given a single IP version for its IPv4v6 request without #50 or #51"
def asksOtherIpVersion := initiates "UE-requested PDU session establishment for the other IP version, with the same DNN and S-NSSAI"
/-- The non-3GPP access path switching: the UE got the NAPS bit in an accept; the registration for it. -/
def napsReceived := fact "given the NAPS bit in a PDU SESSION ESTABLISHMENT ACCEPT"
def registersForPathSwitch := smCause "registration for mobility registration update for non-3GPP access path switching"
def includesNsonr := smDeed "NSONR bit set in the Non-3GPP path switching information IE of the REGISTRATION REQUEST"

/-! ## The reject at the SMF -/

/-- The network rejects the connectivity with the DN and builds the PDU SESSION ESTABLISHMENT REJECT; the facts say what the request had and why the SMF rejects it. -/
def rejectsEstablishment := smCause "PDU SESSION ESTABLISHMENT REJECT to send"
def rejSets (field value : String) : Act := setsSm (fieldOf establishmentRejectName field) value
def sendsReject := smDeed "PDU SESSION ESTABLISHMENT REJECT created and sent"
/-- What subscription or SMF configuration allow for the DNN of the request: neither IPv4 nor IPv6; none of IPv4v6, IPv4 and IPv6; not the PDU session type asked; for an MA PDU session, SMF configuration without Unstructured. -/
def noIpTypeForDnn := fact "supporting neither IPv4 nor IPv6 for the DNN"
def noIpv4v6TypeForDnn := fact "supporting none of IPv4v6, IPv4 and IPv6 for the DNN"
def typeUnsupportedForDnn := fact "not supporting the PDU session type asked for the DNN"
def maTypeUnsupported := fact "not supporting by configuration the PDU session type of an MA PDU session"
def sscUnsupported := fact "given an SSC mode that subscription or configuration do not support"
def maNotAllowed := fact "not allowing an MA PDU session by operator policy and subscription"
/-- A request identified for C2 communication; it lacks the CAA-level UAV ID as service-level device ID; it lacks the service-level-AA payload and its type; the UAS-NF says the UAS service is not allowed. -/
def forC2Request := fact "given a request identified for C2 communication"
def lacksUavId := fact "given no service-level device ID set to the CAA-level UAV ID"
def lacksC2Payload := fact "given no service-level-AA payload with its type"
def uasRefusedByUasNf := fact "told by the UAS-NF that the UAS service is not allowed"
def uuaaNeeded := fact "needing the UUAA-SM procedure for the UE by subscription and operator policy"
def integrityRequired := fact "required by operator configuration to protect the integrity of the user plane of the PDU session"
def ratesTooLow := fact "given UE maximum data rates for integrity protection below what the operator configuration requires"
def eapAuthFailed := fact "having the PDU session authentication and authorization failed"
def slaAuthFailed := fact "having the service-level authentication and authorization failed"
def upfShortage := fact "lacking resources in the UPF"
/-- The SMF finds, for a request of type existing PDU session, that the UE moved between NB-N1 and WB-N1, NB-S1 and WB-N1, or WB-S1 and NB-N1 tracking areas. -/
def movedNbWb := fact "finding the UE moved between NB and WB tracking areas as the reject list says"
/-- A deed of the SMF at the request: it rejects it with this 5GSM cause. -/
def rejectsWithCause (n : Nat) : Act := { verb := "rejects the request with the 5GSM cause", name := "#" ++ toString n }
def refusesForReactivation := smDeed "PDU SESSION ESTABLISHMENT REQUEST rejected with #39 or another 5GSM cause"
def includesReattemptAlone := smDeed "Re-attempt indicator IE without Back-off timer value IE in the reject"

/-! ## The reject at the UE -/

/-- The UE receives the PDU SESSION ESTABLISHMENT REJECT, with a PDU session ID, by the NAS transport procedure; `smCauseIs` gives its cause, `backOffInMessage` and `backOffValueIs` its back-off timer value. -/
def getsEstablishmentReject := smCause "PDU SESSION ESTABLISHMENT REJECT received"
def considersNotEstablished := smDeed "PDU session considered not established"
def reRegistersForEmergency := smDeed "local de-registration if not de-registered, then initial registration for emergency services attempted"
def reestablishesTransferred := initiates "UE-requested PDU session establishment with the PDU session type, SSC mode, DNN and S-NSSAI, with its mapped S-NSSAI if given, of the transferred PDU session"
/-- The UE was rejected with #86 for a request without the CAA-level UAV ID as service-level device ID. -/
def refusedWithoutUavId := fact "rejected with #86 for a request without the CAA-level UAV ID"
/-- The 5GMM sublayer gave a back-off timer value with the indication that the request was not forwarded. -/
def backOffFromMm := fact "given a back-off timer value by the 5GMM sublayer"
def askedMa := fact "having requested an MA PDU session"
def typeGiven := fact "having given a PDU session type IE in the request"
def smRetryForSnpn := fact "having an SM Retry Timer value for the current SNPN"
def startsEstablishmentBackOffWith (what : String) : Act := { verb := "starts the back-off timer of the PDU session establishment with", name := what }
def noEquivalentReattempt := fact "told by the Re-attempt indicator IE that re-attempt in an equivalent PLMN or SNPN is not allowed"
def asksOtherType := initiates "UE-requested PDU session establishment of a new PDU session with another PDU session type"
def asksInitialAgain := initiates "UE-requested PDU session establishment with request type initial request for the same DNN and (mapped) S-NSSAI, or their absence"
def evaluatesUrsp := performs "evaluation of the URSP rules, if available, as 24.526 says"
def abortsEstablishment := smDeed "PDU session establishment procedure aborted"
/-- The back-off timer that the UE starts when the request was not forwarded because the DNN is not supported or not subscribed in a slice: for the PLMN, or the SNPN with the selected entry or PLMN subscription, the DNN and the S-NSSAI sent, or no S-NSSAI. -/
def dnnSliceBackOff := "back-off timer of the PDU session establishment for a DNN not supported or not subscribed in a slice"

/-! ## Asking again -/

/-- A back-off timer runs or is deactivated only for the PLMN or SNPN that the UE left, not for the new one, for what the procedure is for. -/
def leftNetworkOnly (timer : String) : Act := { verb := "is", name := "held back by the timer only in the PLMN or SNPN left", value := timer }
/-- Rejected with #8, #27, #32, #33 for a PDU session that is not an MA PDU session, or #70, without Re-attempt indicator IE, the UE registers to a new PLMN of the equivalent PLMN list, or, supporting equivalent SNPNs, a new SNPN of the equivalent SNPN list. -/
def rejectedNoReattempt := fact "rejected with #8, #27, #32, #33 not for an MA PDU session, or #70, without Re-attempt indicator IE"
def newEquivalentNetwork := fact "registered to a new PLMN or SNPN of the equivalent list"
def withholdsAutomaticRequest := smDeed "no automatic new request for the same combination and PDU session type"
/-- The UE considers a PDN connectivity procedure in S1 mode for a DNN, or no DNN, for which the back-off timer of the PDU session establishment runs for a combination of the PLMN. -/
def wantsPdnInS1 := smCause "PDN connectivity procedure in S1 mode to consider while a back-off timer of the PDU session establishment runs"
def reattemptIndicated := fact "given a Re-attempt indicator IE about S1 mode that it does not ignore"
def appliesRetryAtRat := smDeed "configured SM_RetryAtRATChange value applied to decide on the PDN connectivity procedure"
/-- A back-off timer of a [PLMN, DNN] or [PLMN, no DNN] started or deactivated in S1 mode at a PDN CONNECTIVITY REJECT holds for what the procedure is for, and the network said that re-attempt in N1 mode is allowed; not allowed. -/
def s1BackOffN1Allowed := fact "held by a back-off timer of S1 mode with re-attempt in N1 mode allowed"
def s1BackOffN1Barred := fact "held by a back-off timer of S1 mode with re-attempt in N1 mode not allowed"
/-- The PDU session type is held back for the DNN and (mapped) S-NSSAI, or their absence: after an accept of an IPv4v6 request with #50 or #51, until a new PLMN, switch off, removal of the USIM or an update of the entry as 6.4.1.3 lists; after a reject with #50, #51, #57, #58 or #61, until the conditions of 6.4.1.4.3. -/
def typeHeldByAccept := fact "holding back other PDU session types after an accept with #50 or #51"
def typeHeldByReject := fact "holding back other PDU session types after a reject with #50, #51, #57, #58 or #61"
def asksDisallowedType := smDeed "request for a PDU session type other than allowed by the network"
/-- After #68, the SSC mode is held back for the DNN and (mapped) S-NSSAI, or their absence, until the conditions of 6.4.1.4.3. -/
def sscHeld := fact "holding back SSC modes after a reject with #68"
def asksDisallowedSsc := smDeed "request with the same SSC mode, or one not in the Allowed SSC mode IE"
/-- After #46, the UE is outside the LADN service area and its LADN information, or extended LADN information, for the LADN DNN has not been updated. -/
def ladnHeld := fact "holding back the LADN DNN rejected with #46, outside its service area"

/-! ## Abnormal cases in the UE

T3580 expires while the UE waits for the answer; `fifthT3580` holds when four expiries of it came before for the same request. -/

def t3580Expires := smCause "expiry of T3580"
def fifthT3580 := fact "at the fifth expiry of T3580"

def keepsSourceAccess := smDeed "PDU session considered associated with the source access type"
def retransmitsRequest := smDeed "PDU SESSION ESTABLISHMENT REQUEST sent again with the PDU session information first sent with it"
/-- The UE has been told, since it last registered to the PLMN, that a 5GSM message was not forwarded because it may not request UAS services. -/
def uasRefusedUntilDeregistered := fact "told that a 5GSM message was not forwarded as it may not request UAS services, and not deregistered since"
/-- The UE-requested PDU session establishment of the PDU session that the message names is under way. -/
def establishingIt := fact "one whose UE-requested PDU session establishment is under way"
def accessTypeFirst := fact "given an Access type IE naming the first access"
def proceedsWithRelease := smDeed "network-requested PDU session release procedure carried on"
def goesOnWithEstablishment := smDeed "UE-requested PDU session establishment procedure carried on"
def proceedsWithModification := smDeed "network-requested PDU session modification procedure carried on"
def abortsNetworkModification := smDeed "network-requested PDU session modification procedure aborted"
/-- The accept over the other access gives a selected PDU session type, selected SSC mode, 5GSM cause, PDU address, S-NSSAI or DNN other than the value stored; other than the mapped value stored. -/
def differsFromStored := fact "given in the accept a value of these IEs other than the one stored"
def differsFromMapped := fact "given in the accept a value of these IEs other than the mapped one stored"
def acceptOverNon3gpp := fact "receiving the accept over non-3GPP access"
def registersOverBothWithStatus := initiates "registration for mobility and periodic registration update with the PDU session status IE over both accesses"
def registersOverNon3gppWithStatus := initiates "registration for mobility and periodic registration update with the PDU session status IE over non-3GPP access"
def updatesTrackingAreaWithStatus := initiates "tracking area updating of 24.301 5.5.3.2.2 with the EPS bearer context status IE"
/-- A NOTIFICATION with access type non-3GPP arrives while the UE waits for the answer to a request that hands over a PDU session from non-3GPP access to 3GPP access. -/
def notifiedNon3gpp := smCause "NOTIFICATION with access type non-3GPP received during the PDU session establishment"
def handsOverByServiceRequest := initiates "service request procedure to hand over the existing PDU sessions from non-3GPP access to 3GPP access"
/-- The N1 NAS signalling connection is released while the UE waits for the answer; the request went first over an existing N1 NAS signalling connection; its last sending was due to an expiry of T3580; a 5GSM message about the PDU session came since. -/
def establishmentCut := smCause "N1 NAS signalling connection released during the PDU session establishment"
def establishmentOverExisting := fact "one whose request went first over an existing N1 NAS signalling connection"
def lastSendAfterT3580 := fact "one whose last request was sent at an expiry of T3580"
def smAfterRequest := fact "given a 5GSM message about the PDU session since the request"

/-! ## Abnormal cases on the network side -/

def releasesExistingLocally := smDeed "existing PDU session of the same kind released locally"
def goesOnWithRequest := smDeed "new PDU SESSION ESTABLISHMENT REQUEST processed"
def sameIdExists := fact "having a PDU session with the PDU session ID of the request"
def knowsSession := fact "having information about the PDU session of the request"
def noSteeringCapability := fact "given a 5GSM capability IE indicating no steering functionality nor steering mode"
/-- The SMF finds from the n2SmInfo attribute of 29.502 that the DL NAS TRANSPORT with the accept was not forwarded to the UE by the 5G access network. -/
def acceptNotForwarded := smCause "accept found not forwarded to the UE by the 5G access network"

end FiveG.Nas
