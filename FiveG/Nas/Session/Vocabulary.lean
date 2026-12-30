import FiveG.Nas.CommonReading

/-! What the 5GS session management of 24.501 6.1 and 6.2 adds to the vocabulary of `FiveG/Nas/Events.lean`: what reaches the 5GSM entity of the UE or of the network, what is known of a PDU session, a PDN connection or a QoS rule, and what the entity does.

## Writing a course of events

The nodes, the six sayings and their order are those of `Events.lean`. Most causes here are written `happens _ _ node (smCause what)`, most deeds `does _ _ node (smDeed what)`, with the names below.

* **The node as a whole.** A cause and the deeds after it concern one PDU session, one PDN connection, one packet or one QoS rule: the facts written before the cause describe it. To describe another, take the facts back with `ceases` and write the cause again.
* **Each PDU session at an inter-system change.** For `changesToS1`, `epsRegistrationDone`, `changesToNbN1`, `srvccToUtran` and the SMF's `movesIntoNbN1`, the facts and the deeds of a PDU session are written with `.of (session n)`, beside the fact `(sessionOn x).of (session n)` that makes it known, as the service request does.
* **A deed as a cause.** Some rules start from a deed: `starts t3396`, `initiates proc`, `removesDerivedRule`. Write this deed with `does`, then the other deeds of the same moment.
* **Values.** A value set in a message or a context is a deed with its value: `setsSm field value`. The other values of the same field are not understood as omitted: say `omits` where it matters.
* **Additions.** `FiveG/Nas/Session/EstablishmentVocabulary.lean` adds the words of the UE-requested PDU session establishment of 6.4.1; it changes none of these.

What the network does is said of the node `isNetwork`: the SMF, the AMF, or the MME and PGW of EPS where the text says "the network". -/
namespace FiveG.Nas

/-! ## Forms -/

/-- A cause that reaches the 5GSM entity, or the session management of the network: something it receives, something it is asked, something it notices. -/
def smCause (what : String) : Act := { verb := "comes to the 5GSM entity", name := what }
/-- A deed of the 5GSM entity, or of the session management of the network. -/
def smDeed (what : String) : Act := { verb := "takes the 5GSM action", name := what }
/-- A deed that gives a field of a message or of a context this value. -/
def setsSm (field value : String) : Act := { verb := "sets in session management", name := field, value := value }
/-- A deed: the node starts this procedure. -/
def initiates (procedure : String) : Act := { verb := "initiates the procedure", name := procedure }

/-! ## Procedures and timers -/

def establishmentProc := "UE-requested PDU session establishment"
def ueModificationProc := "UE-requested PDU session modification"
def ueReleaseProc := "UE-requested PDU session release"
def nwModificationProc := "network-requested PDU session modification"
def nwReleaseProc := "network-requested PDU session release"
def pdnConnectivityProc := "UE requested PDN connectivity"
def tunnelDisconnectionProc := "UE initiated tunnel disconnection"
def ciotTransportProc := "UE-initiated NAS transport of CIoT user data"
/-- A UE-requested modification for another reason than a change of the 3GPP PS data off UE status. -/
def otherModificationProc := "UE-requested PDU session modification for another reason than 3GPP PS data off"
/-- The derived QoS rules have a timer each. -/
def t3583 := "T3583"
/-- The back-off timer of 6.2.12, which the network gives with a 5GSM cause not due to congestion. -/
def rejectionBackOff := "back-off timer of a rejection not due to congestion control"

/-! ## Facts about a PDU session -/

def ipSession := fact "a PDU session of IPv4, IPv6 or IPv4v6 PDU session type"
def ipOrEthernet := fact "a PDU session of IPv4, IPv6, IPv4v6 or Ethernet PDU session type"
/-- The PDU session type, the selected one at the network: `"IPv4"`, `"IPv6"`, `"IPv4v6"`, `"Ethernet"`, `"Unstructured"`. -/
def sessionType (t : String) : Act := { verb := "is", name := "a PDU session of the PDU session type", value := t }
def multiHomed := fact "a multi-homed IPv6 PDU session"
/-- The selected SSC mode, 1, 2 or 3. -/
def sscMode (n : Nat) : Act := { verb := "is", name := "a PDU session with the selected SSC mode", value := toString n }
def maOverBoth := fact "an MA PDU session established over both 3GPP access and non-3GPP access"
/-- An MA PDU session established over this access, perhaps over the other too. -/
def maOver (x : Access) : Act := (fact "an MA PDU session established over").over x
/-- Interworking with EPS: the PDU session has mapped EPS bearer contexts, or associations between QoS flows and mapped EPS bearers after a change from S1 mode. -/
def interworks := fact "a PDU session for which interworking with EPS is supported"
def noDefaultEbi := fact "a PDU session whose QoS flow of the default QoS rule has no EPS bearer identity"
def noDefaultMapped := fact "a PDU session without mapped EPS bearer context for the EPS bearer identity of its default QoS rule"
def flowWithoutEbi := fact "a PDU session with a QoS flow of a non-default QoS rule without EPS bearer identity"
def flowWithoutMapped := fact "a PDU session with a QoS flow of a non-default QoS rule whose EPS bearer identity has no mapped EPS bearer context"
def dedicatedMapped := fact "a PDU session with mapped EPS bearer contexts or associations for dedicated EPS bearers"
/-- The 5GSM state of the PDU session in the UE. -/
def sessionState (s : String) : Act := { verb := "is", name := "a PDU session in the 5GSM state", value := s }
def stateActive := "PDU SESSION ACTIVE"
def stateInactive := "PDU SESSION INACTIVE"
def stateActivePending := "PDU SESSION ACTIVE PENDING"
def stateInactivePending := "PDU SESSION INACTIVE PENDING"
def stateModificationPending := "PDU SESSION MODIFICATION PENDING"
def transactionInactive := "PROCEDURE TRANSACTION INACTIVE"
def transactionPending := "PROCEDURE TRANSACTION PENDING"
/-- The state of the procedure transaction of the node. -/
def transactionIn (s : String) : Act := { verb := "is", name := "in the procedure transaction state", value := s }
/-- The node starts a procedure transaction. -/
def startsTransactionProc := initiates "procedure transaction"
/-- What the PDU session is associated with: the control plane only indication, a PDU session pair ID, an RSN, the URSP provisioning in EPS support indicators; a QoS flow of it is used for IMS signalling. -/
def pairIdSession := fact "a PDU session associated with a PDU session pair ID"
def rsnSession := fact "a PDU session associated with an RSN"
def urspIndicatorsSession := fact "a PDU session associated with the URSP provisioning in EPS support indicators"
/-- The UE sent the URSP provisioning in EPS support indicator, and received it, in the PDU session, or in the PDN connection. -/
def urspIndicatorExchanged := fact "one that sent and received the URSP provisioning in EPS support indicator"
def imsSignallingFlow := fact "a PDU session with a QoS flow used for IMS signalling"
/-- The UE is to transfer the PDU session to EPS; it was transferred. -/
def toTransfer := fact "a PDU session to transfer to EPS"
def movedToEps := fact "a PDU session transferred to EPS"
/-- A QoS flow of the PDU session was not transferred to EPS; a QoS flow description is associated with no QoS rule, and with no mapped EPS bearer context; with no QoS rule but with a mapped EPS bearer context whose EPS bearer context is active after the change. -/
def flowLeftBehind := fact "a PDU session with a QoS flow not transferred to EPS"
def descriptionAlone := fact "a PDU session with a QoS flow description associated with no QoS rule and no mapped EPS bearer context"
def descriptionWithoutRule := fact "a PDU session with a QoS flow description associated with no QoS rule"
def descriptionOfActiveBearer := fact "a PDU session with a QoS flow description without QoS rule whose mapped EPS bearer context is active"
/-- The UE can keep a PDU session of non-3GPP access in 5GS while in S1 mode. -/
def keepingSupported := fact "able to keep PDU sessions of non-3GPP access in 5GS"
def sliceNotAllowedOn3gpp := fact "a PDU session or PDN connection whose S-NSSAI is not in the allowed NSSAI for 3GPP access"
def keptActive := fact "a PDU session kept active"
def hasNonDefaultRules := fact "a PDU session with QoS rules other than the default QoS rule"
def toKeepInS1 := fact "a PDU session to transfer from N1 mode to S1 mode"

/-! ## Facts about a PDN connection -/

/-- The PDN type of the default EPS bearer context: `"IPv4"`, `"IPv6"`, `"IPv4v6"`, `"non-IP"`, `"Ethernet"`. -/
def pdnType (t : String) : Act := { verb := "is", name := "a PDN connection of the PDN type", value := t }
/-- The locally available information associated with a PDN connection of PDN type non-IP: `"Ethernet"` or `"Unstructured"`. -/
def localInfo (t : String) : Act := { verb := "is", name := "a PDN connection with the locally available information", value := t }
def pdnIsForEmergency := fact "a PDN connection for emergency bearer services"
def interworksTo5gs := fact "a PDN connection for which interworking to 5GS is supported"
def pdnIsMaResource := fact "a PDN connection that is a user-plane resource of an MA PDU session"
def defaultBearerActive := fact "a PDN connection whose default EPS bearer context is in BEARER CONTEXT ACTIVE"
def bearersControlPlaneOnly := fact "a PDN connection whose EPS bearer contexts have the control plane only indication"
def pdnPairId := fact "a PDN connection whose default EPS bearer context has a PDU session pair ID"
def pdnRsn := fact "a PDN connection whose default EPS bearer context has an RSN"
def pdnUrspIndicators := fact "a PDN connection whose default EPS bearer context has the URSP provisioning in EPS support indicators"
def imsBearer := fact "a PDN connection with an EPS bearer used for IMS signalling"
def establishedInS1 := fact "a PDU session or PDN connection established in S1 mode"
def alwaysOnKept := fact "one that keeps an always-on PDU session indication"
/-- The QoS flow or QoS rule exists already over non-3GPP access, in an MA PDU session. -/
def flowExistsOnNon3gpp := fact "a QoS flow that exists already over non-3GPP access"
def ruleExistsOnNon3gpp := fact "a QoS rule that exists already over non-3GPP access"
def transferredTo5gs := fact "a PDN connection transferred to 5GS"
def pdnOn3gpp := fact "a PDN connection associated with 3GPP access"
/-- The PDN connection was established via an ePDG connected to EPC. -/
def viaEpdg := fact "a PDN connection established via an ePDG connected to EPC"
/-- The home address information allocated over the ePDG: an IPv4 address only, an IPv6 prefix only, both. -/
def homeAddress (what : String) : Act := { verb := "is", name := "a PDN connection whose home address information is", value := what }
def modificationDone := fact "one whose UE-requested PDU session modification was performed successfully since the change to N1 mode"
/-- The UE allocated a PDU session identity to the PDN connection. -/
def idAllocated := fact "a PDN connection to which the UE allocated a PDU session identity"
def sliceFromNetwork := fact "a PDN connection whose S-NSSAI the network gave in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST"
def sliceAssociated := fact "a PDN connection with an S-NSSAI associated with its default EPS bearer context"

/-! ## Facts about the UE and the network -/

def emmIdle := fact "in EMM-IDLE mode"
def gmmIdle := fact "in 5GMM-IDLE mode"
def ueEthernetS1 := fact "a UE supporting Ethernet PDN type in S1 mode"
def nwEthernetS1 := fact "with a network supporting Ethernet PDN type in S1 mode"
def ueNonIpS1 := fact "a UE supporting non-IP PDN type"
/-- The inter-system change goes to NB-S1 mode (else WB-S1 mode); it comes from WB-N1 mode. -/
def towardsNbS1 := fact "changing to NB-S1 mode"
def fromWbN1 := fact "changing from WB-N1 mode"
def n5cwDevice := fact "an N5CW device supporting 3GPP access"
def byAttach := fact "one whose EPS registration was an attach"
def supportsUrspReporting := fact "supporting reporting of URSP rule enforcement"
/-- The UE is to report the enforcement of a URSP rule newly enforced while the PDN connection was over EPC: its indication says that the report is required. -/
def reportRequired := fact "to report a URSP rule enforcement newly made over EPC"
def higherFilterNumber := fact "one that indicated more than 16 supported packet filters"

/-! ## Causes of the coordination with EPS (6.1.4, 6.1.4A, 6.1.5) -/

/-- The UE changes from S1 mode to N1 mode; the network learns it. -/
def changesToN1 := indication "changed from S1 mode to N1 mode"
/-- An EPS attach or tracking area updating procedure is completed successfully after a change from N1 mode to S1 mode. -/
def epsRegistrationDone := indication "EPS attach or tracking area updating completed after the change to S1 mode"
/-- A 5G-SRVCC handover from NG-RAN to UTRAN. -/
def srvccToUtran := indication "5G-SRVCC handover to UTRAN"
/-- A PDU session is transferred from 3GPP access to an ePDG connected to EPC. -/
def movedToEpdg := indication "PDU session transferred from 3GPP access to an ePDG connected to EPC"
/-- A PDU session is transferred to EPS. -/
def sessionMovedToEps := indication "PDU session transferred to EPS"
/-- The UE is to transfer a PDU session to EPS with a PDN CONNECTIVITY REQUEST: one of non-3GPP access, or one that it chose at a change to S1 mode in EMM-IDLE mode without N26. -/
def toEps := smCause "transfer of a PDU session to EPS with a PDN CONNECTIVITY REQUEST"
/-- The UE is to transfer a PDN connection to N1 mode with a PDU SESSION ESTABLISHMENT REQUEST: one established via an ePDG, at a change to N1 mode over 3GPP access, or, without N26, one of EPS with a PDU session identity, at a change to N1 mode in 5GMM-IDLE mode. -/
def to5gs := smCause "transfer of a PDN connection to N1 mode with a PDU SESSION ESTABLISHMENT REQUEST"
/-- The UE is to establish a new PDN connection in S1 mode; via an ePDG connected to EPC. -/
def connectsInS1 := smCause "establishment of a new PDN connection in S1 mode"
def connectsViaEpdg := smCause "establishment of a new PDN connection via an ePDG connected to EPC"
/-- The UE receives an S-NSSAI and its PLMN ID in the protocol configuration options of an ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST. -/
def getsSliceInEsm := smCause "S-NSSAI and PLMN ID in an ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST"
/-- The MME activates a default EPS bearer context for a PDN connection. -/
def mmeActivatesDefaultBearer := indication "default EPS bearer context activated by the MME"
/-- The UE receives QoS rules or QoS flow descriptions in the PCO or ePCO of an ESM message. -/
def getsQosInEsm := smCause "QoS rules or QoS flow descriptions in an ESM message"
/-- The ESM message of `getsQosInEsm`. -/
def esmIs (name : String) : Act := { verb := "is", name := "given QoS in the ESM message", value := name }
def modifyBearerRequest := "MODIFY EPS BEARER CONTEXT REQUEST"
def activateDefaultRequest := "ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST"
def activateDedicatedRequest := "ACTIVATE DEDICATED EPS BEARER CONTEXT REQUEST"
/-- The UE receives a new session-AMBR in the PCO or ePCO of a MODIFY EPS BEARER CONTEXT REQUEST. -/
def getsAmbrInEsm := smCause "new session-AMBR in a MODIFY EPS BEARER CONTEXT REQUEST"
/-- The network gives QoS rules or QoS flow descriptions in the PCO or ePCO of an ESM message: `esmIs` says which. -/
def givesQosInEsm := smCause "QoS rules or QoS flow descriptions to give in an ESM message"
/-- The SMF assigns QoS rules for a PDU session. -/
def assignsQosRules := smCause "assignment of QoS rules"
/-- The UE receives mapped EPS bearer contexts in the Mapped EPS bearer contexts IE of a PDU SESSION MODIFICATION COMMAND. -/
def getsMappedInCommand := smCause "mapped EPS bearer contexts in a PDU SESSION MODIFICATION COMMAND"
/-- What one of them brings for a QoS flow: a new EPS bearer identity, new EPS QoS parameters, new extended EPS QoS parameters, a new APN-AMBR or extended APN-AMBR; a new traffic flow template. -/
def newMappedValue := fact "given a new mapped value for a QoS flow"
def newTft := fact "given a new traffic flow template for a QoS flow"
/-- A QoS flow is deleted; the EPS bearer identity of a QoS flow is deleted; an EPS bearer is released. -/
def flowDeleted := smCause "deletion of a QoS flow"
def ebiDeleted := smCause "deletion of the EPS bearer identity of a QoS flow"
def bearerReleased := smCause "release of an EPS bearer"
def otherFlowOnBearer := fact "an EPS bearer context with another QoS flow"
/-- The UE receives the PDU SESSION ESTABLISHMENT ACCEPT of a handover from 3GPP access to non-3GPP access; the network completes such a handover. -/
def handoverToNon3gppAccepted := smCause "PDU SESSION ESTABLISHMENT ACCEPT of a handover to non-3GPP access"
def handoverToNon3gppDone := smCause "handover of a PDU session to non-3GPP access completed"
/-- The UE receives QoS parameters of a PDU session over an access: QoS rules, QoS flow descriptions, a session-AMBR or mapped EPS bearer contexts. -/
def getsSessionQos := smCause "QoS parameters of a PDU session over an access"
/-- What it receives: mapped EPS bearer contexts; a change to parameters created over the same or the other access. -/
def mappedGiven := fact "given mapped EPS bearer contexts"
def changeGiven := fact "given a modification or deletion of QoS parameters"
/-- The network gives the parameters of a PDU session to the UE: QoS, mapped EPS bearer contexts, rate controls. -/
def givesSessionParameters := smCause "parameters of a PDU session to give to the UE"

/-! ### What the UE knows of the QoS operations in an ESM message -/

/-- The UE finds this case of the list of errors of 6.1.4.1 for the ESM message: `kind` is one of the four lists, `n` its number. -/
def detects (kind : String) (n : Nat) : Act := { verb := "is", name := "finding in the QoS operations the case", value := kind ++ " " ++ toString n }
def semanticQos := "semantic error in QoS operations"
def syntacticQos := "syntactical error in QoS operations"
def semanticFilter := "semantic error in packet filters"
def syntacticFilter := "syntactical error in packet filters"
/-- About the case found. The old QoS rule is not the default one; it is associated with a QoS flow description stored for the EPS bearer context concerned. The existing QoS rule is the default one; the new one says it is. The rule is the default QoS rule. The message has two packet filters with one identifier. -/
def oldRuleNotDefault := fact "one whose old QoS rule is not the default QoS rule"
def oldRuleOfThisBearer := fact "one whose old QoS rule is associated with a QoS flow description stored for this EPS bearer context"
def existingRuleDefault := fact "one whose existing QoS rule is the default QoS rule"
def newRuleDefault := fact "one whose new QoS rule has the DQR bit set to the default QoS rule"
def ruleIsDefault := fact "about the default QoS rule"
def filterIdsTwiceInMessage := fact "one whose message has two packet filters with the same identifier"
def severalErrors := fact "finding several errors that ask for a 5GSM cause"
def noFilterErrors := fact "having found no error in packet filters, semantic or syntactical"
/-- The EPS bearer identity in a QoS flow description: it names the EPS bearer context concerned, or there is none. -/
def ebiOfThisBearer := fact "given a QoS flow description for this EPS bearer context or without EPS bearer identity"

/-! ## Facts and causes of PTI handling (6.2.1) -/

/-- The 5GSM entity is to send a 5GSM message. -/
def sendsSm := smCause "5GSM message to send"
/-- What it is: the request or command that starts a transaction related procedure; a response to a request or command received; a command because of a request received; a command not because of a request received. -/
def smKind (what : String) : Act := { verb := "is", name := "sending a 5GSM message that is", value := what }
def startsTransaction := "the first message of a transaction related procedure"
def answersReceived := "a response to a request or command received"
def commandForRequest := "a command because of a request received"
def commandAlone := "a command not because of a request received"

/-! ## Facts and causes of IP address allocation (6.2.4) -/

/-- The SMF allocates the IP addresses of a PDU session. -/
def allocatesAddresses := smCause "allocation of IP addresses"
def forFnRgByWagf := fact "a PDU session established by the W-AGF on behalf of the FN-RG"
def suggestedIid := fact "asked for an interface identifier in the Suggested interface identifier IE"
/-- The SMF acts as 6.2.4.3 says, for a 5G-RG or the W-AGF; as 6.2.4.4 says, for a ProSe layer-3 UE-to-network relay. -/
def rgAllocation := fact "served as 6.2.4.3 says"
def relayAllocation := fact "served as 6.2.4.4 says"
/-- The SMF receives a PDU SESSION ESTABLISHMENT REQUEST. -/
def getsEstablishmentRequest := smCause "PDU SESSION ESTABLISHMENT REQUEST"
/-- A PDU session is established at the UE. -/
def sessionEstablished := smCause "PDU session established"
/-- A PDU session is released at the UE. -/
def sessionReleased := smCause "PDU session released"
/-- The UE is to send a PDU SESSION ESTABLISHMENT REQUEST, or a PDU SESSION MODIFICATION REQUEST. -/
def buildsSmRequest := smCause "PDU session establishment or modification request to send"
def buildsEstablishment := fact "building a PDU SESSION ESTABLISHMENT REQUEST"
def requestsIp := fact "requesting IP connectivity"
/-- The IP versions that the UE can use. -/
def ipCapable (what : String) : Act := { verb := "is", name := "capable of IP versions", value := what }
def ipUnknown := fact "unaware of the IP version capability of its TE"
def wantsDhcpv4 := fact "wishing to use DHCPv4 for IPv4 address assignment"
/-- The UE is to perform IPv6 prefix delegation via DHCPv6, to ask for more prefixes. -/
def delegatesPrefix := smCause "IPv6 prefix delegation via DHCPv6"
def slaacUsed := fact "using IPv6 stateless address autoconfiguration"
def prefixAllocated := fact "given its IPv6 prefix after the PDU session establishment"
/-- The 5G-RG, or the W-AGF on behalf of the FN-RG or the N5GC device. -/
def rgOrWagf := fact "a 5G-RG or a W-AGF acting on behalf of the FN-RG or the N5GC device"
def relayUe := fact "a UE acting as 5G ProSe layer-3 UE-to-network relay UE"
/-- A ProSe layer-3 relay is to indicate an IPv6 Router, alone or with a DHCPv4 Server, in the IP address configuration IE of 24.554. -/
def indicatesIpv6Router := smCause "IPv6 Router to indicate in the IP address configuration IE"
def supportsRequestingRouter := smDeed "support of acting as Requesting Router for more IPv6 prefixes"
/-- It received prefixes in a DHCPv6 Reply. -/
def hasDelegatedPrefixes := fact "given additional IPv6 prefixes in a DHCPv6 Reply"
/-- The 5G-RG or the W-AGF receives a Router Advertisement; its Managed address configuration flag is one. -/
def getsRouterAdvertisement := smCause "Router Advertisement message"
def managedFlag := fact "given the Managed address configuration flag set to one"
def requestsPrefixes := fact "requesting IPv6 prefixes using DHCPv6"

/-! ## Facts and causes of quality of service (6.2.5) -/

/-- The network provides a signalled QoS rule, as the facts below describe it. -/
def providesQosRule := smCause "signalled QoS rule to provide"
/-- What the rule has. -/
def ruleHas (what : String) : Act := { verb := "is", name := "providing a QoS rule with", value := what }
def noFilter := "no packet filter"
def matchAllUl := "a match-all packet filter for UL direction"
def matchAllBoth := "a match-all packet filter for UL and DL directions"
def otherUlFilter := "a packet filter for UL direction other than match-all"
def otherBothFilter := "a packet filter for UL and DL directions other than match-all"
def highestPrecedence := "the highest precedence value"
def defaultIndication := "the indication that it is the default QoS rule"
def qriOfAnother := "the QRI of another QoS rule of the PDU session"
def anyFilter := "a packet filter"
/-- The SMF serves a UE in NB-N1 mode. -/
def ueInNbN1 := fact "serving a UE in NB-N1 mode"
def withOtherRule := fact "a PDU session that has a QoS rule already"
def otherDefaultRule := fact "a PDU session with another default QoS rule"
def newRule := fact "providing a new QoS rule"
/-- The UE requests a new QoS rule. -/
def requestsQosRule := smCause "new QoS rule to request"
/-- The network establishes a PDU session. -/
def acceptsSession := smCause "PDU session to establish"
/-- The network provides a QoS flow description; it is for a GBR QoS flow; its QFI is not the 5QI of the flow. -/
def providesFlowDescription := smCause "QoS flow description to provide"
def gbrFlow := fact "a GBR QoS flow"
def qfiNot5qi := fact "a QoS flow whose QFI is not its 5QI"
/-- The QoS flow can be mapped to an EPS bearer, as 23.502 4.11.1 says; the description has an EPS bearer identity. -/
def mappableToBearer := fact "a QoS flow that can be mapped to an EPS bearer"
def includesEbi := smDeed "EPS bearer identity in the QoS flow description"
/-- A GBR QoS flow is used, with a QoS flow description without averaging window: its 5QI is in table 5.7.4-1 of 23.501. -/
def usesGbrFlow := smCause "GBR QoS flow without averaging window to use"
def standard5qi := fact "a QoS flow whose 5QI is in table 5.7.4-1 of 23.501"
/-- The UE enforces the session-AMBR on UL. -/
def enforcesAmbr := smCause "UL rate limitation of the session-AMBR"
/-- Upper layers hand the UE an UL user data packet for a PDU session. -/
def getsUplinkPacket := smCause "UL user data packet from upper layers"
def packetMatched := fact "one whose UL user data packet is associated with a QFI"
/-- The UE receives a DL user data packet marked with a QFI and an RQI. -/
def getsRqiPacket := smCause "DL user data packet with a QFI and an RQI"
def supportsRqos := fact "supporting reflective QoS"
def filterDerivable := fact "able to derive a packet filter for UL direction from the DL user data packet"
def sameDerivedRule := fact "with a derived QoS rule of the same packet filter for UL direction"
def rqTimerReceived := fact "given an RQ timer value in the establishment or a network-requested modification of the PDU session"
def qfiChanged := fact "given another QFI than the one stored for the derived QoS rule"
/-- The UE needs to derive a packet filter for UL direction from a DL user data packet. -/
def derivesFilter := smCause "derivation of a packet filter for UL direction"
/-- What the DL user data packet is or has: `"IPv4"`, `"IPv6"`; TCP, UDP or ESP in its protocol or last next header field; a UDP-encapsulated ESP header; C-TAG, S-TAG; an Ethertype of 1536 or above; IPv4 or IPv6 data in its Ethernet frame. -/
def dlPacket (what : String) : Act := { verb := "is", name := "given a DL user data packet with", value := what }
def ulSaExists := fact "holding an uplink IPsec SA for the downlink IPsec SA of the SPI"
def spiKnown := fact "aware in NAS of the SPI of the uplink IPsec SA"
/-- The network accepts the request of the UE to revoke reflective QoS. -/
def revocationAccepted := smCause "acceptance of the revocation of reflective QoS"
def rqTimerOff := fact "given the RQ timer value deactivated or zero"
/-- The UE removes a derived QoS rule. -/
def removesDerivedRule := smDeed "removal of a derived QoS rule"
/-- The UE changes from WB-N1 mode or NR connected to 5GCN to NB-N1 mode. -/
def changesToNbN1 := indication "changed to NB-N1 mode from WB-N1 mode or NR connected to 5GCN"
/-- The SMF determines that the UE moved into a tracking area in NB-N1 mode from one in WB-N1 mode, WB-S1 mode or NR connected to 5GCN. -/
def movesIntoNbN1 := smCause "UE moved into a tracking area in NB-N1 mode"
def indicatedRqos := fact "one that indicated support for reflective QoS for the PDU session"
def revokesRqos := smCause "revocation of reflective QoS"

/-! ## Facts and causes of LADN (6.2.6) -/

/-- The UE locates itself for an LADN DNN. -/
def locatesForLadn := smCause "location for an LADN DNN"
def hasLadnArea := fact "in possession of LADN service area information for the LADN DNN"
def taiInLadnArea := fact "in a TAI of the LADN service area information"
def taiOfRegistered := fact "in a TAI of the registered PLMN or SNPN"
def taiOfEquivalent := fact "in a TAI of an equivalent PLMN"
def inEquivalentPlmn := fact "in an equivalent PLMN of the one that gave the LADN information"
/-- The AMF provides LADN service area information with TAIs of equivalent PLMNs. -/
def givesLadnWithEquivalents := smCause "LADN service area information with TAIs of equivalent PLMNs to provide"
/-- The UE is to start a procedure for a PDU session for LADN or with an LADN DNN. -/
def startsForLadn := smCause "procedure for LADN to start"
def insideLadn := fact "located in the LADN service area"
/-- A PDU session establishment for LADN with the LADN DNN and an S-NSSAI associated with the LADN. -/
def establishmentWithLadnSlice := initiates "UE-requested PDU session establishment with an S-NSSAI of the LADN"
/-- The AMF serves a UE that supports LADN per DNN and S-NSSAI. -/
def ueSupportsLadnPerSlice := fact "serving a UE supporting LADN per DNN and S-NSSAI"
def extendedLadnKnown := fact "in possession of the extended LADN information"
/-- The AMF determines the UE presence in an LADN service area. -/
def determinesLadnPresence := smCause "determination of the presence in an LADN service area"
def dnnInLadn := fact "one whose DNN used for the LADN is in the LADN information"
def outsideLadnOfInfo := fact "outside the LADN service area of the LADN information"
def dnnSliceInExtended := fact "one whose DNN and S-NSSAI used for the LADN are in the extended LADN information"
def outsideLadnOfExtended := fact "outside the LADN service area of the extended LADN information"
def dnnInExtended := fact "one whose DNN used for the LADN is in the extended LADN information"
def noSliceForLadn := fact "one that provided no S-NSSAI for the PDU session for LADN"
def sliceNotOfLadn := fact "one whose S-NSSAI for the PDU session for LADN is not associated with the LADN"
/-- A PDU session whose DNN and S-NSSAI are associated with no LADN service area of the extended LADN information, while one is configured for them. -/
def sessionOutsideExtended := fact "a PDU session of a DNN and S-NSSAI with no LADN service area while one is configured for them"
/-- The LADN service area of the DNN and S-NSSAI of a PDU session for LADN is removed from the extended LADN information. -/
def ladnAreaRemoved := smCause "LADN service area removed from the extended LADN information"
/-- The SMF learns that the UE has moved out of the LADN service area; that it returned to it; that the period of the operator's policy is over. -/
def ueLeftLadn := smCause "UE moved out of the LADN service area"
def ueBackInLadn := smCause "UE back in the LADN service area"
def ladnPeriodOver := smCause "period of the LADN policy over"
def withinPeriod := fact "back within the period of the operator's policy"
def userPlaneKept := fact "a PDU session for LADN whose user-plane resources were released and which was kept"
def dlDataPending := fact "one with downlink user data pending"
def dlCiotPending := fact "one with downlink CIoT user data pending"
/-- The SMF has downlink CIoT user data for the PDU session for LADN of a UE out of its service area. -/
def hasDlCiot := smCause "downlink CIoT user data for the PDU session for LADN"
def knownOutOfLadn := fact "known to be out of the LADN service area"

/-! ## Facts and causes of congestion control and back-off (6.2.7, 6.2.8, 6.2.12) -/

/-- Congestion criteria of 23.501 are met: for a DNN, for an S-NSSAI. -/
def meetsCongestion := smCause "congestion criteria met"
def dnnCriteria := fact "meeting DNN congestion criteria"
def sliceCriteria := fact "meeting S-NSSAI congestion criteria"
/-- The network applies DNN or S-NSSAI based congestion control to a request of a non-emergency PDU session without DNN, without S-NSSAI. -/
def checksCongestion := smCause "congestion control of a request"
def noDnnGiven := fact "one that provided no DNN"
def noSliceGiven := fact "one that provided no S-NSSAI"
def emergencyRequest := fact "requesting an emergency PDU session"
/-- The UE receives a back-off timer in a 5GSM message: `backOffIs` says which. -/
def getsSmBackOff := smCause "back-off timer in a 5GSM message"
def backOffIs (timer : String) : Act := { verb := "is", name := "given the back-off timer", value := timer }
/-- When it came: during the establishment of the PDU session; during its modification or release. -/
def atEstablishment := fact "given it during the PDU session establishment"
def atModificationOrRelease := fact "given it during the PDU session modification or release"
def atModification := fact "given it during the PDU session modification"
def dnnProvided := fact "one that provided a DNN at the establishment"
def sliceProvided := fact "one that provided an S-NSSAI at the establishment"
def forEmergencyProcedure := fact "given it in a 5GSM procedure of an emergency PDU session"
/-- The 5GSM congestion re-attempt indicator: ABO bit for all PLMNs or all equivalent SNPNs; CATBO bit for the current access type. -/
def aboSet := fact "given the ABO bit for all PLMNs or equivalent SNPNs"
def catboSet := fact "given the CATBO bit for the current access type"
def inVplmnOrUnsubscribed := fact "registered in a VPLMN or an unsubscribed SNPN"
def mappedProvided := fact "given mapped S-NSSAIs by the network"
def reattemptAllowed := fact "allowed by the re-attempt indicator to re-attempt in S1 mode"
/-- The 5GSM cause of the message. -/
def smCauseIs (n : Nat) : Act := { verb := "is", name := "given the 5GSM cause", value := "#" ++ toString n }
/-- The UE wants to start a 5GSM procedure, or a NAS transport of CIoT user data, for a DNN, an S-NSSAI or none. -/
def wantsSm := smCause "5GSM procedure to start"
/-- A back-off timer runs or is deactivated for what the procedure is for, in the current PLMN or SNPN, as the clause of the timer says. -/
def blockedBy (timer : String) : Act := { verb := "is", name := "held back by the timer", value := timer }
/-- T3584 or T3585 runs or is deactivated for all PLMNs, or all equivalent SNPNs, associated with an S-NSSAI; with no S-NSSAI. In an SNPN, also with the selected entry of the "list of subscriber data" or the selected PLMN subscription, and with the RSNPN or an equivalent SNPN. -/
def allPlmnsTimer (timer : String) : Act := { verb := "is", name := "held back by a timer for all PLMNs or equivalent SNPNs with an S-NSSAI", value := timer }
def allPlmnsTimerNoSlice (timer : String) : Act := { verb := "is", name := "held back by a timer for all PLMNs or equivalent SNPNs with no S-NSSAI", value := timer }
/-- What the procedure is for matches what the timer is associated with: the S-NSSAI, or no S-NSSAI, and the DNN, or no DNN, that the UE gave at the establishment of the PDU session; the mapped S-NSSAI that it gave. -/
def timerMatchesProvided := fact "one whose combination given at the establishment is the one of the timer"
def timerMatchesMapped := fact "one whose combination given at the establishment with the mapped S-NSSAI is the one of the timer"
def inSubscribedSnpn := fact "registered in its subscribed SNPN"
def startedHere := fact "one whose T3396 was started in this PLMN or an equivalent PLMN"
/-- The UE receives a message that asks to stop T3396 for an LADN DNN. -/
def stopsLadnT3396 := smCause "message stopping T3396 of an LADN DNN"
/-- The UE receives a 5GSM reject without back-off timer: `smCauseIs` gives the cause. -/
def rejectedWithoutTimer := smCause "5GSM rejection without back-off timer"
/-- The network sends a 5GS session management reject message: `smCauseIs` gives the cause. -/
def rejectsSm := smCause "5GS session management reject message to send"
def ladnDnn := fact "about an LADN DNN"
def supportsCredentialsOrEquivalent := fact "supporting credentials from a credentials holder or equivalent SNPNs"

/-! ## Facts and causes of the other clauses of 6.2 -/

def forTransferTo3gpp := fact "establishing to transfer a PDU session from non-3GPP access to 3GPP access"
def forMaOtherAccess := fact "establishing user plane resources on the other access of an MA PDU session"
def supportsDataOff := fact "supporting 3GPP PS data off"
def dataOffChanged := fact "one whose 3GPP PS data off UE status changed since it last gave it"
/-- The 3GPP PS data off UE status changes. -/
def dataOffChanges := smCause "change of the 3GPP PS data off UE status"
/-- The SMF receives the 3GPP PS data off UE status. -/
def getsDataOffStatus := smCause "3GPP PS data off UE status"
def dataOffActive := fact "with the 3GPP PS data off UE status activated"
def viaGpp := fact "sending via 3GPP access"
/-- The UL user data packet: IP, Ethernet, Unstructured. -/
def packetKind (what : String) : Act := { verb := "is", name := "sending an UL user data packet of the kind", value := what }
/-- The cases of a) of 6.2.10 where IP packets still go: 1 to 10. -/
def exemptBy (n : Nat) : Act := { verb := "is", name := "sending traffic exempt from 3GPP PS data off by the case", value := toString n }
def supportsMultiHomed := fact "supporting multi-homed IPv6 PDU sessions"
def multiHomedGiven := fact "one that already indicated multi-homed IPv6 support after the change"
/-- The UE receives small data rate control parameters; initial ones at the establishment. Their validity period expires. -/
def getsRateControl := smCause "small data rate control parameters"
def getsInitialRateControl := smCause "initial small data rate control parameters"
def rateValidityEnds := smCause "validity period of the initial small data rate control parameters over"
/-- The UE has uplink user data messages to send; uplink exception data. -/
def hasUplinkData := smCause "uplink user data messages to send"
def hasExceptionReport := smCause "uplink exception report to send"
def rateLimitReached := fact "at the limit of the small data rate control"
def additionalAllowed := fact "given an allowed indication of additional exception reports"
def additionalParameters := fact "given additional small data rate control parameters for exception data"
def additionalLimitReached := fact "at the limit of the additional rate for exception data reporting"
def rateControlGiven := fact "given small data rate control parameters"
def rateStatusStored := fact "one whose small data rate control status is stored and still valid"
def rateControlApplied := fact "one whose PDU session had small data rate control"
/-- The network releases a PDU session. -/
def releasesSession := smCause "PDU session to release"
/-- The SMF receives the first control plane user data of a PDU session; the UE has control plane user data to send. -/
def getsFirstCpData := smCause "first control plane user data of the PDU session"
def hasCpData := smCause "control plane user data to send"
def servingRateEnabled := fact "under serving PLMN rate control"
def cpCiotSession := fact "a PDU session established for control plane CIoT 5GS optimization"
/-- The UE registers successfully to another PLMN. -/
def registersElsewhere := smCause "successful registration to another PLMN"
def servingRateInfo := "serving PLMN rate control information"
def supportsRds := fact "supporting Reliable Data Service"
/-- The UE has data to send on a PDU session; it is data of Reliable Data Service; the network accepted this service for the session; the session uses control plane CIoT 5GS optimization and the AMF does not move it to the user plane. -/
def hasSessionData := smCause "data to send on the PDU session"
def rdsData := fact "sending data with Reliable Data Service"
def rdsAccepted := fact "one whose use of Reliable Data Service was accepted for the PDU session"
def cpNotMoved := fact "a PDU session using control plane CIoT 5GS optimization that the AMF does not move to the user plane"
/-- The SMF receives a request for Reliable Data Service. -/
def getsRdsRequest := smCause "request for Reliable Data Service"
/-- The UE or the SMF is to compress headers of control plane user data. -/
def compresses := smCause "header compression for control plane CIoT"
def bothSupportCompression := fact "one with which both sides support header compression"
/-- The edge computing of 6.2.17: the UE DNS messages go to an EASDF; to a local DNS server; the SMF decides the EAS rediscovery; the UE supports it, ECS address provisioning, EDC. -/
def toEasdf := fact "one whose DNS messages an EASDF handles for EAS discovery"
def toLocalDns := fact "one whose DNS messages a local DNS server handles for EAS discovery"
def easRediscovery := smCause "EAS rediscovery to trigger"
def getsRediscovery := smCause "EAS rediscovery information"
def supportsEcs := fact "supporting ECS address provisioning over NAS"
def indicatedEcs := fact "one that indicated support of ECS configuration information provisioning over NAS"
def supportsEdc := fact "supporting the edge DNS client"
def indicatedEdc := fact "one that indicated support of EDC"
/-- The 5G VN group of the request is over its maximum group data rate. -/
def groupRateExceeded := fact "one whose 5G VN group exceeds its maximum group data rate"
def supportsPduSets := fact "a network supporting PDU set based handling"
/-- The UE receives the protocol description for UL PDU set based handling. -/
def getsProtocolDescription := smCause "protocol description for UL PDU set based handling"
def urspWanted := fact "wanting redundant PDU sessions by URSP or local configuration"
def getsRedundancyIds := smCause "PDU session pair ID or RSN"
def hasMmContext := fact "one with a 5GMM context and secure exchange of NAS messages"
def hasMmContextOnly := fact "one with a 5GMM context"
def registeredToPlmn := fact "registered to a PLMN"
/-- A successful UE-requested modification or release: the network accepts it. -/
def acceptsTransaction := smCause "successful UE-requested modification or release"
/-- The UE sees the start of a network-requested procedure about the PDU session of its pending transaction. -/
def getsSessionProcedure := smCause "start of a network-requested procedure about the PDU session"
def hasSession := fact "one with a PDU session already"
/-- Upper layers apply the URSP; the ProSeP. -/
def appliesUrsp := smCause "URSP evaluation by upper layers"
def appliesProsep := smCause "ProSeP evaluation by upper layers"
def userPlaneReleased := smCause "release of the radio and network resources of the PDU session"
def ueSmRequest := smCause "UE request to modify or release a PDU session"
def otherAccessSession := fact "one with a PDU session associated with the other access"
def isRegistering := fact "initiating the registration or a PDU session establishment over the current access"

/-! ### 3GPP PS data off, rate controls and edge computing -/

/-- The UE chooses the list of 3GPP PS data off exempt services that holds where it is. -/
def choosesExemptList := smCause "list of 3GPP PS data off exempt services to choose"
/-- The lists: for the HPLMN or EHPLMN, for the VPLMN, for the subscribed SNPN, for the non-subscribed SNPN of the selected entry of the "list of subscriber data", for the non-subscribed SNPN of the selected PLMN subscription. -/
def homeList := "the list for the HPLMN or EHPLMN"
def visitedList := "the list for the VPLMN"
def subscribedList := "the list for the subscribed SNPN"
def entryList := "the list for the non-subscribed SNPN of the selected entry"
def plmnSubscriptionList := "the list for the non-subscribed SNPN of the selected PLMN subscription"
/-- Configured: a list for the VPLMN; for the non-subscribed SNPN with the selected entry; for the non-subscribed SNPN with the PLMN subscription. The UE uses a PLMN subscription in the SNPN. -/
def hasVisitedList := fact "configured with a list of exempt services for the VPLMN"
def hasEntryList := fact "configured with a list of exempt services for the non-subscribed SNPN of the selected entry"
def usesPlmnSubscription := fact "using a PLMN subscription in the SNPN"
/-- The exempt list that holds where the UE is, as `choosesExemptList` gave it. -/
def exemptListIs (l : String) : Act := { verb := "is", name := "using the 3GPP PS data off exempt list", value := l }
/-- The packet belongs to a service of this list; of the EF3GPPPSDATAOFF USIM file. It comes from the procedures of 24.229; of 24.623. -/
def listedIn (l : String) : Act := { verb := "is", name := "sending traffic of a service in", value := l }
def usimList := "the EF3GPPPSDATAOFF USIM file"
def imsTraffic := fact "sending uplink traffic of the procedures of 24.229"
def xcapTraffic := fact "sending uplink traffic of the procedures of 24.623"
def leavesOutDataOffStatus := smDeed "3GPP PS data off UE status left out"
/-- The modification comes after a change from S1 mode to N1 mode. -/
def afterChangeToN1 := fact "after a change from S1 mode to N1 mode"
def alsoGivesRateControl := fact "giving small data rate control parameters too"
def transferredFromS1 := fact "a PDU session transferred from S1 mode"
def servingRateGiven := fact "given serving PLMN rate control"
/-- The network supports the session breakout or the distributed anchor connectivity model for edge computing; the session breakout one. The UE supports EAS rediscovery. -/
def edgeAnchorModel := fact "a network supporting the session breakout or distributed anchor connectivity model"
def breakoutModel := fact "a network supporting the session breakout connectivity model"
def ueSupportsRediscovery := fact "serving a UE that supports EAS rediscovery"

/-! ## Deeds -/

def releasesLocally := smDeed "local release of the PDU session"
def considersOnlyOverNon3gpp := smDeed "MA PDU session considered established over non-3GPP access only"
def deletesFlowRules := smDeed "local deletion of the QoS rules and QoS flow descriptions"
def createsDefaultBearer := smDeed "creation of the default EPS bearer context from the PDU session"
def createsDedicatedBearers := smDeed "creation of the dedicated EPS bearer contexts from the PDU session"
def defaultBearerEbi := smDeed "EPS bearer identity of the QoS flow of the default QoS rule given to the default bearer"
def deletesMapped := smDeed "local deletion of the mapped EPS bearer context"
def keepsOneSet := smDeed "one set of QoS rules, QoS flow descriptions and session-AMBR for both accesses"
def givesViaEitherAccess := smDeed "QoS rules, QoS flow descriptions and session-AMBR given over either access"
def keepsSetPerAccess := smDeed "a set of the parameters kept for each access"
def appliesChange := smDeed "modification or deletion applied whatever the access of creation"
def givesMapped := smDeed "mapped EPS bearer contexts given"
def keepsOneMappedSet := smDeed "one set of mapped EPS bearer contexts for both accesses"
def givesMappedViaEither := smDeed "mapped EPS bearer contexts given over either access"
/-- The UE requests an emergency PDU session. -/
def emergencyEstablishment := initiates "UE-requested PDU session establishment of an emergency PDU session"
/-- Values of the default EPS bearer context, or of a PDN CONNECTIVITY REQUEST: PDN type, request type. -/
def pdnTypeField := "PDN type"
def sscModeField := "SSC mode"
def mapsAddress := smDeed "PDU address mapped to the PDN address"
def pdnAddressZero := smDeed "PDN address set to zero"
def mapsDnnToApn := smDeed "DNN mapped to the APN"
def mapsApnAmbr := smDeed "APN-AMBR and extended APN-AMBR of the mapped default EPS bearer context mapped"
/-- The state of mapped EPS bearer contexts: all of them, that of the default EPS bearer, those of dedicated EPS bearers. -/
def setsMappedState (which state : String) : Act := setsSm ("state of " ++ which) state
def allMappedBearers := "the mapped EPS bearer contexts"
def defaultMapped := "the mapped EPS bearer context of the default EPS bearer"
def dedicatedMappedOnes := "the mapped EPS bearer contexts of dedicated EPS bearers"
def bearerActive := "BEARER CONTEXT ACTIVE"
def bearerInactive := "BEARER CONTEXT INACTIVE"
/-- The values of each EPS bearer context made from mapped EPS bearer contexts or QoS flows. -/
def bearerGets (what : String) : Act := setsSm "EPS bearer context" what
/-- What the UE associates with the default EPS bearer context, with an EPS bearer context, with a PDU session or a QoS flow, or what it keeps. -/
def associatesWith (target what : String) : Act := { verb := "associates in session management", name := target, value := what }
def toDefaultBearer := "the default EPS bearer context"
def toBearer := "the EPS bearer context mapped from QoS flows"
def toBearers := "the EPS bearer contexts of the PDN connection"
def toSession := "the PDU session"
def toFlow := "the QoS flow"
def maintains (what : String) : Act := { verb := "maintains until the PDN connection is released", name := what }
def deemsSupported (what : String) : Act := { verb := "deems supported by the network on the PDN connection", name := what }
def bearerForIms := smDeed "EPS bearer of the QoS flow for IMS signalling used for IMS signalling"
def flowForIms := smDeed "QoS flow of the default QoS rule used for IMS signalling"
def pdnLegOfMa := smDeed "PDN connection of the default EPS bearer considered a user-plane resource of the MA PDU session"
def replacesAmbr := smDeed "old session-AMBR association discarded and the new one associated with the default EPS bearer context"
def mayGiveRulesParameter := smDeed "QoS rules given in one parameter of either kind"
def bothKindsOfParameter := smDeed "both kinds of parameter given for QoS rules or for QoS flow descriptions"
def storesForBearer := smDeed "QoS flow description and its QoS rules stored for the EPS bearer context"
def deletesDescription := smDeed "local deletion of the QoS flow description and its QoS rules"
def processesInOrder := smDeed "QoS rules and QoS flow descriptions processed in order from the first"
/-- The 5GSM cause parameter in the PCO or ePCO of the accept that answers the ESM message. -/
def answersWithCause (n : Nat) : Act := setsSm "5GSM cause parameter of the accept" ("#" ++ toString n)
def severalCauses := smDeed "several 5GSM cause parameters in the accept"
def goesOn := smDeed "no error diagnosed and the request processed further"
def deletesOldRule := smDeed "old QoS rule deleted once the request is processed"
def ruleDeleted := smDeed "QoS rule considered as deleted once the request is processed"
def deletesOldDescription := smDeed "old QoS flow description deleted once the request is processed"
def descriptionDeleted := smDeed "QoS flow description considered as deleted once the request is processed"
def filterDeleted := smDeed "packet filter considered as deleted"
def deletesOldFilters := smDeed "old packet filters of the same identifiers deleted once the message is processed"
def deletesTheRule := smDeed "deletion of the QoS rule"
def deletesDerivedRules := smDeed "deletion of the UE derived QoS rules"
def releasesFlowsLeft := smDeed "local release of the QoS flows not transferred"
def releasesDescriptionsAlone := smDeed "local release of the QoS flow descriptions without QoS rule nor mapped EPS bearer context"
def associatesDescription := smDeed "QoS flow description associated with the EPS bearer context"
def keepsOnNon3gpp := smDeed "PDU session kept associated with non-3GPP access in 5GS"
def createsSession := smDeed "creation of a PDU session associated with 3GPP access from the default EPS bearer context"
def sessionTypeField := "PDU session type"
def mapsPdnAddress := smDeed "PDN address mapped to the PDU address"
def mapsApnToDnn := smDeed "APN mapped to the DNN"
def setsSessionState (state : String) : Act := setsSm "5GSM state of the PDU session" state
def setsTransactionState (state : String) : Act := setsSm "procedure transaction state" state
/-- Values of the PDU session made from a PDN connection, or of a PDU SESSION ESTABLISHMENT REQUEST. -/
def sessionGets (what : String) : Act := setsSm "PDU session" what
def releasesPdnLocally := smDeed "local release of the PDN connection and its EPS bearer contexts"
def considersMaOver3gpp := smDeed "MA PDU session considered established over 3GPP access"
def createsFlows := smDeed "creation of the QoS flows of the EPS bearer context"
def createsRules := smDeed "creation of the QoS rules of the EPS bearer context"
def ethernetSupported := smDeed "Ethernet PDN type in S1 mode considered supported by the other side"
def determinesAlwaysOn := performs "determination of the always-on PDU session indication of 6.3.2.2"
def processesMappedInOrder := smDeed "mapped EPS bearer contexts processed in order from the first"
def replacesMappedValue := smDeed "old associations discarded and the new values associated with the QoS flow"
def checksTft := performs "check of the traffic flow template for TFT errors of 6.3.2.3"
def deletesBearerInfo := smDeed "deletion of the EPS bearer context information mapped from it"
def deletesFromBearer := smDeed "deletion of the QoS flow descriptions and QoS rules mapped from the EPS bearer"
def deletesEbis := smDeed "local deletion of the EPS bearer identities of the PDU session"
def allocatesId := smDeed "allocation of a PDU session identity"
def indicatesIdInPco := smDeed "PDU session identity given in the PDU session ID parameter of the PCO of the PDN CONNECTIVITY REQUEST"
def associatesIdWithBearer := smDeed "PDU session identity associated with the default EPS bearer context"
def allocatesId15 := smDeed "allocation of the PDU session identity value 15"
def considers16Filters := smDeed "16 packet filters considered supported by the UE"
def replacesStoredSlice := smDeed "stored S-NSSAI and PLMN ID deleted, the new ones stored"
def indicatesIdInIke := smDeed "PDU session identity given in the N1_MODE_CAPABILITY Notify payload"
def givesSliceInIke := smDeed "S-NSSAI given in the N1_MODE_INFORMATION Notify payload"
def requestsHandoverToN1 := smDeed "request for the handover of the PDN connection to N1 mode over 3GPP access"
def includesUrspReports := smDeed "URSP rule enforcement reports IE in the PDU SESSION ESTABLISHMENT REQUEST"
def transfersToEps := smDeed "transfer of the PDU session to EPS"
def includesAtsss := smDeed "ATSSS request parameter in the PCO or ePCO"
def releasesDescriptionsWithoutRule := smDeed "local release of the QoS flow descriptions associated with no QoS rule"
def givesSliceInPco := smDeed "S-NSSAI given to the UE"
def givesMappedSession := smDeed "mapped PDU session given to the UE"
def givesSessionIdParameter := smDeed "PDU session ID parameter of the PCO or ePCO set to the PDU session identity"
def keepsViaEpdg := smDeed "PDN connection kept via the ePDG connected to EPC"
/-- The UE can keep a PDN connection via the ePDG after a change to N1 mode over 3GPP access. -/
def keepingEpdgSupported := fact "able to keep PDN connections via the ePDG after the change to N1 mode"
/-- The UE is to establish another PDU session, to the same data network or another, over either access. -/
def establishesAnother := smCause "another PDU session to establish"
/-- The UE starts the registration or a PDU session establishment over the current access. -/
def startsOnCurrentAccess := smCause "registration or PDU session establishment over the current access"
/-- The PTI value in the 5GSM message. -/
def ptiField := "PTI"
def ptiValid := "a valid PTI value"
def ptiReceived := "the PTI value received"
def ptiUnassigned := "no procedure transaction identity assigned"
def answersByNetworkProcedure := smDeed "network-requested PDU session modification or release started"
def completesTransaction := smDeed "transaction related procedure considered completed"
def allocatesIpAddress := smDeed "allocation of an IP address or a MAC address"
def keepsOtherAccessSession := smDeed "PDU session of the other access kept"
def keepsSessionEstablished := smDeed "PDU session kept established"
def performsMmFirst := performs "5GMM procedures to establish a 5GMM context"
def startsSm := smDeed "5GSM procedure performed"
/-- What the SMF allocates. -/
def allocatesIpv4 := smDeed "allocation of an IPv4 address"
def allocatesPrefix := smDeed "allocation of an IPv6 prefix"
def allocatesIid := smDeed "allocation of an interface identifier for the IPv6 link local address"
def allocatesSuggested := smDeed "allocation of the suggested interface identifier"
def allocatesAccordingTo := smDeed "allocation based on the selected IP versions and the operator policies"
def allocatesForRg := smDeed "allocation of an IPv6 address, IPv6 prefixes or both"
def obtainsIpv4 := smDeed "IPv4 address obtained via NAS signalling or DHCPv4"
def ipv4ConfigByDhcp := smDeed "IPv4 configuration parameters obtained via DHCPv4"
def ipv4ConfigByNas := smDeed "IPv4 configuration parameters received in 5GSM procedures"
def buildsLinkLocal := smDeed "IPv6 link local address built from the interface identifier"
def prefixBySlaac := smDeed "/64 IPv6 prefix obtained via stateless address autoconfiguration"
def ipv6ConfigByDhcp := smDeed "IPv6 configuration parameters obtained via DHCPv6"
def ipv6ConfigByNas := smDeed "IPv6 configuration parameters received in 5GSM procedures"
def dnsByRouterAdvertisement := smDeed "DNS server IPv6 addresses received in a Router Advertisement"
def performsDelegation := performs "IPv6 prefix delegation via DHCPv6 of 6.2.4.2a"
def typeByConfiguration := smDeed "PDU session type IE set to IPv4, IPv6 or IPv4v6 by configuration or policy"
def indicatesDhcpv4 := smDeed "wish for DHCPv4 indicated in the ePCO"
def weighsRequest := smDeed "PDU session type IE, operator policies and subscription taken into account"
def addressHasIpv4 := smDeed "IPv4 address in the PDU address IE"
def addressHasIid := smDeed "interface identifier for the IPv6 link local address in the PDU address IE"
def usesDhcpv6ForPrefixes := smDeed "DHCPv6 used to request the additional IPv6 prefixes from the SMF"
def actsAsRequestingRouter := smDeed "acting as Requesting Router"
def insertsIaPd := smDeed "identity association for prefix delegation options in the DHCPv6 Solicit"
def asksPrefixesEarly := smDeed "DHCPv6 request for additional prefixes before the establishment and the prefix allocation"
def includesRapidCommit := smDeed "DHCPv6 Rapid Commit option in the Solicit"
def includesPdExclude := smDeed "OPTION_ORO with the OPTION_PD_EXCLUDE option code in the DHCPv6 message"
def usesDelegatedPrefixes := smDeed "use of the additional prefixes"
def addressByDhcpv6 := smDeed "IPv6 address obtained via DHCPv6 with the identity association for non-temporary addresses"
def asksPrefixesByDhcpv6 := smDeed "IPv6 prefixes requested using DHCPv6"
def bothIaOptions := smDeed "IA_PD and IA_NA options in one DHCPv6 message"
def acsByDhcp := smDeed "ACS information obtained via DHCP"
def provides := smDeed "the QoS rule provided"
def precedence70to99 := smDeed "a precedence value from 70 to 99 for the new QoS rule"
def deletesNonDefaultByModification := smDeed "PDU session modification of 6.3.3.2 started to delete the non-default QoS rules"
def providesDefaultRule := smDeed "a default QoS rule provided"
def includesGbrRates := smDeed "GFBR and MFBR for UL and DL in the QoS flow description"
def includes5qi := smDeed "5QI in the QoS flow description"
def windowOf5qi := smDeed "averaging window of the 5QI in table 5.7.4-1 used"
def twoSecondWindow := smDeed "averaging window of two seconds used"
def matchesByPrecedence := smDeed "packet matched against the QoS rules in increasing order of precedence values"
def qfiOfDefaultRule := smDeed "packet associated with the QFI of the default QoS rule"
def passesQfi := smDeed "QFI passed with the packet to lower layers"
def discardsPacket := smDeed "UL user data packet discarded"
def requestsRqosRevocation := smDeed "request to revoke the usage of reflective QoS"
/-- A packet filter for UL direction is derived; this component goes into it. -/
def derivesUlFilter := smDeed "packet filter for UL direction derived"
def filterGets (component : String) : Act := setsSm "derived packet filter" component
def createsDerivedRule := smDeed "creation of a derived QoS rule"
def derivedRuleGets (what : String) : Act := setsSm "derived QoS rule" what
def startsWithDefault (timer : String) : Act := { verb := "starts with the default standardized value", name := timer }
def replacesQfi := smDeed "QFI of the derived QoS rule replaced with the new one"
def ignoresRqi := smDeed "RQI ignored"
def handlesPacket := smDeed "DL user data packet handled"
def removesDerivedRules := smDeed "removal of the derived QoS rules of the PDU session"
def considersInsideLadn := smDeed "location considered inside the LADN service area"
def treatsAsLadnDnn := smDeed "DNN considered an LADN DNN"
def taisInRegistrationArea := smDeed "TAIs of the equivalent PLMNs included in the registration area"
def findsOutOfLadn := smDeed "UE presence determined as out of the LADN service area"
def appliesLadnPolicy := smDeed "PDU session for LADN released, or its user-plane resources released and the session kept, by operator policy"
def sendsCiotToUe := smDeed "transfer of CIoT user data via the control plane to the UE"
def reestablishesForLadn := smDeed "user-plane resources of the PDU session for LADN re-established"
def asksSmfToRelease := smDeed "request to the SMF to release the PDU session"
def startsDnnCongestion := smDeed "DNN based congestion control started"
def startsSliceCongestion := smDeed "S-NSSAI based congestion control started"
def usesSelectedDnn := smDeed "selected DNN used"
def usesSelectedSlice := smDeed "selected S-NSSAI used"
/-- What this back-off timer applies to, or is associated with. -/
def timerScope (timer what : String) : Act := setsSm ("scope of " ++ timer) what
def memorizesProvided := smDeed "DNN and S-NSSAI provided at the establishment memorized"
def usesLocalBackOff (what : String) : Act := setsSm "local back-off timer" what
def stopsOnOtherAccess := smDeed "running T3585 of the PLMN or SNPN on the other access stopped"
def includesBackOff := smDeed "back-off timer value in the reject"
def includesReattempt := smDeed "re-attempt indicator in the reject"
def forEquivalents := smDeed "back-off indicated for the equivalent PLMNs or SNPNs"
def usesRatc := smDeed "RATC bit applied"
def indicatesAttributes := smDeed "attributes of the new PDU session indicated to upper layers"
def informsReleasedId := smDeed "PDU session identity of the released PDU session given to upper layers"
def asksEstablishment := smDeed "5GSM entity asked to establish a PDU session"
def asksSmRelease := smDeed "5GSM entity asked to release a PDU session"
def asksBoth := smDeed "5GSM entity asked to establish a PDU session and release another"
def givesDataOffStatus := smDeed "3GPP PS data off UE status in the ePCO"
def handlesDataOff := smDeed "3GPP PS data off handled"
def sendsUplink := smDeed "UL user data packet sent"
def actsAsTypeC := smDeed "acting as a type C host"
def indicatesMultiHomed := smDeed "support of multi-homed IPv6 PDU session indicated"
def keepsRateLimit := smDeed "rate of uplink user data messages kept within the small data rate control"
def givesRatesUp := smDeed "indicated rates given to upper layers"
def givesRateControl := smDeed "small data rate control parameters given"
def givesExceptionRateControl := smDeed "small data rate control parameters for exception data given"
def sendsExceptionReport := smDeed "uplink exception report sent"
def storesRateStatus := smDeed "small data rate control status stored"
def givesInitialRateControl := smDeed "remaining small data rate control status given as initial parameters"
def appliesInitialRates := smDeed "initial small data rate control parameters applied"
def appliesRates := smDeed "small data rate control parameters applied"
def storesRateStatusForS1 := smDeed "current small data rate control status stored"
def usesStoredRateStatus := smDeed "stored small data rate control status used"
def startsServingRate := smDeed "serving PLMN rate control started"
def keepsServingRate := smDeed "rate of uplink control plane user data kept within the serving PLMN rate control"
def givesServingRate := smDeed "serving PLMN rate control given"
def requestsRds := smDeed "Reliable Data Service requested in the ePCO"
def usesRds := smDeed "data transferred using Reliable Data Service"
def answersRds := smDeed "acceptance of Reliable Data Service given in the ePCO"
def sendsSessionData := smDeed "data sent on the PDU session"
/-- The header compression used. -/
def compressesWith (what : String) : Act := setsSm "header compression" what
def negotiatesCompression := performs "negotiation of the header compression configuration of 6.3.2, 6.4.1 and 6.4.2"
def givesEasdfDns := smDeed "IP address of the EASDF given as DNS server in the ePCO"
def givesLocalDns := smDeed "IP address of the local DNS server given as DNS server in the ePCO"
def startsRediscoveryModification := smDeed "network-requested PDU session modification started with the EAS rediscovery information"
def givesRediscoveryUp := smDeed "EAS rediscovery information given to upper layers"
def indicatesEcs := smDeed "support of ECS configuration information provisioning indicated in the ePCO"
def givesEcs := smDeed "ECS configuration information given in the ePCO"
def indicatesEdc := smDeed "support of EDC indicated in the ePCO"
def givesEdcUse := smDeed "use of EDC allowed or required in the ePCO"
def rejectsForGroup := smDeed "request rejected with S-NSSAI based congestion control"
def givesProtocolDescription := smDeed "protocol description for UL PDU set based handling given"
def storesProtocolDescription := smDeed "protocol description stored"
def usesProtocolDescription := smDeed "protocol description used to find PDUs of PDU sets"
def includesRedundancyIds := smDeed "PDU session pair ID, RSN or both in the PDU SESSION ESTABLISHMENT REQUEST"
def handlesAsRedundant := smDeed "PDU sessions handled as redundant"
def operatesAs23501 := performs "handling of redundant PDU sessions of 23.501 5.33.2"














/-! ## Network-requested 5GSM procedures, 5GSM status, remote UE report (6.3, 6.5, 6.6) -/

/-! ### Messages, procedures and timers -/

def authCommandName := smName 0xc5
def authCompleteName := smName 0xc6
def authResultName := smName 0xc7
def establishmentAcceptName := smName 0xc2
def establishmentRejectName := smName 0xc3
def modificationRequestName := smName 0xc9
def modificationCommandName := smName 0xcb
def modificationCompleteName := smName 0xcc
def commandRejectName := smName 0xcd
def releaseRequestName := smName 0xd1
def releaseCommandName := smName 0xd3
def releaseCompleteName := smName 0xd4
def slaCommandName := smName 0xd8
def slaCompleteName := smName 0xd9
def remoteReportName := smName 0xda
def remoteResponseName := smName 0xdb
def sessionAuthProc := "PDU session authentication and authorization"
def eapResultProc := "PDU EAP result message transport"
def slaProc := "service-level authentication and authorization"
def remoteReportProc := "remote UE report"
/-- The timers of the network that guard its PDU SESSION AUTHENTICATION COMMAND, PDU SESSION MODIFICATION COMMAND, PDU SESSION RELEASE COMMAND and SERVICE-LEVEL AUTHENTICATION COMMAND; T3593, the wait of the network for the release of an SSC mode 3 PDU session; T3586, the timer of the UE that guards its REMOTE UE REPORT; T3587, the timer of the UE that holds back its requests to join a multicast MBS session; T3581 and T3582, those of its PDU SESSION MODIFICATION REQUEST and PDU SESSION RELEASE REQUEST. -/
def t3590 := "T3590"
def t3591 := "T3591"
def t3592 := "T3592"
def t3593 := "T3593"
def t3594 := "T3594"
def t3586 := "T3586"
def t3587 := "T3587"
def t3581 := "T3581"
def t3582 := "T3582"
/-- The field of a 5GSM message: this information element of this message. -/
def fieldOf (message ie : String) : String := ie ++ " IE of the " ++ message

/-! ### Forms of the network-requested procedures -/

/-- The UE receives with a PDU session ID, by the NAS transport of 5.4.5, a 5GSM message of a procedure that the network starts: `smMessageIs` says which. The facts before it describe the PDU session that the PDU session ID names. -/
def getsNetworkSm := smCause "5GSM message of a network-requested procedure"
/-- The SMF receives a 5GSM message of the UE: `smMessageIs` says which. The facts before it describe the PDU session that it names. -/
def getsUeSm := smCause "5GSM message of the UE"
def smMessageIs (m : String) : Act := { verb := "is", name := "given the 5GSM message", value := m }
/-- A deed: the network sends this 5GSM message; the UE transports it with the PDU session ID by the NAS transport of 5.4.5. -/
def sendsSmMessage (m : String) : Act := { verb := "sends the 5GSM message", name := m }
def transportsSm (m : String) : Act := { verb := "transports by the NAS transport procedure of 5.4.5", name := m }
/-- A deed: the network carries this, an EAP message or a service-level-AA response, in this 5GSM message. -/
def carriesIn (what message : String) : Act := { verb := "transports in the 5GSM message", name := what, value := message }
/-- The UE requested the release of the PDU session that the message names, and its UE-requested release is still under way. -/
def releasingIt := fact "one whose UE-requested release of this PDU session is under way"
/-- A back-off timer runs for what the UE gave at the establishment of the PDU session: T3396 for its DNN, or for no DNN if it gave none; T3584 for its pair of S-NSSAI or none and DNN or none; T3585 for its S-NSSAI, or none. This whatever the reach of the timer: all PLMNs or the registered PLMN; in an SNPN, all equivalent SNPNs or the registered one, with the RSNPN or an equivalent SNPN, and, where the UE keeps timers so, with the selected entry of the list of subscriber data or PLMN subscription; for T3585, the access of the message or both accesses. -/
def runsForSession (timer : String) : Act := { verb := "is", name := "held back for what the PDU session was established with by the running timer", value := timer }

/-! ### PDU session authentication and authorization, service-level-AA (6.3.1, 6.3.1A) -/

/-- The SMF is to start a PDU session authentication and authorization, or a service-level authentication and authorization, during or after the establishment of a PDU session. -/
def wantsSessionAuth := smCause "PDU session authentication and authorization or service-level-AA to start"
/-- The SMF has an EAP-request for the UE: from the DN, or its own. -/
def hasEapRequest := smCause "EAP-request message for the UE"
/-- The DN authentication of the UE, or the service-level-AA of the UE, has ended, with success or not. -/
def dnAuthEnds := smCause "end of the DN authentication of the UE"
def slaEnds := smCause "end of the service-level-AA of the UE"
/-- The SMF has the EAP-success of the DN, the authentication having succeeded after the establishment. -/
def hasEapSuccess := smCause "EAP-success message of the DN after the establishment"
/-- The SMF has a service-level-AA payload of the DN, given via the NEF, or for UUAA via the UAS-NF. -/
def hasSlaPayload := smCause "service-level-AA payload of the DN"
/-- The upper layers of the UE give an EAP-response to the EAP-request received; a service-level-AA payload. -/
def getsEapResponse := smCause "EAP-response message of the upper layers"
def getsSlaPayload := smCause "service-level-AA payload of the upper layers"
/-- The UE receives a service-level-AA response in a PDU SESSION ESTABLISHMENT ACCEPT or a PDU SESSION ESTABLISHMENT REJECT. -/
def getsSlaResponse := smCause "service-level-AA response in the answer to the establishment request"
/-- The procedure runs during the UE-requested establishment of the PDU session, not after it. -/
def duringEstablishment := fact "authenticating during the UE-requested PDU session establishment"
def authSucceeded := fact "one whose authentication and authorization completed successfully"
/-- The PDU session authentication and authorization, or the service-level-AA, of this PDU session is under way at the SMF. -/
def authenticatingIt := fact "one whose authentication and authorization by the DN is under way"
def slaAuthenticatingIt := fact "one whose service-level authentication and authorization is under way"
/-- The DN gave a payload type with the service-level-AA payload; the UE received one in the SERVICE-LEVEL AUTHENTICATION COMMAND. -/
def withPayloadType := fact "given a payload type with the service-level-AA payload"
def eapReceived := "EAP message received in the EAP message IE"
def slaPayloadReceived := "service-level-AA payload received in the Service-level-AA container IE"
def secondaryCredentials := "default UE credentials for secondary authentication"
/-- A deed of the SMF: what the UE sent in the message goes to the DN, or for an EAP message is handled by the SMF itself. -/
def givesEapToDn := smDeed "EAP message received given to the DN or handled locally"
def givesSlaToDn := smDeed "service-level-AA payload received given to the DN"
def authenticatorTimer := "authenticator retransmission timer of RFC 3748 4.3"
/-! ### The timers of the network that guard a 5GSM command (6.3.1.2.3, 6.3.1A.4, 6.3.2.5, 6.3.3.5) -/

/-- The 5GSM timers of the network that guard a message, with this message and its procedure, as `guardedMessages` has those of 5GMM. -/
def smGuardedMessages : List (String × String × String) := [(t3590, authCommandName, sessionAuthProc), (t3591, modificationCommandName, nwModificationProc), (t3592, releaseCommandName, nwReleaseProc), (t3594, slaCommandName, slaProc)]
/-- The expiries of these timers at the network, read as the cause `guardExpires`: the fact `guards` names the timer, and `fifthExpiry` holds when four expiries of it came before, since it was last started other than at one of its expiries. -/
def smGuardSteps (es : List Event) : List (Nat × Step guardExpires) :=
  (nodesOf isNetwork es).flatMap fun l =>
    (((momentsOf l).foldl (fun (acc : List (Nat × Step guardExpires) × List (String × Nat)) m =>
      match smGuardedMessages.find? fun (t, _, _) => m.cause == expires t with
      | some (t, _, _) =>
        let n := (acc.2.lookup t).getD 0
        ((m.whole.map fun (i, d, b) => (i, ({ facts := (guards t, true) :: (fifthExpiry, n ≥ 4) :: m.before.all, reason := m.why, deed := d, done := b } : Step guardExpires))).reverse ++ acc.1, (t, n + 1) :: acc.2)
      | none => (acc.1, acc.2.map fun (t, n) => if m.deeds.any (fun (_, b, a) => b && a == starts t) then (t, 0) else (t, n))) ([], [])).1).reverse
/-! ### The PDU SESSION MODIFICATION COMMAND that the SMF builds (6.3.2.2) -/

/-- The SMF builds a PDU SESSION MODIFICATION COMMAND to start the network-requested modification of a PDU session: the facts before it say why, and what the SMF knows of the PDU session and of the UE. -/
def buildsModificationCommand := smCause "PDU SESSION MODIFICATION COMMAND to build"
/-- A deed: this IE goes in the PDU SESSION MODIFICATION COMMAND, with this content, or with what the name of the IE says when the content is empty. -/
def commandHas (ie value : String) : Act := { verb := "includes in the PDU SESSION MODIFICATION COMMAND", name := ie, value := value }
def epcoIe := "Extended protocol configuration options"
def mbsContainerIe := "Received MBS container"
def authorizedRulesIe := "Authorized QoS rules"
def authorizedDescriptionsIe := "Authorized QoS flow descriptions"
def smCauseIe := "5GSM cause"
def rulesModified := fact "one whose authorized QoS rules are modified"
def rulesToSync := fact "one whose authorized QoS rules are marked to be synchronised with the UE"
def descriptionsModified := fact "one whose authorized QoS flow descriptions are modified"
def descriptionsToSync := fact "one whose authorized QoS flow descriptions are marked to be synchronised with the UE"
/-- The UE asked for traffic segregation of service data flows; a dedicated QoS flow can carry them; it asked so for several flows of different QoS handling; the SMF allows segregation of flows of a QoS rule. -/
def segregationAsked := fact "asked by the UE for traffic segregation of service data flows"
def dedicatedFlowPossible := fact "able to bind the segregated service data flows to a dedicated QoS flow"
def segregationOfSeveral := fact "asked for traffic segregation of several service data flows of different QoS handling"
def allowsSegregation := fact "allowing traffic segregation of service data flows of a QoS rule"
def bindsSegregated (flow : String) : Act := setsSm "QoS flow of the service data flows to segregate" flow
/-- The SMF creates an authorized QoS rule for a new QoS flow, which `gbrFlow` and `qfiNot5qi` then describe; this flow can be mapped to an EPS bearer as 23.502 4.11.1 says, or serves a PDU session for relaying as 23.304 5.6.2.1 says. -/
def newRuleForNewFlow := fact "creating an authorized QoS rule for a new QoS flow"
def mappableToEps := fact "creating a new QoS flow that can be mapped to an EPS bearer"
def forRelaying := fact "creating a new QoS flow for a PDU session used for relaying"
def ambrModified := fact "one whose session-AMBR is modified"
def mappedModified := fact "one whose mapped EPS bearer contexts are modified"
def associationChanged := fact "one whose association of a QoS flow with a mapped EPS bearer context changed"
/-- The network-requested modification answers a UE-requested modification of the PDU session. -/
def triggeredByUe := fact "modifying because of a UE-requested PDU session modification"
/-- A bit of the 5GSM capability IE of the PDU SESSION MODIFICATION REQUEST, and its value. -/
def capabilityIs (bit value : String) : Act := { verb := "is", name := "given in the 5GSM capability of the request", value := bit ++ " " ++ value }
def rqosConsidered := fact "one for whose QoS flows the SMF considers reflective QoS supported"
/-- A port management information container is to reach the UE, as 23.501 and 23.502 say; the UE set the TPMIC bit, supporting the transfer of such containers. -/
def portInfoToDeliver := fact "having a port management information container to deliver"
def tpmicSet := fact "one that supports the transfer of port management information containers"
/-- The command answers the first UE-requested modification of a PDN connection established in S1 mode, after its inter-system change to N1 mode: none succeeded yet. -/
def firstAfterS1 := fact "answering the first UE-requested modification of a PDN connection after its change from S1 mode"
def filterNumberInRequest := fact "given a maximum number of supported packet filters in the request"
/-- The SMF, by its policies or configuration and the Always-on PDU session requested IE if any, wants the PDU session always-on; the UE included this IE. -/
def alwaysOnNeeded := fact "requiring the PDU session to be always-on"
def alwaysOnAsked := fact "asked by the UE for an always-on PDU session"
def alwaysOnIe := "Always-on PDU session indication"
def edcAllowed := fact "a network allowing the use of EDC"
def edcRequired := fact "a network requiring the use of EDC"
/-- A QoS flow for URLLC is created in the PDU session; the SMF had already said always-on required in the establishment or a network-requested modification. -/
def urllcFlowCreated := fact "creating a QoS flow for URLLC"
def alwaysOnRequiredGiven := fact "one already told that the PDU session is required to be always-on"
/-- A single access PDU session of an IP PDU session type; over 3GPP access; over wireline access. -/
def singleAccessIp := fact "a single access PDU session of IP PDU session type"
def single3gppIp := fact "a single access PDU session over 3GPP access of IP PDU session type"
def overWireline := fact "a PDU session established over wireline access"
def descriptionByPolicy := fact "deciding by operator policy to give the protocol description for UL PDU set based handling"
def l4sByPolicy := fact "having determined by operator policy the ECN marking for L4S of the 5G-RG"
/-- The UE asked to join multicast MBS sessions in the Requested MBS container of its request; it may join some; it may not join some; one refused has not started or will not start soon; one asked has a source specific IP multicast address as ID. -/
def joinAsked := fact "asked by the UE to join multicast MBS sessions"
def joinAllowed := fact "allowing the UE to join some multicast MBS sessions"
def joinRefused := fact "refusing to let the UE join some multicast MBS sessions"
def refusedNotStarted := fact "refusing a join because the multicast MBS session has not started or will not start soon"
def sourceSpecific := fact "asked to join a multicast MBS session given by source specific IP multicast address"
/-- Security protection applies to the multicast MBS session, with the control plane security procedure of 33.501 W.4.1.2. -/
def mbsSecured := fact "protecting a multicast MBS session by the control plane security procedure"
def noMulticastFlows := fact "one with no QoS flow dedicated for multicast"
def wantsMulticastFlows := fact "wanting new QoS flows dedicated for multicast"
/-- The SMF removes the UE from multicast MBS sessions, of its own or because the UE asked to leave them; one of them is released. -/
def removesFromMbs := fact "removing the UE from multicast MBS sessions"
def leaveAsked := fact "asked by the UE to leave multicast MBS sessions"
def mbsReleased := fact "removing the UE because the multicast MBS session is released"
def updatesMbsSecurity := fact "updating the MBS security information of a multicast MBS session joined"
def updatesMbsArea := fact "updating the MBS service area of a multicast MBS session joined"
def updatesAtsss := fact "having ATSSS parameters to update"
/-- The SMF relocates the anchor of an SSC mode 3 PDU session with multiple PDU sessions, as 23.502 says; it re-establishes the PDU session on the alternative S-NSSAI, or on the replaced S-NSSAI again available. -/
def relocatesSsc3 := fact "relocating the SSC mode 3 PDU session anchor with multiple PDU sessions"
def reestablishesOnAlternative := fact "re-establishing the PDU session on the alternative S-NSSAI"
def reestablishesOnReplaced := fact "re-establishing the PDU session on the replaced S-NSSAI"
/-- Control plane CIoT 5GS optimization is enabled for the PDU session; the UE gave an IP, an Ethernet, header compression configuration in its establishment or modification request; the SMF supports control plane CIoT 5GS optimization with IP, Ethernet, header compression. -/
def ipCompressionAsked := fact "given an IP header compression configuration by the UE"
def ethernetCompressionAsked := fact "given an Ethernet header compression configuration by the UE"
def smfIpCompression := fact "supporting IP header compression for control plane CIoT 5GS optimization"
def smfEthernetCompression := fact "supporting Ethernet header compression for control plane CIoT 5GS optimization"
/-- The modification goes with a C2 authorization; with a successful UUAA-SM result of a re-authentication of a PDU session for UAS services. The UAS-NF gave a payload, a payload type, a CAA-level UAV ID. -/
def withC2Authorization := fact "modifying with a C2 authorization procedure"
def uuaaReauthenticated := fact "given a successful UUAA-SM result of a re-authentication"
def uasPayload := fact "given a payload by the UAS-NF"
def uasPayloadType := fact "given a payload type by the UAS-NF"
def caaUavId := fact "given the CAA-level UAV ID by the UAS-NF"
/-- The SMF needs to give the UE new ECS configuration information; DNS server addresses; the UE asked for DNS server addresses in its establishment or modification request. -/
def needsNewEcs := fact "having new ECS configuration information for the UE"
def givesEcsInCommand := fact "giving ECS configuration information in the command"
def needsDns := fact "having DNS server addresses for the UE"
def dnsAsked := fact "asked by the UE for DNS server addresses"
/-- The SMF triggers EAS rediscovery; the UE indicated support of it in its establishment or modification request; the UE supports indications with impacted EAS IPv4 or IPv6 address ranges, or FQDN. -/
def triggersRediscovery := fact "triggering EAS rediscovery"
def indicatedRediscovery := fact "one that indicated support of EAS rediscovery"
def impactIpv4Supported := fact "one that supports EAS rediscovery indications with impacted EAS IPv4 address range"
def impactIpv6Supported := fact "one that supports EAS rediscovery indications with impacted EAS IPv6 address range"
def impactFqdnSupported := fact "one that supports EAS rediscovery indications with impacted EAS FQDN"
/-- The UE asked for P-CSCF addresses and the SMF gave some at the establishment; the modification is for P-CSCF restoration. -/
def pcscfGiven := fact "one given P-CSCF addresses at the establishment"
def pcscfRestoration := fact "modifying for P-CSCF restoration"
/-- The S-NSSAI or mapped S-NSSAI of the PDU session is to be replaced, the SMF keeping the PDU session; the replaced S-NSSAI is available again, the SMF keeping the PDU session. -/
def retainedOnAlternative := fact "keeping the PDU session while its S-NSSAI is replaced"
def retainedOnReplaced := fact "keeping the PDU session while the replaced S-NSSAI is available again"
def givesN3qai := fact "giving the authorized QoS flow descriptions with the N3QAI"
def indicatedSrtp := fact "one that indicated support of (S)RTP multiplexed media identification information"
/-! ### What the UE does with a PDU SESSION MODIFICATION COMMAND (6.3.2.3) -/

/-- The 5GSM message received has this IE; this IE with this value, or with an element of this value, such as a rule operation code or an MBS decision. -/
def withIe (ie : String) : Act := { verb := "is", name := "given in the 5GSM message the IE", value := ie }
def ieValue (ie value : String) : Act := { verb := "is", name := "given in the 5GSM message", value := ie ++ ": " ++ value }
/-- The message has a Back-off timer value IE. -/
def backOffInMessage := fact "given a Back-off timer value IE in the 5GSM message"
/-- The UE accepts the PDU SESSION MODIFICATION COMMAND: it found no reason to reject it as 6.3.2.4 says. -/
def acceptsCommand := fact "accepting the PDU SESSION MODIFICATION COMMAND"
/-- The command has the PTI that the UE gave to its own UE-requested modification, or release; the UE has not yet released the PTI of this procedure, and the command has it. -/
def ptiOfOwnRequest := fact "given the PTI of its own UE-requested modification"
def ptiOfOwnRelease := fact "given the PTI of its own UE-requested release"
def ptiStillKept := fact "given a PTI of the procedure not yet released"
def lifetimeGiven := fact "given a PDU session address lifetime in the Extended protocol configuration options"
/-- The UE is registered over both accesses, in the same PLMN; in different PLMNs. -/
def bothInSamePlmn := fact "registered over both accesses in the same PLMN"
def bothInOtherPlmns := fact "registered over both accesses in different PLMNs"
/-- A deed: the UE starts the UE-requested PDU session establishment of 6.4.1 over this access or these accesses. -/
def reestablishesOver (target : String) : Act := { verb := "initiates the UE-requested PDU session establishment of 6.4.1 over", value := target }
/-- A deed: the UE gives this parameter of the PDU SESSION ESTABLISHMENT REQUEST, or of its UL NAS TRANSPORT, of the re-established PDU session this value. -/
def reestablishedWith (parameter value : String) : Act := setsSm ("re-established PDU session: " ++ parameter) value
/-- Kinds of errors that the UE finds in the mapped EPS bearer contexts of the command, numbered as in 6.3.2.3: in the mapped EPS bearer operation; in the TFT operations; in the packet filters of a TFT. Written with `detects`. -/
def mappedSemantic := "semantic error in the mapped EPS bearer operation"
def tftSemantic := "semantic error in TFT operations"
def tftSyntactic := "syntactical error in TFT operations"
def tftFilterSemantic := "semantic error in packet filters of a TFT"
def tftFilterSyntactic := "syntactical error in packet filters of a TFT"
/-- The mapped EPS bearer context that exists with the EPS bearer identity of a create operation belongs to the PDU session being modified. -/
def bearerOfThisSession := fact "one whose existing mapped EPS bearer context of the same identity belongs to the PDU session modified"
/-- The TFT operation of the mapped EPS bearer context. -/
def tftOperationIs (op : String) : Act := { verb := "is", name := "given the TFT operation", value := op }
/-- The packet filters concerned belong to the default EPS bearer context; the new request itself has two packet filters with one identifier. -/
def ofDefaultBearer := fact "about packet filters of the default EPS bearer context"
def idsTwiceInRequest := fact "given two packet filters with the same identifier in the new request"
/-- The checks of items 2, 3 and 4 of the TFT, or of items 3 and 4, find an error too. -/
def laterTftError := fact "finding an error of a later item of the TFT checks"
/-- A deed: after the PDU SESSION MODIFICATION COMPLETE, the UE starts a UE-requested modification whose PDU SESSION MODIFICATION REQUEST deletes the mapped EPS bearer context, with this 5GSM cause. -/
def asksMappedDeletion (n : Nat) : Act := { verb := "asks after the PDU SESSION MODIFICATION COMPLETE to delete the mapped EPS bearer context with the 5GSM cause", value := "#" ++ toString n }
/-- The UE found errors in the mapped EPS bearer contexts that ask for a modification request to delete them; errors in QoS rules that ask for one to delete QoS rules, as 6.3.2.4 says. -/
def mappedErrorsToDelete := fact "finding mapped EPS bearer contexts to delete for errors"
def rulesErrorsToDelete := fact "finding QoS rules to delete for errors"
/-- Some authorized QoS flow descriptions received have an EPS bearer identity in their parameters list; one received for a QoS flow that can be transferred to EPS has a new one. -/
def descriptionsWithEbi := fact "given authorized QoS flow descriptions with an EPS bearer identity"
def newEbiForFlow := fact "given a new EPS bearer identity for a QoS flow that can be transferred to EPS"
def bearerDeleteOp := fact "given the operation code Delete existing EPS bearer in the Mapped EPS bearer contexts"
def bearerCreateOp := fact "given the operation code Create new EPS bearer in the Mapped EPS bearer contexts"
/-- For the mapped EPS bearer context created, neither the command has a QoS flow description nor one exists with its EPS bearer identity. -/
def createdWithoutDescription := fact "creating a mapped EPS bearer context without QoS flow description"
/-- The PDU session has mapped EPS bearer contexts, none of them associated with the default QoS rule. -/
def mappedWithoutDefault := fact "one whose mapped EPS bearer contexts are none of the default QoS rule"
/-- The QoS flow of a description received is associated with a mapped EPS bearer context. -/
def flowAssociated := fact "one whose QoS flow is associated with a mapped EPS bearer context"
def previouslyRequired := fact "one told before that the PDU session is required to be always-on"
/-- The UE supports DNS server addresses in protocol configuration options. -/
def supportsDnsInPco := fact "supporting DNS server addresses in protocol configuration options"
/-- A deed on an MBS decision: the UE considers that it joined, left; that the join is rejected; that the session is released. -/
def mbsOutcome (what : String) : Act := setsSm "multicast MBS session of the TMGI received" what
def mbsTmgi := "TMGI received"
/-- The rejection cause received is that the UE is outside the local MBS service area, which neither its current TAI nor its current cell is in; that the session has not started or will not start soon. -/
def outsideMbsArea := fact "told it is outside of the local MBS service area, with neither its TAI nor its cell in the area received"
def mbsNotStarted := fact "told the multicast MBS session has not started or will not start soon"
/-- The MBS back-off timer value: neither zero nor deactivated; deactivated; zero. -/
def mbsTimerIs (what : String) : Act := { verb := "is", name := "given the MBS back-off timer value", value := what }
/-- The UE is to join a multicast MBS session that the facts describe. -/
def wantsMbsJoin := smCause "join of a multicast MBS session to request"
def sameTmgiHeldBack := fact "about the TMGI, or its source or destination IP address information, of a running T3587"
def sameTmgiBarred := fact "about the TMGI of a deactivated MBS back-off timer, since which the UE was not switched off, its USIM not removed, its entry of the list of subscriber data not updated"
def sameAreaRefused := fact "about a multicast MBS session refused as outside the area, with neither its TAI nor its cell in the area received"
def joinsMbs := initiates "request to join the multicast MBS session"
/-- The UE is switched on with the same USIM after a switch off while T3587 ran: the time left then is longer than the time switched off; or not. -/
def switchedOnT3587 := indication "switched on with the same USIM after a switch off while T3587 ran"
def t3587TimeLeft := fact "one whose T3587 had more time left at switch off than the time switched off"
/-- The protocol description field received for an existing QoS rule has length 1; more than 1. The ECN marking for L4S indication received has contents of length 0; more than 0 for the QoS rule, which its entry names or not. -/
def descriptionLength (what : String) : Act := { verb := "is", name := "given a protocol description field of length", value := what }
def l4sLength (what : String) : Act := { verb := "is", name := "given ECN marking for L4S contents of length", value := what }
def ruleInL4sEntry := fact "about a QoS rule named in the ECN marking for L4S entry"
def l4sStored := fact "one with an ECN marking for L4S indication stored for the QoS rule"
/-! ### The PDU SESSION MODIFICATION COMMAND rejected, and the abnormal cases of the modification (6.3.2.4 to 6.3.2.6) -/

/-- The UE rejects the PDU SESSION MODIFICATION COMMAND. -/
def rejectsCommand := fact "rejecting the PDU SESSION MODIFICATION COMMAND"
/-- Kinds of errors that the UE finds in the QoS rules and QoS flow descriptions of the command, numbered as in the four lists of 6.3.2.4. Written with `detects`, as the lists of 6.1.4.1 are. -/
def commandSemanticQos := "semantic error in the QoS operations of the command"
def commandSyntacticQos := "syntactical error in the QoS operations of the command"
def commandSemanticFilter := "semantic error in the packet filters of the command"
def commandSyntacticFilter := "syntactical error in the packet filters of the command"
/-- A deed: the UE rejects the command with this 5GSM cause; it starts a UE-requested release of the PDU session with this cause; after the PDU SESSION MODIFICATION COMPLETE, or the end of the modification, it sends a PDU SESSION MODIFICATION REQUEST with this cause to delete what is named. -/
def rejectsCommandWith (n : Nat) : Act := { verb := "rejects the PDU SESSION MODIFICATION COMMAND with the 5GSM cause", value := "#" ++ toString n }
def asksReleaseWith (n : Nat) : Act := { verb := "initiates the UE-requested PDU session release with the 5GSM cause", value := "#" ++ toString n }
def asksQosDeletion (what : String) (n : Nat) : Act := { verb := "asks after the modification to delete with the 5GSM cause", name := what, value := "#" ++ toString n }
/-- The checks of packet filters find an error too. -/
def filterErrorToo := fact "finding an error in packet filters too"
/-- The Authorized QoS rules IE has another valid QoS rule; the command has another valid QoS flow description. -/
def otherValidRule := fact "given another valid QoS rule in the command"
def otherValidDescription := fact "given another valid QoS flow description in the command"
/-- The QoS rule of a GBR QoS flow left without QoS flow description is the default QoS rule; the QoS flow description lacking a mandatory parameter is the one of the default QoS rule. -/
def gbrRuleIsDefault := fact "one whose QoS rule of a GBR QoS flow without description is the default QoS rule"
def defaultOfBadDescription := fact "one whose default QoS rule is of the QoS flow description lacking parameters"
/-- The UE cannot afford the establishment of 6.4.1 that the reactivation asks; it refuses new or modified QoS rules, or QoS flow descriptions, for want of room, such as the number of rules, packet filters or descriptions it supports. -/
def noResourcesToReestablish := fact "lacking the resources to start the PDU session establishment again"
def refusesForRuleRoom := fact "refusing new or modified QoS rules for want of room"
def refusesForDescriptionRoom := fact "refusing new or modified QoS flow descriptions for want of room"
/-- The UE rejects the command for a semantic error in QoS operations or in packet filters; the command has other optional IEs. -/
def semanticRejection := fact "rejecting the command for a semantic error in QoS operations or in packet filters"
def otherOptionalIes := fact "given other optional IEs in the command"
/-- The command has no procedure transaction identity; the UE-requested modification of this PDU session is under way. -/
def noPtiGiven := fact "given no procedure transaction identity"
def modifyingOwnIt := fact "one whose UE-requested modification of this PDU session is under way"
/-- At the SMF: its network-requested modification of the PDU session is under way; its network-requested release of it; it keeps the previous configuration of the PDU session after the fifth expiry of T3591. -/
def modifyingIt := fact "one whose network-requested modification of this PDU session is under way"
def releasingItNw := fact "one whose network-requested release of this PDU session is under way"
/-- T3591 expires for the fifth time, the SMF giving up the modification. -/
def t3591Exhausted := smCause "fifth expiry of T3591"
def keepsPrevious := fact "keeping the previous configuration of the PDU session"
/-- The SMF learns from the n2SmInfo attribute of 29.502 that the access network did not forward to the UE the DL NAS TRANSPORT with its command; because of a handover. -/
def commandNotForwarded := smCause "DL NAS TRANSPORT of the command not forwarded by the access network"
def dueToHandover := fact "not forwarded because of a handover"
/-- The AMF asks the SMF to re-establish the user-plane resources of the PDU session. -/
def userPlaneReestablishAsked := smCause "indication to re-establish the user-plane resources"
def establishmentRequestName := smName 0xc1
def userPlaneProc := "re-establishment of the user-plane resources of 29.502 5.2.2.3.2.2"
/-! ### The network-requested PDU session release (6.3.3) -/

/-- The SMF builds a PDU SESSION RELEASE COMMAND; a deed: it puts this IE in it, with this value or content. -/
def buildsReleaseCommand := smCause "PDU SESSION RELEASE COMMAND to build"
def releaseHas (ie value : String) : Act := { verb := "includes in the PDU SESSION RELEASE COMMAND", name := ie, value := value }
def accessTypeIe := "Access type"
/-- What the SMF knows when it builds the command: it relocates the anchor of an SSC mode 2 PDU session with different PDU sessions, as 23.502 says. -/
def relocatesSsc2 := fact "relocating the SSC mode 2 PDU session anchor with different PDU sessions"
/-- The release comes from a UE-requested release. -/
def forReleaseRequest := fact "releasing because of a UE-requested PDU session release"
/-- The command it sends: with this 5GSM cause; with an Access type IE, saying 3GPP access; the PDU session has multicast MBS sessions. -/
def releaseCauseIs (n : Nat) : Act := { verb := "is", name := "sending the PDU SESSION RELEASE COMMAND with the 5GSM cause", value := "#" ++ toString n }
def releaseWithAccessType := fact "sending the PDU SESSION RELEASE COMMAND with the Access type IE"
def releaseOver3gpp := fact "sending the PDU SESSION RELEASE COMMAND with the Access type IE saying 3GPP access"
def mbsAssociated := fact "one whose PDU session has multicast MBS sessions"
/-- The SMF, by local policy and subscription, releases the PDU session after the UE moved between tracking areas of NB-N1 mode and WB-N1 mode, of NB-S1 mode and WB-N1 mode, of WB-S1 mode and NB-N1 mode, or because the PDU session is no longer only for control plane CIoT 5GS optimization. -/
def ciotModeMoved := fact "releasing because of a move between NB and WB tracking areas, or a PDU session no longer only for control plane CIoT"
/-- The AMF told the SMF that the UE is out of the LADN service area, and the SMF releases the PDU session. -/
def outOfLadnRelease := fact "releasing because the UE is out of the LADN service area"
/-- The UE is of high priority access in the selected PLMN or SNPN, or the PDU session was established with request type "initial emergency request" or "existing emergency PDU session". -/
def priorityOrEmergency := fact "one of high priority access, or of a PDU session established as an emergency one"
/-- The UAS-NF tells the SMF, during a service-level-AA re-authentication of an established PDU session for UAS services, that UUAA-SM failed, or revokes the UUAA; that the C2 authorization of a PDU session for C2 communication is revoked. -/
def uuaaWithdrawn := smCause "UUAA-SM failed or revoked by the UAS-NF"
def uuaaSmWithdrawn := fact "told that UUAA-SM failed, or revoked, for an established PDU session for UAS services"
def c2Revoked := fact "told that the C2 authorization of a PDU session for C2 communication is revoked"
/-- The SMF lets the AMF skip sending the N1 SM container to the UE. -/
def allowsSkip := fact "allowing the AMF to skip sending the N1 SM container"
/-- The AMF tells the SMF that N1 SM delivery was skipped; the command went with the N1 SM delivery skip allowed indication. -/
def deliverySkipped := smCause "indication that N1 SM delivery was skipped"
def sentWithSkip := fact "one whose PDU SESSION RELEASE COMMAND went with the N1 SM delivery skip allowed indication"
/-- At the UE. The MA PDU session has user-plane resources on both accesses; only on the access of the Access type IE; only on the other access. -/
def userPlaneOnBoth := fact "one whose MA PDU session has user-plane resources on both accesses"
def userPlaneOnNamedOnly := fact "one whose MA PDU session has user-plane resources only on the access of the Access type IE"
def userPlaneOnOtherOnly := fact "one whose MA PDU session has user-plane resources only on the access other than that of the Access type IE"
/-- The UE is configured with on-demand S-NSSAIs with a slice deregistration inactivity timer, and no PDU session, nor user-plane resources of an MA PDU session, is left with the on-demand S-NSSAI of the PDU session over an access. -/
def onDemandLeftUnused := fact "one whose on-demand S-NSSAI, with a slice deregistration inactivity timer, is left without PDU session or MA user-plane resources over an access"
/-- The back-off timer value received: neither zero nor deactivated; deactivated; zero. -/
def backOffValueIs (what : String) : Act := { verb := "is", name := "given the back-off timer value", value := what }
/-- A deed: the UE holds the timer deactivated. -/
def deactivates (timer : String) : Act := { verb := "holds deactivated", name := timer }
/-- The back-off timer that a release with #29 starts for the PDU session establishment, for the PLMN or SNPN, with the selected entry or PLMN subscription in an SNPN, and for the DNN and (mapped) S-NSSAI that the UE gave at the establishment, or their absence. -/
def authBackOff := "back-off timer of the PDU session establishment after #29"
/-- The UE changes PLMN or SNPN, makes an inter-system change, or registers over the other access type; a back-off timer runs or is deactivated. -/
def changesNetwork := smCause "change of PLMN or SNPN, inter-system change, or registration over another access type"
def holdsTimer (timer : String) : Act := { verb := "is", name := "running or holding deactivated the timer", value := timer }
/-- The UE enters 5GMM-DEREGISTERED, staying switched on with the same USIM and the same entry of the list of subscriber data. -/
def deregisteredKeepingUsim := smCause "5GMM-DEREGISTERED entered, still switched on with the same USIM and entry"
/-- The UE is switched on with the same USIM and the same entry of the list of subscriber data after a switch off while the timer ran; the time left at switch off is longer than the time switched off; the UE cannot tell this time. -/
def switchedOnWithTimer := smCause "switched on with the same USIM and entry after a switch off while a back-off timer ran"
def ranAtSwitchOff (timer : String) : Act := { verb := "is", name := "one whose timer ran at switch off", value := timer }
def moreLeftThanOff := fact "one whose timer had more time left at switch off than the time switched off"
def offTimeUnknown := fact "unable to tell the time switched off"
/-- The UE is told by a PDU SESSION RELEASE COMMAND that it may ask again: a zero value, or no back-off timer value with #26, #67 or #69. -/
def releaseFrees := fact "told by the release that it may ask again"
/-- At the SMF: its command had no procedure transaction identity; the MA PDU session has user-plane resources on an access other than that of the Access type IE it sent. -/
def commandWithoutPti := fact "one whose PDU SESSION RELEASE COMMAND has no procedure transaction identity"
def userPlaneOnOtherAccess := fact "one whose MA PDU session has user-plane resources on the access other than that of the Access type IE sent"
/-! ### 5GSM status, extended protocol configuration options, remote UE report (6.5, 6.6) -/

/-- The UE or the SMF receives a 5GSM STATUS; its cause is read with `smCauseIs`. The PTI it carries is that of a PDU SESSION ESTABLISHMENT ACCEPT. -/
def getsSmStatus := smCause "5GSM STATUS received"
def ptiOfEstablishmentAccept := fact "given the PTI of a PDU SESSION ESTABLISHMENT ACCEPT"
/-- Deeds at a 5GSM STATUS: the 5GSM procedures under way for its PDU session ID, for its PTI, for either, are aborted; the timers of these procedures are stopped. -/
def sessionProcedures := "5GSM procedures under way for the PDU session ID received"
def ptiProcedures := "5GSM procedures under way for the PTI received"
def ptiOrSessionProcedures := "5GSM procedures under way for the PTI or the PDU session ID received"
def stopsTheirTimers := smDeed "timers of the aborted procedures stopped"
def radioVisibleChange := smDeed "state transition, or action seen from the radio interface"
/-- The UE or the SMF has protocol configuration options to give in a 5GSM procedure. -/
def givesPco := smCause "protocol configuration options to give in a 5GSM procedure"
/-- The UE, acting as 5G ProSe layer-3 UE-to-network relay, has newly connected or disconnected 5G ProSe remote UEs to tell the network of, as 23.304 says. -/
def remoteUesChange := smCause "5G ProSe remote UEs connected or disconnected"
/-- A deed: the UE puts this in the REMOTE UE REPORT. -/
def reportHas (ie value : String) : Act := { verb := "includes in the REMOTE UE REPORT", name := ie, value := value }
/-- What the relay knows of a remote UE. The security of 5G ProSe communication via the relay runs over the user plane; over the control plane, as 33.503 says; the RSC is for emergency services and the remote UE is known by a PEI (24.554); the UP-PRUK ID given is a 64-bit string; the relay gave it an IPv4 address and enabled UDP, TCP. -/
def userPlaneSecurity := fact "one whose 5G ProSe security via the relay runs over the user plane"
def controlPlaneSecurity := fact "one whose 5G ProSe security via the relay runs over the control plane"
def emergencyRscByPei := fact "one known by a PEI for an RSC of emergency services"
def prukId64 := fact "given a UP-PRUK ID that is a 64-bit string"
def ipv4WithUdp := fact "one given an IPv4 address by the relay, with UDP enabled"
def ipv4WithTcp := fact "one given an IPv4 address by the relay, with TCP enabled"
/-- A timer T3396, T3584 or T3585 runs. -/
def runsT (timer : String) : Act := { verb := "is", name := "one whose timer runs", value := timer }
/-- At the SMF: the DN gave an EAP-success or EAP-failure for the remote UE. -/
def dnEapOutcome := fact "given by the DN an EAP-success or EAP-failure for the remote UE"
/-- T3586 expires the first or second time; the third time. -/
def t3586Expires := smCause "expiry of T3586"
def thirdExpiry := fact "at the third expiry"
/-- A deed: the UE sends this 5GSM message again. -/
def resendsSm (m : String) : Act := { verb := "sends again the 5GSM message", name := m }
/-- At the UE, during a remote UE report: the N1 NAS signalling connection is released; the report went first over an existing N1 NAS signalling connection; its last sending was due to an expiry of T3586. -/
def reportCut := smCause "N1 NAS signalling connection released during the remote UE report"
def reportOverExisting := fact "one whose REMOTE UE REPORT went first over an existing N1 NAS signalling connection"
def lastSendAfterExpiry := fact "one whose last REMOTE UE REPORT was sent at an expiry of T3586"
/-- A remote UE report is under way for the PDU session. -/
def reportingIt := fact "one whose remote UE report for this PDU session is under way"

/-! ## Added on 2026-12-30, after a reading of 6.2.13 -/

/-- What the UE does with the small data rates that a NAS procedure gives: they hold for the PDU session of this procedure alone, and last until another value comes for it or it is released. -/
def appliesRatesToItsSession := smDeed "small data rates of the procedure held for its PDU session alone, until a new value or the release"

/-! ## End of 6.3, 6.5, 6.6 -/

/-! ## UE-requested PDU session modification and release (6.4.2, 6.4.3)

Additions only. What reaches the UE: the answer of the network to its own request (`getsOwnAnswer`), an indication of 5GMM that a 5GSM message or CIoT user data was not forwarded (`getsSmNotForwarded`), an expiry of T3581 or T3582, the release of the N1 NAS signalling connection during the request (`requestCut`), the expiry of a back-off timer (`backOffEnds`). None of these changes a fact by itself: the facts said before it stay, and the deeds after it say what the UE does. What reaches the SMF is the `getsUeSm` of 6.3, then `buildsModificationReject` or `buildsReleaseReject` when it refuses. -/

/-! ### Messages, causes and forms -/

def modificationRejectName := smName 0xca
def releaseRejectName := smName 0xd2
/-- The UE receives, with a PDU session ID by the NAS transport of 5.4.5, the answer to its own UE-requested modification or release: `smMessageIs` says which message. The facts before it describe the PDU session and what the UE asked. -/
def getsOwnAnswer := smCause "answer of the network to a UE-requested modification or release"
/-- 5GMM tells 5GSM that a 5GSM message, or CIoT user data, was not forwarded: `notForwardedBecause` says why, with one of the reasons of `notForwarded`; the facts below say what came with the indication. -/
def getsSmNotForwarded := smCause "indication of 5GMM that a 5GSM message or CIoT user data was not forwarded"
def notForwardedBecause (reason : String) : Act := { verb := "is", name := "told by 5GMM that it was not forwarded because of", value := reason }
/-- The indication came with the PDU SESSION MODIFICATION REQUEST, or the PDU SESSION RELEASE REQUEST, that the UE sent for this PDU session. -/
def withModificationRequestSent := fact "one whose indication came with its PDU SESSION MODIFICATION REQUEST for the PDU session"
def withReleaseRequestSent := fact "one whose indication came with its PDU SESSION RELEASE REQUEST for the PDU session"
/-- 5GMM gave a back-off timer value with the indication; `backOffValueIs` says which. -/
def backOffFrom5gmm := fact "given a back-off timer value by the 5GMM sublayer"
/-- A deed: this IE of the PDU SESSION MODIFICATION REQUEST, or of the PDU SESSION RELEASE REQUEST, gets this value; the one of a reject, at the SMF. -/
def modRequestHas (ie value : String) : Act := setsSm (fieldOf modificationRequestName ie) value
def relRequestHas (ie value : String) : Act := setsSm (fieldOf releaseRequestName ie) value
def modRejectHas (ie value : String) : Act := setsSm (fieldOf modificationRejectName ie) value
def relRejectHas (ie value : String) : Act := setsSm (fieldOf releaseRejectName ie) value
/-- A deed: the request type, or the MA PDU session information, of the UL NAS TRANSPORT that carries the request gets this value. -/
def ulRequestTypeIs (value : String) : Act := setsSm "request type of the UL NAS TRANSPORT" value
def maInfoIs (value : String) : Act := setsSm "MA PDU session information of the UL NAS TRANSPORT" value
/-- Deeds: the UE releases the PTI value it allocated to its request; the SMF rejects the request with this 5GSM cause. -/
def releasesPtiValue := smDeed "allocated PTI value released"
def rejectsModificationWith (n : Nat) : Act := comesToAnswer modificationRejectName n
/-- The SMF builds a PDU SESSION MODIFICATION REJECT, or a PDU SESSION RELEASE REJECT: the facts before it say why. -/
def buildsModificationReject := smCause "PDU SESSION MODIFICATION REJECT to build"
def buildsReleaseReject := smCause "PDU SESSION RELEASE REJECT to build"
/-- T3581, T3582 expires; `fifthExpiry` holds at the fifth expiry. -/
def t3581Expires := smCause "expiry of T3581"
def t3582Expires := smCause "expiry of T3582"
/-- The N1 NAS signalling connection is released while the UE-requested modification (`modifyingOwnIt`) or release (`releasingIt`) of the PDU session is under way; the procedure began over an existing connection; the last sending of the request came from an expiry of its timer. -/
def requestCut := smCause "N1 NAS signalling connection released during a UE-requested modification or release"
def requestOverExisting := fact "one whose UE-requested procedure began over an existing N1 NAS signalling connection"
def lastRequestAfterExpiry := fact "one whose last request was sent at an expiry of its timer"
/-- A back-off timer of 5GSM expires: `expiredTimer` names it, T3396, T3584, T3585 or `rejectionBackOff`, as associated with what the PDU session was established with. -/
def backOffEnds := smCause "expiry of a 5GSM back-off timer"
def expiredTimer (timer : String) : Act := { verb := "is", name := "one whose expired back-off timer is", value := timer }
/-- The UE enters 5GMM-REGISTERED.NORMAL-SERVICE; an inter-system change from S1 mode to N1 mode is done, the facts before it describing one PDU session. -/
def normalServiceEntered := smCause "5GMM-REGISTERED.NORMAL-SERVICE entered"
def changedToN1 := smCause "inter-system change from S1 mode to N1 mode done"
/-- The UE fills the Uplink data status IE of a SERVICE REQUEST: the facts before it describe one PDU session. -/
def fillsUplinkStatus := smCause "Uplink data status IE of a SERVICE REQUEST to fill"
/-- Service area restrictions keep the UE from signalling the release of the PDU session that it wants. -/
def restrictedRelease := smCause "PDU session release held back by service area restrictions"

/-! ### What the UE knows when it starts or builds a modification (6.4.2.1, 6.4.2.2) -/

/-- The UE needs to indicate its 5GSM parameters and capabilities, as item e) of 6.4.2.1 says, for this PDN connection; it could not, being in 5GMM-REGISTERED.NON-ALLOWED-SERVICE. The modification is only for this. -/
def needsCapabilityIndication := fact "needing to indicate its 5GSM parameters and capabilities for the PDN connection"
def heldInNonAllowedService := fact "one that did not perform this modification while in 5GMM-REGISTERED.NON-ALLOWED-SERVICE"
def forCapabilityIndication := fact "modifying only to indicate 5GSM parameters and capabilities after the change from S1 mode"
/-- The modification is for an error case of 6.4.1.3 or 6.3.2.3. -/
def forErrorCase := fact "modifying for an error case of 6.4.1.3 or 6.3.2.3"
/-- The UE asks a specific QoS handling; a dedicated QoS flow for some service data flows; newly created QoS rules, QoS flow descriptions. -/
def requestsSpecificQos := fact "requesting a specific QoS handling"
def wantsDedicatedFlow := fact "requesting the binding of service data flows to a dedicated QoS flow"
def newRulesAsked := fact "requesting newly created QoS rules"
def newDescriptionsAsked := fact "requesting newly created QoS flow descriptions"
/-- The UE asks to join, or to leave, multicast MBS sessions of the PDU session; the ID it has for one is a TMGI, a source specific IP multicast address. -/
def mbsJoinOp := fact "requesting to join multicast MBS sessions of the PDU session"
def mbsLeaveOp := fact "requesting to leave multicast MBS sessions of the PDU session"
def mbsIdTmgi := fact "holding a TMGI as multicast MBS session ID"
def mbsIdSource := fact "holding a source specific IP multicast address as multicast MBS session ID"
/-- The multicast MBS session to join is for local MBS service; the UE has valid information of its MBS service areas; its current TAI, the CGI of its current cell, is in one of them. -/
def localMbs := fact "about a multicast MBS session for local MBS service"
def validMbsArea := fact "holding valid information on the MBS service areas of the multicast MBS session"
def taiInMbsArea := fact "in a TAI of an MBS service area of the multicast MBS session"
def cellInMbsArea := fact "in a cell whose CGI is in an MBS service area of the multicast MBS session"
/-- The modification is to say that the UE supports reflective QoS, that it does not; to revoke the support it indicated; the UE revoked it before for this PDU session. The same for multi-homed IPv6 PDU sessions. -/
def givesRqosSupport := fact "modifying to indicate support of reflective QoS"
def givesRqosNoSupport := fact "modifying to indicate no support of reflective QoS"
def revokingRqos := fact "modifying to revoke the support of reflective QoS it indicated"
def rqosRevoked := fact "one for which the UE revoked the usage of reflective QoS"
def givesMh6Support := fact "modifying to indicate support of multi-homed IPv6 PDU session"
def givesMh6NoSupport := fact "modifying to indicate no support of multi-homed IPv6 PDU session"
def moreThan16Filters := fact "supporting more than 16 packet filters for the PDU session"
/-- A UE-requested modification of the PDU session succeeded already in giving this: `"RQoS"`, `"MH6-PDU"`, `"packet filters"`, `"integrity rate"`, `"always-on"`, `"DNS"`, `"EAS rediscovery"`, `"EDC"`. -/
def indicatedBefore (what : String) : Act := { verb := "is", name := "one that already gave by a successful UE-requested modification", value := what }
/-- The modification asks the deletion of a non-default QoS rule for errors in QoS operations or packet filters, of a QoS flow description for errors in QoS operations, or of a mapped EPS bearer context for errors in the mapped EPS bearer operation, the TFT operation or packet filters. -/
def deletesForErrors := fact "modifying to delete QoS rules, QoS flow descriptions or mapped EPS bearer contexts for errors"
def wantsAlwaysOn := fact "requesting an always-on PDU session"
def supportsPortTransfer := fact "supporting transfer of port management information containers"
/-- The UE asks a re-negotiation of the IP, the Ethernet, header compression configuration. -/
def renegotiatesIpCompression := fact "requesting re-negotiation of the IP header compression configuration"
def renegotiatesEthernetCompression := fact "requesting re-negotiation of the Ethernet header compression configuration"
/-- The network indicated, in the 5GS network feature support IE, control plane CIoT 5GS optimization and IP, or Ethernet, header compression for it; the UE indicated the same in the 5GMM capability IE of its REGISTRATION REQUEST. -/
def networkOffersIpCompression := fact "with a network that indicated control plane CIoT 5GS optimization and IP header compression for it"
def networkOffersEthernetCompression := fact "with a network that indicated control plane CIoT 5GS optimization and Ethernet header compression for it"
def ueOffersIpCompression := fact "one that indicated control plane CIoT 5GS optimization and IP header compression for it at registration"
def ueOffersEthernetCompression := fact "one that indicated control plane CIoT 5GS optimization and Ethernet header compression for it at registration"
/-- The UE modifies an established PDU session for C2 communication, and has a C2 authorization payload; one for PIN-DN or PIN indirect communication. -/
def modifiesForC2 := fact "modifying an established PDU session for C2 communication"
def c2PayloadAvailable := fact "having a C2 authorization payload"
def modifiesPinSession := fact "modifying an established PDU session for PIN-DN or PIN indirect communication"
def supportsEasRediscovery := fact "supporting EAS rediscovery"
/-- The UE supports URSP rule enforcement reports and the matching URSP rule asks for a report; this rule was newly enforced while in S1 mode. -/
def reportsUrsp := fact "supporting URSP rule enforcement reports and told by the matching URSP rule to send one"
def enforcedInS1 := fact "one whose matching URSP rule was newly enforced while in S1 mode"
def supportsRtpmmii := fact "supporting (S)RTP multiplexed media identification information"
/-- The UE is registered in a network supporting ATSSS; it asks to modify the PDU session to an MA PDU session; it allows the network to upgrade it to one. -/
def atsssNetwork := fact "registered in a network supporting ATSSS"
def asksMaUpgrade := fact "requesting the modification of the PDU session to an MA PDU session"
def allowsMaUpgrade := fact "allowing the network to upgrade the PDU session to an MA PDU session"
def measuresPerFlow := fact "with a performance measurement function able to measure over the QoS flow of a non-default QoS rule"
/-- The UE modifies an established PDU session for QoS differentiation of traffic of non-3GPP devices connecting through it; it suspends the one it asked for some device identifiers. -/
def modifiesForDeviceQos := fact "modifying an established PDU session for QoS differentiation of traffic of non-3GPP devices behind it"
def suspendsDeviceQos := fact "suspending QoS differentiation asked before for non-3GPP device identifiers"
/-- At the SMF, for an MA PDU session modification: what the 5GSM capability of the request supports, read from the bits that `readsSteeringFrom` names; what the DNN configuration allows; some of the newer steering bits are set. -/
def requestIndicates (what : String) : Act := { verb := "is", name := "given in the 5GSM capability of the request support for", value := what }
def dnnAllows (what : String) : Act := { verb := "is", name := "with a DNN configuration that allows", value := what }
def newSteeringBits := fact "given some of the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits set"
/-- The request asks an MA PDU session modification. -/
def forMaModification := fact "asking an MA PDU session modification"
def readsSteeringFrom (bits : String) : Act := setsSm "bits read for the steering functionalities of the request" bits
def ensuresCapability (what : String) : Act := setsSm "capability of the MA PDU session being modified" what

/-! ### Refusals and their handling (6.4.2.4, 6.4.3.4) -/

/-- At the SMF: it refuses the request; the request is for a PDU session for LADN outside its service area; it modifies or deletes packet filters that the network created without request of the UE; its Extended protocol configuration options give a 3GPP PS data off UE status that the SMF finds changed; it asks with request type "MA PDU request" a modification to an MA PDU session that policy and subscription refuse; it names non-3GPP device identifiers not available for the UE. -/
def refusesModification := fact "not accepting the UE-requested PDU session modification"
def refusesRelease := fact "not accepting the UE-requested PDU session release"
def ladnOutsideRequest := fact "asked to modify a PDU session for LADN outside its service area"
def networkFiltersTouched := fact "asked to modify or delete packet filters created by the network without request of the UE"
def dataOffChangeSeen := fact "given a 3GPP PS data off UE status that the SMF finds changed"
def maUpgradeRefused := fact "refusing by policy and subscription a modification to an MA PDU session asked as MA PDU request"
def deviceIdsMissing := fact "given non-3GPP device identifiers not available for the UE"
/-- The 5GSM cause that the SMF puts in the PDU SESSION MODIFICATION REJECT. -/
def rejectCauseIs (n : Nat) : Act := { verb := "is", name := "sending the PDU SESSION MODIFICATION REJECT with the 5GSM cause", value := "#" ++ toString n }
/-- At the UE: its request asked to join, to leave, multicast MBS sessions; to delete non-default QoS rules. -/
def askedMbsJoin := fact "one whose request asked to join multicast MBS sessions"
def askedMbsLeave := fact "one whose request asked to leave multicast MBS sessions"
def askedRuleDeletion := fact "one whose request asked to delete non-default QoS rules"
/-- An SM Retry Timer value is configured, by 24.368 or in NASCONFIG of the USIM; in an SNPN, one for the current SNPN by 24.368, or one of NASCONFIG with the USIM used to register to it. -/
def smRetryConfigured := fact "configured with an SM Retry Timer value"
def snpnRetryAvailable := fact "with an SM Retry Timer value usable for the current SNPN"
/-- A deed: the back-off timer of the PDU session modification starts with this value. -/
def startsBackOffWith (value : String) : Act := setsSm "back-off timer of the PDU session modification started with" value
/-- The back-off timer of the modification, started at a PDU SESSION MODIFICATION REJECT or deactivated by it, runs or stays deactivated for the PLMN or SNPN left; for the new one. -/
def backOffOfLeftNetwork := fact "one whose modification back-off timer runs or is deactivated for the PLMN or SNPN left"
def backOffForNewNetwork := fact "one whose modification back-off timer runs or is deactivated for the new PLMN or SNPN"
/-- The modification was rejected with #32 or #33 without Re-attempt indicator IE; the new PLMN is in the list of equivalent PLMNs, or the new SNPN in the list of equivalent SNPNs. -/
def rejected32or33Bare := fact "one whose modification was rejected with #32 or #33 without Re-attempt indicator IE"
def toEquivalentNetwork := fact "registered to a new PLMN or SNPN of the list of equivalent ones"
/-- An SM_RetryAtRATChange value is configured; the modification back-off timer runs for the PLMN and the DNN of the PDU session, with its S-NSSAI or none. -/
def retryAtRatConfigured := fact "configured with an SM_RetryAtRATChange value"
def backOffForTheDnn := fact "one whose modification back-off timer runs for the PLMN and DNN of the PDU session"
/-- The network gave a Re-attempt indicator IE about re-attempt in S1 mode, which the UE does not ignore; one that says that re-attempt in an equivalent PLMN or SNPN is not allowed. -/
def reattemptS1Given := fact "given a Re-attempt indicator IE on re-attempt in S1 mode that it does not ignore"
def equivalentReattemptRefused := fact "told by the Re-attempt indicator IE that re-attempt in an equivalent PLMN or SNPN is not allowed"
/-- The back-off timer of a [PLMN, DNN] or [PLMN, no DNN] combination started or deactivated in S1 mode at a BEARER RESOURCE ALLOCATION REJECT or BEARER RESOURCE MODIFICATION REJECT; it came with re-attempt in N1 mode not allowed; allowed. -/
def s1BackOff := "back-off timer of an EPS bearer resource allocation or modification rejected in S1 mode"
def s1BackOffForbidsN1 := fact "one whose back-off timer of S1 mode came with re-attempt in N1 mode not allowed"
def s1BackOffAllowsN1 := fact "one whose back-off timer of S1 mode came with re-attempt in N1 mode allowed"
/-- The modification was rejected with #46 and the LADN information of the LADN DNN, or the extended LADN information of the LADN DNN and S-NSSAI, was not updated since. -/
def ladnRejectStands := fact "one whose modification was rejected with #46 with no update of its LADN information since"
/-- At a change of PLMN or SNPN, this timer, applied for the registered PLMN or SNPN, runs or is deactivated for the network left but not for the new one; T3585 applied for all the equivalent SNPNs does not hold for the new SNPN, which is not equivalent. -/
def heldOnlyInOld (timer : String) : Act := { verb := "is", name := "one whose timer of the registered network left does not hold in the new one", value := timer }
def t3585OnlyInOldEquivalents := fact "one whose T3585 of all the equivalent SNPNs left does not hold in the new non-equivalent SNPN"
/-- The PDU SESSION MODIFICATION REQUEST was sent for this PDN connection established in S1 mode after the change to N1 mode. -/
def sentModificationAfterS1 := fact "one whose modification request was sent for the PDN connection after the change to N1 mode"

/-! ### Abnormal cases (6.4.2.5, 6.4.2.6, 6.4.3.5, 6.4.3.6) -/

/-- Deeds: the registration for mobility and periodic registration update with the PDU session status IE; over each access with user-plane resources of an MA PDU session, or over the access of a single access PDU session. -/
def registersWithSessionStatus := performs "registration for mobility and periodic registration update with the PDU session status IE"
def registersOverAccesses := performs "registration for mobility and periodic registration update with the PDU session status IE over the accesses of the PDU session"
/-- The local release follows a rejection with #31 of the deletion of non-default QoS rules; service area restrictions that hold back the release. -/
def rejectedAt31AfterDeletion := fact "one released locally after a rejection with #31 of its deletion of non-default QoS rules"
def releasedWhileRestricted := fact "one released locally while service area restrictions held back the release"
/-- At the SMF: the request has a 5GSM cause among #41, #42, #44, #45, #83, #84 and #85; the AMF said that the message was exempted from this congestion control; the request gives the 3GPP PS data off UE status; its 5GSM capability indicates no steering functionality nor steering mode. -/
def requestCauseAllowed := fact "given in the request a 5GSM cause among #41, #42, #44, #45, #83, #84 and #85"
def exemptedFrom (what : String) : Act := { verb := "is", name := "told by the AMF that the message was exempted from", value := what }
def givesDataOffStatusIe := fact "given the 3GPP PS data off UE status in the Extended protocol configuration options"
def noSteeringIndicated := fact "given a 5GSM capability that indicates no steering functionality nor steering mode"
/-- The UE releases the PDU session for errors in QoS operations or packet filters, or because the numbers of authorized QoS rules, packet filters or authorized QoS flow descriptions reached its maximum. -/
def releasesForErrors := fact "releasing for errors in QoS operations or packet filters, or for a maximum number reached"
/-- Deeds when service area restrictions hold back the release: it waits until they no longer do; the PDU session status IE goes in the next registration, over each access with user-plane resources of an MA PDU session or the access of a single access one. -/
def delaysRelease := smDeed "release delayed until service area restrictions no longer hold"
def statusInNextRegistration := smDeed "PDU session status IE in the next registration over the accesses of the PDU session"

/-! ## End of 6.4.2, 6.4.3 -/

end FiveG.Nas
