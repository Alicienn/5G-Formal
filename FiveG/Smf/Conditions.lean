import FiveG.Amf.Conditions

/-! The circumstances that the tables of the PDU session service of the SMF name (29.502 6.1.6.2). A condition on the value itself is written with the words of `FiveG/SmPolicy/Conditions.lean`; any other is a text that the sender tells, or that `FiveG/Smf/Service.lean` reads from the message around the value. Those that the service shares with the AMF are in `FiveG/Amf/Conditions.lean`. -/
namespace FiveG.Smf

/-! ## The PDU session -/

def withIsmf : String := "the PDU session has an I-SMF"
def localBreakout : String := "the PDU session is a local breakout one"
def roaming : String := "the PDU session is a roaming one"
def maSession : String := "the PDU session is a multi-access one"
def singleAccess : String := "the request is for a PDU session with a single access"
def otherDnn : String := "another DNN than the one that the UE asked for is selected"
def dnnIsLadn : String := "the DNN is one of a LADN"
def bothAccesses : String := "the UE is registered over both accesses"
def existingSession : String := "the request refers to an existing PDU session, for emergency or not"
def prioritized : String := "the PDU session is for a prioritized service by regulation"
def ciotEnabled : String := "the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"
def ciotOnly : String := "the PDU session may use only the Control Plane CIoT 5GS Optimisation"
def viaNef : String := "the Control Plane CIoT 5GS Optimisation is enabled and the data go through the NEF"
def ciotVerified : String := "the consumer checked that the SMF supports CIOT, and the H-SMF of a home-routed PDU session too"
def mayMoveToEps : String := "the PDU session may move to EPS during its life"
def gpsiKnown : String := "the SMF knows a GPSI of the PDU session"
def networkSharing : String := "the network is shared through an indirect network sharing"
def homeSliceMapped : String := "the serving network is not the one of the SUPI, and the allowed NSSAI has a slice of the home network"
def noUicc : String := "the UE is registered for emergency and has no UICC"
def areaRestricted : String := "the slice of the PDU session is restricted to an area"
def newlyRestricted : String := "the slice of the PDU session became restricted to an area"
def restrictionEnds : String := "the slice of the PDU session is not restricted to an area any more"
def sliceReplaced : String := "the slice of the serving network has to be replaced"
def homeSliceReplaced : String := "the slice of the home network has to be replaced"
def sliceDiffers : String := "the slice derived from the one of the home network is not the one given at the creation"
def retains : String := "the H-SMF keeps the PDU session for the other slice of the home network"
def integrityWanted : String := "the security policy prefers or requires integrity protection"
def integrityWantedNoRate : String := "the security policy would prefer or require integrity protection, and the rate for it is not given"
def multiHoming : String := "IPv6 multi-homing applies to the PDU session"
def delayCritical : String := "the QoS flow is a delay critical GBR one"
def gbrFlow : String := "the QoS flow is a GBR one"
def flowEstablished : String := "the QoS flow is being established"
def flowsAdded : String := "QoS flows were established or modified"
def flowsReleased : String := "QoS flows were released"
def pduSetDl : String := "PDU sets are handled as such on the QoS flow in the downlink"
def nothingFulfilled : String := "the NG-RAN fulfils not even the lowest alternative QoS profile"
def arpChanged : String := "a modification changed the priority of a QoS flow with an EPS bearer identity"
def pdnInfoChanged : String := "the information on the PDN connection of the PDU session changed"
def interfaceIdAssigned : String := "the SMF assigned an IPv6 interface identifier to the UE"
def accumulated : String := "the delay is accumulated end to end in the uplink packets of GTP-U"

/-! ## What is going on -/

def establishes : String := "the PDU session is being established"
def epsIdle : String := "the UE moves from EPS to 5GS in idle mode over N26"
def epsHandover : String := "the UE is handed over from EPS to 5GS over N26"
def epsPreparation : String := "a handover from EPS to 5GS over N26 is being prepared"
def epsExecution : String := "a handover from EPS to 5GS over N26 is being executed"
def epsHandoverWithIsmf : String := "the UE is handed over from EPS to 5GS over N26 and an I-SMF is inserted"
def afterEpsHandover : String := "a registration of a connected UE follows a handover from EPS"
def epsRegistration : String := "the UE registers for its mobility from EPS to 5GS over N26"
def toEpsIdle : String := "the UE moves from 5GS to EPS in idle mode over N26"
def toEpsHandover : String := "the UE is handed over from 5GS to EPS over N26"
def n26Interworking : String := "a procedure of the interworking over N26 is going on"
def interSystem : String := "the UE moves between systems"
def dataForwarding : String := "the data are forwarded"
def handsOverN2 : String := "an N2 based handover is going on"
def n2Preparation : String := "an N2 based handover is being prepared"
def n2Execution : String := "an N2 based handover is being executed"
def handsOverXn : String := "an Xn based handover is going on"
def accessHandover : String := "the PDU session is handed over between 3GPP and non-3GPP access"
def to3gpp : String := "the PDU session is handed over from non-3GPP to 3GPP access"
def handoverStep : String := "a handover of the PDU session has to be prepared, executed or cancelled"
def serviceRequest : String := "a service request is going on"
def registration : String := "a registration is going on"
def ismfInserted : String := "an I-SMF is inserted"
def ismfChanged : String := "the I-SMF changes"
def ismfRemoved : String := "the I-SMF is removed"
def vsmfInserted : String := "a V-SMF is inserted"
def vsmfChanged : String := "the V-SMF changes"
def vsmfRemoved : String := "the V-SMF is removed"
def leavesHome : String := "the UE of a PDU session with an I-SMF moves from the home network to a visited one"
def betweenPlmns : String := "the SMFs on the two sides of the change are in different networks"
def samePlmnSmfs : String := "the new and the old SMF are in the same network"
def contextTransfer : String := "the SMF context of a PDU session without I-SMF or V-SMF is transferred"
def amfChange : String := "the AMF changes"
def accessChanges : String := "the access type of the PDU session changes"
def ratChanges : String := "the RAT type changed"
def anchorChanged : String := "the anchor SMF changed"
def anchorChangeMode3 : String := "the anchor of a PDU session of SSC mode 3 changes with several PDU sessions"
def afCoordinated : String := "the old SMF and the AF coordinate at run time"
def newSmfMode3 : String := "an SMF has to be selected for a new PDU session of SSC mode 3"
def ismfForDnai : String := "an I-SMF has to be selected or removed for the PDU session"
def branchingChange : String := "branching points or uplink classifiers of different I-SMFs change at the same time"
def branchingMove : String := "branching points or uplink classifiers of one I-SMF or of several change at the same time"
def n9BetweenUlcl : String := "an N9 forwarding tunnel is set up between branching points of different I-SMFs"
def plainIupf : String := "the I-SMF inserted an I-UPF without uplink classifier, branching point or local anchor"
def localPsaInserted : String := "the SMF tells the I-SMF to insert an anchor UPF with a branching point or uplink classifier"
def dnaiNoLongerUsed : String := "the SMF removes the I-SMF because the PDU session does not use the DNAI any more"
def sameRan : String := "the NG-RAN does not change"
def connected : String := "the UE is connected"
def pagedForNon3gpp : String := "the UE answers a paging or a notification for non-3GPP access"
def pdnRestored : String := "the AMF restores the PDN connection at another PGW-C+SMF"
def ueModification : String := "the UE asked for a modification of the PDU session"
def answersUe : String := "the request follows a modification or a release that the UE asked for"
def onboarding : String := "the UE is registered for onboarding in an SNPN"
def disasterSaid : String := "the AMF told the V-SMF that the UE is registered for disaster roaming"
def satelliteBackhaul : String := "the access network that serves the UE has a satellite backhaul"
def satelliteSilent : String := "the AMF changed, the new one names no satellite backhaul, and the SMF knows of one"
def priorityUser : String := "the subscriber is a priority user"
def ueMeasurements : String := "the UE level measurements by signalling are activated"
def offloadingAllowed : String := "the subscription and the area of the UE allow the management of local offloading"

/-! ## What the sender wants -/

def wantsOtherAccess : String := "the UE asks for the resources of a multi-access PDU session over the other access"
def reactivates : String := "the user plane connection over one access has to be activated again"
def activates : String := "the user plane connection has to be activated"
def deactivates : String := "the user plane connection has to be deactivated"
def toSwitch : String := "the PDU session has to be switched to a new downlink N3 tunnel"
def releaseWanted : String := "the network wants the PDU session to be released"
def causeCalled : String := "the procedure is a P-CSCF restoration, a release of resources by the NG-RAN, or a release because the slice is not available"
def dlForwarding : String := "downlink tunnels for indirect forwarding between the I-UPFs are asked for"
def ulForwarding : String := "uplink tunnels for indirect forwarding between the I-UPFs are asked for"
def forwardBuffered : String := "buffered downlink data have to be forwarded at the I-UPF"
def indirectForwarding : String := "indirect data forwarding is asked for"
def upWillCome : String := "the I-SMF or the V-SMF is about to set up the user plane"
def upActivated : String := "the user plane is activated at the I-SMF or the V-SMF"
def upSetOrReleased : String := "the resources of the PDU session in the NG-RAN were set up or released"
def alwaysOnWanted : String := "the UE asks for an always-on PDU session and the policy of the sender allows it"
def wantsMa : String := "a multi-access PDU session is asked for"
def maUpgradeAllowed : String := "the PDU session may become a multi-access one"
def maAccepted : String := "the request for a multi-access PDU session was accepted"
def wantsWholeContext : String := "the whole SM context is asked for"
def wantsAfCoordination : String := "the coordination with the AF is asked for"
def ebisStay : String := "the AMF finds that some EPS bearers are not to be moved to EPS"
def udmWantsDdn : String := "the UDM subscribed to the availability after a failure of a downlink data notification"
def udmEndsDdn : String := "the UDM ended its subscription to the availability after a failure of a downlink data notification"
def ddnChanges : String := "subscriptions to failures of downlink data notifications are added, changed or removed"
def ddnToReport : String := "a failure of a downlink data notification has to be reported"
def amfRejects : String := "the AMF found that the establishment has to be rejected"
def ceModeB : String := "the UE supports CE mode B"
def ceModeBFree : String := "the use of CE mode B is not restricted"
def ceModeBChanges : String := "the restriction of CE mode B changes"
def exempted : String := "the AMF exempted the NAS message from a congestion control"
def beforeCreated : String := "the request goes out before the answer to the creation"
def uriUnknown : String := "the URI of the PDU session in the H-SMF was not given before"
def n2ToAn : String := "N2 SM information has to go to the access network"
def n1ForUe : String := "the SMF has N1 SM information for the UE that the I-SMF or the V-SMF need not interpret"
def knownN1 : String := "the UE sent known N1 SM information that the sender need not interpret"
def unknownN1 : String := "the UE sent N1 SM information that the sender does not know"
def n4ToSend : String := "N4 information has to be sent"
def lomApplies : String := "the I-SMF manages local offloading for the PDU session"
def lomToSend : String := "there is something to tell on the management of local offloading"
def amfAllowsLom : String := "the AMF allows the I-SMF to manage local offloading"
def lomAsked : String := "the request says that the AMF allows the management of local offloading"
def lomAllowed : String := "the SMF allowed the management of local offloading"
def newIsmfHasLom : String := "the request says that the new I-SMF supports the management of local offloading"
def sboAuthorized : String := "the H-SMF permitted session breakout"
def newVsmfHasSbo : String := "the request says that the new V-SMF supports session breakout"
def newVsmfWantsSbo : String := "the new V-SMF asks for the permission of session breakout"
def asksSbo : String := "the V-SMF of a home-routed PDU session asks for the permission of session breakout"
def sboAsked : String := "the request asks for the permission of session breakout of a home-routed PDU session"
def sboToUpdate : String := "the information of the H-SMF on session breakout has to be updated"
def wantsRediscovery : String := "the UE of a home-routed PDU session supports a new discovery of the edge server and the V-SMF asks for one"
def easInfoReceived : String := "the source V-SMF or the H-SMF gave the EAS information to refresh"
def viaVeasdf : String := "the edge server is discovered through the V-EASDF"
def viaIpReplacement : String := "the edge server is discovered through the V-EASDF with a replacement of its address"
def viaLocalDns : String := "the edge server is discovered through a local DNS server after the insertion of a branching point or uplink classifier"
def offloadIdsStored : String := "the sender has offload identifiers of the network of the PDU session"
def idsAmongStored : String := "the offload identifiers are among those that the request names"
def policyForwards : String := "the policy of the operator lets this go to the home network"
def plmnRateControl : String := "the serving network limits the rate of downlink NAS PDUs"
def refersToTc : String := "an entry of traffInfluData refers to traffic control data"
def ecnSilent : String := "the NG-RAN gives no status of ECN marking or of congestion monitoring"
def ecnWasActive : String := "ECN marking or the monitoring of congestion was active before"
def locationIn3gpp : String := "a valid location of the UE in the 3GPP access is there"
def locationToReport : String := "the SMF has to be told of the location of the UE"
def timeZoneToReport : String := "the time zone of the UE changed and the SMF has to be told"
def withoutUdsf : String := "the AMF manages the GUAMIs without UDSF"
def combinedSmf : String := "the SMF selected is a PGW-C+SMF"
def anchorLeftOut : String := "the AMF and the SMF that it asks support ACSCR"
def interPlmnUri : String := "the UE may move between networks, and other URIs are used between networks than within one"
def rootChanged : String := "the root of the URI changed"
def ebisFailed : String := "the AMF did not assign EPS bearer identities for some priorities"

/-! ## Who sends, and where the value stands -/

def byAmf : String := "the consumer is an AMF"
def fromAnchor : String := "the anchor SMF sends it to the I-SMF"
def byNewVsmf : String := "a new V-SMF sends the request"
def byNewIsmf : String := "a new I-SMF sends the request"
def ciotAtConsumer : String := "the consumer supports CIoT"
def statusToAmf : String := "the status goes from the V-SMF or the I-SMF to the AMF"
def causeFromAnchor : String := "the cause comes from the anchor SMF"
def remoteToAmf : String := "the V-SMF or the I-SMF gives an error of the anchor SMF to the AMF"
def remoteToSmf : String := "the V-SMF or the I-SMF gives an error of the AMF to the anchor SMF"
def atCreation : String := "it stands in a request to create"
def atUpdate : String := "it stands in a request to update"
def atCreationAnswer : String := "it stands in the answer to a creation"
def atUpdateAnswer : String := "it stands in the answer to an update"

/-! ## What the request had -/

def askedToActivate : String := "the request asked to activate the user plane connection"
def askedToDeactivate : String := "the request asked to deactivate the user plane connection"
def wholeContextAsked : String := "the request asked for the whole SM context"
def epsTypeAsked : String := "the request asked by its type for the PDN connection in EPS"
def noTypeAsked : String := "the request named no type of context"
def coordinationAsked : String := "the request asked for the coordination with the AF"
def ranTunnelAsked : String := "the request said that the NG-RAN is unchanged and that its tunnel is wanted"
def dataForEps : String := "buffered downlink data have to be forwarded to EPS"
def noResources : String := "the user plane connection was not activated for lack of resources"
def otherAnchorUsed : String := "the PDU session was established at another anchor SMF of the list"
def anchorReselected : String := "another instance of the set of the anchor SMF was selected"
def newAnchorSelected : String := "a new anchor SMF was selected because the other one could not be reached"
def otherOldSelected : String := "another old I-SMF or V-SMF was selected because the first one could not be reached"
def twoFromAn : String := "the access network sent more than one N2 SM information"
def typeFromUe : String := "the request type comes from the UE"

/-! ## With the thing that they are about -/

/-- The request that is answered has this. -/
def askedHas (thing : String) : String := "the request has " ++ thing
/-- The sender told the receiver this earlier. -/
def givenBefore (thing : String) : String := "the SMF was told before of: " ++ thing
/-- The value is not the one that the receiver has. -/
def changedSince (thing : String) : String := "it changed since it was told: " ++ thing
/-- The UE gave this. -/
def fromUe (thing : String) : String := "the UE sent: " ++ thing
/-- The AMF gave this attribute, or this thing, to the V-SMF or the I-SMF. -/
def fromAmf (thing : String) : String := "the AMF sent: " ++ thing
/-- The AMF learnt it from a notification of the status of an SM context. -/
def statusSaidBefore (thing : String) : String := "an earlier notification of the SM context status gave: " ++ thing
/-- The AMF learnt it from a notification that left the SM context unchanged. -/
def unchangedBefore (thing : String) : String := "an earlier notification of the status UNCHANGED gave: " ++ thing
/-- The SMF supports this feature; the AMF that gives the information supports the feature of the row. -/
def smfHas (thing : String) : String := "the SMF supports the feature " ++ thing
/-- Both the sender and the receiver support this feature. -/
def bothHave (thing : String) : String := "both sides support the feature " ++ thing
/-- The AMF changed together with the I-SMF or the V-SMF, and the target AMF does not support this feature. -/
def amfWithout (thing : String) : String := "the AMF changed, and the new one does not support the feature " ++ thing
/-- The attribute `resourceStatus` in `statusInfo` of the same message. -/
def statusIs (thing : String) : String := "the resource status is " ++ thing
/-- The attribute `cause` in `statusInfo` of the same message. -/
def statusCause (thing : String) : String := "the cause of the status is " ++ thing
/-- The congestion control from which the message was exempted. -/
def exemptedBy (thing : String) : String := "the AMF exempted the message from the congestion control by " ++ thing
/-- What the monitoring of congestion is for. -/
def monitorCongestion (thing : String) : String := "the monitoring of congestion in the NG-RAN is asked for, " ++ thing

/-! ## Forms -/

/-- A charging identifier as a text: zero, or up to ten decimal digits of which the first is not zero. -/
def isPlainCharging (s : String) : Bool := s == "0" || (CommonData.digitsIn 1 10 s && s.toList.head? != some '0')
/-- The SSC mode as one digit from 0 to 7, the value that the NAS message has. -/
def isSscMode (s : String) : Bool := ["0", "1", "2", "3", "4", "5", "6", "7"].contains s

end FiveG.Smf
