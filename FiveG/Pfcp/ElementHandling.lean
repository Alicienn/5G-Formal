import FiveG.Pfcp.ElementMeanings

/-! What the text of 29.244 8.1.2 and 8.2.1 to 8.2.282 asks of a node that fills in or reads an element, beyond its octets: tables of deeds and of the circumstances that call for them, one rule for each strength and actor. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- What a node did with an element, among `deeds`, in which circumstances.
From: 29.244 8.1.2, 29.244 8.2.1 -/
structure ElementTreated (deeds : List ElementDeed) where
  deed : ElementDeed
  known : List ElementCircumstance := []
  done : Bool
deriving DecidableEq
def elementsTreated (deeds : List ElementDeed) (s : PfcpStep) : List (ElementTreated deeds) := match s.happens with
  | .acts _ (.treatsElement d k b) => if deeds.contains d then [⟨d, k, b⟩] else []
  | _ => []
/-- A row of a table: the deed, the circumstances that call for it all together, and whether it is to be done.
From: none, it is how the tables of this file are written -/
abbrev TreatmentRow := ElementDeed × List ElementCircumstance × Bool
/-- What the rows that the circumstances call for want, if any. -/
def ElementTreated.wanted {deeds : List ElementDeed} (x : ElementTreated deeds) (table : List TreatmentRow) : Option Bool :=
  (table.find? fun r => r.1 == x.deed && r.2.1.all x.known.contains).map (·.2.2)
def deedsOf (table : List TreatmentRow) : List ElementDeed := (table.map (·.1)).foldl (fun l d => if l.contains d then l else l ++ [d]) []

/-! ## Receivers -/

def receiverRows : List TreatmentRow := [
  (.ignoresTheOctets, [.unknownOctets], true),
  (.takesAsAnError, [.nullLength], false),
  (.handlesAnyOrder, [.elementsOutOfOrder], true),
  (.evaluatesSpareBits, [], false),
  (.treatsAsAnInvalidElement, [.causeZero], true),
  (.acceptsAnUnsetMandatoryFeature, [.mandatoryFeatureUnset], true),
  (.ignoresTheSdBit, [.ueIpOutsidePdi], true),
  (.takesCiamIntoAccount, [.ciamWithoutAspoc], false),
  (.usesTheField, [.fieldFlagged], true), (.usesTheField, [.fieldNotFlagged], false), (.usesTheField, [.auriSet], false),
  (.ignoresTheReservedBit, [], true)]
/-- A receiver ignores the octets of an element that it does not know, takes no null length as an error, handles elements in any order, and does not look at spare bits;
it takes a Cause of value 0 as an invalid element; it accepts features of the other function without a bit that this release makes mandatory; it ignores S/D outside a PDI, and CIAM for a URR without ASPOC;
it uses the PCP, DEI and VID of a C-TAG or S-TAG, and the Format, PSSA and NPDS of an RTP header extension, only when their flag is set, ignores the number of additional usage reports when AURI is set, and ignores the reserved bit of the Reporting Frequency. -/
abbrev receiversReadElementsAsTold : Rule (ElementTreated (deedsOf receiverRows)) where
  sources := [⟨"29.244", "8.1.2"⟩, ⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.58"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.91"⟩, ⟨"29.244", "8.2.94"⟩,
    ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.119"⟩, ⟨"29.244", "8.2.120"⟩, ⟨"29.244", "8.2.134"⟩, ⟨"29.244", "8.2.136"⟩, ⟨"29.244", "8.2.174"⟩,
    ⟨"29.244", "8.2.178"⟩, ⟨"29.244", "8.2.192"⟩, ⟨"29.244", "8.2.204"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.208"⟩, ⟨"29.244", "8.2.211"⟩, ⟨"29.244", "8.2.215"⟩, ⟨"29.244", "8.2.216"⟩,
    ⟨"29.244", "8.2.223"⟩, ⟨"29.244", "8.2.238"⟩, ⟨"29.244", "8.2.267"⟩, ⟨"29.244", "8.2.280"⟩]
  strength := .must
  actors := ["receiver"]
  applies x := (x.wanted receiverRows).isSome = true
  demands x := x.wanted receiverRows = some x.done
  respected := ⟨.ignoresTheOctets, [.unknownOctets], true⟩
  broken := ⟨.takesAsAnError, [.nullLength], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receiversReadElementsAsTold.watch : Watch receiversReadElementsAsTold where read := observe (elementsTreated (deedsOf receiverRows))

/-! ## The UP function -/

def upRows : List TreatmentRow := [
  (.assignsAnFteid, [.chooseSet], true),
  (.matchesTheSdfFilter, [.matchesAnInstanceAndTheRest], true), (.matchesTheSdfFilter, [.matchesNoInstance], false),
  (.matchesAnRtpInstance, [.allComponentsMatch], true), (.matchesAnRtpInstance, [.componentDiffers], false),
  (.appliesTheBidirectionalFilter, [.bidirectionalFilter], true),
  (.changesOnlyThePort, [.portRedirect], true),
  (.supportsTreu, [.trafficMayBeRedirected], true),
  (.supportsTheMandatoryFeatures, [.compliesWithThisRelease], true),
  (.dropsTheBufferedPackets, [.drobuSet], true),
  (.sendsEndMarkers, [.sndemSet], true),
  (.reportsAllUrrsAtOnce, [.qaurrSet], true),
  (.assignsAUeAddress, [.chooseIpv4], true), (.assignsAUeAddress, [.chooseIpv6], true),
  (.takesTheDefaultPrefix, [.noDelegationBits], true),
  (.matchesOnThePrefix, [.ueIpInPdi], true),
  (.choosesByLocalConfiguration, [.zeroDelegationBits], true), (.choosesByLocalConfiguration, [.zeroPrefixLength], true),
  (.sendsToOneAddress, [.bothGtpuFamilies], true),
  (.recreatesStoredExtensionHeaders, [.storedExtensionHeaders], true),
  (.setsTheStoredMessageType, [.storedMessageType], true),
  (.marksTheInterfaceOfOrigin, [.n19Indication], true), (.marksTheInterfaceOfOrigin, [.n6Indication], true),
  (.buildsTheLowLayerSsmHeader, [.lowLayerSsm], true),
  (.storesTheExtensionHeaders, [.extensionHeadersToForward], true),
  (.storesTheMessageType, [.signallingToForward], true),
  (.popsTheOuterTag, [.vlanPop], true), (.popsBothTags, [.vlanPopPop], true),
  (.rejectsAsIncorrect, [.unknownRemovalValue], true),
  (.setsAoci, [.ociTiedToNodeId], true), (.setsAoci, [.ociInRejectedEstablishment], true),
  (.reportsNonZeroUsage, [.parpsSet], true),
  (.prefersTheAlternativeSmf, [.ppeSet], true),
  (.replicatesThePacket, [.fromAnExcludedSource], false), (.replicatesThePacket, [.notFromAnExcludedSource], true), (.continuesDetection, [.dcaroniSet], true),
  (.deletesTheSessionOnSmfFailure, [.epriSet], true),
  (.allocatesSteeringResources, [.tciSet], true), (.allocatesSteeringResources, [.pmfiSet], true), (.allocatesSteeringResources, [.mpquicProxyAsked], true),
  (.includesBothAddressFamilies, [.ipv4v6MpquicUdpOrIp], true),
  (.reportsRateControlStatus, [.rcsrSet], true), (.reportsRateControlStatus, [.rcsrUnset], false),
  (.requestsFromTheLns, [.reuiaSet], true), (.requestsFromTheLns, [.redsaSet], true), (.requestsFromTheLns, [.rensaSet], true),
  (.replacesTheSourceAddress, [.umn6rsSet], true),
  (.alsoReportsOverN4, [.duplSet], true),
  (.allocatesALowLayerSsm, [.pllssmSet], true), (.joinsTheMulticastTree, [.jmbssmSet], true),
  (.assignsAUdpTunnel, [.chooseTunnel], true),
  (.marksAsTheQerAsks, [.iqfisnSet], true), (.marksAsTheQerAsks, [.edbmiSet], true), (.marksAsTheQerAsks, [.eml4sSet], true), (.marksAsTheQerAsks, [.pdusmSet], true),
  (.marksAsTheQerAsks, [.dbsmiSet], true), (.marksAsTheQerAsks, [.tnbmiSet], true),
  (.measuresTrafficParameters, [.ulpmiSet], true), (.measuresTrafficParameters, [.dlpmiSet], true), (.measuresTrafficParameters, [.n6jmiSet], true),
  (.echoesTheIndication, [.dqfiSet], true),
  (.assignsAMappedAddress, [.chooseMappedAddress], true),
  (.sendsToTheTraceCollectionEntity, [.uelmSet], true),
  (.derivesTheDscpFromIncoming, [.tlmipSet], true)]
/-- The UP function allocates the F-TEID when CH is set, and the UE IPv4 or IPv6 address when CHV4 or CHV6 is; a packet matches an SDF Filter with multiplexed media when it matches one instance and the rest, and an instance when it matches all that it has;
it applies a bidirectional filter as 5.2.1A.2A says; for a redirection to a port it changes only the port; it supports TREU if its traffic may be redirected, and FTUP and EMPU if it complies with this release;
with DROBU it drops the buffered packets first, with SNDEM it sends End Markers to the old F-TEID, with QAURR it reports all URRs at once; it takes a /64 prefix without IPv6D, matches on the prefix only, and decides by itself when the delegation bits or the prefix length are 0;
it sends to one address when both GTP-U families are asked; it adds the extension headers and the message type that it stored, marks packets from N19 or N6, builds the low layer SSM header, stores the extension headers and the type of signalling messages to forward;
it pops one or two VLAN tags as asked, and rejects an unknown removal value with cause 69 and the type of the Outer Header Removal;
it sets AOCI when its overload information goes with its Node ID or comes in a rejected Session Establishment Response; with PARPS it reports all usage that is not zero; with PPE it prefers the alternative SMF address;
it neither copies nor processes a packet from a source that PRIUEAI, PRIN19I or PRIN6I excludes, and copies and processes the others; with DCARONI it goes on detecting in other sessions; with EPRI it deletes the session on an SMF failure;
it allocates the resources of TCI, PMFI, CUDP, CIP and CETH; it gives both proxy or link-specific address families for an IPv4v6 session with MPQUIC-UDP or MPQUIC-IP; it reports the rate control status at release only with RCSR;
it asks the LNS for what REUIA, REDSA and RENSA name; with UMN6RS it puts the mapped N6 address as source; with DUPL it reports over N4 too; the MB-UPF allocates a low layer SSM with PLLSSM and joins the tree with JMBSSM;
it chooses a UDP tunnel with CH and a mapped N6 address with CHV4; it marks packets as the QER Indications ask, measures what the Traffic Parameter Measurement Indication asks, puts DQFI in the QoS monitoring report of a QoS flow for which the SMF had set it,
sends UE level measurements to the trace collection entity with UELM, and derives the outer DSCP from the incoming one with TLMIP. -/
abbrev upFunctionActsOnElements : Rule (ElementTreated (deedsOf upRows)) where
  sources := [⟨"29.244", "7.5.2.9"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.64"⟩,
    ⟨"29.244", "8.2.76"⟩, ⟨"29.244", "8.2.120"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.130"⟩, ⟨"29.244", "8.2.136"⟩, ⟨"29.244", "8.2.154"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.225"⟩,
    ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.174"⟩, ⟨"29.244", "8.2.192"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.204"⟩, ⟨"29.244", "8.2.208"⟩, ⟨"29.244", "8.2.209"⟩,
    ⟨"29.244", "8.2.216"⟩, ⟨"29.244", "8.2.223"⟩, ⟨"29.244", "8.2.231"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.272"⟩, ⟨"29.244", "8.2.280"⟩]
  strength := .must
  actors := ["UP function", "UPF", "SGW-U", "I-UPF", "MB-UPF", "V-UPF"]
  applies x := (x.wanted upRows).isSome = true
  demands x := x.wanted upRows = some x.done
  respected := ⟨.assignsAnFteid, [.chooseSet], true⟩
  broken := ⟨.assignsAnFteid, [.chooseSet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upFunctionActsOnElements.watch : Watch upFunctionActsOnElements where read := observe (elementsTreated (deedsOf upRows))

/-! ## The CP function -/

def cpRows : List TreatmentRow := [
  (.setsBothInterfacesToAccess, [.indirectForwardingInSgw], true), (.setsBothInterfacesToAccess, [.httpRedirection], true),
  (.reusesAnSdfFilterId, [.otherFilterInSession], false),
  (.writesBidirectionalAsDownlink, [.bidirectionalFilter], true),
  (.roundsUpTheBitRate, [.convertedFromBps], true),
  (.keepsTheBitRateRange, [], true),
  (.assignsTheCorrelationId, [.correlatesQers], true),
  (.setsZeroDelayToClear, [.clearsTheDelay], true),
  (.removesTheCsid, [.removesAnFqCsid], true),
  (.givesTheTunnelEndpointAddress, [.n6Tunnelling], true),
  (.asksBothGtpuFamilies, [.peerGaveOneFamily], false),
  (.usesValue6ForGtpuRemoval, [.removesGtpuWhateverTheIp], true),
  (.includesTheDeletionField, [.extensionHeadersNotForwarded], true), (.includesTheDeletionField, [.allExtensionHeadersStored], false),
  (.deletesThePduSessionContainer, [.forwardingTo4g], true),
  (.followsTheHttpFormat, [.httpHeaderEnrichment], true),
  (.carriesAnotherIdentity, [.supiField], false), (.carriesAnotherIdentity, [.gpsiField], false), (.carriesAnotherIdentity, [.peiField], false),
  (.movesTheIdentityToItsField, [.imsiOrNaiInSupi], true), (.movesTheIdentityToItsField, [.msisdnReceived], true), (.movesTheIdentityToItsField, [.imeiInPei], true),
  (.givesTheFullApn, [], true),
  (.copiesTheFramedPool, [.poolFromExternalServer], true),
  (.disallowsPmfRtt, [.ueWithoutPmfRtt], true),
  (.setsUmn6rs, [.downlinkFar], false),
  (.setsPduSetFlags, [.otherHeaderExtension], false)]
/-- The CP function sets the Source and the Destination Interface to Access for indirect forwarding in a forwarding SGW and for an HTTP redirection; gives each SDF Filter of a session its own ID, and writes a bidirectional one as for downlink;
rounds bit rates up to whole kilobits and keeps them in the range of 36.413; allocates the QER Correlation ID itself; clears a notification delay with 0; removes an FQ-CSID with no CSID;
gives the address of the tunnel endpoint for N6 routing; asks for both GTP-U families only if the peer gave both addresses; removes GTP-U of either version with the value 6;
puts the GTP-U Extension Header Deletion when extension headers are not forwarded and not when all are stored, and deletes the PDU Session Container for forwarding to EPS; writes an HTTP header as RFC 9110 wants;
keeps the SUPI field of a User ID for GCI and GLI, the GPSI field for External Identifiers and the PEI field for MAC addresses and EUIs, and moves an IMSI, NAI, MSISDN or IMEI received there to its own field;
writes an APN or DNN in full; copies the pool of an external server into the UE IP address Pool Identity; sets DRTTI for a UE without PMF RTT; sets UMN6RS only for uplink, and PSSAI or NPDSI only for the PDU Set marking extension. -/
abbrev cpFunctionWritesElements : Rule (ElementTreated (deedsOf cpRows)) where
  sources := [⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.8"⟩, ⟨"29.244", "8.2.9"⟩, ⟨"29.244", "8.2.10"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.28"⟩, ⟨"29.244", "8.2.43"⟩,
    ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.117"⟩, ⟨"29.244", "8.2.128"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.200"⟩,
    ⟨"29.244", "8.2.241"⟩]
  strength := .must
  actors := ["CP function", "SMF", "SGW-C"]
  applies x := (x.wanted cpRows).isSome = true
  demands x := x.wanted cpRows = some x.done
  respected := ⟨.roundsUpTheBitRate, [.convertedFromBps], true⟩
  broken := ⟨.roundsUpTheBitRate, [.convertedFromBps], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpFunctionWritesElements.watch : Watch cpFunctionWritesElements where read := observe (elementsTreated (deedsOf cpRows))

/-! ## Any sender -/

def senderRows : List TreatmentRow := [
  (.fillsTheMncWithOnes, [.twoDigitMnc], true),
  (.writesThePortOnTwoOctets, [.bridgeInfoAsked], true),
  (.roundsUpTheBitRate, [.rateInKbps], true)]
/-- A sender writes 1111 in the third MNC digit of a Trace Information for a two-digit MNC; writes a port number for TSN or TSCTS on its last two octets; rounds up the data rates in kilobits per second of a QoS Monitoring Measurement or of Reporting Thresholds. -/
abbrev sendersWriteElementsAsTold : Rule (ElementTreated (deedsOf senderRows)) where
  sources := [⟨"29.244", "8.2.108"⟩, ⟨"29.244", "8.2.141"⟩, ⟨"29.244", "8.2.142"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.240"⟩]
  strength := .must
  actors := ["sender"]
  applies x := (x.wanted senderRows).isSome = true
  demands x := x.wanted senderRows = some x.done
  respected := ⟨.fillsTheMncWithOnes, [.twoDigitMnc], true⟩
  broken := ⟨.fillsTheMncWithOnes, [.twoDigitMnc], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendersWriteElementsAsTold.watch : Watch sendersWriteElementsAsTold where read := observe (elementsTreated (deedsOf senderRows))

/-! ## Causes -/

def causeRows : List TreatmentRow := [
  (.givesCause 3, [.partialPsucc], true), (.givesCause 3, [.partialPapfd], true),
  (.givesCause 64, [.noSpecificReason], true),
  (.givesCause 67, [.conditionalMissing], true),
  (.givesCause 69, [.mandatoryIncorrect], true),
  (.givesCause 70, [.unknownForwardingPolicy], true),
  (.givesCause 71, [.incompatibleFteidOption], true),
  (.givesCause 72, [.noAssociation], true),
  (.givesCause 73, [.ruleNotApplied], true),
  (.givesCause 74, [.congestion], true),
  (.givesCause 75, [.noResources], true),
  (.givesCause 76, [.unsupportedRequest], true),
  (.givesCause 77, [.systemError], true),
  (.givesCause 82, [.l2tpTunnelFailure], true),
  (.givesCause 83, [.l2tpSessionFailure], true),
  (.givesCause 87, [.tunnelAuthFailure], true),
  (.givesCause 88, [.sessionAuthFailure], true),
  (.givesCause 89, [.lnsUnreachable], true)]
/-- A response has the cause that its reason calls for: 3 for a partial acceptance with PSUCC or PAPFD on both sides; 64 when no other reason applies; 67, 69 for a conditional element missing or a mandatory one wrong;
70 for an unknown forwarding policy; 71 for an F-TEID allocated in a way that clashes with the PDRs already created, without the Restoration Indication; 72 for a message without association, other than an Association Setup Request or a Heartbeat Request;
73 for a rule that could not be stored and applied; 74 in congestion; 75 when resources are missing for a while; 76 for a feature or service not supported; 77 for a system error;
82, 83, 87, 88, 89 for the failures of L2TP tunnels and sessions. -/
abbrev causesFollowTheirReason : Rule (ElementTreated (deedsOf causeRows)) where
  sources := [⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := (x.wanted causeRows).isSome = true
  demands x := x.wanted causeRows = some x.done
  respected := ⟨.givesCause 70, [.unknownForwardingPolicy], true⟩
  broken := ⟨.givesCause 70, [.unknownForwardingPolicy], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causesFollowTheirReason.watch : Watch causesFollowTheirReason where read := observe (elementsTreated (deedsOf causeRows))

/-! ## What is advised -/

def adviceRows : List TreatmentRow := [
  (.ordersAsTheTables, [], true), (.supportsPdiOptimisation, [], true)]
/-- A sender should put the elements in the order of their table; both functions should support the PDI optimisation. -/
abbrev elementsShouldBeHandledAsAdvised : Rule (ElementTreated (deedsOf adviceRows)) where
  sources := [⟨"29.244", "8.1.2"⟩, ⟨"29.244", "8.2.25"⟩]
  strength := .should
  actors := ["sender", "CP function", "UP function"]
  applies x := (x.wanted adviceRows).isSome = true
  demands x := x.wanted adviceRows = some x.done
  respected := ⟨.ordersAsTheTables, [], true⟩
  broken := ⟨.ordersAsTheTables, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsShouldBeHandledAsAdvised.watch : Watch elementsShouldBeHandledAsAdvised where read := observe (elementsTreated (deedsOf adviceRows))

def cpAdviceRows : List TreatmentRow := [
  (.buffersInTheUp, [], true), (.overlapsRtpInstances, [], false), (.usesTheSeparateRoamingValue, [.roamingSplitWanted], true)]
/-- The CP function should rather have downlink data buffered in the UP function; the instances of (S)RTP Multiplexed Media Identification Information that it puts in one SDF Filter should not overlap;
when roaming and non-roaming traffic are told apart, it should keep the interface types S5/S8-U, Gn/Gp-U and N9 for the non-roaming side and use S8-U, Gp-U and N9 for roaming for the other. -/
abbrev cpShouldWriteElementsAsAdvised : Rule (ElementTreated (deedsOf cpAdviceRows)) where
  sources := [⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.118"⟩]
  strength := .should
  actors := ["CP function", "SMF"]
  applies x := (x.wanted cpAdviceRows).isSome = true
  demands x := x.wanted cpAdviceRows = some x.done
  respected := ⟨.buffersInTheUp, [], true⟩
  broken := ⟨.buffersInTheUp, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpShouldWriteElementsAsAdvised.watch : Watch cpShouldWriteElementsAsAdvised where read := observe (elementsTreated (deedsOf cpAdviceRows))

def upAdviceRows : List TreatmentRow := [
  (.givesCause 86, [.restorationResourceMissing], true), (.givesCause 86, [.mbsRestorationResourceMissing], true), (.includesBothAddressFamilies, [.mpquicE], true),
  (.usesAuthenticatedStamp, [.intpSet], true), (.usesASecureTransport, [.conpSet], true)]
/-- A UP function or an MB-UPF that cannot restore a session because the resource given is not available should answer with cause 86;
the UPF should give both proxy or link-specific address families for MPQUIC-E, and should use authenticated STAMP with INTP and a secure transport with CONP. -/
abbrev upShouldHandleElementsAsAdvised : Rule (ElementTreated (deedsOf upAdviceRows)) where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.273"⟩]
  strength := .should
  actors := ["UP function", "UPF", "MB-UPF"]
  applies x := (x.wanted upAdviceRows).isSome = true
  demands x := x.wanted upAdviceRows = some x.done
  respected := ⟨.givesCause 86, [.restorationResourceMissing], true⟩
  broken := ⟨.givesCause 86, [.restorationResourceMissing], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upShouldHandleElementsAsAdvised.watch : Watch upShouldHandleElementsAsAdvised where read := observe (elementsTreated (deedsOf upAdviceRows))

/-! ## What is allowed -/

def permissionRows : List TreatmentRow := [
  (.buffersInTheCp, [.cpBufferingWanted], true), (.usesAFilterOfThisKind, [.fiveTuplePattern], true), (.usesAFilterOfThisKind, [.destinationWithSpi], true),
  (.usesAFilterOfThisKind, [.destinationWithFlowLabel], true), (.usesAFilterOfThisKind, [.deeperInspection], true), (.usesAFilterOfThisKind, [.multiplexedMedia], true),
  (.splitsRtpAndRtcpByPrecedence, [.differentQosForRtpAndRtcp], true), (.givesCause 78, [.otherSmfWanted], true), (.usesThisValue, [.nonIpSgiTunnelling], true),
  (.usesThisValue, [.ethernetSessionOverN6], true), (.usesThisValue, [.n6RoutingGiven], true), (.asksToModifyTheContainer, [.mbsDataOverN19mb], true),
  (.encodesAsAnNfInstanceId, [], true), (.setsUmn6rs, [.uplinkFar], true), (.setsPduSetFlags, [.pduSetMarkingExtension], true),
  (.provisionsDeepInspection, [.dpidAnnounced], true)]
/-- Downlink data may be buffered in the CP function, for example for UEs that save power; an SDF Filter may be a pattern on the 5 tuple, a destination with the SPI or the flow label, a deeper inspection predefined in the PGW-U, or match multiplexed media;
the SMF may give RTP and RTCP of one source to PDRs of different precedence when they need different QoS, and may name another SMF to ask with cause 78;
the values of the Outer Header Creation and Removal for UDP/IP, IP and VLAN tags may be used for non-IP SGi tunnelling, Ethernet sessions over N6 and N6 routing; the PSA UPF may be asked to change the PDU Session Container that it keeps;
a Group Id may be written as an NF Instance ID; UMN6RS may be set in an uplink FAR, PSSAI and NPDSI for the PDU Set marking extension; the SMF may provision deep packet inspection with a UPF that announced DPID. -/
abbrev elementsMayBeHandledSo : Rule (ElementTreated (deedsOf permissionRows)) where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.198"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.250"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := (x.wanted permissionRows).isSome = true
  demands x := x.wanted permissionRows = some x.done
  respected := ⟨.buffersInTheCp, [.cpBufferingWanted], true⟩
  broken := ⟨.buffersInTheCp, [.cpBufferingWanted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsMayBeHandledSo.watch : Watch elementsMayBeHandledSo where read := observe (elementsTreated (deedsOf permissionRows))

def upPermissionRows : List TreatmentRow := [
  (.givesCause 75, [.ruleLacksResources], true), (.givesCause 79, [.addressesOccupied], true), (.givesCause 80, [.unknownPredefinedRule], true),
  (.givesCause 81, [.unknownApplicationId], true), (.givesCause 84, [.l2tpTunnelReleased], true), (.givesCause 85, [.l2tpSessionReleased], true),
  (.givesCause 90, [.pfdSyntaxError], true), (.givesCause 91, [.pfdSemanticError], true), (.givesCause 92, [.pfdApplicationUnknown], true),
  (.usesUnauthenticatedStamp, [.intpUnset], true)]
/-- The UP function may name, by causes 75, 79 to 81, 84, 85 and 90 to 92, a rule without resources, addresses all taken, an unknown predefined rule or Application ID, a released L2TP tunnel or session, PFD contents with errors or an unknown Application ID;
without INTP the UPF may use unauthenticated STAMP. -/
abbrev upMayHandleElementsSo : Rule (ElementTreated (deedsOf upPermissionRows)) where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.273"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies x := (x.wanted upPermissionRows).isSome = true
  demands x := x.wanted upPermissionRows = some x.done
  respected := ⟨.givesCause 75, [.ruleLacksResources], true⟩
  broken := ⟨.givesCause 75, [.ruleLacksResources], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upMayHandleElementsSo.watch : Watch upMayHandleElementsSo where read := observe (elementsTreated (deedsOf upPermissionRows))

def numberPermissionRows : List TreatmentRow := [
  (.usesTheRouterId, [.withoutTsn], true), (.refersToAPtpPort, [.bridgeInfoAsked], true)]
/-- Without TSN a user plane node ID may be a router ID; for TSN a port number may be of a PTP port. The clauses do not say of which function: the elements go both ways. -/
abbrev nodeAndPortNumbersMayBeSo : Rule (ElementTreated (deedsOf numberPermissionRows)) where
  sources := [⟨"29.244", "8.2.141"⟩, ⟨"29.244", "8.2.142"⟩, ⟨"29.244", "8.2.143"⟩]
  strength := .may
  actors := ["CP function", "SMF", "UP function", "UPF"]
  applies x := (x.wanted numberPermissionRows).isSome = true
  demands x := x.wanted numberPermissionRows = some x.done
  respected := ⟨.usesTheRouterId, [.withoutTsn], true⟩
  broken := ⟨.usesTheRouterId, [.withoutTsn], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nodeAndPortNumbersMayBeSo.watch : Watch nodeAndPortNumbersMayBeSo where read := observe (elementsTreated (deedsOf numberPermissionRows))

end FiveG.Pfcp
