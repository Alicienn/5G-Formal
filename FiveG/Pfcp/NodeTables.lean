import FiveG.Pfcp.Network

/-! The information elements of the PFCP node related messages, and of the grouped elements in them: the tables of 29.244 7.4, with those of the Load Control Information and the Overload Control Information (7.5.3.3, 7.5.3.4) that 6.2.3 and 6.2.4 speak of. The tables of the session related messages (7.5) are in the files `SessionTables*.lean`, in the same form; `SessionTables.lean` gathers them all in `Container.rows`. The rules over all these tables are in `NodeElements.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-- What the condition of a table speaks of. `sentBy`: this function sends the message. `senderSupportsAFeature`: it supports at least one feature of those that its Features IE can say. `cpAnnounces`, `upAnnounces`: that function announced the feature, in this message or before. `partiallyAccepted`, `rejected`, `rejectedForMissingOrFaultyElement`: what the Cause of the message says.
`flag type bit`: beside it, the first octet of the element of this type has this bit at 1. `without type`: there is no element of this type beside it. `told`: a fact.
Added for the session related messages: `holds what`: the sender said, by the act `circumstance`, that the case written in `what` is true; `causeIs n`: the Cause of the message has this value; `alongside type`: there is an element of this type beside it; `within kind`: the message is of this kind; `asked type`: the request that the message answers has an element of this type at its own level; `someBitSet type`: beside it, the element of this type has at least one bit at 1; `flagAt type octet bit`: as `flag`, in another octet of the element; `notHolds what`: the sender said that this case is not true; `several type`: the message has at least two elements of this type at its own level; `valueIs type value`: beside it, the element of this type has this value in the four low bits of its first octet, as an interface, a steering mode or a steering functionality has it; `unless c`: the condition `c` is not met; `changes`: in an update, the element changes what the UP function holds; the rules of `SessionProcedures.lean` judge it, `modificationBringsWhatIsWanted` and `updatesHaveOnlyChanges`, so it is not judged here.
From: 29.244 7.2.3.2 -/
inductive Condition where
  | sentBy (side : Side)
  | senderSupportsAFeature
  | cpAnnounces (f : CpFeature)
  | upAnnounces (f : UpFeature)
  | partiallyAccepted
  | rejected
  | rejectedForMissingOrFaultyElement
  | flag (type bit : Nat)
  | without (type : Nat)
  | told (f : Fact)
  | holds (what : String)
  | causeIs (n : Nat)
  | alongside (type : Nat)
  | within (kind : MessageKind)
  | asked (type : Nat)
  | someBitSet (type : Nat)
  | flagAt (type octet bit : Nat)
  | notHolds (what : String)
  | several (type : Nat)
  | valueIs (type value : Nat)
  | unless (c : Condition)
  | changes
deriving DecidableEq

/-- What a table asks for one element: `mandatory`: it shall be there; `conditional`: it shall be there if the condition is met; `recommended`: it should then be there; `optional`: it may be there, if there is a condition only when it is met.
From: 29.244 7.2.3.2
Also: presence requirement -/
inductive Need where
  | mandatory
  | conditional
  | recommended
  | optional
deriving DecidableEq

/-- One row of a table. `on`: the reference points with an X. `several`: several elements of this type may be present. `when`: the condition: at least one item of each list. `only`: written in the same way, when the text leaves no other occasion for the element. `nodeType`: for an FQ-CSID, the Node Type that tells its row from the others. `says`: what the element says.
Added for the session related messages: `least`: how many elements of this type a mandatory or conditional row asks for; `most`: when several may be there, how many at most, `none` when the table sets no bound; `severalWhen`: written as `when`, the condition under which several may be there, `[]` when there is none.
From: 29.244 7.4.1
Differs: FiveG.Ngap.IeRow, a row of the tables of NGAP -/
structure ElementRow where
  name : String
  type : Nat
  need : Need
  on : List Interface
  several : Bool := false
  when : List (List Condition) := []
  only : List (List Condition) := []
  nodeType : Option Nat := none
  says : String
  least : Nat := 1
  most : Option Nat := none
  severalWhen : List (List Condition) := []
deriving DecidableEq

/-- What a table describes: a message, or a grouped element, by its IE type. `groupOf kind type`: the grouped element when it is at the level of a message of this kind, and `groupIn outer type` when it is inside the grouped element of type `outer`, for the few grouped elements whose table depends on where they are.
From: 29.244 7.4.1, 29.244 7.2.3.3, 29.244 7.5.1 -/
inductive Container where
  | message (kind : MessageKind)
  | group (type : Nat)
  | groupOf (kind : MessageKind) (type : Nat)
  | groupIn (outer type : Nat)
deriving DecidableEq

def allInterfaces : List Interface := [.sxa, .sxb, .sxc, .n4, .n4mb]

/-- The rows of each table of the node related messages. -/
def Container.nodeRows : Container → List ElementRow
  -- 7.4.2.1
  | .message .heartbeatRequest => [
    { name := "Recovery Time Stamp", type := 96, need := .mandatory, on := allInterfaces,
      says := "the time when the PFCP entity was started" },
    { name := "Source IP Address", type := 192, need := .optional, on := allInterfaces, when := [[.told .natDeployed]], only := [[.told .natDeployed]],
      says := "the source IP address of the message, for a network with address translation" }]
  -- 7.4.2.2
  | .message .heartbeatResponse => [
    { name := "Recovery Time Stamp", type := 96, need := .mandatory, on := allInterfaces,
      says := "the time when the PFCP entity was started" }]
  -- 7.4.3.1
  | .message .pfdManagementRequest => [
    { name := "Application ID's PFDs", type := 58, need := .optional, on := [.sxb, .sxc, .n4], several := true,
      says := "an Application Identifier and the PFDs to provision for it in the UP function" },
    { name := "Node ID", type := 60, need := .optional, on := [.sxb, .sxc, .n4],
      says := "the unique identifier of the sending node" }]
  -- 7.4.3.2
  | .message .pfdManagementResponse => [
    { name := "Cause", type := 19, need := .mandatory, on := [.sxb, .sxc, .n4],
      says := "whether the request is accepted, partially accepted or rejected" },
    { name := "Offending IE", type := 40, need := .conditional, on := [.sxb, .sxc, .n4], when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
      says := "an IE that is missing or faulty" },
    { name := "Node ID", type := 60, need := .optional, on := [.sxb, .sxc, .n4],
      says := "the unique identifier of the sending node" },
    { name := "PFD Partial Failure Information", type := 397, need := .conditional, on := [.sxb, .sxc, .n4], several := true, when := [[.partiallyAccepted]], only := [[.partiallyAccepted]],
      says := "the failure to provision the PFDs of one Application ID" }]
  -- 7.4.4.1.1
  | .message .associationSetupRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Recovery Time Stamp", type := 96, need := .mandatory, on := allInterfaces,
      says := "the time when the CP or UP function was started" },
    { name := "UP Function Features", type := 43, need := .conditional, on := allInterfaces, when := [[.sentBy .up], [.senderSupportsAFeature]], only := [[.sentBy .up]],
      says := "the features that the UP function supports" },
    { name := "CP Function Features", type := 89, need := .conditional, on := allInterfaces, when := [[.sentBy .cp], [.senderSupportsAFeature]], only := [[.sentBy .cp]],
      says := "the features that the CP function supports" },
    { name := "Alternative SMF IP Address", type := 178, need := .optional, on := [.n4, .n4mb], several := true, when := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]], only := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]],
      says := "an IPv4 or IPv6 address, or both, of an alternative SMF or an alternative PFCP entity of the same SMF with the SSET feature, or an alternative PFCP entity of the same SMF with the MPAS feature" },
    { name := "SMF Set ID", type := 180, need := .conditional, on := [.n4, .n4mb], when := [[.sentBy .cp], [.cpAnnounces .smfSetAssociations]], only := [[.sentBy .cp]],
      says := "an FQDN that represents the SMF set to which the SMF belongs" },
    { name := "PFCP Session Retention Information", type := 183, need := .optional, on := allInterfaces, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "which PFCP sessions the UP function is to keep, if it has an association for the same Node ID" },
    { name := "UE IP address Pool Information", type := 233, need := .optional, on := [.sxb, .n4], several := true, when := [[.sentBy .up], [.told .poolsConfigured]], only := [[.sentBy .up], [.told .poolsConfigured]],
      says := "UE IP address pools configured in the UP function" },
    { name := "GTP-U Path QoS Control Information", type := 238, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "GTP-U paths on which the UPF is to monitor the QoS" },
    { name := "Clock Drift Control Information", type := 203, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "time domains for which the UPF is to report clock drift between the external time and the 5GS time" },
    { name := "UPF Instance ID", type := 253, need := .conditional, on := [.n4, .n4mb], when := [[.sentBy .up], [.told .instanceIdAvailable]], only := [[.sentBy .up]],
      says := "the NF Instance ID of the UPF" },
    { name := "PFCPASReq-Flags", type := 259, need := .conditional, on := [.n4], when := [[.sentBy .up], [.told .ipups]],
      says := "the flags of the request" },
    { name := "N6 Delay Measurement Control Information", type := 355, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "measurement endpoints to which the UPF is to measure the N6 delay" },
    { name := "N6 Delay Measurement Protocols", type := 354, need := .recommended, on := [.n4], when := [[.sentBy .up], [.upAnnounces .n6DelayMeasurement]], only := [[.sentBy .up]],
      says := "the N6 delay measurement protocols that the UPF supports" },
    { name := "Operator Configurable UPF Capability", type := 359, need := .optional, on := [.n4], several := true, when := [[.sentBy .up], [.told .operatorCapabilities]], only := [[.sentBy .up], [.told .operatorCapabilities]],
      says := "an Operator Configurable UPF Capability that the UP function supports" },
    { name := "Packet Inspection functionality", type := 360, need := .optional, on := [.n4], when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the packet inspection capabilities that the UP function supports" }]
  -- 7.4.4.2
  | .message .associationSetupResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
      says := "whether the request is accepted or rejected" },
    { name := "Recovery Time Stamp", type := 96, need := .mandatory, on := allInterfaces,
      says := "the time when the CP or UP function was started" },
    { name := "UP Function Features", type := 43, need := .conditional, on := allInterfaces, when := [[.sentBy .up], [.senderSupportsAFeature]], only := [[.sentBy .up]],
      says := "the features that the UP function supports" },
    { name := "CP Function Features", type := 89, need := .conditional, on := allInterfaces, when := [[.sentBy .cp], [.senderSupportsAFeature]], only := [[.sentBy .cp]],
      says := "the features that the CP function supports" },
    { name := "Alternative SMF IP Address", type := 178, need := .optional, on := [.n4, .n4mb], several := true, when := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]], only := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]],
      says := "an IPv4 or IPv6 address, or both, of an alternative SMF or an alternative PFCP entity of the same SMF with the SSET feature, or an alternative PFCP entity of the same SMF with the MPAS feature" },
    { name := "SMF Set ID", type := 180, need := .conditional, on := [.n4, .n4mb], when := [[.sentBy .cp], [.cpAnnounces .smfSetAssociations]], only := [[.sentBy .cp]],
      says := "an FQDN that represents the SMF set to which the SMF belongs" },
    { name := "PFCPASRsp-Flags", type := 184, need := .conditional, on := allInterfaces, when := [[.sentBy .up], [.told .sessionsRetained, .told .ipups]],
      says := "the flags of the response" },
    { name := "Clock Drift Control Information", type := 203, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "time domains for which the UPF is to report clock drift between the external time and the 5GS time" },
    { name := "UE IP address Pool Information", type := 233, need := .optional, on := [.sxb, .n4], several := true, when := [[.sentBy .up], [.told .poolsConfigured]], only := [[.sentBy .up], [.told .poolsConfigured]],
      says := "UE IP address pools configured in the UP function" },
    { name := "GTP-U Path QoS Control Information", type := 238, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "GTP-U paths on which the UPF is to monitor the QoS" },
    { name := "UPF Instance ID", type := 253, need := .conditional, on := [.n4, .n4mb], when := [[.sentBy .up], [.told .instanceIdAvailable]], only := [[.sentBy .up]],
      says := "the NF Instance ID of the UPF" },
    { name := "N6 Delay Measurement Control Information", type := 355, need := .optional, on := [.n4], several := true, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "measurement endpoints to which the UPF is to measure the N6 delay" },
    { name := "N6 Delay Measurement Protocols", type := 354, need := .recommended, on := [.n4], when := [[.sentBy .up], [.upAnnounces .n6DelayMeasurement]], only := [[.sentBy .up]],
      says := "the N6 delay measurement protocols that the UPF supports" },
    { name := "Operator Configurable UPF Capability", type := 359, need := .optional, on := [.n4], several := true, when := [[.sentBy .up], [.told .operatorCapabilities]], only := [[.sentBy .up], [.told .operatorCapabilities]],
      says := "an Operator Configurable UPF Capability that the UP function supports" },
    { name := "Packet Inspection functionality", type := 360, need := .optional, on := [.n4], when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the packet inspection capabilities that the UP function supports" }]
  -- 7.4.4.3
  | .message .associationUpdateRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "UP Function Features", type := 43, need := .optional, on := allInterfaces, when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the features that the UP function supports" },
    { name := "CP Function Features", type := 89, need := .optional, on := allInterfaces, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "the features that the CP function supports" },
    { name := "PFCP Association Release Request", type := 111, need := .conditional, on := allInterfaces, when := [[.sentBy .up], [.told .releaseWanted]], only := [[.sentBy .up]],
      says := "that the UP function requests the release of the association, or has sent all the non-zero usage reports" },
    { name := "Graceful Release Period", type := 112, need := .conditional, on := allInterfaces, when := [[.sentBy .up], [.told .gracefulReleaseWanted]], only := [[.sentBy .up]],
      says := "the time for a graceful release" },
    { name := "PFCPAUReq-Flags", type := 162, need := .conditional, on := [.sxa, .sxb, .sxc, .n4], when := [[.told .preparesRelease]],
      says := "the flags of the request" },
    { name := "Alternative SMF IP Address", type := 178, need := .optional, on := [.n4, .n4mb], several := true, when := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]], only := [[.sentBy .cp], [.cpAnnounces .smfSetSessions, .cpAnnounces .smfSetAssociations]],
      says := "an IPv4 or IPv6 address, or both, of an alternative SMF or an alternative PFCP entity of the same SMF with the SSET feature, or an alternative PFCP entity of the same SMF with the MPAS feature" },
    { name := "SMF Set ID", type := 180, need := .optional, on := [.n4, .n4mb], when := [[.sentBy .cp], [.cpAnnounces .smfSetAssociations], [.told .smfSetNameChanged]], only := [[.sentBy .cp]],
      says := "an FQDN that represents the SMF set to which the SMF belongs" },
    { name := "Clock Drift Control Information", type := 203, need := .conditional, on := [.n4], several := true, when := [[.sentBy .cp], [.told .clockDriftToModify]], only := [[.sentBy .cp]],
      says := "what the UPF is to report from now on on clock drift; with a null length, nothing" },
    { name := "UE IP address Pool Information", type := 233, need := .optional, on := [.sxb, .n4], several := true, when := [[.sentBy .up], [.told .poolsConfigured]], only := [[.sentBy .up], [.told .poolsConfigured]],
      says := "UE IP address pools configured in the UP function" },
    { name := "GTP-U Path QoS Control Information", type := 238, need := .conditional, on := [.n4], several := true, when := [[.sentBy .cp], [.told .pathQosToModify]], only := [[.sentBy .cp]],
      says := "the GTP-U paths on which the UPF is to monitor the QoS from now on; with a null length, none" },
    { name := "UE IP Address Usage Information", type := 267, need := .optional, on := [.sxb, .n4], several := true, when := [[.sentBy .up], [.cpAnnounces .addressUsageReporting], [.told .usageReportingSupported]], only := [[.sentBy .up], [.cpAnnounces .addressUsageReporting], [.told .usageReportingSupported]],
      says := "the usage of UE IP addresses, one IE for each pool or network instance" },
    { name := "N6 Delay Measurement Control Information", type := 355, need := .conditional, on := [.n4], several := true, when := [[.sentBy .cp], [.told .n6ControlToModify]], only := [[.sentBy .cp]],
      says := "an N6 delay measurement to start, modify or stop; with a null length, all are to stop" },
    { name := "N6 Delay Measurement Protocols", type := 354, need := .recommended, on := [.n4], when := [[.sentBy .up], [.told .n6ProtocolsChanged]], only := [[.sentBy .up]],
      says := "the N6 delay measurement protocols that the UPF supports" },
    { name := "Operator Configurable UPF Capability", type := 359, need := .conditional, on := [.n4], several := true, when := [[.sentBy .up], [.told .operatorCapabilitiesChanged]], only := [[.sentBy .up]],
      says := "an Operator Configurable UPF Capability that the UP function supports" },
    { name := "Packet Inspection functionality", type := 360, need := .optional, on := [.n4], when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the packet inspection capabilities that the UP function supports" }]
  -- 7.4.4.4
  | .message .associationUpdateResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
      says := "whether the request is accepted or rejected" },
    { name := "UP Function Features", type := 43, need := .optional, on := allInterfaces, when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the features that the UP function supports" },
    { name := "CP Function Features", type := 89, need := .optional, on := allInterfaces, when := [[.sentBy .cp]], only := [[.sentBy .cp]],
      says := "the features that the CP function supports" },
    { name := "UE IP Address Usage Information", type := 267, need := .optional, on := [.sxb, .n4], several := true, when := [[.sentBy .up], [.cpAnnounces .addressUsageReporting], [.told .usageReportingSupported]], only := [[.sentBy .up], [.cpAnnounces .addressUsageReporting], [.told .usageReportingSupported]],
      says := "the usage of UE IP addresses, one IE for each pool or network instance" },
    { name := "N6 Delay Measurement Protocols", type := 354, need := .optional, on := [.n4], when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the N6 delay measurement protocols that the UPF supports" },
    { name := "Operator Configurable UPF Capability", type := 359, need := .conditional, on := [.n4], several := true, when := [[.sentBy .up], [.told .operatorCapabilitiesChanged]], only := [[.sentBy .up]],
      says := "an Operator Configurable UPF Capability that the UP function supports" },
    { name := "Packet Inspection functionality", type := 360, need := .optional, on := [.n4], when := [[.sentBy .up]], only := [[.sentBy .up]],
      says := "the packet inspection capabilities that the UP function supports" }]
  -- 7.4.4.5
  | .message .associationReleaseRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" }]
  -- 7.4.4.6
  | .message .associationReleaseResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
      says := "whether the request is accepted or rejected" }]
  -- 7.4.5.1.1
  | .message .nodeReportRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Node Report Type", type := 101, need := .mandatory, on := allInterfaces,
      says := "the type of the report" },
    { name := "Vendor-Specific Node Report Type", type := 320, need := .conditional, on := allInterfaces, when := [[.flag 101 6]], only := [[.flag 101 6]],
      says := "the type of the vendor-specific report" },
    { name := "User Plane Path Failure Report", type := 102, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], when := [[.flag 101 1]], only := [[.flag 101 1]],
      says := "the user plane paths that failed" },
    { name := "User Plane Path Recovery Report", type := 187, need := .conditional, on := [.sxa, .sxb, .n4, .n4mb], when := [[.flag 101 2]], only := [[.flag 101 2]],
      says := "the user plane paths that recovered" },
    { name := "Clock Drift Report", type := 205, need := .conditional, on := [.n4], several := true, when := [[.flag 101 3]], only := [[.flag 101 3]],
      says := "the clock drift of one Time Domain Number" },
    { name := "GTP-U Path QoS Report", type := 239, need := .conditional, on := [.n4], several := true, when := [[.flag 101 4]], only := [[.flag 101 4]],
      says := "the QoS towards one remote GTP-U peer" },
    { name := "Peer UP Restart Report", type := 315, need := .conditional, on := [.sxa, .sxb, .n4], when := [[.flag 101 5]], only := [[.flag 101 5]],
      says := "the peer GTP-U entities that restarted" },
    { name := "N6 Delay Measurement Report", type := 356, need := .conditional, on := [.n4], several := true, when := [[.flag 101 7]], only := [[.flag 101 7]],
      says := "the N6 delay to one measurement endpoint" }]
  -- 7.4.5.2.1
  | .message .nodeReportResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := allInterfaces,
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := allInterfaces,
      says := "whether the request is accepted or rejected" },
    { name := "Offending IE", type := 40, need := .conditional, on := allInterfaces, when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
      says := "an IE that is missing or faulty" }]
  -- 7.4.6.1
  | .message .sessionSetDeletionRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := [.sxa, .sxb, .n4],
      says := "the unique identifier of the sending node" },
    { name := "SGW-C FQ-CSID", type := 65, need := .conditional, on := [.sxa, .sxb], when := [[.told .csidOfSgwC]], nodeType := some 1,
      says := "the FQ-CSID of the SGW-C" },
    { name := "PGW-C/SMF FQ-CSID", type := 65, need := .conditional, on := [.sxa, .sxb, .n4], when := [[.told .csidOfSmf]], nodeType := some 2,
      says := "the FQ-CSID of the PGW-C/SMF" },
    { name := "PGW-U/SGW-U/UPF FQ-CSID", type := 65, need := .conditional, on := [.sxa, .sxb, .n4], when := [[.told .csidOfUpf]], nodeType := some 5,
      says := "the FQ-CSID of the PGW-U/SGW-U/UPF" },
    { name := "TWAN FQ-CSID", type := 65, need := .conditional, on := [.sxb], when := [[.told .csidOfTwan]], nodeType := some 4,
      says := "the FQ-CSID of the TWAN" },
    { name := "ePDG FQ-CSID", type := 65, need := .conditional, on := [.sxb], when := [[.told .csidOfEpdg]], nodeType := some 3,
      says := "the FQ-CSID of the ePDG" },
    { name := "MME FQ-CSID", type := 65, need := .conditional, on := [.sxa, .sxb], when := [[.told .csidOfMme]], nodeType := some 0,
      says := "the FQ-CSID of the MME" }]
  -- 7.4.6.2
  | .message .sessionSetDeletionResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := [.sxa, .sxb, .n4],
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := [.sxa, .sxb, .n4],
      says := "whether the request is accepted or rejected" },
    { name := "Offending IE", type := 40, need := .conditional, on := [.sxa, .sxb, .n4], when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
      says := "an IE that is missing or faulty" }]
  -- 7.4.7.1
  | .message .sessionSetModificationRequest => [
    { name := "Node ID", type := 60, need := .mandatory, on := [.sxb, .n4],
      says := "the unique identifier of the sending node" },
    { name := "PFCP Session Change Info", type := 290, need := .mandatory, on := [.sxb, .n4], several := true,
      says := "the PFCP sessions, by FQ-CSID, Group Id or CP IP address, whose further reports go to an alternative address" }]
  -- 7.4.7.2
  | .message .sessionSetModificationResponse => [
    { name := "Node ID", type := 60, need := .mandatory, on := [.sxb, .n4],
      says := "the unique identifier of the sending node" },
    { name := "Cause", type := 19, need := .mandatory, on := [.sxb, .n4],
      says := "whether the request is accepted or rejected" },
    { name := "Offending IE", type := 40, need := .conditional, on := [.sxb, .n4], when := [[.rejectedForMissingOrFaultyElement]], only := [[.rejected]],
      says := "an IE that is missing or faulty" }]
  -- 7.4.3.1
  | .group 58 => [
    { name := "Application ID", type := 24, need := .mandatory, on := [.sxb, .sxc, .n4],
      says := "the Application ID for which PFDs are provisioned" },
    { name := "PFD context", type := 59, need := .conditional, on := [.sxb, .sxc, .n4], several := true, when := [[.told .pfdToProvision]],
      says := "one PFD to provision in the UP function" }]
  -- 7.4.3.1
  | .group 59 => [
    { name := "PFD Contents", type := 61, need := .mandatory, on := [.sxb, .sxc, .n4], several := true,
      says := "the PFD to provision" }]
  -- 7.4.3.2
  | .group 397 => [
    { name := "Application ID", type := 24, need := .mandatory, on := [.sxb, .sxc, .n4],
      says := "the Application ID whose PFDs failed" },
    { name := "Failure Cause", type := 19, need := .mandatory, on := [.sxb, .sxc, .n4],
      says := "why these PFDs could not be installed" }]
  -- 7.4.4.1.1
  | .group 183 => [
    { name := "CP PFCP Entity IP Address", type := 185, need := .optional, on := allInterfaces, several := true,
      says := "the IP address of a CP PFCP entity whose PFCP sessions are to be kept" }]
  -- 7.4.4.1.1
  | .group 233 => [
    { name := "UE IP address Pool Identity", type := 177, need := .mandatory, on := [.sxb, .n4], several := true,
      says := "the identity of a UE IP address pool" },
    { name := "Network Instance", type := 22, need := .optional, on := [.sxb, .n4],
      says := "the DNN or APN for which the pools are configured" },
    { name := "S-NSSAI", type := 257, need := .optional, on := [.n4], several := true,
      says := "an S-NSSAI for which the pools are configured" },
    { name := "IP version", type := 258, need := .optional, on := [.n4],
      says := "the IP version for which the pools are configured" }]
  -- 7.4.4.1.2
  | .group 203 => [
    { name := "Requested Clock Drift Information", type := 204, need := .mandatory, on := [.n4],
      says := "the clock drift information requested" },
    { name := "Time Domain Number", type := 206, need := .optional, on := [.n4], several := true, when := [[.without 321]], only := [[.without 321]],
      says := "an external time domain for which clock drift is requested" },
    { name := "Configured Time Domain", type := 321, need := .optional, on := [.n4], when := [[.without 206]], only := [[.without 206]],
      says := "that the request is for the external time domain configured to the NW-TT in the UPF" },
    { name := "Time Offset Threshold", type := 207, need := .conditional, on := [.n4], when := [[.flag 204 1]], only := [[.flag 204 1]],
      says := "the threshold to report the time offset" },
    { name := "Cumulative rateRatio Threshold", type := 208, need := .conditional, on := [.n4], when := [[.flag 204 2]], only := [[.flag 204 2]],
      says := "the threshold to report the cumulative rateRatio" }]
  -- 7.4.4.1.3
  | .group 238 => [
    { name := "Remote GTP-U Peer", type := 103, need := .optional, on := [.n4], several := true,
      says := "the IP address of the remote GTP-U peer to report on, and the network instance used towards it if available" },
    { name := "GTP-U Path Interface Type", type := 241, need := .optional, on := [.n4],
      says := "the interface type of the GTP-U paths to report on" },
    { name := "QoS Report Trigger", type := 237, need := .mandatory, on := [.n4],
      says := "what triggers the reports" },
    { name := "DSCP", type := 30, need := .conditional, on := [.n4], several := true, when := [[.told .dscpAvailable]],
      says := "a DSCP value with which the packet delay is measured" },
    { name := "Measurement Period", type := 64, need := .conditional, on := [.n4], when := [[.flag 237 1]], only := [[.flag 237 1]],
      says := "the time period of the reports" },
    { name := "Average Packet Delay Threshold", type := 234, need := .optional, on := [.n4], when := [[.flag 237 2]], only := [[.flag 237 2]],
      says := "the threshold for the average packet delay" },
    { name := "Minimum Packet Delay Threshold", type := 235, need := .optional, on := [.n4], when := [[.flag 237 2]], only := [[.flag 237 2]],
      says := "the threshold for the minimum packet delay" },
    { name := "Maximum Packet Delay Threshold", type := 236, need := .optional, on := [.n4], when := [[.flag 237 2]], only := [[.flag 237 2]],
      says := "the threshold for the maximum packet delay" },
    { name := "Minimum Waiting Time", type := 55, need := .optional, on := [.n4], when := [[.flag 237 2]], only := [[.flag 237 2]],
      says := "how long to wait at least between two reports on one type of measurement for the same remote GTP-U peer" }]
  -- 7.4.4.1.4
  | .group 355 => [
    { name := "N6 Delay Measurement Control Information ID", type := 377, need := .mandatory, on := [.n4],
      says := "a number that identifies this control information and no other" },
    { name := "Measurement Endpoint Address", type := 358, need := .mandatory, on := [.n4], several := true,
      says := "the IP address of a measurement endpoint" },
    { name := "Network Instance", type := 22, need := .mandatory, on := [.n4],
      says := "the Network Instance at the UPF used to reach the endpoints" },
    { name := "Measurement Protocols", type := 354, need := .mandatory, on := [.n4], several := true,
      says := "a measurement protocol that the endpoints support" },
    { name := "Protocol Specific Configuration Parameters", type := 378, need := .optional, on := [.n4],
      says := "configuration parameters of a measurement protocol" },
    { name := "Measurement Reporting Type", type := 375, need := .mandatory, on := [.n4],
      says := "the type of reporting requested: periodic, event triggered or immediate" },
    { name := "Measurement Period", type := 64, need := .conditional, on := [.n4], when := [[.flag 375 1]], only := [[.flag 375 1]],
      says := "the time period to generate the reports" },
    { name := "Average Packet Delay Threshold", type := 234, need := .optional, on := [.n4], when := [[.flag 375 2]], only := [[.flag 375 2]],
      says := "the threshold for the average packet delay" },
    { name := "Minimum Packet Delay Threshold", type := 235, need := .optional, on := [.n4], when := [[.flag 375 2]], only := [[.flag 375 2]],
      says := "the threshold for the minimum packet delay" },
    { name := "Maximum Packet Delay Threshold", type := 236, need := .optional, on := [.n4], when := [[.flag 375 2]], only := [[.flag 375 2]],
      says := "the threshold for the maximum packet delay" },
    { name := "Minimum Waiting Time", type := 55, need := .optional, on := [.n4], when := [[.flag 375 2]], only := [[.flag 375 2]],
      says := "how long to wait at least between two reports on one type of measurement for the same measurement endpoint" }]
  -- 7.4.4.1.4
  | .group 378 => [
    { name := "Measurement Protocol", type := 354, need := .mandatory, on := [.n4],
      says := "the protocol for which these parameters are" },
    { name := "Measurement EndPoint Port Number", type := 379, need := .optional, on := [.n4],
      says := "the port number to use for the protocol" },
    { name := "Security Mode (STAMP)", type := 390, need := .optional, on := [.n4], when := [[.flag 354 3]], only := [[.flag 354 3]],
      says := "whether the communication with the endpoint is protected in integrity, in confidentiality or both" },
    { name := "HMAC Key (STAMP)", type := 391, need := .optional, on := [.n4], when := [[.flag 354 3]], only := [[.flag 354 3]],
      says := "the HMAC key for the integrity protection" },
    { name := "Session Reflector Mode (STAMP)", type := 396, need := .optional, on := [.n4], when := [[.flag 354 3]], only := [[.flag 354 3]],
      says := "whether the endpoint is a stateless or a stateful Session Reflector" },
    { name := "Security Mode (OWAMP or TWAMP)", type := 392, need := .optional, on := [.n4], when := [[.flag 354 1, .flag 354 2]], only := [[.flag 354 1, .flag 354 2]],
      says := "the mode value requested to protect the communication" },
    { name := "Key ID and Shared Secret (OWAMP or TWAMP)", type := 393, need := .optional, on := [.n4], several := true, when := [[.flag 354 1, .flag 354 2]], only := [[.flag 354 1, .flag 354 2]],
      says := "a Key ID and its Shared Secret to protect the communication" }]
  -- 7.4.4.3.1
  | .group 267 => [
    { name := "UE IP Address Usage Sequence Number", type := 52, need := .mandatory, on := [.sxb, .n4],
      says := "the sequence number of this information" },
    { name := "UE IP Address Usage Metric", type := 53, need := .mandatory, on := [.sxb, .n4],
      says := "the ratio of occupied UE IP addresses for the Network Instance, and for the pool if one is given, in percent" },
    { name := "Validity Timer", type := 269, need := .mandatory, on := [.sxb, .n4],
      says := "how long the information is valid" },
    { name := "Number of UE IP Addresses", type := 268, need := .mandatory, on := [.sxb, .n4],
      says := "how many UE IP addresses are configured for the Network Instance, and for the pool if one is given" },
    { name := "Network Instance", type := 22, need := .mandatory, on := [.sxb, .n4],
      says := "the network instance concerned" },
    { name := "UE IP Address Pool Id", type := 177, need := .optional, on := [.sxb, .n4], when := [[.told .poolsConfigured]], only := [[.told .poolsConfigured]],
      says := "the identity of the pool concerned" },
    { name := "S-NSSAI", type := 257, need := .optional, on := [.sxb, .n4], when := [[.upAnnounces .perSliceResources]], only := [[.upAnnounces .perSliceResources]],
      says := "the S-NSSAI for which the usage is reported" }]
  -- 7.4.5.1.2
  | .group 102 => [
    { name := "Remote GTP-U Peer", type := 103, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      says := "the IP address of the remote GTP-U peer towards which a user plane path failure was detected" }]
  -- 7.4.5.1.3
  | .group 187 => [
    { name := "Remote GTP-U Peer", type := 103, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      says := "the IP address of the remote GTP-U peer towards which a failure was reported and the path has recovered in time" }]
  -- 7.4.5.1.4
  | .group 205 => [
    { name := "Time Domain Number", type := 206, need := .mandatory, on := [.n4],
      says := "the time domain of the measurements" },
    { name := "Time Offset Measurement", type := 209, need := .optional, on := [.n4],
      says := "the time offset measured" },
    { name := "Cumulative rateRatio Measurement", type := 210, need := .optional, on := [.n4],
      says := "the cumulative rateRatio measured" },
    { name := "Time Stamp", type := 156, need := .optional, on := [.n4],
      says := "when the collection of the information was generated" },
    { name := "Network Instance", type := 22, need := .conditional, on := [.n4], when := [[.told .networkInstanceAvailable]],
      says := "the Network Instance" },
    { name := "APN/DNN", type := 159, need := .conditional, on := [.n4], when := [[.told .dnnAvailable]],
      says := "the DNN" },
    { name := "S-NSSAI", type := 257, need := .conditional, on := [.n4], when := [[.told .snssaiAvailable]],
      says := "the S-NSSAI" }]
  -- 7.4.5.1.5
  | .group 239 => [
    { name := "Remote GTP-U Peer", type := 103, need := .mandatory, on := [.n4],
      says := "the IP address of the remote GTP-U peer reported on, and the network instance used towards it if available" },
    { name := "GTP-U Path Interface Type", type := 241, need := .conditional, on := [.n4], when := [[.told .interfaceTypeAvailable]],
      says := "the interface type of the path to this peer" },
    { name := "QoS Report Trigger", type := 237, need := .mandatory, on := [.n4],
      says := "the trigger of this report" },
    { name := "Time Stamp", type := 156, need := .mandatory, on := [.n4],
      says := "when the collection of the information was generated" },
    { name := "Start Time", type := 75, need := .optional, on := [.n4],
      says := "when the collection of the information was started" },
    { name := "QoS Information", type := 240, need := .mandatory, on := [.n4], several := true,
      says := "the QoS measured" }]
  -- 7.4.5.1.6
  | .group 240 => [
    { name := "Average Packet Delay", type := 234, need := .mandatory, on := [.n4],
      says := "the average packet delay of the path" },
    { name := "Minimum Packet Delay", type := 235, need := .conditional, on := [.n4], when := [[.told .minimumDelayAvailable]],
      says := "the minimum packet delay of the path" },
    { name := "Maximum Packet Delay", type := 236, need := .conditional, on := [.n4], when := [[.told .maximumDelayAvailable]],
      says := "the maximum packet delay of the path" },
    { name := "DSCP", type := 30, need := .conditional, on := [.n4], when := [[.told .dscpAvailable]],
      says := "the DSCP in the Echo messages that measured the delay" }]
  -- 7.4.5.1.7
  | .group 315 => [
    { name := "Remote GTP-U Peer", type := 103, need := .mandatory, on := [.sxa, .sxb, .n4, .n4mb], several := true,
      says := "the IP address of the remote GTP-U peer that has restarted" }]
  -- 7.4.5.1.8
  | .group 356 => [
    { name := "Measurement EndPoint Address", type := 358, need := .mandatory, on := [.n4],
      says := "the IP address of the endpoint reported on" },
    { name := "Network Instance", type := 22, need := .mandatory, on := [.n4],
      says := "the Network Instance at the UPF used to reach the endpoint" },
    { name := "Measurement Reporting Type", type := 375, need := .mandatory, on := [.n4],
      says := "the trigger of the report: periodic, event triggered or immediate" },
    { name := "Time Stamp", type := 156, need := .mandatory, on := [.n4],
      says := "when the collection of the information was generated" },
    { name := "Start Time", type := 75, need := .optional, on := [.n4],
      says := "when the collection of the information was started" },
    { name := "N6 Delay Measurement Information", type := 357, need := .conditional, on := [.n4], when := [[.told .n6DelaysReported]],
      says := "the N6 delay measured" },
    { name := "N6 Delay Measurement Failure Information", type := 376, need := .conditional, on := [.n4], when := [[.told .n6DelaysImpossible]],
      says := "the failure to measure" },
    { name := "Measurement EndPoint Port Number", type := 379, need := .optional, on := [.n4],
      says := "the port number of the endpoint" }]
  -- 7.4.7.1
  | .group 290 => [
    { name := "PGW-C/SMF FQ-CSID", type := 65, need := .optional, on := [.sxb, .n4], several := true,
      says := "an FQ-CSID of the PFCP sessions concerned" },
    { name := "Group Id", type := 291, need := .optional, on := [.sxb, .n4], several := true,
      says := "a Group Id of the PFCP sessions concerned" },
    { name := "CP IP Address", type := 292, need := .optional, on := [.sxb, .n4], several := true,
      says := "an IP address in the CP F-SEID of the PFCP sessions concerned" },
    { name := "Alternative SMF/PGW-C IP Address", type := 178, need := .mandatory, on := [.sxb, .n4],
      says := "the IPv4 or IPv6 address, or both, to which the UP function sends the subsequent PFCP Session Report Requests" }]
  -- 7.5.3.3
  | .group 51 => [
    { name := "Load Control Sequence Number", type := 52, need := .mandatory, on := allInterfaces,
      says := "the sequence number of this information" },
    { name := "Load Metric", type := 53, need := .mandatory, on := allInterfaces,
      says := "the current load level of the sender, in percent" }]
  -- 7.5.3.4
  | .group 54 => [
    { name := "Overload Control Sequence Number", type := 52, need := .mandatory, on := allInterfaces,
      says := "the sequence number of this information" },
    { name := "Overload Reduction Metric", type := 53, need := .mandatory, on := allInterfaces,
      says := "the reduction of traffic that the sender requests, in percent" },
    { name := "Period of Validity", type := 55, need := .mandatory, on := allInterfaces,
      says := "how long the overload condition is valid" },
    { name := "Overload Control Information Flags", type := 110, need := .conditional, on := allInterfaces, when := [[.told .overloadForNode]],
      says := "the flags of this information" }]
  | _ => []

end FiveG.Pfcp
