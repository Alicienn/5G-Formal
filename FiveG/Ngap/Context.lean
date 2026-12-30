import FiveG.Ngap.Nas

/-! What a node does because of a message about the UE context, or about its mobility, beyond storing and using IEs (38.413 8.3, 8.4). -/
namespace FiveG.Ngap

/-- What can be true when a node does something because of a message. The node supports the IE that the sentence is about; the UE Security Capabilities IE only contains the EIA0 or NIA0 algorithm for integrity, and the node allows it; the UE is configured with MR-DC; it is, and the PSCell information is available;
one or more IEs in the IE are "not authorized"; the node waits for the response of another class 1 procedure that it initiated; the message has neither the UE Radio Capability IE nor the UE Radio Capability ID IE;
the CONNECTION ESTABLISHMENT INDICATION answers a RAN CP RELOCATION INDICATION and has no DL CP Security Information IE, or the AMF could not authenticate the UE; the UE is in RRC_INACTIVE state; the PDU session or QoS flow is in one of the lists of those that failed to resume;
the PDU session was set up without splitting, and the request had Additional UL NG-U UP TNL Information; the INITIAL CONTEXT SETUP REQUEST had a NAS-PDU IE; the MDT Activation IE is not "Logged MDT only"; the Area Scope of MDT IE does not prevail over the PNI-NPN Area Scope of MDT IE (see `Circumstance`).
For the mobility of the UE (8.4): the handover is an intra-system one, or an inter-system one; the appropriate address space for direct data forwarding applies; the HANDOVER REQUEST has no No PDU Session Indication IE, or it has; the S-NSSAI is dedicated to the backhaul of a WAB-MT;
the only PDU Session ID in the list is 0, "No PDU session identity assigned" (TS 24.007), and the UE is a mobile IAB-MT, or, for a path switch, a mobile IAB-MT or an IAB-MT; MT communication handling is active for a PDU session of the UE;
the source NG-RAN node has sent a HANDOVER CANCEL for this preparation before the message came, or has not; the HANDOVER CANCEL ACKNOWLEDGE that it expects is missing; the target NG-RAN node uses Full Configuration, or no handover is prepared there for the UE; the context that the message refers to does not exist;
the PDU session has no valid GTP tunnel address pair, for downlink nor for uplink; QoS parameters that the message gives for the PDU session, or the QoS flow, could not be accepted.
`given`: any other `Condition`.
From: 38.413 8.3, 38.413 8.4, 38.413 8.5, 38.413 8.7 -/
inductive Occasion where
  | supported
  | nullIntegrityOnly
  | mrDc
  | pscellAvailable
  | notAuthorized
  | otherProcedureOngoing
  | noRadioCapability
  | authenticationFailed
  | rrcInactive
  | failedToResume
  | notSplit
  | nasIncluded
  | notLoggedMdtOnly
  | otherAreaScope
  | intraSystem
  | interSystem
  | addressSpaceApplies
  | sessionsToSetUp
  | noSessionIndicated
  | forWabMt
  | noSessionIdentity
  | mtHandlingActive
  | cancelled
  | notCancelled
  | acknowledgeMissing
  | fullConfiguration
  | noPreparedHandover
  | noContext
  | noValidTunnel
  | notAccepted
  | given (c : Condition)
deriving DecidableEq

/-- What a node does, or does not, because of a message that it received, or sent. `path`: the IE of the message that calls for it; empty if the message itself does. `value`: its value, for an IE that is a word. `holds`: what is true.
From: 38.413 8.3 -/
structure Doing where
  message : String
  path : List String
  value : Option String
  holds : List Occasion
  action : String
  done : Bool
deriving DecidableEq

/-- One case of a sentence "upon this message [with this IE, set to one of these values], the node shall do this", when all this is true.
From: 38.413 8.3 -/
structure ActionCase where
  message : String
  path : List String
  action : String
  when_ : List Occasion := []
  values : List String := []
deriving DecidableEq

def ActionCase.covers (c : ActionCase) (x : Doing) : Bool := c.message == x.message && c.path == x.path && c.action == x.action && (c.values.isEmpty || x.value.any c.values.contains) && c.when_.all x.holds.contains

/-- The name under which the support of what an action is about is said. -/
def actionSupport (path : List String) : String := match path.getLastD "" with
  | "" => "UE Radio Capability"
  | "MDT Activation" => "Trace Activation"
  | "Unavailable GUAMI List" => "Timer Approach for GUAMI Removal"
  | "Ranging and Sidelink Positioning Authorized" => "Ranging and Sidelink Positioning Service Information"
  | "PDU Session Resource Admitted List" => "No PDU Session Indication"
  | "PDU Session Resource List" | "PDU Session Resource to be Switched in Downlink List" | "PDU Session Resource Switched List" => "IAB-MT without PDU session"
  | x => x

/-- The class 1 procedures that an NG-RAN node initiates for a UE: the request and the messages that answer it. -/
def ranProcedures : List (String × List String) := [("HANDOVER REQUIRED", ["HANDOVER COMMAND", "HANDOVER PREPARATION FAILURE"]), ("HANDOVER CANCEL", ["HANDOVER CANCEL ACKNOWLEDGE"]), ("PATH SWITCH REQUEST", ["PATH SWITCH REQUEST ACKNOWLEDGE", "PATH SWITCH REQUEST FAILURE"]),
  (indication.request, [indication.response]), (suspendRequest, [suspendResponse, suspendFailure]), (resumeRequest, [resumeResponse, resumeFailure]), (mtRequest, [mtResponse, mtFailure])]

/-- The lists of the PDU sessions resumed in a request and in a response, with their transfers. -/
def resumeLists : List (String × String) := [(resumeRequest, "UE Context Resume Request Transfer"), (resumeResponse, "UE Context Resume Response Transfer")]
/-- The PDU session, or the QoS flow of it, is in a list of those that failed to resume in this message. -/
def Message.failedToResume (m : Message) (transfer : String) (session : Nat) (flow : Option Nat) : Bool := match flow with
  | none => (m.sessionsIn "PDU Session Resource Failed to Resume List").contains session
  | some f => ((m.transferOf "PDU Session Resource Resume List" transfer session).map (flowsIn · "QoS Flow Failed to Resume List")).any (·.contains f)

/-- This was said to be so since this event. -/
def UeView.isSo (u : UeView) (start : Nat) (fact : String) (session flow : Option Nat := none) : Option Bool := u.says start "is so" session flow fact
/-- Which handover it is: the Handover Type of the message, or else of the HANDOVER REQUEST. -/
def UeView.handoverType (u : UeView) (m : Message) : Option String := (wordIn m.ies "Handover Type").orElse fun _ => (u.sent handoverRequest).bind fun q => wordIn q.message.ies "Handover Type"
/-- An UP Transport Layer Information with both a GTP-TEID and an Endpoint IP Address: written as a number, it has both; otherwise its parts say it. -/
def Ie.validTunnel (i : Ie) : Bool := i.number?.isSome || (has i.parts "GTP-TEID" && has i.parts "Endpoint IP Address")
/-- The tunnels for forwarded data in a Handover Command Transfer. -/
def forwardingTunnels (t : List Ie) : List Ie := (t ++ (itemsIn t "Data Forwarding Response E-RAB List").flatten ++ (itemsIn t "Data Forwarding Response DRB List").flatten).filter fun i => ["DL Forwarding UP TNL Information", "UL Forwarding UP TNL Information"].contains i.name
/-- No PDU session is meant by this list: its only identity is 0, "No PDU session identity assigned" in TS 24.007. -/
def Message.noIdentity (m : Message) (list : String) : Bool := m.sessionsIn list == [0]

def Moment.occasions (m : Moment) (n : String) (s : SentMessage) (path : List String) (i : Option Ie) (session flow : Option Nat) (asked : List Occasion := []) : List Occasion :=
  let u := m.was
  let says (what : String) := (u.act what).any (·.2.yes)
  let is : Occasion → Bool
    | .supported => m.supports n (actionSupport path)
    | .nullIntegrityOnly => u.nullIntegrityOnly s.message
    | .mrDc => says "is configured with DC"
    | .pscellAvailable => says "is configured with DC" && says "PSCell information available"
    | .notAuthorized => i.any fun i => i.word? == some "not authorized" || i.parts.any (·.word? == some "not authorized")
    | .otherProcedureOngoing => ranProcedures.any fun (request, answers) => (u.waiting request answers).any fun r => r.source == n && r.number < s.number
    | .noRadioCapability => !has s.message.ies "UE Radio Capability" && !has s.message.ies "UE Radio Capability ID"
    | .authenticationFailed => if (m.node n).isRan then u.relocatedTo == some n && s.message.name == establishment && !has s.message.ies "DL CP Security Information" else (u.act "authenticates the UE").any (!·.2.yes)
    | .rrcInactive => u.rrc == some "Inactive"
    | .failedToResume => session.any fun k => resumeLists.any fun (name, transfer) => (u.sent name).any (·.message.failedToResume transfer k flow)
    | .notSplit => session.any fun k => (contextSetup.answered s.message k).any (fun t => !has t "Additional DL QoS Flow per TNL Information") && (u.sent contextSetup.request).any fun q => has (contextSetup.asked q.message k) "Additional UL NG-U UP TNL Information"
    | .nasIncluded => (u.sent contextSetup.request).any fun q => has q.message.ies "NAS-PDU"
    | .notLoggedMdtOnly => (m.circumstances n s path none none).contains .notLoggedMdtOnly
    | .otherAreaScope => (m.circumstances n s path none none).contains .otherAreaScope
    | .intraSystem => u.handoverType s.message == some "Intra5GS"
    | .interSystem => (u.handoverType s.message).any (· != "Intra5GS")
    | .addressSpaceApplies => u.isSo s.number "the appropriate address space applies" == some true
    | .sessionsToSetUp => !has s.message.ies "No PDU Session Indication"
    | .noSessionIndicated => (u.sent handoverRequest).any fun q => q.number < s.number && has q.message.ies "No PDU Session Indication"
    | .forWabMt => u.isSo 0 "the S-NSSAI is dedicated to the backhaul of a WAB-MT" session == some true
    | .noSessionIdentity => let (list, q) := if s.message.name == pathSwitchAcknowledge then (pathSwitch.list, u.sent pathSwitchRequest) else (path.headD "", some s)
      q.any (·.message.noIdentity list) && (says "is a mobile IAB-MT" || (s.message.name != handoverRequired && u.isSo 0 "the UE is an IAB-MT" == some true))
    | .mtHandlingActive => u.sessions.toList.any fun (_, v) => v.told.any fun (_, a) => a.what == "MT communication handling" && a.yes
    | .cancelled => u.sentAt handoverRequired < u.sentAt handoverCancel && u.sentAt handoverCancel < s.number
    | .notCancelled => !(u.sentAt handoverRequired < u.sentAt handoverCancel && u.sentAt handoverCancel < s.number)
    | .acknowledgeMissing => u.isSo s.number "the expected HANDOVER CANCEL ACKNOWLEDGE is missing" == some true
    | .fullConfiguration => u.isSo (u.sentAt handoverRequest) "it uses Full Configuration for the handover" == some true
    | .noPreparedHandover => !u.preparedAt n && u.relocatedTo != some n
    | .noContext => (u.connectionBetween s.source s.target).isNone
    | .noValidTunnel => session.any fun k => ((s.message.transferOf preparation.okList preparation.okTransfer k).map fun t => !(forwardingTunnels t).any (·.validTunnel)) == some true
    | .notAccepted => match session, flow with
      | some k, some f => (u.act "becomes" (some k) (some f) "update not accepted").any (s.number < ·.1)
      | some k, none => (u.session k).told.any fun (i, a) => a.what == "becomes" && a.detail == "update not accepted" && s.number < i
      | _, _ => false
    | .given c => m.meets s path i c
  [.supported, .nullIntegrityOnly, .mrDc, .pscellAvailable, .notAuthorized, .otherProcedureOngoing, .noRadioCapability, .authenticationFailed, .rrcInactive, .failedToResume, .notSplit, .nasIncluded, .notLoggedMdtOnly, .otherAreaScope,
    .intraSystem, .interSystem, .addressSpaceApplies, .sessionsToSetUp, .noSessionIndicated, .forWabMt, .noSessionIdentity, .mtHandlingActive, .cancelled, .notCancelled, .acknowledgeMissing, .fullConfiguration, .noPreparedHandover, .noContext, .noValidTunnel, .notAccepted].filter is ++ asked.filter fun | .given c => is (.given c) | _ => false

/-- Every act `does` whose action is one of these cases, with the last message that calls for it: one that the node received, or that it sent, or for the SMF or the MB-SMF, one that the AMF did. -/
def doingsOf (cases : List ActionCase) (es : List Event) : List (Nat × Doing) := observe (fun m => match m.telling "does" with
  | none => []
  | some (n, a) =>
    let mine := cases.filter fun c => c.action == a.detail && a.ies.all fun i => c.path.contains i.name
    let found := mine.filterMap fun c => (m.was.sent c.message).bind fun s =>
      if s.target != n && s.source != n && !["SMF", "MB-SMF"].contains (m.node n).kind then none else
      if c.path.contains "MDT Configuration-NR" && m.mdtName n != "MDT Configuration-NR" || c.path.contains "MDT Configuration-EUTRA" && m.mdtName n != "MDT Configuration-EUTRA" then none else
      if c.path.isEmpty then some (s, c.path, none) else (follow a.session a.flow c.path s.message.ies).head?.map fun i => (s, c.path, some i)
    match found.foldl (fun b x => match b with | some y => if y.1.number < x.1.number then some x else b | none => some x) none with
      | none => []
      | some (s, path, i) => [⟨s.message.name, path, i.bind (·.word?), m.occasions n s path i a.session a.flow (mine.flatMap (·.when_)), a.detail, a.yes⟩]) es

/-- In the MDT Configuration-NR IE, or the MDT Configuration-EUTRA IE. -/
def inEachMdt (ie : String) : List (List String) := ["MDT Configuration-NR", "MDT Configuration-EUTRA"].map fun c => ["Trace Activation", "MDT Configuration", c, ie]

def requestActions : List ActionCase :=
  let first := contextSetup.request
  [⟨first, [setup.list], "attempts to execute the requested PDU session configuration", [], []⟩, ⟨first, [setup.list], "behaves as defined in the PDU Session Resource Setup procedure", [], []⟩, ⟨first, [], "stores an initial value for the Next Hop Chaining Count", [], []⟩,
    ⟨handoverRequest, [handover.list], "attempts to execute the requested PDU session configuration", [.sessionsToSetUp], []⟩, ⟨handoverRequest, [handover.list], "behaves as defined in the PDU Session Resource Setup procedure", [.sessionsToSetUp], []⟩] ++
  ⟨traceStart, [], "initiates the requested trace session", [.given (.notSo "it is not able to start or stop the trace session due to an ongoing handover")], []⟩ :: [first, handoverRequest].map (fun m => ⟨m, ["Trace Activation"], "initiates the requested trace function", [.supported], []⟩) ++
  ([first, handoverRequest, traceStart].flatMap fun m => [⟨m, ["Trace Activation", "MDT Configuration", "MN Only MDT Collection"], "considers the MDT configuration as only applicable for the MN", [.supported, .mrDc], ["MN only"]⟩,
    ⟨m, inMdtNr ["PNI-NPN Area Scope of MDT"], "considers the area scope in PNI-NPN areas as defined only by this IE", [.otherAreaScope], []⟩,
    ⟨m, inMdtNr ["Network Slice Area Scope of MDT"], "considers the area scope as defined only by this IE and the Area Scope of MDT IE", [.notLoggedMdtOnly], []⟩]) ++
  [⟨first, ["UE Security Capabilities"], "takes the EIA0 or NIA0 algorithm into use", [.nullIntegrityOnly], []⟩, ⟨first, inAssistance "UE Radio Capability for Paging", "checks and updates it with all the radio capabilities for paging of the UE", [.supported], []⟩,
    ⟨first, inAssistance "UE Radio Capability for Paging", "uses it, once updated, for RAN paging", [.supported], []⟩] ++
  [first, handoverRequest, traceStart].flatMap (fun m => (inEachMdt "MDT Activation").flatMap fun p => [⟨m, p, "initiates the requested trace session and MDT session", [.supported], ["Immediate MDT and Trace"]⟩, ⟨m, p, "initiates the requested MDT session", [.supported], ["Immediate MDT only", "Logged MDT only"]⟩]) ++
  [first, establishment].map (fun m => ⟨m, [], "requests the UE Radio Capability information from the UE", [.supported, .noRadioCapability], []⟩) ++
  [⟨"UE RADIO CAPABILITY CHECK REQUEST", [], "requests the UE Radio Capability information from the UE", [.supported, .noRadioCapability, .given (.notSo "UE Radio Capability information is available in the node")], []⟩] ++
  [modifyContext, pathSwitchAcknowledge].flatMap (fun m => [["NR V2X Services Authorized"], ["LTE V2X Services Authorized"], ["NR A2X Services Authorized"], ["LTE A2X Services Authorized"], ["5G ProSe Authorized"], ["Ranging and Sidelink Positioning Service Information", "Ranging and Sidelink Positioning Authorized"]].map
    fun p => ⟨m, p, "initiates actions so that the UE no longer accesses what is not authorized", [.supported, .notAuthorized], []⟩) ++
  [⟨modifyContext, ["New AMF UE NGAP ID"], "is prepared to receive the response with the new AMF UE NGAP ID", [.otherProcedureOngoing], []⟩]

/-- What the NG-RAN node does because of a message that gives it the UE context, or changes it, a HANDOVER REQUEST and a PATH SWITCH REQUEST ACKNOWLEDGE included, because of a TRACE START, and to have the radio capability of the UE for a UE RADIO CAPABILITY CHECK REQUEST. -/
abbrev actsOnContextRequest : Rule Doing where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.4"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.14.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ requestActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨modifyContext, ["5G ProSe Authorized"], none, [.supported, .notAuthorized], "initiates actions so that the UE no longer accesses what is not authorized", true⟩
  broken := ⟨contextSetup.request, [], none, [.supported, .noRadioCapability], "requests the UE Radio Capability information from the UE", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnContextRequest.watch : Watch actsOnContextRequest where read := doingsOf requestActions

/-- What the text of the mobility procedures asks beyond that. -/
def mobilityActions : List ActionCase :=
  let ofHistory := inSourceContainer ["UE History Information"]
  -- the source NG-RAN node
  [⟨handoverRequired, [], "starts the timer TNGRELOCprep", [], []⟩, ⟨handoverCommand, [], "stops the timer TNGRELOCprep", [.notCancelled], []⟩, ⟨handoverCommand, [], "starts the timer TNGRELOCOverall", [.notCancelled], []⟩,
    ⟨handoverCommand, [preparation.okList], "considers it as a logical error and acts as described in clause 10.4", [.interSystem, .noValidTunnel, .notCancelled], []⟩,
    ⟨handoverCommand, [], "ignores the message", [.cancelled], []⟩, ⟨preparationFailure, [], "ignores the message", [.cancelled], []⟩, ⟨handoverSuccess, [], "ignores the message", [.noContext], []⟩,
    ⟨handoverCancel, [], "considers the Handover Cancellation procedure as successfully terminated", [.acknowledgeMissing], []⟩,
  -- the target NG-RAN node
    ⟨handoverRequest, ofHistory, "collects the mandatory information of the UE history for as long as the UE stays in one of its cells", [], []⟩, ⟨handoverRequest, ofHistory, "collects the optional information of the UE history for as long as the UE stays in one of its cells", [.supported], []⟩,
    ⟨handoverRequest, ofHistory, "stores the information collected for future handover preparations", [], []⟩,
    ⟨handoverRequest, inHandover ["Direct Forwarding Path Availability"], "assigns the information for direct data forwarding from the appropriate address space", [.supported, .intraSystem, .addressSpaceApplies], ["direct path available"]⟩,
    ⟨handoverRequest, ["No PDU Session Indication"], "ignores the PDU Session Resource Setup List and takes no action to set up PDU sessions", [.supported, .given (.beside "Mobile IAB Authorized")], []⟩, ⟨handoverRequest, [handover.list, "S-NSSAI"], "acts as defined in TS 38.401", [.forWabMt], []⟩,
    ⟨downlinkStatus, [], "ignores the message", [.fullConfiguration], []⟩, ⟨downlinkStatus, [], "ignores the message", [.noPreparedHandover], []⟩, ⟨downlinkEarlyStatus, [], "ignores the message", [.noPreparedHandover], []⟩,
  -- the path switch
    ⟨pathSwitchAcknowledge, [pathSwitch.okList], "ignores the PDU Session Resource Switched List", [.supported, .noSessionIdentity], []⟩] ++
  [pathSwitchAcknowledge, pathSwitchFailure].flatMap fun m => ["releases the QoS flows of the PDU sessions listed", "regards the PDU sessions listed as released"].map fun a => ⟨m, [pathSwitch.failedList], a, [], []⟩

/-- What an NG-RAN node does in a handover, as its source or its target, or in a path switch, because of a message or of its absence. -/
abbrev actsOnMobility : Rule Doing where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.1.4"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "8.4.5.4"⟩, ⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.4.7.3"⟩, ⟨"38.413", "8.4.8.3"⟩, ⟨"38.413", "8.4.10.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ mobilityActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨handoverCommand, [], none, [.intraSystem, .sessionsToSetUp, .notCancelled], "stops the timer TNGRELOCprep", true⟩
  broken := ⟨downlinkStatus, [], none, [.sessionsToSetUp, .noPreparedHandover], "ignores the message", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnMobility.watch : Watch actsOnMobility where read := doingsOf mobilityActions

def releaseActions : List ActionCase :=
  let ending (message : String) (path : List String) : List ActionCase := [⟨message, path, "suspends the UE context, the connection and the PDU session contexts", [], []⟩, ⟨message, path, "sends the UE to RRC_IDLE", [], []⟩]
  [⟨releaseRequest, [], "stores the PSCell information in the UE context", [.pscellAvailable], []⟩, ⟨releaseCommand, [], "releases all related signalling and user data transport resources", [], []⟩,
    ⟨suspendResponse, ["Security Context"], "removes any existing unused stored NH and NCC", [], []⟩, ⟨resumeResponse, [], "releases the resources of what failed to resume", [.failedToResume], []⟩, ⟨resumeResponse, [], "assumes that the 5GC has released what failed to resume", [.failedToResume], []⟩,
    ⟨resumeFailure, [], "releases the RRC connection", [], []⟩, ⟨resumeFailure, [], "releases all related signalling and user data transport resources", [], []⟩, ⟨amfRelocation, [], "terminates the delivery of the NAS messages received from the AMF", [], []⟩,
    ⟨establishment, [], "fails the RRC re-establishment", [.authenticationFailed], []⟩, ⟨ranPaging, [], "performs RAN Paging for the UE", [.rrcInactive], []⟩] ++ ending suspendResponse [] ++ ending resumeResponse ["Suspend Response Indication"]

/-- What the NG-RAN node does when the UE context is released, suspended, resumed or relocated, and when the UE is to be paged. -/
abbrev actsOnReleaseSuspendOrPaging : Rule Doing where
  sources := [⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.7.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.14.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ releaseActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨suspendResponse, [], none, [], "sends the UE to RRC_IDLE", true⟩
  broken := ⟨ranPaging, [], none, [.rrcInactive], "performs RAN Paging for the UE", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsOnReleaseSuspendOrPaging.watch : Watch actsOnReleaseSuspendOrPaging where read := doingsOf releaseActions

def amfActions : List ActionCase :=
  let without := [Occasion.supported, .noSessionIdentity]; let behaves := "behaves as specified in TS 23.501 for a UE without PDU session"
  [suspendRequest, resumeRequest].map (fun m => ⟨m, [], "acts as defined in TS 23.502", [], []⟩) ++
  ([(handoverRequired, preparation.list), (pathSwitchRequest, pathSwitch.list)].flatMap fun (m, list) => [⟨m, [list], "considers that the UE has no PDU session", without, []⟩, ⟨m, [list], behaves, without, []⟩]) ++
  [⟨handoverRequired, [preparation.list], "ignores the PDU Session Resource List", without, []⟩, ⟨handoverAcknowledge, [handover.okList], "ignores the PDU Session Resource Admitted List", [.supported, .noSessionIndicated], []⟩,
    ⟨pathSwitchRequest, [], "deactivates the MT communication handling", [.mtHandlingActive], []⟩]

/-- The AMF acts as TS 23.502 defines upon a UE CONTEXT SUSPEND REQUEST and a UE CONTEXT RESUME REQUEST, and deactivates the MT communication handling upon a PATH SWITCH REQUEST. It considers that a mobile IAB-MT, or for a path switch also an IAB-MT, without a PDU session identity has no PDU session, and ignores
the list of the HANDOVER REQUIRED; it ignores the PDU Session Resource Admitted List IE after a HANDOVER REQUEST with the No PDU Session Indication IE. -/
abbrev amfActsAsDefined : Rule Doing where
  sources := [⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ amfActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨suspendRequest, [], none, [], "acts as defined in TS 23.502", true⟩
  broken := ⟨resumeRequest, [], none, [], "acts as defined in TS 23.502", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfActsAsDefined.watch : Watch amfActsAsDefined where read := doingsOf amfActions

def advisedActions : List ActionCase := [⟨contextSetup.request, ["Location Reporting Request Type"], "performs the requested location reporting", [], []⟩, ⟨contextSetup.response, [], "removes the Additional Transport Layer Information", [.notSplit], []⟩,
  ⟨establishment, [], "locally releases the allocated NG resources", [.authenticationFailed], []⟩, ⟨ranRelocation, [], "locally releases the allocated NG resources", [.authenticationFailed], []⟩,
  ⟨handoverRequest, ["Location Reporting Request Type"], "performs the requested location reporting", [], []⟩,
  ⟨handoverCommand, inCommand ["QoS Flow to be Forwarded List"], "initiates data forwarding for the QoS flows", [.notCancelled], []⟩, ⟨handoverCommand, inCommand ["Data Forwarding Response DRB List"], "initiates data forwarding for the QoS flows", [.notCancelled], []⟩,
  ⟨handoverCommand, inCommand ["Additional DL Forwarding UP TNL Information"], "initiates data forwarding of the PDU session split in different tunnels", [.notCancelled], []⟩,
  ⟨handoverCommand, inCommand ["Additional UL Forwarding UP TNL Information"], "initiates data forwarding of the PDU session split in different tunnels, with the information received", [.notCancelled], []⟩,
  ⟨pathSwitchAcknowledge, [pathSwitch.okList], "continues to use the old values received from the source NG-RAN node", [.notAccepted], []⟩]

/-- The NG-RAN node should perform the location reporting that an INITIAL CONTEXT SETUP REQUEST or a HANDOVER REQUEST asks for, forward the data for which a HANDOVER COMMAND gives tunnels, and go on with the old QoS parameters if it could not accept those of a PATH SWITCH REQUEST ACKNOWLEDGE; the SMF should remove the Additional Transport Layer Information of a PDU session that is not split; after an authentication failure, the NG-RAN node and the AMF should release the allocated NG resources locally. -/
abbrev shouldActOnContext : Rule Doing where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .should
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := ∃ c ∈ advisedActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨contextSetup.request, ["Location Reporting Request Type"], none, [], "performs the requested location reporting", true⟩
  broken := ⟨ranRelocation, [], none, [.authenticationFailed], "locally releases the allocated NG resources", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldActOnContext.watch : Watch shouldActOnContext where read := doingsOf advisedActions

def permittedActions : List ActionCase := ⟨contextSetupFailed.response, [], "considers the NAS PDU of the request as not delivered", [.nasIncluded], []⟩ ::
  [contextSetup.request, modifyContext].map fun m => ⟨m, ["Emergency Fallback Indicator"], "takes mobility actions for the emergency service fallback", [.supported], []⟩

/-- The NG-RAN node may take the mobility actions for an emergency service fallback; the AMF may consider that the NAS PDU of an INITIAL CONTEXT SETUP REQUEST that failed was not delivered. -/
abbrev mayActOnContext : Rule Doing where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.4.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ permittedActions, c.covers x = true
  demands x := x.done = true
  respected := ⟨modifyContext, ["Emergency Fallback Indicator"], none, [.supported], "takes mobility actions for the emergency service fallback", true⟩
  broken := ⟨modifyContext, ["Emergency Fallback Indicator"], none, [.supported], "takes mobility actions for the emergency service fallback", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActOnContext.watch : Watch mayActOnContext where read := doingsOf permittedActions

/-! Every action asked for is listed in the vocabulary, with its IE, and every action listed is asked for, but for the two of `servesReturnedUe`. -/
def allActions : List ActionCase := requestActions ++ mobilityActions ++ releaseActions ++ amfActions ++ advisedActions ++ permittedActions
example : (allActions.all fun c => actions.any fun (_, a, l) => a == c.action && (c.path.isEmpty || l.contains (c.path.getLastD ""))) = true := by decide +kernel
example : (actions.all fun (_, a, _) => allActions.any (·.action == a) || ["stops the timer TNGRELOCOverall", "continues to serve the UE"].contains a) = true := by decide +kernel
example : (allActions.all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (actionSupport c.path))) = true := by decide +kernel

end FiveG.Ngap
