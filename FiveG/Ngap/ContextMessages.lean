import FiveG.Ngap.Context

/-! The messages about the UE context (38.413 8.3), and what those about its mobility (8.4) share with them: when each one is sent, which one answers, and what has to be in it. -/
namespace FiveG.Ngap

/-! ## The connection and the kind of the node -/

/-- A message about the UE context, and whether its NG-RAN node is an ng-eNB.
From: 38.413 8.3.6.1, 38.413 8.3.7.1, 38.413 8.3.8.1, 38.413 8.3.9.1, 38.413 8.3.10.1, 38.413 8.3.11.1, 38.413 8.3.12.1 -/
structure MessageOfNode where
  message : String
  ngEnb : Bool
deriving DecidableEq

/-- These procedures apply only if the NG-RAN node is an ng-eNB. -/
abbrev onlyWithNgEnb : Rule MessageOfNode where
  sources := [⟨"38.413", "8.3.6.1"⟩, ⟨"38.413", "8.3.7.1"⟩, ⟨"38.413", "8.3.8.1"⟩, ⟨"38.413", "8.3.9.1"⟩, ⟨"38.413", "8.3.10.1"⟩, ⟨"38.413", "8.3.11.1"⟩, ⟨"38.413", "8.3.12.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ [establishment, amfRelocation, ranRelocation, retrieveInformation, informationTransfer, suspendRequest, suspendResponse, suspendFailure, resumeRequest, resumeResponse, resumeFailure]
  demands x := x.ngEnb = true
  respected := ⟨suspendRequest, true⟩
  broken := ⟨establishment, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyWithNgEnb.watch : Watch onlyWithNgEnb where
  read := observe fun m => match m.anySending with
    | some s => let n := if (m.node s.source).isRan then s.source else s.target
      if (m.node n).isRan then [⟨s.message.name, (m.node n).kind == "ng-eNB"⟩] else []
    | none => []

/-- The UE NGAP IDs in a message of a procedure that uses non UE-associated signalling.
From: 38.413 8.3.9.1, 38.413 8.3.10.1 -/
structure IdentifiersIn where
  message : String
  identifiers : List String
deriving DecidableEq

/-- The messages of the interface, of configuration transfer, of warnings, of NRPPa and RIM transport, of MBS sessions and of the timing synchronisation status that are about no UE. An ERROR INDICATION is about a UE or not: see `errorIndicationIdentifies`. -/
def nonUeMessages : List String := ["MULTICAST GROUP PAGING", "NG SETUP REQUEST", "NG SETUP RESPONSE", "NG SETUP FAILURE", "RAN CONFIGURATION UPDATE", "RAN CONFIGURATION UPDATE ACKNOWLEDGE", "RAN CONFIGURATION UPDATE FAILURE", "AMF CONFIGURATION UPDATE",
  "AMF CONFIGURATION UPDATE ACKNOWLEDGE", "AMF CONFIGURATION UPDATE FAILURE", "AMF STATUS INDICATION", "NG RESET", "NG RESET ACKNOWLEDGE", "OVERLOAD START", "OVERLOAD STOP", "NG REMOVAL REQUEST", "NG REMOVAL RESPONSE",
  "NG REMOVAL FAILURE", "UPLINK RAN CONFIGURATION TRANSFER", "DOWNLINK RAN CONFIGURATION TRANSFER", "WRITE-REPLACE WARNING REQUEST", "WRITE-REPLACE WARNING RESPONSE", "PWS CANCEL REQUEST", "PWS CANCEL RESPONSE",
  "PWS RESTART INDICATION", "PWS FAILURE INDICATION", "DOWNLINK NON UE ASSOCIATED NRPPA TRANSPORT", "UPLINK NON UE ASSOCIATED NRPPA TRANSPORT", "UE RADIO CAPABILITY ID MAPPING REQUEST", "UE RADIO CAPABILITY ID MAPPING RESPONSE",
  "UPLINK RIM INFORMATION TRANSFER", "DOWNLINK RIM INFORMATION TRANSFER", "BROADCAST SESSION SETUP REQUEST", "BROADCAST SESSION SETUP RESPONSE", "BROADCAST SESSION SETUP FAILURE", "BROADCAST SESSION MODIFICATION REQUEST",
  "BROADCAST SESSION MODIFICATION RESPONSE", "BROADCAST SESSION MODIFICATION FAILURE", "BROADCAST SESSION RELEASE REQUEST", "BROADCAST SESSION RELEASE RESPONSE", "BROADCAST SESSION RELEASE REQUIRED",
  "BROADCAST SESSION TRANSPORT REQUEST", "BROADCAST SESSION TRANSPORT RESPONSE", "BROADCAST SESSION TRANSPORT FAILURE", "DISTRIBUTION SETUP REQUEST", "DISTRIBUTION SETUP RESPONSE", "DISTRIBUTION SETUP FAILURE",
  "DISTRIBUTION RELEASE REQUEST", "DISTRIBUTION RELEASE RESPONSE", "MULTICAST SESSION ACTIVATION REQUEST", "MULTICAST SESSION ACTIVATION RESPONSE", "MULTICAST SESSION ACTIVATION FAILURE", "MULTICAST SESSION DEACTIVATION REQUEST",
  "MULTICAST SESSION DEACTIVATION RESPONSE", "MULTICAST SESSION UPDATE REQUEST", "MULTICAST SESSION UPDATE RESPONSE", "MULTICAST SESSION UPDATE FAILURE", "TIMING SYNCHRONISATION STATUS REQUEST",
  "TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE", "TIMING SYNCHRONISATION STATUS REPORT", "INVENTORY REQUEST", "INVENTORY RESPONSE", "INVENTORY FAILURE",
  "INVENTORY REPORT", "COMMAND REQUEST", "COMMAND RESPONSE", "COMMAND FAILURE", "AIOT SESSION RELEASE COMMAND", "AIOT SESSION RELEASE COMPLETE", "AIOT SESSION RELEASE REQUEST"]

/-- Retrieve UE Information, UE Information Transfer and the procedures of `nonUeMessages` use non UE-associated signalling: their messages name no connection. -/
abbrev usesNonUeAssociatedSignalling : Rule IdentifiersIn where
  sources := [⟨"38.413", "8.3.9.1"⟩, ⟨"38.413", "8.3.10.1"⟩, ⟨"38.413", "8.5.2.1"⟩, ⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.2.1"⟩, ⟨"38.413", "8.7.3.1"⟩, ⟨"38.413", "8.7.4.1"⟩, ⟨"38.413", "8.7.6.1"⟩, ⟨"38.413", "8.7.7.1"⟩, ⟨"38.413", "8.7.8.1"⟩, ⟨"38.413", "8.7.9.1"⟩, ⟨"38.413", "8.8.1.1"⟩, ⟨"38.413", "8.8.2.1"⟩, ⟨"38.413", "8.9.1.1"⟩, ⟨"38.413", "8.9.2.1"⟩, ⟨"38.413", "8.9.3.1"⟩, ⟨"38.413", "8.9.4.1"⟩, ⟨"38.413", "8.10.1"⟩, ⟨"38.413", "8.14.3.1"⟩, ⟨"38.413", "8.16.1.1"⟩, ⟨"38.413", "8.16.2.1"⟩, ⟨"38.413", "8.17.1.1"⟩, ⟨"38.413", "8.17.2.1"⟩, ⟨"38.413", "8.17.3.1"⟩, ⟨"38.413", "8.17.4.1"⟩, ⟨"38.413", "8.17.5.1"⟩, ⟨"38.413", "8.18.1.1"⟩, ⟨"38.413", "8.18.2.1"⟩, ⟨"38.413", "8.18.3.1"⟩, ⟨"38.413", "8.18.4.1"⟩, ⟨"38.413", "8.18.5.1"⟩, ⟨"38.413", "8.19.1.1"⟩, ⟨"38.413", "8.19.2.1"⟩, ⟨"38.413", "8.20.1.1"⟩, ⟨"38.413", "8.20.2.1"⟩, ⟨"38.413", "8.20.3.1"⟩, ⟨"38.413", "8.20.4.1"⟩, ⟨"38.413", "8.20.5.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.message ∈ [retrieveInformation, informationTransfer] ∨ x.message ∈ nonUeMessages
  demands x := x.identifiers = []
  respected := ⟨retrieveInformation, []⟩
  broken := ⟨informationTransfer, ["AMF UE NGAP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesNonUeAssociatedSignalling.watch : Watch usesNonUeAssociatedSignalling where
  read := observe fun m => match m.anySending with
    | some s => [⟨s.message.name, ["AMF UE NGAP ID", "RAN UE NGAP ID"].filter (has s.message.ies)⟩]
    | none => []

/-- The UE NGAP IDs of a UE CONTEXT RELEASE COMMAND, that of the NG-RAN node and that of the AMF, and those of the connection to be released, if the AMF has both.
From: 38.413 8.3.3.2 -/
structure ReleaseNames where
  given : Option Nat × Option Nat
  connection : Option (Nat × Nat)
deriving DecidableEq

/-- The UE CONTEXT RELEASE COMMAND contains both identifiers if they are available, and otherwise the AMF UE NGAP ID. -/
abbrev releaseNamesTheConnection : Rule ReleaseNames where
  sources := [⟨"38.413", "8.3.3.1"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "9.2.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := True
  demands x := (x.connection = none ∧ x.given.2 ≠ none) ∨ (x.connection ≠ none ∧ x.given = (x.connection.map (·.1), x.connection.map (·.2)))
  respected := ⟨(some 5, some 70), some (5, 70)⟩
  broken := ⟨(none, some 70), some (5, 70)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseNamesTheConnection.watch : Watch releaseNamesTheConnection where
  read := observe fun m => match m.sending releaseCommand with | some s => [⟨s.message.identifiers, m.was.connectionBetween s.source s.target⟩] | none => []

/-- A message about the UE context, and whether what the procedure is for was the case when it was sent: for a UE CONTEXT RELEASE REQUEST, the UE has a UE-associated logical NG-connection; for an RRC INACTIVE TRANSITION REPORT, it has entered or left RRC_INACTIVE state; for a UE CONTEXT RESUME REQUEST, its context is suspended; for an MT COMMUNICATION HANDLING REQUEST, it is in RRC_INACTIVE state; for a RAN PAGING REQUEST, the 5GC has downlink data or signalling for it; for the others, see `occasionsNeeded`.
From: 38.413 8.3.2.2, 38.413 8.3.5.1, 38.413 8.3.12.1, 38.413 8.3.13.1, 38.413 8.3.14.1, 38.413 8.7.5.1, 38.413 8.7.7.1, 38.413 8.11.2.1, 38.413 8.12.2.1 -/
structure SentWhen where
  message : String
  occasion : Bool
deriving DecidableEq

/-- What has to be so in the node that sends each of these messages, one of `facts`. -/
def occasionsNeeded : List (String × String) := [("ERROR INDICATION", "a detected error of an incoming message cannot be reported by an appropriate failure message"),
  ("TRACE FAILURE INDICATION", "a trace procedure or an ongoing trace has failed due to a handover or to multiple trace activations"),
  ("LOCATION REPORTING FAILURE INDICATION", "a location reporting request or an ongoing aerial UE flight information reporting has failed"), ("PWS FAILURE INDICATION", "ongoing PWS operation has failed for one or more cells"),
  ("PWS RESTART INDICATION", "PWS information for some or all cells may be reloaded"), ("OVERLOAD START", "the AMF is overloaded"), ("OVERLOAD STOP", "the overload situation has ended"),
  ("BROADCAST SESSION RELEASE REQUIRED", "it lacks MBS session resources for the established broadcast session")]

/-- Each of these messages is sent when its procedure is for this. An error is indicated only if it cannot be reported by an appropriate failure message. -/
abbrev sentOnItsOccasion : Rule SentWhen where
  sources := [⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.5.1"⟩, ⟨"38.413", "8.3.12.1"⟩, ⟨"38.413", "8.3.13.1"⟩, ⟨"38.413", "8.3.14.1"⟩, ⟨"38.413", "8.7.5.1"⟩, ⟨"38.413", "8.7.5.2"⟩, ⟨"38.413", "8.7.7.1"⟩, ⟨"38.413", "8.7.8.1"⟩, ⟨"38.413", "8.9.3.1"⟩, ⟨"38.413", "8.9.4.1"⟩, ⟨"38.413", "8.11.2.1"⟩, ⟨"38.413", "8.12.2.1"⟩, ⟨"38.413", "8.12.2.2"⟩, ⟨"38.413", "8.17.4.1"⟩, ⟨"38.413", "8.17.4.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.message ∈ [releaseRequest, inactiveReport, resumeRequest, mtRequest, ranPaging] ∨ x.message ∈ occasionsNeeded.map (·.1)
  demands x := x.occasion = true
  respected := ⟨ranPaging, true⟩
  broken := ⟨mtRequest, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sentOnItsOccasion.watch : Watch sentOnItsOccasion where
  read := observe fun m => match m.anySending with
    | none => []
    | some s =>
      let u := m.was; let suspended := ((u.sent resumeResponse).filter fun r => has r.message.ies "Suspend Response Indication").isSome || u.sentAt resumeResponse < u.sentAt suspendResponse
      let known : Option Bool := if s.message.name == releaseRequest then some (u.connectionBetween s.source s.target).isSome
        else if s.message.name == inactiveReport then if u.atOnce && u.reports == 0 then none else if u.reports > 0 || u.transition.isSome then some (u.transition.any fun (a, b) => a == "Inactive" || b == "Inactive") else none
        else if s.message.name == resumeRequest then if u.sentAt suspendResponse == 0 && u.sentAt resumeResponse == 0 then none else some suspended
        else if s.message.name == mtRequest then u.rrc.map (· == "Inactive")
        else if s.message.name == ranPaging then (u.act "has downlink signalling").map (·.2.yes) else (occasionsNeeded.lookup s.message.name).bind fun f => (u.act "is so" none none f).map (·.2.yes)
      (known.map fun b => ⟨s.message.name, b⟩).toList

/-! ## What an INITIAL CONTEXT SETUP REQUEST has, and its answer -/

/-- What the AMF puts in an INITIAL CONTEXT SETUP REQUEST. `available`: the Index to RAT/Frequency Selection Priority that it has for the UE. `sessions`: the message has the PDU Session Resource Setup Request List IE; `ambr`: it has the UE Aggregate Maximum Bit Rate IE.
From: 38.413 8.3.1.2, 38.413 9.2.2.1 -/
structure SetupContent where
  available : Option Ie
  included : Option Ie
  sessions : Bool
  ambr : Bool
deriving DecidableEq

/-- The message contains the Index to RAT/Frequency Selection Priority IE if it is available in the AMF, and the UE Aggregate Maximum Bit Rate IE if there are PDU sessions to set up. -/
abbrev setupHasWhatIsDue : Rule SetupContent where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "9.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.available ≠ none ∨ x.sessions = true
  demands x := (x.available ≠ none → x.included = x.available) ∧ (x.sessions = true → x.ambr = true)
  respected := ⟨some (num "Index to RAT/Frequency Selection Priority" 3), some (num "Index to RAT/Frequency Selection Priority" 3), true, true⟩
  broken := ⟨none, none, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupHasWhatIsDue.watch : Watch setupHasWhatIsDue where
  read := observe fun m => match m.sending contextSetup.request with
    | some s => let rfsp := "Index to RAT/Frequency Selection Priority"; let i := s.message.ies
      [⟨(m.was.act "has available" none none rfsp).bind (·.2.ies.head?), get i rfsp, has i setup.list, has i "UE Aggregate Maximum Bit Rate"⟩]
    | none => []

/-- An MDT Configuration IE for an NG-RAN node, in an INITIAL CONTEXT SETUP REQUEST, a HANDOVER REQUEST or a TRACE START, and which of its two IEs are in it.
From: 38.413 8.3.1.2, 38.413 8.4.2.2, 38.413 8.11.1.2 -/
structure MdtForNode where
  ngEnb : Bool
  forNr : Bool
  forEutra : Bool
deriving DecidableEq

/-- For a gNB at least the MDT Configuration-NR IE is present, for an ng-eNB at least the MDT Configuration-EUTRA IE. -/
abbrev mdtConfigurationFitsNode : Rule MdtForNode where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.11.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := True
  demands x := if x.ngEnb = true then x.forEutra = true else x.forNr = true
  respected := ⟨false, true, false⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mdtConfigurationFitsNode.watch : Watch mdtConfigurationFitsNode where
  read := observe fun m => [contextSetup.request, handoverRequest, traceStart].flatMap fun x => match m.sending x with
    | some s => ((get (partsIn s.message.ies "Trace Activation") "MDT Configuration").map fun c => ⟨(m.node s.target).kind == "ng-eNB", has c.parts "MDT Configuration-NR", has c.parts "MDT Configuration-EUTRA"⟩).toList
    | none => []

/-- Whether the 5GC was prepared to receive user data of a PDU session to be set up by an Initial Context Setup, before the AMF received the INITIAL CONTEXT SETUP RESPONSE.
From: 38.413 8.3.1.2 -/
structure DataReadiness where
  prepared : Bool
deriving DecidableEq

/-- The 5GC is prepared to receive user data before the response comes. -/
abbrev coreIsPreparedForData : Rule DataReadiness where
  sources := [⟨"38.413", "8.3.1.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := True
  demands x := x.prepared = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coreIsPreparedForData.watch : Watch coreIsPreparedForData where
  read := observe fun m => match m.answer contextSetup with
    | some (q, _) => each (q.message.sessionsIn setup.list).eraseDups fun s => (m.was.says q.number "is prepared for user data" (some s)).map fun b => ⟨b⟩
    | none => []

/-- The algorithms of one kind, `"ciphering"` or `"integrity protection"`, that a UE supports according to the UE Security Capabilities IE of an INITIAL CONTEXT SETUP REQUEST or a HANDOVER REQUEST, those that the NG-RAN node allows, and the message with which it answers.
From: 38.413 8.3.1.4, 38.413 8.4.2.4 -/
structure AlgorithmsMet where
  request : String
  kind : String
  supported : List String
  allowed : List String
  answer : String
deriving DecidableEq

/-- The null algorithms, that every UE supports. -/
def nullAlgorithms (kind : String) : List String := if kind == "ciphering" then ["NEA0", "EEA0"] else ["NIA0", "EIA0"]
/-- The algorithms of the first seven bits of a bitmap: the first bit is the algorithm 1. -/
def algorithmsIn (name : String) (o : List UInt8) : List String := [(1, 128), (2, 64), (3, 32), (4, 16), (5, 8), (6, 4), (7, 2)].filterMap fun (i, b) => if o.headD 0 &&& b != 0 then some s!"{name}{(i : Nat)}" else none
def supportedAlgorithms (m : Message) (kind : String) : List String := let c := partsIn m.ies "UE Security Capabilities"
  (if kind == "ciphering" then [("NR Encryption Algorithms", "NEA"), ("E-UTRA Encryption Algorithms", "EEA")] else [("NR Integrity Protection Algorithms", "NIA"), ("E-UTRA Integrity Protection Algorithms", "EIA")]).flatMap fun (ie, name) => algorithmsIn name ((octetsIn c ie).getD [])

/-- If neither the supported algorithms nor the null ones, which every UE supports, match an allowed one, the NG-RAN node rejects the procedure with the INITIAL CONTEXT SETUP FAILURE, or the HANDOVER FAILURE. -/
abbrev noCommonAlgorithmFails : Rule AlgorithmsMet where
  sources := [⟨"38.413", "8.3.1.4"⟩, ⟨"38.413", "8.4.2.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.request ∈ ["INITIAL CONTEXT SETUP REQUEST", "HANDOVER REQUEST"] ∧ ∀ a ∈ x.allowed, a ∉ x.supported ∧ a ∉ nullAlgorithms x.kind
  demands x := x.answer = if x.request = "HANDOVER REQUEST" then "HANDOVER FAILURE" else "INITIAL CONTEXT SETUP FAILURE"
  respected := ⟨contextSetup.request, "ciphering", ["NEA1"], ["NEA2"], contextSetupFailed.response⟩
  broken := ⟨contextSetup.request, "integrity protection", [], ["NIA1", "NIA2"], contextSetup.response⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCommonAlgorithmFails.watch : Watch noCommonAlgorithmFails where
  read := observe fun m => [contextSetup, handover].flatMap fun p => p.answers.flatMap fun r => match m.sending r, m.was.pending p with
    | some _, some q => each ["ciphering", "integrity protection"] fun kind => ((m.was.act "allows algorithms" none none kind).filter fun (k, _) => p == contextSetup || q.number < k).map fun (_, a) => ⟨p.request, kind, supportedAlgorithms q.message kind, a.ies.filterMap (·.word?), r⟩
    | _, _ => []

/-! ## Which message answers a request -/

/-- The answer to a request about the UE context or its mobility, or to one about no UE. `able`: the receiver can do what is asked, and decides to: see `Act.succeeds`.
From: 38.413 8.4.1.2, 38.413 8.4.1.3, 38.413 8.4.2.2, 38.413 8.4.2.3, 38.413 8.4.4.2, 38.413 8.4.4.3, 38.413 8.3.1.2, 38.413 8.3.1.3, 38.413 8.3.4.2, 38.413 8.3.4.3, 38.413 8.3.11.2, 38.413 8.3.11.3, 38.413 8.3.12.2, 38.413 8.3.12.3, 38.413 8.3.13.2, 38.413 8.3.13.3, 38.413 8.7.2.3, 38.413 8.7.3.3, 38.413 8.7.9.3, 38.413 8.17.2.3, 38.413 8.17.5.3, 38.413 8.18.1.3, 38.413 8.18.3.3, 38.413 8.18.5.3, 38.413 8.19.1.3, 38.413 8.17.1.3 -/
structure ContextAnswer where
  request : String
  able : Bool
  answer : String
deriving DecidableEq

/-- The receiver answers with the RESPONSE if it can do what is asked, and with the FAILURE if it cannot, or for a suspension decides not to. For a HANDOVER REQUIRED, a HANDOVER REQUEST and a PATH SWITCH REQUEST these are the HANDOVER COMMAND or the HANDOVER PREPARATION FAILURE, the HANDOVER REQUEST ACKNOWLEDGE or the HANDOVER FAILURE, and the PATH SWITCH REQUEST ACKNOWLEDGE or the PATH SWITCH REQUEST FAILURE. The same for the update of a configuration, the removal of the interface, the shared NG-U transport of an MBS session, the activation or update of one, the report of the timing synchronisation status, and the inventory and the command of A-IoT: see `answeredProcedures`. A node that supports the procedure and cannot do what its request asks answers with the failure. For a broadcast session, the NG-RAN node answers with the response if it accepts all the MBS QoS flows in at least one of its cells, and with the failure if it accepts them in none. The setup of the interface is in `answersNgSetup`. -/
abbrev answersWithTheOutcome : Rule ContextAnswer where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.3"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.4.3"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.11.3"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.12.3"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.3.13.3"⟩, ⟨"38.413", "9.2.2.2"⟩, ⟨"38.413", "9.2.2.3"⟩, ⟨"38.413", "9.2.2.8"⟩, ⟨"38.413", "9.2.2.9"⟩, ⟨"38.413", "9.2.2.17"⟩, ⟨"38.413", "9.2.2.18"⟩, ⟨"38.413", "9.2.2.20"⟩, ⟨"38.413", "9.2.2.21"⟩, ⟨"38.413", "9.2.2.23"⟩, ⟨"38.413", "9.2.2.24"⟩,
    ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.4.3"⟩, ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "9.2.3.3"⟩, ⟨"38.413", "9.2.3.5"⟩, ⟨"38.413", "9.2.3.6"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.2.3.10"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.2.3"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.3.3"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.7.9.3"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.17.2.3"⟩, ⟨"38.413", "8.17.5.2"⟩, ⟨"38.413", "8.17.5.3"⟩, ⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.1.3"⟩, ⟨"38.413", "8.18.3.2"⟩, ⟨"38.413", "8.18.3.3"⟩, ⟨"38.413", "8.18.5.2"⟩, ⟨"38.413", "8.18.5.3"⟩, ⟨"38.413", "8.19.1.3"⟩, ⟨"38.413", "8.17.1.2"⟩, ⟨"38.413", "8.17.1.3"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.1.3"⟩, ⟨"38.413", "8.20.3.2"⟩, ⟨"38.413", "8.20.3.3"⟩, ⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.request ∈ [contextSetup.request, modifyContext, suspendRequest, resumeRequest, mtRequest, handoverRequired, handoverRequest, pathSwitchRequest, "BROADCAST SESSION SETUP REQUEST",
    "RAN CONFIGURATION UPDATE", "AMF CONFIGURATION UPDATE", "NG REMOVAL REQUEST", "BROADCAST SESSION MODIFICATION REQUEST", "BROADCAST SESSION TRANSPORT REQUEST", "DISTRIBUTION SETUP REQUEST",
    "MULTICAST SESSION ACTIVATION REQUEST", "MULTICAST SESSION UPDATE REQUEST", "TIMING SYNCHRONISATION STATUS REQUEST", "INVENTORY REQUEST", "COMMAND REQUEST"]
  demands x := x.answer ∈ (answeredProcedures.filter (·.1 == x.request)).map fun (_, ok, failed) => if x.able = true then ok else failed.getD ""
  respected := ⟨modifyContext, true, contextModified⟩
  broken := ⟨resumeRequest, false, resumeResponse⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersWithTheOutcome.watch : Watch answersWithTheOutcome where
  read := observe fun m => answeredProcedures.flatMap fun (request, ok, failed) => each (ok :: failed.toList) fun r => (m.sending r).bind fun _ => (m.was.waiting request (ok :: failed.toList)).bind fun q =>
    (m.was.says q.number "can do what is asked" none none request).map fun b => ⟨request, b, r⟩

/-! ## Release -/

/-- A UE CONTEXT RELEASE REQUEST that the AMF received, once it has had the time that it needs. `cause`: the value of its Cause IE. `downlink`: the AMF has downlink signalling for the UE, if this is known. `initiated`: it has sent the UE CONTEXT RELEASE COMMAND since.
From: 38.413 8.3.2.2 -/
structure ReleaseAsked where
  cause : String
  downlink : Option Bool
  initiated : Bool
deriving DecidableEq

/-- The AMF should initiate the UE Context Release procedure, if the cause is not "User inactivity", or if it is and there is no downlink signalling. -/
abbrev releasesOnRequest : Rule ReleaseAsked where
  sources := [⟨"38.413", "8.3.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.cause ≠ "User inactivity" ∨ x.downlink = some false
  demands x := x.initiated = true
  respected := ⟨"User inactivity", some false, true⟩
  broken := ⟨"Redirection", none, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOnRequest.watch : Watch releasesOnRequest where
  read := observe fun m => match m.telling "settled", m.was.sent releaseRequest with
    | some (n, _), some q => if q.target != n then [] else ((wordIn q.message.ies "Cause").map fun c => ⟨c, (m.was.act "has downlink signalling").map (·.2.yes), q.number < m.was.sentAt releaseCommand⟩).toList
    | _, _ => []

/-- The timer TNGRELOCOverall has expired at the NG-RAN node, which has then had the time that it needs. `released`: the AMF had initiated the UE Context Release procedure before. `requested`: the node has asked for it since.
From: 38.413 8.3.3.4 -/
structure RelocationExpiry where
  released : Bool
  requested : Bool
deriving DecidableEq

/-- If the release was not initiated before the timer expires, the NG-RAN node requests the AMF to release the UE context. -/
abbrev requestsReleaseAtExpiry : Rule RelocationExpiry where
  sources := [⟨"38.413", "8.3.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.released = false
  demands x := x.requested = true
  respected := ⟨false, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsReleaseAtExpiry.watch : Watch requestsReleaseAtExpiry where
  read := observe fun m => match m.telling "settled", m.was.act "timer" none none "TNGRELOCOverall" with
    | some (n, _), some (k, a) => if a.yes || !(m.node n).isRan then [] else [⟨(m.was.sent releaseCommand).any fun s => s.target == n && s.number < k, (m.was.sent releaseRequest).any fun s => s.source == n && k < s.number⟩]
    | _, _ => []

/-- What the NG-RAN node does, or not, when the UE returns to it while the timer TNGRELOCOverall is known to have been started. `released`: it had received the UE CONTEXT RELEASE COMMAND. `expired`: the timer had expired.
From: 38.413 8.3.3.4 -/
structure ReturnedUe where
  released : Bool
  expired : Bool
  action : String
  done : Bool
deriving DecidableEq

/-- If the UE returns before the UE CONTEXT RELEASE COMMAND or before the expiry of the timer, the NG-RAN node stops the timer and continues to serve the UE. -/
abbrev servesReturnedUe : Rule ReturnedUe where
  sources := [⟨"38.413", "8.3.3.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.released = false ∧ x.expired = false ∧ x.action ∈ ["stops the timer TNGRELOCOverall", "continues to serve the UE"]
  demands x := x.done = true
  respected := ⟨false, false, "stops the timer TNGRELOCOverall", true⟩
  broken := ⟨false, false, "continues to serve the UE", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servesReturnedUe.watch : Watch servesReturnedUe where
  read := observe fun m => match m.telling "does", m.was.act "the UE returns", m.was.act "timer" none none "TNGRELOCOverall" with
    | some (n, a), some (k, _), some (e, t) => [⟨(m.was.sent releaseCommand).any fun s => s.target == n && s.number < k, !t.yes && e < k, a.detail, a.yes⟩]
    | _, _, _ => []

/-! ## The RRC state -/

/-- The UE has gone from one RRC state to another. `atOnce`: the request came with a PATH SWITCH REQUEST ACKNOWLEDGE, which asks for one report at once, before this one. `request`: the last RRC Inactive Transition Report Request that the NG-RAN node received; `supported`: it supports this IE; `inactive`: the UE was in RRC_INACTIVE state when the request came; `reports`: how many reports it has sent since. `reported`: the RRC State of the RRC INACTIVE TRANSITION REPORT sent for this change.
From: 38.413 8.3.1.2, 38.413 8.3.4.2, 38.413 8.3.5.1, 38.413 8.3.5.2, 38.413 8.4.2.2, 38.413 8.4.4.2 -/
structure StateChange where
  atOnce : Bool
  request : String
  supported : Bool
  inactive : Bool
  reports : Nat
  old : String
  new : String
  reported : Option String
deriving DecidableEq

/-- With "Subsequent state transition report", the NG-RAN node reports each time that the UE enters or leaves RRC_INACTIVE state; with "Single RRC connected state report", if the UE is in RRC_INACTIVE state, once, when it goes to RRC_CONNECTED, beyond the report that a PATH SWITCH REQUEST ACKNOWLEDGE asks for at once. The report gives the RRC state of the UE; the RRC State IE has no value for a UE that is in RRC_IDLE. -/
abbrev reportsRrcTransitions : Rule StateChange where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.5.1"⟩, ⟨"38.413", "8.3.5.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ ((x.request = "Subsequent state transition report" ∧ x.old ≠ x.new ∧ (x.old = "Inactive" ∨ x.new = "Inactive")) ∨ (x.request = "Single RRC connected state report" ∧ x.inactive = true ∧ x.reports < (if x.atOnce = true then 2 else 1) ∧ x.old = "Inactive" ∧ x.new = "Connected"))
  demands x := x.reported ≠ none ∧ (x.new ≠ "Idle" → x.reported = some x.new)
  respected := ⟨false, "Subsequent state transition report", true, false, 2, "Connected", "Inactive", some "Inactive"⟩
  broken := ⟨false, "Single RRC connected state report", true, true, 0, "Inactive", "Connected", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsRrcTransitions.watch : Watch reportsRrcTransitions where
  read := observe fun m => let of (n : String) (r : Option String) : List StateChange := let request := "RRC Inactive Transition Report Request"
      match m.was.transition, wordIn m.was.kept request with | some (a, b), some q => [⟨m.was.atOnce, q, m.supports n request, m.was.inactiveThen, m.was.reports, a, b, r⟩] | _, _ => []
    match m.sending inactiveReport, m.telling "settled" with
    | some s, _ => of s.source (wordIn s.message.ies "RRC State")
    | _, some (n, _) => if (m.node n).isRan then of n none else []
    | _, _ => []

/-- Whether the NG-RAN node sends one more RRC INACTIVE TRANSITION REPORT: when it does, or once it has had the time that it needs. The other fields are those of `StateChange`.
From: 38.413 8.3.4.2, 38.413 8.4.4.2 -/
structure FurtherReport where
  atOnce : Bool
  inactive : Bool
  request : String
  supported : Bool
  reports : Nat
  sent : Bool
deriving DecidableEq

/-- After "Cancel report" the NG-RAN node stops reporting; for "Single RRC connected state report" it sends one report and no other; if a PATH SWITCH REQUEST ACKNOWLEDGE asked for it while the UE was in RRC_INACTIVE state, one at once and one more. -/
abbrev stopsReporting : Rule FurtherReport where
  sources := [⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ (x.request = "Cancel report" ∨ (x.request = "Single RRC connected state report" ∧ (if x.atOnce = true ∧ x.inactive = true then 1 else 0) < x.reports))
  demands x := x.sent = false
  respected := ⟨false, false, "Cancel report", true, 0, false⟩
  broken := ⟨false, false, "Single RRC connected state report", true, 1, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsReporting.watch : Watch stopsReporting where
  read := observe fun m => let of (n : String) (b : Bool) : List FurtherReport := let request := "RRC Inactive Transition Report Request"; ((wordIn m.was.kept request).map fun q => ⟨m.was.atOnce, m.was.inactiveThen, q, m.supports n request, m.was.reports, b⟩).toList
    match m.sending inactiveReport, m.telling "settled" with
    | some s, _ => of s.source true
    | _, some (n, _) => if (m.node n).isRan then of n false else []
    | _, _ => []

/-- A PATH SWITCH REQUEST ACKNOWLEDGE had the RRC Inactive Transition Report Request IE, and the NG-RAN node has had the time that it needs. `request`: its value. `reported`: the node has sent an RRC INACTIVE TRANSITION REPORT since.
From: 38.413 8.4.4.2 -/
structure ReportAtOnce where
  request : String
  supported : Bool
  reported : Bool
deriving DecidableEq

/-- With both "Single RRC connected state report" and "Subsequent state transition report", the NG-RAN node sends one report of the RRC state of the UE, without waiting for a transition, whether the UE is in RRC_CONNECTED or in RRC_INACTIVE state. -/
abbrev reportsStateAfterPathSwitch : Rule ReportAtOnce where
  sources := [⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ x.request ∈ ["Single RRC connected state report", "Subsequent state transition report"]
  demands x := x.reported = true
  respected := ⟨"Single RRC connected state report", true, true⟩
  broken := ⟨"Subsequent state transition report", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsStateAfterPathSwitch.watch : Watch reportsStateAfterPathSwitch where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => let request := "RRC Inactive Transition Report Request"; if !(m.node n).isRan || !m.was.atOnce then [] else ((wordIn m.was.kept request).map fun q => ⟨q, m.supports n request, m.was.reports > 0⟩).toList
    | none => []

/-- What a UE CONTEXT MODIFICATION RESPONSE reports, when the request had the RRC Inactive Transition Report Request IE. `supported`: the NG-RAN node supports this IE.
From: 38.413 8.3.4.2 -/
structure StateInResponse where
  supported : Bool
  location : Bool
  state : Bool
deriving DecidableEq

/-- The response has the User Location Information IE and the RRC State IE. -/
abbrev reportsStateInResponse : Rule StateInResponse where
  sources := [⟨"38.413", "8.3.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.location = true ∧ x.state = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsStateInResponse.watch : Watch reportsStateInResponse where
  read := observe fun m => match m.sending contextModified, m.was.waiting modifyContext [contextModified, contextNotModified] with
    | some r, some q => let request := "RRC Inactive Transition Report Request"; if has q.message.ies request then [⟨m.supports r.source request, has r.message.ies "User Location Information", has r.message.ies "RRC State"⟩] else []
    | _, _ => []

/-- The RRC State IE of a message, and the RRC state in which the UE is.
From: 38.413 8.3.4.2, 38.413 9.3.1.92 -/
structure StateReported where
  message : String
  reported : String
  actual : String
deriving DecidableEq

/-- The RRC State IE is the current RRC state of the UE, if this is one of its values. -/
abbrev reportsTheCurrentState : Rule StateReported where
  sources := [⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.5.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "9.2.2.8"⟩, ⟨"38.413", "9.2.2.10"⟩, ⟨"38.413", "9.3.1.92"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ [contextModified, inactiveReport] ∧ x.actual ∈ ["Inactive", "Connected"]
  demands x := x.reported = x.actual
  respected := ⟨contextModified, "Connected", "Connected"⟩
  broken := ⟨inactiveReport, "Inactive", "Connected"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsTheCurrentState.watch : Watch reportsTheCurrentState where
  read := observe fun m => each [contextModified, inactiveReport] fun x => (m.sending x).bind fun s => (wordIn s.message.ies "RRC State").bind fun r => m.was.rrc.map fun a => ⟨x, r, a⟩

/-! ## The radio capabilities of the UE -/

/-- A message that sets up the UE context, or a UE RADIO CAPABILITY CHECK REQUEST, without the UE Radio Capability IE or without the UE Radio Capability ID IE, once the NG-RAN node has had the time that it needs. `capability`, `identifier`: which of the two it has; for the check, `capability` also if the node has the capability already. `supported`: the node supports to ask the UE. `retrieved`: it got the information from the UE. `sent`: it has sent it to the AMF in a UE RADIO CAPABILITY INFO INDICATION since.
From: 38.413 8.3.1.2, 38.413 8.3.6.2, 38.413 8.14.2.2 -/
structure CapabilityMissing where
  message : String
  capability : Bool
  identifier : Bool
  supported : Bool
  retrieved : Bool
  sent : Bool
deriving DecidableEq

/-- With neither of the two, the NG-RAN node sends to the AMF the UE Radio Capability information that it requested from the UE. -/
abbrev sendsMissingCapability : Rule CapabilityMissing where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.14.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ [contextSetup.request, establishment, capabilityCheck] ∧ x.capability = false ∧ x.identifier = false ∧ x.supported = true ∧ x.retrieved = true
  demands x := x.sent = true
  respected := ⟨establishment, false, false, true, true, true⟩
  broken := ⟨contextSetup.request, false, false, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsMissingCapability.watch : Watch sendsMissingCapability where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [contextSetup.request, establishment, capabilityCheck] fun x => ((m.was.sent x).filter (·.target == n)).map fun s => let c := "UE Radio Capability"
        ⟨x, has s.message.ies c || (x == capabilityCheck && m.was.saysSo "UE Radio Capability information is available in the node"), has s.message.ies "UE Radio Capability ID", m.supports n c, m.was.says s.number "UE capability retrieved" == some true, (m.was.sent capabilityInfo).any fun i => s.number < i.number && has i.message.ies c⟩
    | none => []

/-- The UE Radio Capability for Paging IE of an INITIAL CONTEXT SETUP REQUEST, in the message itself or in its Core Network Assistance Information for RRC INACTIVE IE, once the NG-RAN node has had the time that it needs. `ofUe`: the RATs that the UE supports, according to the UE Radio Capability IE; `received`: those whose radio capability for paging the message has; `supported`: the node supports the IE; `sent`: those in the UE RADIO CAPABILITY INFO INDICATION sent since.
From: 38.413 8.3.1.2 -/
structure PagingCapability where
  ofUe : List String
  received : List String
  supported : Bool
  sent : Option (List String)
deriving DecidableEq

/-- The RATs of a UE Radio Capability for Paging IE. -/
def pagingRatsIn (l : List Ie) : List String := ["NR", "E-UTRA", "NB-IoT"].filter fun r => has (partsIn l "UE Radio Capability for Paging") ("UE Radio Capability for Paging of " ++ r)

/-- If the message does not include the radio capability for paging of all the RATs of the UE, the NG-RAN node sends that of all of them to the AMF. -/
abbrev sendsAllPagingCapabilities : Rule PagingCapability where
  sources := [⟨"38.413", "8.3.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ ∃ r ∈ x.ofUe, r ∉ x.received
  demands x := x.sent ≠ none ∧ ∀ r ∈ x.ofUe, r ∈ x.sent.getD []
  respected := ⟨["NR", "E-UTRA"], ["NR"], true, some ["NR", "E-UTRA"]⟩
  broken := ⟨["NR", "E-UTRA"], ["NR"], true, some ["E-UTRA"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAllPagingCapabilities.watch : Watch sendsAllPagingCapabilities where
  read := observe fun m => match m.telling "settled", m.was.sent contextSetup.request, m.was.act "RATs of the UE" with
    | some (n, _), some s, some (_, a) => let paging := "UE Radio Capability for Paging"
      let given := s.message.ies ++ partsIn s.message.ies "Core Network Assistance Information for RRC INACTIVE"
      if s.target != n || !has given paging then [] else [⟨a.ies.filterMap (·.word?), pagingRatsIn given, m.supports n paging, ((m.was.sent capabilityInfo).filter (s.number < ·.number)).map fun i => pagingRatsIn i.message.ies⟩]
    | _, _, _ => []

/-! ## Relocation of the control plane -/

/-- The AMF has received a RAN CP RELOCATION INDICATION. `authenticated`: the authentication of the request is successful. `indication`: the CONNECTION ESTABLISHMENT INDICATION that it sends, by whether this has the DL CP Security Information IE; `none` if it has had the time that it needs and sends none.
From: 38.413 8.3.8.2 -/
structure RelocationAnswer where
  authenticated : Bool
  indication : Option Bool
deriving DecidableEq

/-- If the authentication is successful, the AMF initiates the Connection Establishment Indication procedure with the DL CP Security Information IE; if it is not, the message has no such information. -/
abbrev answersRelocation : Rule RelocationAnswer where
  sources := [⟨"38.413", "8.3.8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.authenticated = true ∨ x.indication ≠ none
  demands x := x.indication = some x.authenticated
  respected := ⟨true, some true⟩
  broken := ⟨false, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersRelocation.watch : Watch answersRelocation where
  read := observe fun m => match m.was.sent ranRelocation, m.was.act "authenticates the UE" with
    | some q, some (_, a) => match m.sending establishment, m.telling "settled" with
      | some s, _ => if s.source == q.target && s.target == q.source then [⟨a.yes, some (has s.message.ies "DL CP Security Information")⟩] else []
      | _, some (n, _) => if n == q.target && m.was.sentAt establishment < q.number then [⟨a.yes, none⟩] else []
      | _, _ => []
    | _, _ => []

/-- The UE has an NG-connection in its old NG-RAN node, the AMF has authenticated its request from another one, and has had the time that it needs. `released`: it has sent a UE CONTEXT RELEASE COMMAND to the old node since.
From: 38.413 8.3.8.2 -/
structure OldConnection where
  authenticated : Bool
  released : Bool
deriving DecidableEq

/-- After a successful authentication, the AMF initiates the UE Context Release procedure to release the connection in the old NG-RAN node. -/
abbrev releasesTheOldConnection : Rule OldConnection where
  sources := [⟨"38.413", "8.3.8.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.authenticated = true
  demands x := x.released = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesTheOldConnection.watch : Watch releasesTheOldConnection where
  read := observe fun m => match m.telling "settled", m.was.sent ranRelocation, m.was.act "authenticates the UE" with
    | some (n, _), some q, some (_, a) => let released := (m.was.sent releaseCommand).any fun s => s.target != q.source && q.number < s.number
      if n == q.target && m.was.relocatedTo.all (· == q.source) && (released || m.was.oldConnection.isSome) then [⟨a.yes, released⟩] else []
    | _, _, _ => []

/-- Another procedure that a node may start. `procedure`: its first message. `occasion`: it is the case for it. INITIAL CONTEXT SETUP REQUEST: a signalling only connection, whose INITIAL UE MESSAGE had no UE Context Request IE. MT COMMUNICATION HANDLING REQUEST: the NG-RAN node supports and has stored the CN MT Communication Handling IE. AMF CP RELOCATION INDICATION: the AMF has authenticated the UE after a RAN CP RELOCATION INDICATION and has not yet released its connection in the old node. NAS NON DELIVERY INDICATION: the node has received an AMF CP RELOCATION INDICATION, and NAS PDUs before it.
From: 38.413 8.3.1.1, 38.413 8.3.1.2, 38.413 8.3.4.2, 38.413 8.3.7.2, 38.413 8.3.8.2, 38.413 8.4.2.2, 38.413 8.4.4.2 -/
structure ProcedureStarted where
  procedure : String
  occasion : Bool
  started : Bool
deriving DecidableEq

/-- In each of these cases the node may initiate the procedure. -/
abbrev mayStartProcedure : Rule ProcedureStarted where
  sources := [⟨"38.413", "8.3.1.1"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.7.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := x.procedure ∈ [contextSetup.request, mtRequest, amfRelocation, nonDelivery] ∧ x.occasion = true
  demands x := x.started = true
  respected := ⟨amfRelocation, true, true⟩
  broken := ⟨mtRequest, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartProcedure.watch : Watch mayStartProcedure where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => let u := m.was; let name := s.message.name; let ie := "CN MT Communication Handling"
      if name == contextSetup.request then [⟨name, (u.sent initialUe).any (fun i => !has i.message.ies "UE Context Request") && !has s.message.ies setup.list, true⟩]
      else if name == mtRequest then [⟨name, m.supports s.source ie && [contextSetup.request, modifyContext, handoverRequest, pathSwitchAcknowledge].any fun x => (u.sent x).any fun r => r.target == s.source && has (partsIn r.message.ies "Core Network Assistance Information for RRC INACTIVE") ie, true⟩]
      else if name == amfRelocation then [⟨name, (u.act "authenticates the UE").any (·.2.yes) && u.oldConnection.isSome && u.relocatedTo.any (· != s.target) && u.sentAt releaseCommand < u.sentAt ranRelocation + 1, true⟩]
      else if name == nonDelivery then [⟨name, (u.sent amfRelocation).any (·.target == s.source) && !u.down.isEmpty, true⟩] else []

/-! ## Resumption, and MT communication handling -/

/-- A suspended PDU session, or QoS flow of one, in a UE CONTEXT RESUME REQUEST or RESPONSE. `admitted`: the sender, for a QoS flow in the response the SMF, is able to admit it. `listed`: it is in the PDU Session Resource Failed to Resume List IE, or for a QoS flow in the QoS Flow Failed to Resume List IE of the transfer of its PDU session.
From: 38.413 8.3.12.2, 38.413 9.2.2.19, 38.413 9.2.2.20 -/
structure Resumed where
  message : String
  ofFlow : Bool
  admitted : Bool
  listed : Bool
deriving DecidableEq

/-- What cannot be admitted is indicated in the list of what failed to resume, and nothing else is. -/
abbrev indicatesFailedToResume : Rule Resumed where
  sources := [⟨"38.413", "8.3.12.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := x.message ∈ [resumeRequest, resumeResponse]
  demands x := x.listed = !x.admitted
  respected := ⟨resumeRequest, false, false, true⟩
  broken := ⟨resumeResponse, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesFailedToResume.watch : Watch indicatesFailedToResume where
  read := observe fun m => resumeLists.flatMap fun (name, transfer) => match m.sending name with
    | none => []
    | some s => let start := if name == resumeRequest then max (m.was.sentAt suspendResponse) (m.was.sentAt resumeResponse) else m.was.sentAt resumeRequest
      m.was.sessions.toList.flatMap fun (k, v) => v.told.filterMap fun (i, a) => if a.what == "admits what was suspended" && start < i && (a.flow.isNone || (s.message.sessionsIn "PDU Session Resource Resume List").contains k) then some ⟨name, a.flow.isSome, a.yes, s.message.failedToResume transfer k a.flow⟩ else none

/-- A PDU session that an MT COMMUNICATION HANDLING REQUEST lists. `action`: the 5GC Action. `able`: the AMF is not known as unable to do it. `active`: the MT communication handling is active for the PDU session afterwards.
From: 38.413 8.3.13.2 -/
structure MtHandled where
  action : String
  able : Bool
  active : Bool
deriving DecidableEq

/-- The AMF activates the MT communication handling for the PDU sessions listed with "HLCom Activate", and deactivates it for those listed with "HLCom Deactivate". -/
abbrev handlesMtCommunication : Rule MtHandled where
  sources := [⟨"38.413", "8.3.13.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.able = true ∧ x.action ∈ ["HLCom Activate", "HLCom Deactivate"]
  demands x := x.active = (x.action == "HLCom Activate")
  respected := ⟨"HLCom Deactivate", true, false⟩
  broken := ⟨"HLCom Activate", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesMtCommunication.watch : Watch handlesMtCommunication where
  read := observe fun m => match m.telling "MT communication handling", m.was.sent mtRequest with
    | some (_, a), some q => if !a.session.any (q.message.sessionsIn "PDU Session Resource List").contains then [] else
        each ["HLCom Activate", "HLCom Deactivate"] fun x => if has q.message.ies x then some ⟨x, m.was.says q.number "can do what is asked" none none mtRequest != some false, a.yes⟩ else none
    | _, _ => []

end FiveG.Ngap
