import FiveG.Ngap.Handling

/-! What the NG-RAN node does with a request to set up, release or modify PDU sessions (38.413 8.2.1, 8.2.2, 8.2.3), and what the AMF puts in it. -/
namespace FiveG.Ngap

/-! ## Finding the situations -/

/-- The last request of these procedures that this node received about this PDU session. -/
def Moment.latest (m : Moment) (ps : List SessionProcedure) (n : String) (session : Nat) : Option (SessionProcedure × SentMessage) :=
  (ps.filterMap fun p => ((m.was.sent p.request).filter fun s => s.target == n && (s.message.sessionsIn p.list).contains session).map (p, ·)).foldl (fun b x => match b with | some y => if y.2.number < x.2.number then some x else b | none => some x) none
/-- An act about a PDU session, with the last request for it. -/
def Moment.telling? (m : Moment) (what : String) (ps : List SessionProcedure) : Option (String × Act × Nat × SessionProcedure × SentMessage) :=
  (m.telling what).bind fun (n, a) => a.session.bind fun s => (m.latest ps n s).map fun (p, r) => (n, a, s, p, r)
/-- Whether a session, or a flow, succeeded: what the node says of it after the request, or what the response says. -/
def UeView.outcome (u : UeView) (p : SessionProcedure) (request : SentMessage) (session : Nat) (flow : Option Nat := none) : Option Bool :=
  (u.says request.number "accepts" (some session) flow).orElse fun _ => ((u.sent p.response).filter (request.number < ·.number)).bind fun r =>
    match p.answered r.message session, flow with
    | some _, none => some true
    | some t, some f => some ((bearersIn t).any (·.2.contains f) || (flowsIn t "QoS Flow Add or Modify Response List").contains f || (flowsIn t "QoS Flow Modify Confirm List").contains f)
    | none, _ => if (p.refused r.message session).isSome then some false else none
/-- The QoS flows that a request wants set up or modified, for a session, with their items. -/
def SessionProcedure.askedFlows (p : SessionProcedure) (m : Message) (session : Nat) : List (Nat × List Ie) :=
  let t := p.asked m session
  (itemsIn t "QoS Flow Setup Request List" ++ itemsIn t "QoS Flow Add or Modify Request List").filterMap fun i => (numberIn i "QoS Flow Identifier").map (·, i)
def SessionProcedure.askedFlow (p : SessionProcedure) (m : Message) (session flow : Nat) : List Ie := ((p.askedFlows m session).lookup flow).getD []
def qosOf (item : List Ie) : List Ie := partsIn item "QoS Flow Level QoS Parameters"
def arpOf (item : List Ie) : List Ie := partsIn (qosOf item) "Allocation and Retention Priority"

/-! ## The request -/

/-- The PDU sessions that the AMF has to have set up, or released, and those that its message lists for it.
From: 38.413 8.2.1.2, 38.413 8.2.2.2 -/
structure SessionsAsked where
  message : String
  wanted : List Nat
  listed : List Nat
deriving DecidableEq

/-- The request has each PDU session resource to set up, or to release, in its list, and at least one. -/
abbrev listsEverySessionAsked : Rule SessionsAsked where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.message = "PDU SESSION RESOURCE SETUP REQUEST" ∨ x.message = "PDU SESSION RESOURCE RELEASE COMMAND"
  demands x := x.listed ≠ [] ∧ ∀ s ∈ x.wanted, s ∈ x.listed
  respected := ⟨setup.request, [5, 6], [5, 6]⟩
  broken := ⟨setup.request, [5, 6], [5]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsEverySessionAsked.watch : Watch listsEverySessionAsked where
  read := observe fun m => each [(setup, "asks for setup"), (release, "asks for release")] fun (p, what) => (m.sending p.request).map fun s =>
    ⟨p.request, ((m.was.since (m.was.sentAt p.request) what).map (·.numbers)).getD [], s.message.sessionsIn p.list⟩

/-- A message that can bring the UE Aggregate Maximum Bit Rate to the NG-RAN node, and whether the AMF had sent it before.
From: 38.413 8.2.1.2, 38.413 8.6.2.2 -/
structure AmbrSending where
  message : String
  sentBefore : Bool
  included : Bool
deriving DecidableEq

abbrev sendsUeAmbrOnce : Rule AmbrSending where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := (x.message = "PDU SESSION RESOURCE SETUP REQUEST" ∨ x.message = "DOWNLINK NAS TRANSPORT") ∧ x.sentBefore = false
  demands x := x.included = true
  respected := ⟨setup.request, false, true⟩
  broken := ⟨setup.request, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsUeAmbrOnce.watch : Watch sendsUeAmbrOnce where
  read := observe fun m => each [setup.request, downlinkNas] fun x => (m.sending x).map fun s => ⟨x, m.was.ambrSent, has s.message.ies "UE Aggregate Maximum Bit Rate"⟩

/-! ## Executing the request -/

/-- What an NG-RAN node does with the configuration that a request asks for a PDU session. `available`: resources are available for it. `triggered`: the request triggers a modification of the NG-RAN configuration. `executes`: it executes the configuration, its modification, or the release.
From: 38.413 8.2.1.2, 38.413 8.2.2.2, 38.413 8.2.3.2 -/
structure Execution where
  request : String
  available : Bool
  triggered : Bool
  executes : Bool
deriving DecidableEq

/-- The release is executed in any case, the setup if resources are available, the modification if it is triggered and resources are available. -/
abbrev executesTheRequest : Rule Execution where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.request = "PDU SESSION RESOURCE RELEASE COMMAND" ∨ (x.request = "PDU SESSION RESOURCE SETUP REQUEST" ∧ x.available = true) ∨ (x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.triggered = true ∧ x.available = true)
  demands x := x.executes = true
  respected := ⟨setup.request, true, false, true⟩
  broken := ⟨modify.request, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def executesTheRequest.watch : Watch executesTheRequest where
  read := observe fun m => match m.telling? "executes the configuration" [setup, release, modify] with
    | some (_, a, s, p, r) => [⟨p.request, m.was.says r.number "has resources" (some s) == some true, m.was.says r.number "configuration to be modified" (some s) == some true, a.yes⟩]
    | none => []

/-- The resources that an NG-RAN node has for a PDU session after a request.
From: 38.413 8.2.1.2, 38.413 8.2.2.2 -/
structure ResourcesAfter where
  request : String
  available : Bool
  overUu : Bool
  overNg : Bool
deriving DecidableEq

/-- For a setup, if resources are available, they are allocated over NG and over Uu; for a release, none is left over Uu nor over NG. -/
abbrev allocatesOrFreesResources : Rule ResourcesAfter where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.request = "PDU SESSION RESOURCE SETUP REQUEST" ∧ x.available = true) ∨ x.request = "PDU SESSION RESOURCE RELEASE COMMAND"
  demands x := if x.request = "PDU SESSION RESOURCE SETUP REQUEST" then x.overUu = true ∧ x.overNg = true else x.overUu = false ∧ x.overNg = false
  respected := ⟨setup.request, true, true, true⟩
  broken := ⟨release.request, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesOrFreesResources.watch : Watch allocatesOrFreesResources where
  read := observe fun m => match m.telling? "has allocated" [setup, release] with
    | some (_, a, s, p, r) => [⟨p.request, m.was.says r.number "has resources" (some s) == some true, a.numbers.getD 0 0 == 1, a.numbers.getD 1 0 == 1⟩]
    | none => []

/-- How many times a release command has a PDU session, and how many times its release was initiated.
From: 38.413 8.2.2.4 -/
structure ReleaseCount where
  listed : Nat
  releases : Nat
deriving DecidableEq

/-- With the same PDU Session ID several times, the release of one PDU session is initiated and the duplicates are ignored. -/
abbrev releasesOnceDespiteDuplicates : Rule ReleaseCount where
  sources := [⟨"38.413", "8.2.2.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := 2 ≤ x.listed
  demands x := x.releases = 1
  respected := ⟨2, 1⟩
  broken := ⟨2, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOnceDespiteDuplicates.watch : Watch releasesOnceDespiteDuplicates where
  read := observe fun m => match m.answer release with
    | some (q, _) => each (q.message.sessionsIn release.list).eraseDups fun s => (m.was.since q.number "releases the PDU session" (some s)).map fun a => ⟨(q.message.sessionsIn release.list).count s, a.numbers.headD 0⟩
    | none => []

/-- A PDU session that a release command had, once the response was sent or not: whether the node is ready to receive a setup request with its ID.
From: 38.413 8.2.2.2 -/
structure AfterRelease where
  inCommand : Bool
  responded : Bool
  prepared : Bool
deriving DecidableEq

abbrev preparedForNewSetup : Rule AfterRelease where
  sources := [⟨"38.413", "8.2.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.inCommand = true ∧ x.responded = true
  demands x := x.prepared = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedForNewSetup.watch : Watch preparedForNewSetup where
  read := observe fun m => match m.telling? "is prepared for a setup" [release] with
    | some (_, a, _) => [⟨true, (m.was.pending release).isNone, a.yes⟩]
    | none => []

/-! ## DRBs -/

/-- The DRBs that the NG-RAN node has for a PDU session after a setup request.
From: 38.413 8.2.1.2 -/
structure DrbsOfSession where
  available : Bool
  drbs : List Nat
deriving DecidableEq

abbrev establishesADrb : Rule DrbsOfSession where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.available = true
  demands x := x.drbs ≠ []
  respected := ⟨true, [1]⟩
  broken := ⟨true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesADrb.watch : Watch establishesADrb where
  read := observe fun m => match m.telling? "has DRBs" [setup] with
    | some (_, a, s, _, r) => [⟨m.was.says r.number "has resources" (some s) == some true, a.numbers⟩]
    | none => []

/-- The DRB with which a QoS flow is associated because of a request. `accepted`: the node accepted to set it up or modify it. `mbs`: it is associated with an MBS QoS flow. `toRelease`: it is in the QoS Flow to Release List IE, and not also in the QoS Flow Add or Modify Request List IE. `before`: its DRB before the request. `drbs`: those of the PDU session.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure FlowOnDrb where
  request : String
  accepted : Bool
  mbs : Bool
  toRelease : Bool
  before : Option Nat
  drb : Option Nat
  drbs : List Nat
deriving DecidableEq

/-- Each QoS flow accepted, unless it is associated with an MBS QoS flow, is associated with a DRB of the PDU session. -/
abbrev acceptedFlowHasADrb : Rule FlowOnDrb where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.accepted = true ∧ x.mbs = false
  demands x := ∃ d ∈ x.drbs, x.drb = some d
  respected := ⟨modify.request, true, false, false, some 1, some 1, [1]⟩
  broken := ⟨modify.request, true, false, false, some 1, none, [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsOnDrbs (es : List Event) : List (Nat × FlowOnDrb) := observe (fun m => match m.telling? "associates with a DRB" [setup, modify] with
    | some (_, a, s, p, r) => each a.flow.toList fun f => some ⟨p.request, m.was.outcome p r s (some f) == some true, (m.was.act "is associated with an MBS QoS flow" (some s) (some f)).isSome,
        (flowsIn (p.asked r.message s) "QoS Flow to Release List").contains f && !(p.askedFlows r.message s).any (·.1 == f), (m.was.act "associates with a DRB" (some s) (some f)).bind (·.2.numbers.head?), a.numbers.head?,
        ((m.was.act "has DRBs" (some s)).map (·.2.numbers)).getD []⟩
    | none => []) es
def acceptedFlowHasADrb.watch : Watch acceptedFlowHasADrb where read := flowsOnDrbs

/-- A QoS flow to be released is de-associated from the DRB that it had. -/
abbrev releasedFlowLeavesItsDrb : Rule FlowOnDrb where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.toRelease = true ∧ x.before ≠ none
  demands x := x.drb ≠ x.before
  respected := ⟨modify.request, false, false, true, some 1, none, [1]⟩
  broken := ⟨modify.request, false, false, true, some 1, some 1, [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedFlowLeavesItsDrb.watch : Watch releasedFlowLeavesItsDrb where read := flowsOnDrbs

/-- The DRB of a QoS flow accepted to be modified may stay the same. -/
abbrev modifiedFlowMayKeepItsDrb : Rule FlowOnDrb where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.accepted = true ∧ x.toRelease = false ∧ x.before ≠ none
  demands x := x.drb = x.before
  respected := ⟨modify.request, true, false, false, some 1, some 1, [1, 2]⟩
  broken := ⟨modify.request, true, false, false, some 1, some 2, [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifiedFlowMayKeepItsDrb.watch : Watch modifiedFlowMayKeepItsDrb where read := flowsOnDrbs

/-- A part of the configuration that the NG-RAN node changes, or not, because of a request.
From: 38.413 8.2.3.2 -/
structure ConfigurationPart where
  request : String
  part : String
  changed : Bool
deriving DecidableEq

/-- Because of a modification, the NG-RAN node may establish, modify or release the DRB configuration, and change the allocation of resources on NG or Uu. -/
abbrev mayChangeConfiguration : Rule ConfigurationPart where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.part ∈ ["DRB configuration", "resources on NG", "resources on Uu"]
  demands x := x.changed = true
  respected := ⟨modify.request, "DRB configuration", true⟩
  broken := ⟨modify.request, "DRB configuration", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChangeConfiguration.watch : Watch mayChangeConfiguration where
  read := observe fun m => match m.telling? "changes" [setup, modify] with | some (_, a, _, p, _) => [⟨p.request, a.detail, a.yes⟩] | none => []

/-! ## NAS messages in the requests -/

/-- A NAS message of a request, for a PDU session or, without a session, for the UE. `outcome`: the setup or modification of the session succeeded or not, if it is known. `passed`: the NAS message that the node passes to the UE for it.
From: 38.413 8.2.1.2, 38.413 8.2.2.2, 38.413 8.2.3.2, 38.413 8.3.1.2 -/
structure NasForUe where
  request : String
  session : Option Nat
  outcome : Option Bool
  received : Option (List UInt8)
  passed : Option (List UInt8)
deriving DecidableEq

/-- The NAS message of a PDU session that was set up, or modified for at least one of the requests, is passed to the UE. -/
abbrev passesNasOfSession : Rule NasForUe where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.session ≠ none ∧ x.outcome = some true ∧ x.received ≠ none
  demands x := x.passed = x.received
  respected := ⟨setup.request, some 5, some true, some [1], some [1]⟩
  broken := ⟨setup.request, some 5, some true, some [1], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasForUe (es : List Event) : List (Nat × NasForUe) := observe (fun m => match m.telling "passes NAS to the UE" with
    | none => []
    | some (n, a) => match a.session with
      | some s => match m.latest [setup, modify] n s with
        | some (p, r) => [⟨p.request, some s, m.was.outcome p r s, octetsIn ((r.message.sessionItem? p.list s).getD []) (if p == setup then "PDU Session NAS-PDU" else "NAS-PDU"), if a.yes then octetsIn a.ies "NAS-PDU" else none⟩]
        | none => []
      | none =>
        let l := [setup.request, release.request, downlinkNas, contextSetup.request].filterMap fun x => (m.was.sent x).filter fun s => s.target == n && has s.message.ies "NAS-PDU"
        match l.foldl (fun b x => match b with | some y => if y.number < x.number then some x else b | none => some x) none with
          | some s => [⟨s.message.name, none, none, octetsIn s.message.ies "NAS-PDU", if a.yes then octetsIn a.ies "NAS-PDU" else none⟩]
          | none => []) es
def passesNasOfSession.watch : Watch passesNasOfSession where read := nasForUe

/-- The NAS message of a PDU session that failed is not passed to the UE. -/
abbrev withholdsNasOfFailedSession : Rule NasForUe where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.session ≠ none ∧ x.outcome = some false
  demands x := x.passed = none
  respected := ⟨modify.request, some 5, some false, some [1], none⟩
  broken := ⟨modify.request, some 5, some false, some [1], some [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withholdsNasOfFailedSession.watch : Watch withholdsNasOfFailedSession where read := nasForUe

/-- The NAS-PDU IE of the whole request is passed to the UE. -/
abbrev passesNasOfRequest : Rule NasForUe where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.3.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.session = none ∧ (x.request = "PDU SESSION RESOURCE SETUP REQUEST" ∨ x.request = "PDU SESSION RESOURCE RELEASE COMMAND" ∨ x.request = "INITIAL CONTEXT SETUP REQUEST") ∧ x.received ≠ none
  demands x := x.passed = x.received
  respected := ⟨release.request, none, none, some [1], some [1]⟩
  broken := ⟨release.request, none, none, some [1], some [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesNasOfRequest.watch : Watch passesNasOfRequest where read := nasForUe

/-! ## Further NG-U transport bearers -/

/-- Two lists have the same QoS flows, in any order. -/
def sameFlows (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

/-- A further NG-U transport bearer proposed by a request for a PDU session. `proposal`: the IE that proposes it. `asked`: the QoS flows in the list of flows to set up, add or modify. `allocated`: those for which the node allocates it. `reported`: the flows in the IE of the response transfer that corresponds to it, `none` if it is absent.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure FurtherBearer where
  request : String
  proposal : String
  supported : Bool
  asked : List Nat
  allocated : List Nat
  reported : Option (List Nat)
deriving DecidableEq

/-- The proposals, with the IE of the response transfer where the flows are indicated, and whether this is asked only "if supported". -/
def bearerProposals : List (SessionProcedure × String × String × Bool) := [
  (setup, "Additional UL NG-U UP TNL Information", "Additional DL QoS Flow per TNL Information", false), (setup, "Additional Redundant UL NG-U UP TNL Information", "Additional Redundant DL QoS Flow per TNL Information", false),
  (modify, "Additional UL NG-U UP TNL Information", "Additional DL QoS Flow per TNL Information", false), (modify, "Additional Redundant UL NG-U UP TNL Information", "Additional Redundant DL QoS Flow per TNL Information", true)]

/-- The node may allocate resources for a further bearer, for some or all of the QoS flows that the request has in its list. -/
abbrev mayAllocateFurtherBearer : Rule FurtherBearer where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := (∃ p ∈ bearerProposals, p.1.request = x.request ∧ p.2.1 = x.proposal) ∨ (x.request = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.proposal = "Redundant UL NG-U UP TNL Information")
  demands x := x.allocated ≠ [] ∧ ∀ f ∈ x.allocated, f ∈ x.asked
  respected := ⟨setup.request, "Additional UL NG-U UP TNL Information", true, [1, 2], [2], some [2]⟩
  broken := ⟨setup.request, "Additional UL NG-U UP TNL Information", true, [1, 2], [], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAllocateFurtherBearer.watch : Watch mayAllocateFurtherBearer where
  read := observe fun m => match m.telling? "allocates an NG-U bearer" [setup, modify] with
    | some (n, a, s, p, r) => if has (p.asked r.message s) a.detail then [⟨p.request, a.detail, m.supports n a.detail, (p.askedFlows r.message s).map (·.1), a.numbers.drop 1, none⟩] else []
    | none => []

/-- The QoS flows for which it allocated a further bearer are indicated in the response transfer. -/
abbrev reportsFlowsOfFurtherBearer : Rule FurtherBearer where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.allocated ≠ [] ∧ ∃ p ∈ bearerProposals, p.1.request = x.request ∧ p.2.1 = x.proposal ∧ (p.2.2.2 = true → x.supported = true)
  demands x := sameFlows (x.reported.getD []) x.allocated = true
  respected := ⟨setup.request, "Additional UL NG-U UP TNL Information", true, [1, 2], [2], some [2]⟩
  broken := ⟨setup.request, "Additional UL NG-U UP TNL Information", true, [1, 2], [2], some [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The flows of a list of QoS Flow per TNL Information. -/
def flowsOfList (t : List Ie) (name : String) : Option (List Nat) := if has t name then some ((itemsIn t name).flatMap fun i => ((get i "QoS Flow per TNL Information").map fun x => (tnlOf x).2).getD []) else none
def reportsFlowsOfFurtherBearer.watch : Watch reportsFlowsOfFurtherBearer where
  read := observe fun m => bearerProposals.flatMap fun (p, proposal, report, _) => match m.answer p with
    | some (q, r) => each (r.message.sessionsIn p.okList) fun s => (m.was.since q.number "allocates an NG-U bearer" (some s) none proposal).map fun a =>
        ⟨p.request, proposal, m.supports r.source proposal, (p.askedFlows q.message s).map (·.1), a.numbers.drop 1, flowsOfList ((p.answered r.message s).getD []) report⟩
    | none => []

/-- A redundant NG-U transport bearer that the node allocated because of a modification, and the endpoint in the Redundant DL NG-U UP TNL Information IE of the response transfer.
From: 38.413 8.2.3.2 -/
structure RedundantBearer where
  supported : Bool
  endpoint : Nat
  reported : Option Nat
deriving DecidableEq

abbrev reportsRedundantEndpoint : Rule RedundantBearer where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true
  demands x := x.reported = some x.endpoint
  respected := ⟨true, 300, some 300⟩
  broken := ⟨true, 300, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsRedundantEndpoint.watch : Watch reportsRedundantEndpoint where
  read := observe fun m => match m.answer modify with
    | some (q, r) => each (r.message.sessionsIn modify.okList) fun s => ((m.was.since q.number "allocates an NG-U bearer" (some s) none "Redundant UL NG-U UP TNL Information").filter (2 ≤ ·.numbers.length)).map fun a =>
        ⟨m.supports r.source "Redundant UL NG-U UP TNL Information", a.numbers.headD 0, numberIn ((modify.answered r.message s).getD []) "Redundant DL NG-U UP TNL Information"⟩
    | none => []

/-- A proposal of a further bearer once the response transfer is with the SMF. `answered`: the transfer has the IE that corresponds to it. `takenBack`: the SMF considers the proposed UL NG-U UP TNL information as available again.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure ProposalAnswered where
  request : String
  proposal : String
  answered : Bool
  takenBack : Bool
deriving DecidableEq

abbrev smfTakesBackUnusedProposal : Rule ProposalAnswered where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answered = false ∧ ∃ p ∈ bearerProposals, p.1.request = x.request ∧ p.2.1 = x.proposal
  demands x := x.takenBack = true
  respected := ⟨setup.request, "Additional UL NG-U UP TNL Information", false, true⟩
  broken := ⟨setup.request, "Additional UL NG-U UP TNL Information", false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesBackUnusedProposal.watch : Watch smfTakesBackUnusedProposal where
  read := observe fun m => match m.telling "takes back" with
    | some (_, a) =>
      let l := bearerProposals.filterMap fun (p, proposal, report, _) => if proposal != a.detail then none else a.session.bind fun s => (m.was.sent p.request).bind fun q => ((m.was.sent p.response).filter (q.number < ·.number)).bind fun r =>
        if has (p.asked q.message s) proposal then (p.answered r.message s).map fun t => (r.number, (⟨p.request, proposal, has t report, a.yes⟩ : ProposalAnswered)) else none
      ((l.foldl (fun b x => match b with | some y => if y.1 < x.1 then some x else b | none => some x) none).map (·.2)).toList
    | none => []

/-! ## Header compression and protection -/

/-- Header compression of a PDU session set up with this PDU Session Type.
From: 38.413 8.2.1.2 -/
structure HeaderCompression where
  type : String
  compresses : Bool
deriving DecidableEq

def headerCompressions (es : List Event) : List (Nat × HeaderCompression) := observe (fun m => match m.telling? "compresses headers" [setup] with
    | some (_, a, s, p, r) => (wordIn (p.asked r.message s) "PDU Session Type").toList.map (⟨·, a.yes⟩) | none => []) es

abbrev mayCompressEthernet : Rule HeaderCompression where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.type = "ethernet"
  demands x := x.compresses = true
  respected := ⟨"ethernet", true⟩
  broken := ⟨"ethernet", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCompressEthernet.watch : Watch mayCompressEthernet where read := headerCompressions

abbrev neverCompressesUnstructured : Rule HeaderCompression where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.type = "unstructured"
  demands x := x.compresses = false
  respected := ⟨"unstructured", false⟩
  broken := ⟨"unstructured", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neverCompressesUnstructured.watch : Watch neverCompressesUnstructured where read := headerCompressions

/-- User plane integrity protection, or ciphering, of a PDU session for which the setup request had a Security Indication IE. `indication`: the value for this protection. `possible`: the node can perform it. `supported`: the node supports what the IE asks "if supported".
From: 38.413 8.2.1.2, 38.413 9.3.1.27 -/
structure UserPlaneProtection where
  kind : String
  indication : String
  ngEnb : Bool
  possible : Bool
  supported : Bool
  performs : Bool
deriving DecidableEq

/-- The two protections, with their IEs in the Security Indication and in the Security Result. -/
def protections : List (String × String × String) := [("integrity protection", "Integrity Protection Indication", "Integrity Protection Result"), ("ciphering", "Confidentiality Protection Indication", "Confidentiality Protection Result")]
def protectionsPerformed (es : List Event) : List (Nat × UserPlaneProtection) := observe (fun m => match m.telling? "protects" [setup] with
    | some (n, a, s, p, r) => each protections fun (kind, ie, _) => if kind != a.detail then none else (wordIn (partsIn (p.asked r.message s) "Security Indication") ie).map fun w =>
        ⟨kind, w, (m.node n).kind == "ng-eNB", !((m.was.act "can protect" (some s) none kind).any fun (_, b) => !b.yes), m.supports n "Security Indication", a.yes⟩
    | none => []) es

/-- "required": the protection is performed. An ng-eNB behaves as TS 33.501 says instead. -/
abbrev performsRequiredProtection : Rule UserPlaneProtection where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.27"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.indication = "required" ∧ x.possible = true ∧ x.ngEnb = false
  demands x := x.performs = true
  respected := ⟨"ciphering", "required", false, true, true, true⟩
  broken := ⟨"ciphering", "required", false, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def performsRequiredProtection.watch : Watch performsRequiredProtection where read := protectionsPerformed

/-- "preferred": the protection should be performed, if supported. -/
abbrev performsPreferredProtection : Rule UserPlaneProtection where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.27"⟩]
  strength := .should
  actors := ["NG-RAN node"]
  applies x := x.indication = "preferred" ∧ x.supported = true
  demands x := x.performs = true
  respected := ⟨"integrity protection", "preferred", false, true, true, true⟩
  broken := ⟨"integrity protection", "preferred", false, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def performsPreferredProtection.watch : Watch performsPreferredProtection where read := protectionsPerformed

/-- "not needed": the protection is not performed. -/
abbrev omitsUnneededProtection : Rule UserPlaneProtection where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.27"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.indication = "not needed"
  demands x := x.performs = false
  respected := ⟨"integrity protection", "not needed", false, true, true, false⟩
  broken := ⟨"integrity protection", "not needed", false, true, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def omitsUnneededProtection.watch : Watch omitsUnneededProtection where read := protectionsPerformed

/-- A PDU session for which a protection is "required" and that the node cannot perform, as the setup response reports it.
From: 38.413 8.2.1.2 -/
structure ImpossibleProtection where
  kind : String
  ngEnb : Bool
  rejected : Bool
  cause : Option String
deriving DecidableEq

/-- The setup is rejected, with a cause. Whether the cause is appropriate is another rule. -/
abbrev rejectsImpossibleProtection : Rule ImpossibleProtection where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ngEnb = false
  demands x := x.rejected = true ∧ x.cause ≠ none
  respected := ⟨"ciphering", false, true, some "UP confidentiality protection not possible"⟩
  broken := ⟨"ciphering", false, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsImpossibleProtection.watch : Watch rejectsImpossibleProtection where
  read := observe fun m => match m.answer setup with
    | some (q, r) => (q.message.sessionsIn setup.list).flatMap fun s => each protections fun (kind, ie, _) =>
        if wordIn (partsIn (setup.asked q.message s) "Security Indication") ie == some "required" && (m.was.act "can protect" (some s) none kind).any (fun (_, b) => !b.yes) then
          some ⟨kind, (m.node r.source).kind == "ng-eNB", (setup.refused r.message s).isSome && (setup.answered r.message s).isNone, wordIn ((setup.refused r.message s).getD []) "Cause"⟩ else none
    | none => []

/-- What the setup response transfer, or the Handover Request Acknowledge Transfer, says of a protection. `performed`: what the node does.
From: 38.413 8.2.1.2, 38.413 8.4.2.2, 38.413 9.3.1.59 -/
structure ProtectionReport where
  kind : String
  indication : String
  performed : Bool
  result : Option String
deriving DecidableEq

/-- "preferred": the response says whether the protection is performed; this is the security result of the PDU session. -/
abbrev notifiesPreferredProtection : Rule ProtectionReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "9.3.1.59"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.indication = "preferred"
  demands x := x.result = some (if x.performed = true then "performed" else "not performed")
  respected := ⟨"ciphering", "preferred", false, some "not performed"⟩
  broken := ⟨"ciphering", "preferred", false, some "performed"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesPreferredProtection.watch : Watch notifiesPreferredProtection where
  read := observe fun m => [setup, handover].flatMap fun p => match m.answer p with
    | some (q, r) => (r.message.sessionsIn p.okList).flatMap fun s => each protections fun (kind, ie, result) => (wordIn (partsIn (p.asked q.message s) "Security Indication") ie).bind fun w =>
        (m.was.since q.number "protects" (some s) none kind).map fun a => ⟨kind, w, a.yes, wordIn (partsIn ((p.answered r.message s).getD []) "Security Result") result⟩
    | none => []

/-- An ng-eNB that received a Security Indication IE in a setup request, and whether it behaves as TS 33.501 specifies.
From: 38.413 8.2.1.2 -/
structure SecurityOfNgEnb where
  ngEnb : Bool
  follows : Bool
deriving DecidableEq

abbrev ngEnbFollows33501 : Rule SecurityOfNgEnb where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ngEnb = true
  demands x := x.follows = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbFollows33501.watch : Watch ngEnbFollows33501 where
  read := observe fun m => match m.telling? "follows" [setup] with
    | some (n, a, s, p, r) => if a.detail == "TS 33.501" && has (p.asked r.message s) "Security Indication" then [⟨(m.node n).kind == "ng-eNB", a.yes⟩] else []
    | none => []

/-! ## Alternative QoS parameters sets -/

/-- A QoS flow for which the request has an Alternative QoS Parameters Set List IE. `notificationControl`: it is enabled. `canFulfil`: what the node can fulfil now, 0 for the requested QoS parameters and i for the alternative set with index i.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure AlternativeChoice where
  request : String
  notificationControl : Bool
  canFulfil : List Nat
  accepts : Bool
deriving DecidableEq

def alternativeChoices (es : List Event) : List (Nat × AlternativeChoice) := observe (fun m => match m.telling? "accepts" [setup, modify] with
    | some (_, a, s, p, r) => each a.flow.toList fun f => let g := partsIn (qosOf (p.askedFlow r.message s f)) "GBR QoS Flow Information"
        if has g "Alternative QoS Parameters Set List" then (m.was.since r.number "can fulfil" (some s) (some f)).map fun c => ⟨p.request, wordIn g "Notification Control" == some "notification requested", c.numbers, a.yes⟩ else none
    | none => []) es

/-- With notification control, the node may accept the flow if it can fulfil the requested QoS parameters or at least one alternative set. -/
abbrev mayAcceptWithAlternatives : Rule AlternativeChoice where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.notificationControl = true ∧ x.canFulfil ≠ []
  demands x := x.accepts = true
  respected := ⟨setup.request, true, [2], true⟩
  broken := ⟨setup.request, true, [2], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAcceptWithAlternatives.watch : Watch mayAcceptWithAlternatives where read := alternativeChoices

/-- It does not accept the flow if it can fulfil neither the requested parameters nor any alternative set, nor for an alternative set when notification control is not enabled. -/
abbrev acceptsOnlyWhatItFulfils : Rule AlternativeChoice where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.canFulfil = [] ∨ (x.notificationControl = false ∧ 0 ∉ x.canFulfil)
  demands x := x.accepts = false
  respected := ⟨setup.request, true, [], false⟩
  broken := ⟨setup.request, false, [2], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsOnlyWhatItFulfils.watch : Watch acceptsOnlyWhatItFulfils where read := alternativeChoices

/-- A QoS flow accepted with an Alternative QoS Parameters Set List IE: what the node fulfils (0: the requested parameters), and the Current QoS Parameters Set Index IE of the flow in the response transfer.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure AlternativeReport where
  response : String
  fulfils : Nat
  index : Option Nat
deriving DecidableEq

/-- The index of the alternative set that is fulfilled is indicated; none is when the requested parameters are fulfilled. -/
abbrev indicatesTheSetFulfilled : Rule AlternativeReport where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "9.3.1.152"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.index = if x.fulfils = 0 then none else some x.fulfils
  respected := ⟨setup.response, 2, some 2⟩
  broken := ⟨setup.response, 2, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesTheSetFulfilled.watch : Watch indicatesTheSetFulfilled where
  read := observe fun m => [setup, modify].flatMap fun p => match m.answer p with
    | some (q, r) => (r.message.sessionsIn p.okList).flatMap fun s => each (p.askedFlows q.message s) fun (f, i) =>
        if !has (partsIn (qosOf i) "GBR QoS Flow Information") "Alternative QoS Parameters Set List" || !(m.is.outcome p q s (some f) == some true) then none else
        let t := (p.answered r.message s).getD []
        let places := [["DL QoS Flow per TNL Information", "Associated QoS Flow List"], ["Additional DL QoS Flow per TNL Information", "QoS Flow per TNL Information", "Associated QoS Flow List"], ["QoS Flow Add or Modify Response List"]]
        (m.was.since q.number "fulfils" (some s) (some f)).map fun a => ⟨r.message.name, a.numbers.headD 0, (places.flatMap fun x => follow (some s) (some f) (x ++ ["Current QoS Parameters Set Index"]) t).head?.bind (·.number?)⟩
    | none => []

/-! ## Allocation and retention, pre-emption -/

/-- The request for a QoS flow, and the pre-emption procedure. `needed`: the resource situation requires it.
From: 38.413 8.2.1.2, 38.413 9.3.1.19 -/
structure PreemptionTrigger where
  capability : String
  needed : Bool
  triggers : Bool
deriving DecidableEq

def preemptionTriggers (es : List Event) : List (Nat × PreemptionTrigger) := observe (fun m => match m.telling? "triggers pre-emption" [setup, modify] with
    | some (_, a, s, p, r) => each a.flow.toList fun f => (wordIn (arpOf (p.askedFlow r.message s f)) "Pre-emption Capability").bind fun c => (m.was.since r.number "resources require pre-emption" (some s) (some f)).map fun n => ⟨c, n.yes, a.yes⟩
    | none => []) es

abbrev mayTriggerPreemption : Rule PreemptionTrigger where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.19"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.capability = "may trigger pre-emption" ∧ x.needed = true
  demands x := x.triggers = true
  respected := ⟨"may trigger pre-emption", true, true⟩
  broken := ⟨"may trigger pre-emption", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTriggerPreemption.watch : Watch mayTriggerPreemption where read := preemptionTriggers

/-- With "shall not trigger pre-emption", or when the resource situation does not require it, the pre-emption procedure is not triggered. -/
abbrev triggersPreemptionOnlyIfAllowed : Rule PreemptionTrigger where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.19"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.capability = "shall not trigger pre-emption" ∨ x.needed = false
  demands x := x.triggers = false
  respected := ⟨"shall not trigger pre-emption", true, false⟩
  broken := ⟨"shall not trigger pre-emption", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersPreemptionOnlyIfAllowed.watch : Watch triggersPreemptionOnlyIfAllowed where read := preemptionTriggers

/-- Whether a QoS flow with this Pre-emption Vulnerability is included in the pre-emption process.
From: 38.413 8.2.1.2, 38.413 9.3.1.19 -/
structure PreemptionCandidate where
  vulnerability : String
  included : Bool
deriving DecidableEq

/-- "pre-emptable": it is included. "not pre-emptable": it is not. -/
abbrev includesOnlyPreemptable : Rule PreemptionCandidate where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "9.3.1.19"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.vulnerability = "pre-emptable" ∨ x.vulnerability = "not pre-emptable"
  demands x := x.included = decide (x.vulnerability = "pre-emptable")
  respected := ⟨"pre-emptable", true⟩
  broken := ⟨"not pre-emptable", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The Allocation and Retention Priority of a QoS flow in the last requests that had it, the oldest first. -/
def UeView.arps (u : UeView) (s f : Nat) : List (List Ie) :=
  ((u.session s).given.filter fun (k, i) => k == f && !(arpOf i).isEmpty).reverse.map fun (_, i) => arpOf i
def includesOnlyPreemptable.watch : Watch includesOnlyPreemptable where
  read := observe fun m => match m.telling "is included in pre-emption" with
    | some (_, a) => match a.session, a.flow with | some s, some f => ((m.was.arps s f).getLast?.bind (wordIn · "Pre-emption Vulnerability")).toList.map (⟨·, a.yes⟩) | _, _ => []
    | none => []

/-- The Priority Level or Pre-emption Vulnerability IEs received for a QoS flow, the oldest first, and the one that the node applies.
From: 38.413 8.2.1.2 -/
structure RetentionValues where
  received : List Ie
  applied : Option Ie
deriving DecidableEq

/-- The last received values of Pre-emption Vulnerability and Priority Level prevail. -/
abbrev lastRetentionValuesPrevail : Rule RetentionValues where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.received ≠ [] ∧ ∀ i ∈ x.received, i.name = "Pre-emption Vulnerability" ∨ i.name = "Priority Level"
  demands x := x.applied = x.received.getLast?
  respected := ⟨[num "Priority Level" 5, num "Priority Level" 9], some (num "Priority Level" 9)⟩
  broken := ⟨[num "Priority Level" 5, num "Priority Level" 9], some (num "Priority Level" 5)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastRetentionValuesPrevail.watch : Watch lastRetentionValuesPrevail where
  read := observe fun m => match m.telling "uses" with
    | some (_, a) => match a.session, a.flow, a.ies with
      | some s, some f, [i] => if a.detail == "pre-emption" then [⟨(m.was.arps s f).filterMap (get · i.name), if a.yes then some i else none⟩] else []
      | _, _, _ => []
    | none => []

/-- The QoS flows pre-empted for a QoS flow, in order, each with its UE and its Priority Level (1 is the highest priority).
From: 38.413 8.2.1.2, 38.413 9.3.1.19 -/
structure PreemptedFlows where
  ue : Nat
  priority : Nat
  victims : List (Nat × Nat)
deriving DecidableEq

def preemptedFlows (es : List Event) : List (Nat × PreemptedFlows) := observe (fun m => match m.telling "pre-empts" with
    | some (_, a) => match a.session, a.flow with
      | some s, some f => ((m.was.arps s f).getLast?.bind (numberIn · "Priority Level")).toList.map fun p =>
          ⟨m.ue, p, (List.range (a.numbers.length / 2)).map fun i => (a.numbers.getD (2 * i) 0, a.numbers.getD (2 * i + 1) 0)⟩
      | _, _ => []
    | none => []) es

/-- Only QoS flows with lower priority are pre-empted, in ascending order of priority: a greater Priority Level is a lower priority. -/
abbrev preemptsLowerPriorityFirst : Rule PreemptedFlows where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.victims ≠ []
  demands x := (∀ v ∈ x.victims, x.priority < v.2) ∧ x.victims.Pairwise (fun a b => b.2 ≤ a.2)
  respected := ⟨1, 5, [(1, 12), (2, 9)]⟩
  broken := ⟨1, 5, [(1, 9), (2, 12)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preemptsLowerPriorityFirst.watch : Watch preemptsLowerPriorityFirst where read := preemptedFlows

/-- QoS flows of the same UE, or of other UEs, may be pre-empted. -/
abbrev mayPreemptAnyUe : Rule PreemptedFlows where
  sources := [⟨"38.413", "8.2.1.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := ∃ v ∈ x.victims, v.1 = x.ue ∨ v.1 ≠ x.ue
  respected := ⟨1, 5, [(1, 12), (2, 9)]⟩
  broken := ⟨1, 5, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPreemptAnyUe.watch : Watch mayPreemptAnyUe where read := preemptedFlows

/-! ## IMS voice, handover -/

/-- A QoS flow for IMS voice in a request, for a node that cannot support IMS voice: whether it initiates the EPS fallback or RAT fallback for IMS voice procedure.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure ImsVoiceFlow where
  request : String
  ableToSupport : Bool
  fallsBack : Bool
deriving DecidableEq

abbrev initiatesImsVoiceFallback : Rule ImsVoiceFlow where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ableToSupport = false
  demands x := x.fallsBack = true
  respected := ⟨setup.request, false, true⟩
  broken := ⟨setup.request, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesImsVoiceFallback.watch : Watch initiatesImsVoiceFallback where
  read := observe fun m => match m.telling? "initiates IMS voice fallback" [setup, modify] with
    | some (n, a, s, p, _) => if (m.was.act "is for IMS voice" (some s) a.flow).isSome then (m.supportOf n "IMS voice").toList.map (⟨p.request, ·, a.yes⟩) else []
    | none => []

/-- An ongoing setup or modification of PDU sessions, and a handover.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure HandoverMeanwhile where
  request : String
  necessary : Bool
  interrupts : Bool
deriving DecidableEq

/-- If a handover becomes necessary during the procedure, the node may interrupt it. -/
abbrev mayInterruptForHandover : Rule HandoverMeanwhile where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.necessary = true
  demands x := x.interrupts = true
  respected := ⟨setup.request, true, true⟩
  broken := ⟨setup.request, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayInterruptForHandover.watch : Watch mayInterruptForHandover where
  read := observe fun m => match m.telling "interrupts the procedure" with
    | some (_, a) => each [setup, modify] fun p => (m.was.pending p).map fun q => ⟨p.request, (m.was.since q.number "handover is necessary").isSome, a.yes⟩
    | none => []

/-- A procedure that the node interrupted for a handover, once the node has had the time that it needs.
From: 38.413 8.2.1.2, 38.413 8.2.3.2 -/
structure InterruptedProcedure where
  request : String
  responded : Bool
  handoverTriggered : Bool
deriving DecidableEq

/-- It then sends the response, and triggers the handover procedure. What the response says of the sessions that failed is in the rules about the result. -/
abbrev closesInterruptedProcedure : Rule InterruptedProcedure where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.responded = true ∧ x.handoverTriggered = true
  respected := ⟨setup.request, true, true⟩
  broken := ⟨setup.request, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def closesInterruptedProcedure.watch : Watch closesInterruptedProcedure where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [setup, modify] fun p => ((m.was.sent p.request).filter (·.target == n)).bind fun q => match m.was.act "interrupts the procedure" with
        | some (k, a) => if a.yes && q.number < k && (m.was.sentAt p.response < q.number || k < m.was.sentAt p.response) then some ⟨p.request, (m.was.pending p).isNone, (m.was.since k "triggers the handover").isSome⟩ else none
        | none => none
    | none => []

end FiveG.Ngap
