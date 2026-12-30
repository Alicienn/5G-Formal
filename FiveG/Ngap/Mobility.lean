import FiveG.Ngap.ContextMessages

/-! What the messages about the mobility of the UE (38.413 8.4) have to have in them, and may have. What the receiver does with their IEs is in `Handling` and in `Context`. -/
namespace FiveG.Ngap

/-! ## Finding the situations -/

/-- The content of the containers between the source and the target NG-RAN node. -/
def sourceContainer (m : Message) : List Ie := follow none none (inSourceContainer []) m.ies |>.headD (group "" []) |>.parts
def targetContainer (m : Message) : List Ie := follow none none (inTargetContainer []) m.ies |>.headD (group "" []) |>.parts
def failureContainer (m : Message) : List Ie := follow none none (inFailureContainer []) m.ies |>.headD (group "" []) |>.parts
/-- What the numbers of this fact are, if it was said after this event: none if it is not so. -/
def UeView.numbersOf (u : UeView) (start : Nat) (fact : String) (session : Option Nat := none) : Option (List Nat) := (u.since start "is so" session none fact).map fun a => if a.yes then a.numbers else []
/-- What the source container says of a QoS flow of a PDU session. -/
def flowInformation (c : List Ie) (session flow : Nat) : List Ie := (((itemsIn c "PDU Session Resource Information List").find? (numberIn · "PDU Session ID" == some session)).bind (flowItem · "QoS Flow Information List" flow)).getD []
/-- The item of a list that has this identifier. -/
def itemWith (l : List Ie) (name id : String) (n : Nat) : List Ie := ((itemsIn l name).find? (numberIn · id == some n)).getD []

/-! ## What is indicated is so -/

/-- An IE of a message about a handover that indicates something by being there, or by its value, and whether this is so for the node that sends it: one of `facts`. `ie`: for the DL Forwarding IE and the UL Forwarding IE, only if they are set to "DL forwarding proposed" and "UL forwarding proposed".
From: 38.413 8.4.1.2, 38.413 8.4.2.2 -/
structure HandoverIndicated where
  message : String
  ie : String
  fact : String
  so : Bool
deriving DecidableEq

/-- The message, the IE, and what it indicates. The UL Forwarding UP TNL Information IE is the one of a DRB in the Data Forwarding Response DRB List IE. -/
def indications : List (String × String × String) := [
  ("HANDOVER REQUIRED", "DL Forwarding", "it proposes forwarding of downlink data"), ("HANDOVER REQUIRED", "UL Forwarding", "it proposes forwarding of uplink data"),
  ("HANDOVER REQUIRED", "DRBs to QoS Flows Mapping List", "it proposes forwarding of downlink data for DRBs"), ("HANDOVER REQUIRED", "QoS Flow Mapping Indication", "only the uplink or the downlink of the QoS flow is mapped to the DRB"),
  ("HANDOVER REQUIRED", "DAPS Request Information", "it requests a DAPS handover for DRBs"), ("HANDOVER REQUEST ACKNOWLEDGE", "UL Forwarding UP TNL Information", "it requests forwarding of uplink data for DRBs"),
  ("HANDOVER REQUEST ACKNOWLEDGE", "Data Forwarding Accepted", "it accepts data forwarding"), ("HANDOVER REQUEST ACKNOWLEDGE", "Direct Forwarding Path Availability", "a direct forwarding path is available")]

/-- What these IEs indicate is so. -/
abbrev indicatesWhatIsSo : Rule HandoverIndicated where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.message, x.ie, x.fact) ∈ indications
  demands x := x.so = true
  respected := ⟨handoverRequired, "DL Forwarding", "it proposes forwarding of downlink data", true⟩
  broken := ⟨handoverAcknowledge, "Data Forwarding Accepted", "it accepts data forwarding", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesWhatIsSo.watch : Watch indicatesWhatIsSo where
  read := observe fun m =>
    let of (name ie : String) (so : String → Option Bool) : List HandoverIndicated := each (indications.filter fun (x, i, _) => x == name && i == ie) fun (_, _, fact) => (so fact).map (⟨name, ie, fact, ·⟩)
    (match m.sending handoverRequired with
      | none => []
      | some s => let start := m.was.sentAt handoverRequired
        (itemsIn (sourceContainer s.message) "PDU Session Resource Information List").flatMap fun i => match numberIn i "PDU Session ID" with
          | none => []
          | some k => let aboutFlow (ie : String) (f : List Ie) := match numberIn f "QoS Flow Identifier" with | some q => of handoverRequired ie fun x => m.was.isSo start x (some k) (some q) | none => []
            let aboutDrb (ie : String) (d : List Ie) := match numberIn d "DRB ID" with | some n => of handoverRequired ie fun x => (m.was.numbersOf start x (some k)).map (·.contains n) | none => []
            ((itemsIn i "QoS Flow Information List").flatMap fun f => (if wordIn f "DL Forwarding" == some "DL forwarding proposed" then aboutFlow "DL Forwarding" f else []) ++ if wordIn f "UL Forwarding" == some "UL forwarding proposed" then aboutFlow "UL Forwarding" f else []) ++
            (itemsIn i "DRBs to QoS Flows Mapping List").flatMap fun d => aboutDrb "DRBs to QoS Flows Mapping List" d ++ (if has d "DAPS Request Information" then aboutDrb "DAPS Request Information" d else []) ++
              (itemsIn d "Associated QoS Flow List").flatMap fun f => if has f "QoS Flow Mapping Indication" then aboutFlow "QoS Flow Mapping Indication" f else []) ++
    match m.result handover with
      | none => []
      | some (q, r) => (if has (targetContainer r.message) "Direct Forwarding Path Availability" then of handoverAcknowledge "Direct Forwarding Path Availability" (m.was.isSo q.number ·) else []) ++
        (r.message.sessionsIn handover.okList).flatMap fun k => let t := (handover.answered r.message k).getD []
          ((itemsIn t "Data Forwarding Response DRB List").flatMap fun d => match numberIn d "DRB ID" with
            | some n => if has d "UL Forwarding UP TNL Information" then of handoverAcknowledge "UL Forwarding UP TNL Information" fun x => (m.was.numbersOf q.number x (some k)).map (·.contains n) else []
            | none => []) ++
          (itemsIn t "QoS Flow Setup Response List").flatMap fun f => match numberIn f "QoS Flow Identifier" with
            | some n => if has f "Data Forwarding Accepted" then of handoverAcknowledge "Data Forwarding Accepted" fun x => m.was.isSo q.number x (some k) (some n) else []
            | none => []

/-! ## Containers -/

/-- The definition according to which the information in a container of a message is encoded, by the name of the IE in it. `type`: the Handover Type IE.
From: 38.413 8.4.1.2 -/
structure ContainerEncoding where
  message : String
  type : String
  container : String
  encoded : String
deriving DecidableEq

/-- An intra-system handover, one to LTE and one to UTRA, both ways: the container is encoded as the target system defines it. -/
def containerEncodings : List ContainerEncoding := [⟨"HANDOVER REQUIRED", "Intra5GS", "Source to Target Transparent Container", "Source NG-RAN Node to Target NG-RAN Node Transparent Container"⟩,
  ⟨"HANDOVER REQUIRED", "5GStoEPS", "Source to Target Transparent Container", "Source eNB to Target eNB Transparent Container"⟩, ⟨"HANDOVER COMMAND", "5GStoEPS", "Target to Source Transparent Container", "Target eNB to Source eNB Transparent Container"⟩,
  ⟨"HANDOVER REQUIRED", "5GStoUTRA", "Source to Target Transparent Container", "Source RNC to Target RNC Transparent Container"⟩, ⟨"HANDOVER COMMAND", "Intra5GS", "Target to Source Transparent Container", "Target NG-RAN Node to Source NG-RAN Node Transparent Container"⟩,
  ⟨"HANDOVER COMMAND", "5GStoUTRA", "Target to Source Transparent Container", "Target RNC to Source RNC Transparent Container"⟩]
def ContainerEncoding.same (c x : ContainerEncoding) : Bool := c.message == x.message && c.type == x.type && c.container == x.container

/-- The information in the container is encoded according to the definition for this kind of handover. -/
abbrev encodesForTheTarget : Rule ContainerEncoding where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "9.3.1.20"⟩, ⟨"38.413", "9.3.1.21"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ containerEncodings, c.same x = true
  demands x := x ∈ containerEncodings
  respected := ⟨handoverRequired, "Intra5GS", "Source to Target Transparent Container", "Source NG-RAN Node to Target NG-RAN Node Transparent Container"⟩
  broken := ⟨handoverRequired, "5GStoEPS", "Source to Target Transparent Container", "Source NG-RAN Node to Target NG-RAN Node Transparent Container"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encodesForTheTarget.watch : Watch encodesForTheTarget where
  read := observe fun m => each [(handoverRequired, "Source to Target Transparent Container"), (handoverCommand, "Target to Source Transparent Container")] fun (x, c) => (m.sending x).bind fun s =>
    (wordIn s.message.ies "Handover Type").bind fun t => (partsIn s.message.ies c).head?.map fun i => ⟨x, t, c, i.name⟩

/-- An IE that a node has and that belongs in a message. `held`: what it has; `included`: what the message has. HANDOVER COMMAND, HANDOVER PREPARATION FAILURE: the container that the AMF received from the handover target. PATH SWITCH REQUEST: the GUAMI of the AMF that serves the UE.
From: 38.413 8.4.1.2, 38.413 8.4.1.3, 38.413 8.4.4.2 -/
structure HeldIe where
  message : String
  name : String
  supported : Bool
  held : List Ie
  included : List Ie
deriving DecidableEq

/-- The AMF includes the container that it received from the target, as it is; the NG-RAN node includes, if supported, the GUAMI of the serving AMF if it is available. -/
abbrev includesWhatItHas : Rule HeldIe where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := (x.message, x.name) = ("HANDOVER COMMAND", "Target to Source Transparent Container") ∨ (x.message, x.name) = ("HANDOVER PREPARATION FAILURE", "Target to Source Failure Transparent Container") ∨
    ((x.message, x.name) = ("PATH SWITCH REQUEST", "Source AMF GUAMI") ∧ x.supported = true)
  demands x := x.included = x.held
  respected := ⟨pathSwitchRequest, "Source AMF GUAMI", true, [group "GUAMI" []], [group "GUAMI" []]⟩
  broken := ⟨handoverCommand, "Target to Source Transparent Container", true, [group "Target NG-RAN Node to Source NG-RAN Node Transparent Container" []], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The content of an IE: its parts, or itself under one name for all if it has none. -/
def contentOf (i : Ie) : List Ie := if i.parts.isEmpty then [⟨"", i.value, []⟩] else i.parts
def includesWhatItHas.watch : Watch includesWhatItHas where
  read := observe fun m =>
    let content (l : List Ie) (name : String) := ((get l name).map contentOf).getD []
    each [(handoverCommand, handoverAcknowledge, "Target to Source Transparent Container"), (preparationFailure, handoverFailure, "Target to Source Failure Transparent Container")] (fun (x, from_, c) => (m.sending x).bind fun s => (m.was.sent from_).bind fun r =>
      if r.number < m.was.sentAt handoverRequired || !has r.message.ies c then none else some ⟨x, c, true, content r.message.ies c, content s.message.ies c⟩) ++
    match m.sending pathSwitchRequest with
      | some s => let name := "Source AMF GUAMI"; ((m.was.act "has available" none none name).bind (·.2.ies.head?)).toList.map fun i => ⟨pathSwitchRequest, name, m.supports s.source name, contentOf i, content s.message.ies name⟩
      | none => []

/-! ## Lists -/

/-- What a message has to list, by identifiers, and what it lists. `about`: see `listsDue`. `supported`: the node supports it.
From: 38.413 8.4.1.2, 38.413 8.4.2.2, 38.413 8.4.4.2 -/
structure ListDue where
  message : String
  about : String
  supported : Bool
  so : List Nat
  listed : List Nat
deriving DecidableEq

/-- What a list is about: the message, what is to be listed, the list, whether this is asked only "if supported", and whether the text defines the list as the list of exactly this. -/
def listsDue : List (String × String × String × Bool × Bool) := [("HANDOVER COMMAND", "PDU sessions that could not be admitted in the target", "PDU Session Resource to Release List", false, false),
  ("HANDOVER REQUEST", "MBS sessions that the UE has joined", "MBS Session Setup Request List", true, false),
  ("PATH SWITCH REQUEST", "QoS flows accepted", "QoS Flow Accepted List", false, true), ("PATH SWITCH REQUEST", "PDU sessions which failed to be set up", "PDU Session Resource Failed to Setup List", false, true)]

/-- Each one is in the list; the lists of the PATH SWITCH REQUEST have no other. The MBS sessions are listed in the transfer of the PDU session associated with them, by the SMF if it supports this. -/
abbrev listsWhatIsDue : Rule ListDue where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := ∃ l ∈ listsDue, l.1 = x.message ∧ l.2.1 = x.about ∧ (l.2.2.2.1 = true → x.supported = true)
  demands x := (∀ a ∈ x.so, a ∈ x.listed) ∧ ∀ l ∈ listsDue, l.1 = x.message ∧ l.2.1 = x.about ∧ l.2.2.2.2 = true → ∀ a ∈ x.listed, a ∈ x.so
  respected := ⟨pathSwitchRequest, "QoS flows accepted", true, [1, 2], [1, 2]⟩
  broken := ⟨handoverCommand, "PDU sessions that could not be admitted in the target", true, [6], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsWhatIsDue.watch : Watch listsWhatIsDue where
  read := observe fun m =>
    (match m.sending handoverCommand, m.was.sent handoverRequired, m.was.sent handoverAcknowledge with
      | some s, some q, some r => if r.number < q.number || (m.was.sent handoverRequest).any (fun h => has h.message.ies "No PDU Session Indication") then [] else
          [⟨handoverCommand, "PDU sessions that could not be admitted in the target", true, (q.message.sessionsIn preparation.list).filter fun k => !(r.message.sessionsIn handover.okList).contains k, s.message.sessionsIn preparation.failedList⟩]
      | _, _, _ => []) ++
    (match m.sending handoverRequest with
      | some s => each (s.message.sessionsIn handover.list) fun k => (m.was.numbersOf (m.was.sentAt handoverRequest) "the UE has joined MBS sessions" (some k)).map fun l =>
          ⟨handoverRequest, "MBS sessions that the UE has joined", ((m.was.session k).told.find? (·.2.what == "SMF")).any fun (_, a) => m.supports a.detail "MBS Session Setup Request List", l,
            (itemsIn (handover.asked s.message k) "MBS Session Setup Request List").filterMap (numberIn · "MBS Session ID")⟩
      | none => []) ++
    match m.sending pathSwitchRequest with
      | some s => let start := m.was.sentAt pathSwitchRequest
        ((m.was.numbersOf start "it failed to set up PDU sessions").map fun l => (⟨pathSwitchRequest, "PDU sessions which failed to be set up", true, l, s.message.sessionsIn "PDU Session Resource Failed to Setup List"⟩ : ListDue)).toList ++
        each (s.message.sessionsIn pathSwitch.list) fun k => (m.was.numbersOf start "it has accepted QoS flows" (some k)).map fun l => ⟨pathSwitchRequest, "QoS flows accepted", true, l, flowsIn (pathSwitch.asked s.message k) "QoS Flow Accepted List"⟩
      | none => []

/-! ## IEs due, and IEs allowed -/

/-- An occasion on which an IE belongs in a message, or may be in it or not. `supported`: the node supports what the text asks "if supported".
From: 38.413 8.4.1.2, 38.413 8.4.2.2, 38.413 8.4.2.4, 38.413 8.4.4.2, 38.413 8.4.6.2, 38.413 9.2.3.2 -/
structure IeOnOccasion where
  message : String
  occasion : String
  ie : String
  supported : Bool
  included : Bool
deriving DecidableEq

/-- The occasions of the messages of 38.413 8.7 to 8.18: the message, the occasion, the IE, whether only "if supported", and the IEs that it is in, `"Item"` for any item of a list. The occasion is one of the `facts` that the vocabulary lists, or what the message itself, or its request, shows. -/
def duePlaces : List (String × String × String × Bool × List String) :=
  let area := "the multicast session is location dependent"; let backup := "a backup AMF name is available for a GUAMI served"
  [("NG SETUP RESPONSE", "it supports IAB", "IAB Supported", false, []), ("NG SETUP RESPONSE", "it supports mobile IAB", "Mobile IAB Supported", false, []), ("NG SETUP RESPONSE", backup, "Backup AMF Name", false, ["Served GUAMI List"]),
    ("NG SETUP RESPONSE", "answer of the AIOTF", "AIOTF Name", false, []), ("NG SETUP RESPONSE", "answer of the AIOTF", "AIOTF Identifier", false, []),
    ("WRITE-REPLACE WARNING RESPONSE", "the warning message is already being broadcast", "Broadcast Completed Area List", false, []), ("PWS RESTART INDICATION", "the Emergency Area ID is available", "Emergency Area ID List for Restart", false, []),
    ("LOCATION REPORT", "PSCell asked for while Dual Connectivity is activated", "PSCell Information", false, ["User Location Information"]), ("SECONDARY RAT DATA USAGE REPORT", "any", "User Location Information", true, []),
    ("DISTRIBUTION SETUP REQUEST", area, "MBS Area Session ID", false, []), ("DISTRIBUTION RELEASE REQUEST", area, "MBS Area Session ID", false, []), ("MULTICAST SESSION UPDATE REQUEST", area, "MBS Area Session ID", false, []),
    ("DISTRIBUTION SETUP RESPONSE", "the request has no Shared NG-U Unicast TNL Information", "Shared NG-U Multicast TNL Information", false, ["MBS Distribution Setup Response Transfer"]),
    ("DISTRIBUTION RELEASE REQUEST", "unicast shared NG-U transport is used", "Shared NG-U Unicast TNL Information", false, ["MBS Distribution Release Request Transfer"])]

/-- An occasion, and the IE that it calls for; whether only "if supported". A HANDOVER REQUEST ACKNOWLEDGE has some of them for the UE, some for a PDU session admitted, a QoS flow set up, a DRB, an E-RAB or an MBS session; a PATH SWITCH REQUEST for each PDU session to be switched. -/
def iesDue : List (String × String × String × Bool) := [
  ("HANDOVER COMMAND", "intra-system handover", "PDU Session Resource Handover List", false), ("HANDOVER COMMAND", "handover to EPS or UTRA", "NAS Security Parameters from NG-RAN", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "data forwarding accepted for the QoS flow", "Data Forwarding Accepted", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "redundant transmission for the PDU session", "Redundant DL NG-U UP TNL Information", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "PDU session set up", "PDU Set based Handling Indicator", true),
  ("HANDOVER REQUEST ACKNOWLEDGE", "report of ECN marking or congestion information requested", "ECN Marking or Congestion Information Reporting Status", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "from E-UTRAN with a direct path, downlink data forwarding accepted for the E-RAB", "DL Forwarding UP TNL Information", true),
  ("HANDOVER REQUEST ACKNOWLEDGE", "inter-system handover with indirect data forwarding, downlink data forwarding accepted for a QoS flow", "DL Forwarding UP TNL Information", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "from E-UTRAN to a CAG cell", "NPN Access Information", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "DAPS handover requested for the DRB", "DAPS Response Information", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "direct forwarding path available from the node of the Source Node ID", "Direct Forwarding Path Availability", true),
  ("HANDOVER REQUEST ACKNOWLEDGE", "resources for data forwarding of the active MBS session", "Data Forwarding Response MRB List", false),
  ("PATH SWITCH REQUEST", "PDU session to be switched", "PDU Set based Handling Indicator", true), ("PATH SWITCH REQUEST", "PDU session to be switched", "ECN Marking or Congestion Information Reporting Status", true)] ++
  duePlaces.map fun (message, occasion, ie, support, _) => (message, occasion, ie, support)

/-- On each of these occasions, the message has the IE. -/
abbrev includesWhatIsDue : Rule IeOnOccasion where
  sources := [⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "9.2.3.2"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.3.2"⟩, ⟨"38.413", "8.12.1.2"⟩, ⟨"38.413", "8.15.1.2"⟩, ⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.2.2"⟩, ⟨"38.413", "8.18.5.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node"]
  applies x := ∃ d ∈ iesDue, d.1 = x.message ∧ d.2.1 = x.occasion ∧ d.2.2.1 = x.ie ∧ (d.2.2.2 = true → x.supported = true)
  demands x := x.included = true
  respected := ⟨handoverAcknowledge, "from E-UTRAN to a CAG cell", "NPN Access Information", true, true⟩
  broken := ⟨handoverCommand, "intra-system handover", "PDU Session Resource Handover List", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The occasions of a HANDOVER REQUEST ACKNOWLEDGE. -/
def Moment.dueInAcknowledge (m : Moment) (q r : SentMessage) : List IeOnOccasion :=
  let u := m.was; let start := q.number; let type := wordIn q.message.ies "Handover Type"; let fromEutran := type == some "EPSto5GS"; let source := sourceContainer q.message; let target := targetContainer r.message
  let so (fact : String) := u.isSo start fact == some true
  let row (is : Bool) (occasion ie support : String) (l : List Ie) : List IeOnOccasion := if is then [⟨handoverAcknowledge, occasion, ie, support == "" || m.supports r.source support, has l ie⟩] else []
  let drbs := (itemsIn source "PDU Session Resource Information List").flatMap fun i => (itemsIn i "DRBs to QoS Flows Mapping List").filter (has · "DAPS Request Information")
  row (fromEutran && so "the target cell is a CAG cell") "from E-UTRAN to a CAG cell" "NPN Access Information" "" r.message.ies ++
  row (has source "Source Node ID" && so "a direct forwarding path is available") "direct forwarding path available from the node of the Source Node ID" "Direct Forwarding Path Availability" "Source Node ID" target ++
  drbs.flatMap (fun d => row true "DAPS handover requested for the DRB" "DAPS Response Information" "" (itemWith target "DAPS Response Information List" "DRB ID" ((numberIn d "DRB ID").getD 0))) ++
  ((u.numbersOf start "it allocates resources for data forwarding of the MBS session").getD []).flatMap (fun b => row true "resources for data forwarding of the active MBS session" "Data Forwarding Response MRB List" "" (itemWith target "MBS Active Session Information Target to Source List" "MBS Session ID" b)) ++
  if has q.message.ies "No PDU Session Indication" then [] else (r.message.sessionsIn handover.okList).flatMap fun k =>
    let asked := handover.asked q.message k; let t := (handover.answered r.message k).getD []; let flows := (handover.askedFlows q.message k).map (·.1)
    let accepted := flows.filter fun f => u.isSo start "it accepts data forwarding" (some k) (some f) == some true
    let ecn := "ECN Marking or Congestion Information Reporting"
    accepted.flatMap (fun f => row (has (flowItem t "QoS Flow Setup Response List" f |>.getD []) "QoS Flow Identifier") "data forwarding accepted for the QoS flow" "Data Forwarding Accepted" "" ((flowItem t "QoS Flow Setup Response List" f).getD [])) ++
    row (has asked "Redundant UL NG-U UP TNL Information" && u.isSo start "it uses redundant transmission" (some k) == some true) "redundant transmission for the PDU session" "Redundant DL NG-U UP TNL Information" "" t ++
    row true "PDU session set up" "PDU Set based Handling Indicator" "PDU Set based Handling Indicator" t ++
    row (anywhere (ecn ++ " Request") 6 asked) "report of ECN marking or congestion information requested" (ecn ++ " Status") "" t ++
    (if fromEutran && wordIn asked "Direct Forwarding Path Availability" == some "direct path available" then ((u.numbersOf start "it accepts downlink data forwarding for E-RABs" (some k)).getD []).flatMap fun e =>
      row true "from E-UTRAN with a direct path, downlink data forwarding accepted for the E-RAB" "DL Forwarding UP TNL Information" "Direct Forwarding Path Availability" (itemWith t "Data Forwarding Response E-RAB List" "E-RAB ID" e) else []) ++
    row (type.any (· != "Intra5GS") && u.isSo start "direct data forwarding is applied" == some false && !accepted.isEmpty) "inter-system handover with indirect data forwarding, downlink data forwarding accepted for a QoS flow" "DL Forwarding UP TNL Information" "" t
/-- The occasions of `duePlaces`, for the message being sent. The MB-SMF writes the transfer of a DISTRIBUTION SETUP RESPONSE. -/
def Moment.duePlaced (m : Moment) : List IeOnOccasion := match m.anySending with
  | none => []
  | some s =>
    let u := m.was; let l := s.message.ies
    let is (occasion : String) : Bool :=
      if occasion == "any" then true
      else if occasion == "answer of the AIOTF" then (m.node s.source).kind == "AIOTF"
      else if occasion == "PSCell asked for while Dual Connectivity is activated" then u.saysSo "Dual Connectivity is activated" && (u.sent "LOCATION REPORTING CONTROL").any fun q => q.target == s.source && !(everywhere ["Location Reporting Request Type", "Additional Location Information"] q.message.ies).isEmpty
      else if occasion == "the request has no Shared NG-U Unicast TNL Information" then (u.sent "DISTRIBUTION SETUP REQUEST").any fun q => (everywhere ["MBS Distribution Setup Request Transfer", "Shared NG-U Unicast TNL Information"] q.message.ies).isEmpty
      else u.saysSo occasion
    (duePlaces.filter fun d => d.1 == s.message.name && is d.2.1).map fun (message, occasion, ie, support, path) => ⟨message, occasion, ie, !support || m.supports s.source ie, anywhere ie 3 (if path.isEmpty then l else (everywhere path l).flatMap (·.parts))⟩
def includesWhatIsDue.watch : Watch includesWhatIsDue where
  read := observe fun m => m.duePlaced ++
    (match m.answer handover with | some (q, r) => m.dueInAcknowledge q r | none => []) ++
    (match m.sending handoverCommand with
      | some s => each [("Intra5GS", "intra-system handover", preparation.okList), ("5GStoEPS", "handover to EPS or UTRA", "NAS Security Parameters from NG-RAN"), ("5GStoUTRA", "handover to EPS or UTRA", "NAS Security Parameters from NG-RAN")] fun (t, occasion, ie) =>
          if wordIn s.message.ies "Handover Type" == some t then some ⟨handoverCommand, occasion, ie, true, has s.message.ies ie⟩ else none
      | none => []) ++
    match m.sending pathSwitchRequest with
      | some s => (s.message.sessionsIn pathSwitch.list).flatMap fun k => if k == 0 then [] else ["PDU Set based Handling Indicator", "ECN Marking or Congestion Information Reporting Status"].map fun ie => ⟨pathSwitchRequest, "PDU session to be switched", ie, m.supports s.source ie, has (pathSwitch.asked s.message k) ie⟩
      | none => []

/-- An occasion on which the procedure text does not ask for an optional IE of a response, though it asks for it on another, and the IE. -/
def iesNotIndicated : List (String × String × String) := [
  ("DISTRIBUTION SETUP RESPONSE", "the request has Shared NG-U Unicast TNL Information", "Shared NG-U Multicast TNL Information")]

/-- On each of these occasions the response leaves the IE out: 4.1 keeps out of a response every optional IE that the text does not ask for, and the multicast address of the shared NG-U transport is asked for only when the NG-RAN node gave no unicast endpoint, which the MB-SMF then uses. -/
abbrev omitsWhatIsNotIndicated : Rule IeOnOccasion where
  sources := [⟨"38.413", "4.1"⟩, ⟨"38.413", "8.18.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := ∃ d ∈ iesNotIndicated, d.1 = x.message ∧ d.2.1 = x.occasion ∧ d.2.2 = x.ie
  demands x := x.included = false
  respected := ⟨"DISTRIBUTION SETUP RESPONSE", "the request has Shared NG-U Unicast TNL Information", "Shared NG-U Multicast TNL Information", true, false⟩
  broken := ⟨"DISTRIBUTION SETUP RESPONSE", "the request has Shared NG-U Unicast TNL Information", "Shared NG-U Multicast TNL Information", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The MB-SMF writes the transfer of a DISTRIBUTION SETUP RESPONSE; the request is the last DISTRIBUTION SETUP REQUEST about the same MBS session. -/
def omitsWhatIsNotIndicated.watch : Watch omitsWhatIsNotIndicated where
  read := observe fun m => match m.sending "DISTRIBUTION SETUP RESPONSE", m.was.sent "DISTRIBUTION SETUP REQUEST" with
    | some r, some q => let unicastGiven := !(everywhere ["MBS Distribution Setup Request Transfer", "Shared NG-U Unicast TNL Information"] q.message.ies).isEmpty
      if unicastGiven then [⟨"DISTRIBUTION SETUP RESPONSE", "the request has Shared NG-U Unicast TNL Information", "Shared NG-U Multicast TNL Information", true,
        !(everywhere ["MBS Distribution Setup Response Transfer", "Shared NG-U Multicast TNL Information"] r.message.ies).isEmpty⟩] else []
    | _, _ => []

/-- An occasion, the IE that may be in the message, or may be left out of it, and which of the two: `true`, it may be included; `false`, it may be omitted. Of the PATH SWITCH REQUEST ACKNOWLEDGE, the SMF writes the transfer. -/
def iesAllowed : List (String × String × String × Bool) := [
  ("HANDOVER REQUEST ACKNOWLEDGE", "data forwarding not possible for the PDU session", "DL Forwarding UP TNL Information", false), ("HANDOVER REQUEST ACKNOWLEDGE", "intra-system handover, data forwarding not possible for the PDU session", "Data Forwarding Response DRB List", false),
  ("HANDOVER REQUEST ACKNOWLEDGE", "intra-system handover, downlink data forwarding proposed and accepted for a QoS flow", "DL Forwarding UP TNL Information", true),
  ("HANDOVER REQUEST ACKNOWLEDGE", "intra-system handover, uplink data forwarding proposed and accepted for a QoS flow", "UL Forwarding UP TNL Information", true),
  ("HANDOVER REQUEST ACKNOWLEDGE", "intra-system handover, data forwarding accepted for the DRB", "DL Forwarding UP TNL Information", true),
  ("HANDOVER FAILURE", "the Allowed PNI-NPN List does not allow access to the target cell", "Cell CAG Information", true),
  ("PATH SWITCH REQUEST ACKNOWLEDGE", "User Plane Security Information received for the PDU session", "Security Indication", true),
  ("UPLINK RAN STATUS TRANSFER", "uplink forwarding accepted for the DRB", "Receive Status of UL PDCP SDUs", true), ("UE RADIO CAPABILITY INFO INDICATION", "paging specific UE radio capability information", "UE Radio Capability for Paging", true)]

/-- On each of these occasions the node may include the IE, or, if data forwarding is not possible, omit it. -/
abbrev mayIncludeOrOmit : Rule IeOnOccasion where
  sources := [⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.6.2"⟩, ⟨"38.413", "8.14.1.2"⟩]
  strength := .may
  actors := ["NG-RAN node", "SMF"]
  applies x := ∃ d ∈ iesAllowed, d.1 = x.message ∧ d.2.1 = x.occasion ∧ d.2.2.1 = x.ie
  demands x := (x.message, x.occasion, x.ie, x.included) ∈ iesAllowed
  respected := ⟨uplinkStatus, "uplink forwarding accepted for the DRB", "Receive Status of UL PDCP SDUs", true, true⟩
  broken := ⟨handoverFailure, "the Allowed PNI-NPN List does not allow access to the target cell", "Cell CAG Information", true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- What is in the alternatives for a PDCP-SN of 12 bits, or of 18 bits, for the uplink and for the downlink. -/
def bitsOf (item : List Ie) : List Ie := (item.filter fun i => i.name == "12 bits" || i.name == "18 bits").flatMap (·.parts)
/-- The DRBs of a status transfer, each with what is in its status for the uplink and for the downlink. -/
def statusOf (m : Message) : List (Nat × List Ie) := (itemsIn (partsIn m.ies "RAN Status Transfer Transparent Container") "DRBs Subject to Status Transfer List").filterMap fun i => (numberIn i "DRB ID").map (·, bitsOf i)
def mayIncludeOrOmit.watch : Watch mayIncludeOrOmit where
  read := observe fun m =>
    let row (is : Bool) (name occasion ie : String) (l : List Ie) : List IeOnOccasion := if is then [⟨name, occasion, ie, true, has l ie⟩] else []
    (match m.sending "UE RADIO CAPABILITY INFO INDICATION" with | some s => row true "UE RADIO CAPABILITY INFO INDICATION" "paging specific UE radio capability information" "UE Radio Capability for Paging" s.message.ies | none => []) ++
    (match m.result handover with
      | some (q, r) => let intra := wordIn q.message.ies "Handover Type" == some "Intra5GS"; let source := sourceContainer q.message
        (r.message.sessionsIn handover.okList).flatMap fun k => let t := (handover.answered r.message k).getD []; let asked := handover.asked q.message k
          let impossible := wordIn asked "Data Forwarding Not Possible" == some "data forwarding not possible"; let flows := (handover.askedFlows q.message k).map (·.1)
          let accepted (ie value fact : String) := flows.any fun f => wordIn (flowInformation source k f) ie == some value && m.was.isSo q.number fact (some k) (some f) == some true
          row impossible handoverAcknowledge "data forwarding not possible for the PDU session" "DL Forwarding UP TNL Information" t ++ row (impossible && intra) handoverAcknowledge "intra-system handover, data forwarding not possible for the PDU session" "Data Forwarding Response DRB List" t ++
          row (intra && accepted "DL Forwarding" "DL forwarding proposed" "it accepts data forwarding") handoverAcknowledge "intra-system handover, downlink data forwarding proposed and accepted for a QoS flow" "DL Forwarding UP TNL Information" t ++
          row (intra && accepted "UL Forwarding" "UL forwarding proposed" "it accepts uplink data forwarding") handoverAcknowledge "intra-system handover, uplink data forwarding proposed and accepted for a QoS flow" "UL Forwarding UP TNL Information" t ++
          if intra then ((m.was.numbersOf q.number "it accepts data forwarding for DRBs" (some k)).getD []).flatMap fun d => row true handoverAcknowledge "intra-system handover, data forwarding accepted for the DRB" "DL Forwarding UP TNL Information" (itemWith t "Data Forwarding Response DRB List" "DRB ID" d) else []
      | none => []) ++
    (match m.sending handoverFailure, m.was.pending handover with
      | some r, some q => row (m.was.isSo q.number "the Allowed PNI-NPN List allows access to the target cell" == some false) handoverFailure "the Allowed PNI-NPN List does not allow access to the target cell" "Cell CAG Information" (failureContainer r.message)
      | _, _ => []) ++
    (match m.answer pathSwitch with
      | some (q, r) => (r.message.sessionsIn pathSwitch.okList).flatMap fun k => row (has (pathSwitch.asked q.message k) "User Plane Security Information") pathSwitchAcknowledge "User Plane Security Information received for the PDU session" "Security Indication" ((pathSwitch.answered r.message k).getD [])
      | none => []) ++
    match m.sending uplinkStatus with
      | some s => ((m.was.numbersOf (m.was.sentAt handoverRequired) "it has accepted the uplink forwarding requested for DRBs").getD []).flatMap fun d => row true uplinkStatus "uplink forwarding accepted for the DRB" "Receive Status of UL PDCP SDUs" (((statusOf s.message).lookup d).getD [])
      | none => []

/-! ## The status of the DRBs -/

/-- A DRB whose status an UPLINK RAN STATUS TRANSFER, or an UPLINK RAN EARLY STATUS TRANSFER, has to give: one for which PDCP-SN and HFN status preservation applies, or one for which DAPS handover applies, unless the message has the alternative DL Discarding. `given`: the IEs that it has for this DRB, found by its DRB ID.
From: 38.413 8.4.6.2, 38.413 8.4.9.2 -/
structure DrbStatus where
  message : String
  given : List String
deriving DecidableEq

/-- The DRB is in the list with its DRB ID IE, and the UL COUNT Value IE and the DL COUNT Value IE, or, in an UPLINK RAN EARLY STATUS TRANSFER, the FIRST DL COUNT Value IE. -/
abbrev givesTheStatusOfEachDrb : Rule DrbStatus where
  sources := [⟨"38.413", "8.4.6.2"⟩, ⟨"38.413", "8.4.9.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ ["UPLINK RAN STATUS TRANSFER", "UPLINK RAN EARLY STATUS TRANSFER"]
  demands x := if x.message = "UPLINK RAN STATUS TRANSFER" then "UL COUNT Value" ∈ x.given ∧ "DL COUNT Value" ∈ x.given else "FIRST DL COUNT Value" ∈ x.given
  respected := ⟨uplinkEarlyStatus, ["FIRST DL COUNT Value"]⟩
  broken := ⟨uplinkStatus, ["UL COUNT Value"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The DRBs of an early status transfer, with the COUNT of the first downlink SDU forwarded, or with the one below which they are to be discarded. -/
def earlyStatusOf (m : Message) : List (Nat × List Ie) := let c := partsIn m.ies "Early Status Transfer Transparent Container"
  (itemsIn (partsIn c "First DL COUNT") "DRBs Subject To Early Status Transfer List" ++ itemsIn (partsIn c "DL Discarding") "DRBs Subject To DL Discarding List").filterMap fun i => (numberIn i "DRB ID").map (·, bitsOf i)
def givesTheStatusOfEachDrb.watch : Watch givesTheStatusOfEachDrb where
  read := observe fun m => [(uplinkStatus, "PDCP-SN and HFN status preservation applies to DRBs", statusOf), (uplinkEarlyStatus, "DAPS handover applies to DRBs", earlyStatusOf)].flatMap fun (x, fact, status) => match m.sending x with
    | some s => if has (partsIn s.message.ies "Early Status Transfer Transparent Container") "DL Discarding" then [] else ((m.was.numbersOf (m.was.sentAt handoverRequired) fact).getD []).map fun d => ⟨x, (((status s.message).lookup d).getD []).map (·.name)⟩
    | none => []

/-! ## NGAP IE Support Information -/

/-- An NGAP Protocol IE-Id in the NGAP IE Support Information Request List IE of the source container of a HANDOVER REQUEST, and what the answer says of it. `able`: the target NG-RAN node supports to answer such a request. `functionality`: it has information that the functionality of this IE is supported, or that it is not, on the interface instance of the request. `received`: this IE was in the HANDOVER REQUEST. `support`, `presence`: the NGAP Protocol IE Support Information IE and the NGAP Protocol IE Presence Information IE for it, in the container of the answer.
From: 38.413 8.4.2.2, 38.413 8.4.2.3 -/
structure SupportAnswer where
  answer : String
  able : Bool
  functionality : Bool
  received : Bool
  support : Option String
  presence : Option String
deriving DecidableEq

/-- The HANDOVER REQUEST ACKNOWLEDGE, or the HANDOVER FAILURE, says for each IE whether its functionality is supported and whether the IE was received; the value for one that was not is written "not present" in 38.413 9.3.1.241. -/
abbrev answersOnIeSupport : Rule SupportAnswer where
  sources := [⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.3"⟩, ⟨"38.413", "9.3.1.240"⟩, ⟨"38.413", "9.3.1.241"⟩, ⟨"38.413", "9.3.1.242"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.answer ∈ ["HANDOVER REQUEST ACKNOWLEDGE", "HANDOVER FAILURE"] ∧ x.able = true
  demands x := x.support = some (if x.functionality = true then "supported" else "not-supported") ∧ x.presence ∈ (if x.received = true then [some "present"] else [some "not-present", some "not present"])
  respected := ⟨handoverFailure, true, true, false, some "supported", some "not-present"⟩
  broken := ⟨handoverAcknowledge, true, false, true, some "supported", some "present"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersOnIeSupport.watch : Watch answersOnIeSupport where
  read := observe fun m => [(handoverAcknowledge, targetContainer), (handoverFailure, failureContainer)].flatMap fun (x, content) => match m.sending x, m.was.pending handover with
    | some r, some q => let id := "NGAP Protocol IE-Id"
      each (itemsIn (sourceContainer q.message) "NGAP IE Support Information Request List") fun i => (numberIn i id).bind fun n => (m.was.since q.number "knows the support of an IE" none none (toString n)).map fun a =>
        let said := itemWith (content r.message) "NGAP IE Support Information Response List" id n
        ⟨x, m.supports r.source "NGAP IE Support Information Request List", a.numbers.getD 1 0 == 1, a.numbers.getD 2 0 == 1, wordIn said "NGAP Protocol IE Support Information", wordIn said "NGAP Protocol IE Presence Information"⟩
    | _, _ => []

end FiveG.Ngap
