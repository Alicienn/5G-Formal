import FiveG.Ngap.ContextScenarios
import FiveG.Ngap.Elements

/-! The principles of 38.413 that hold for all messages: the optional IEs of a response (4.1), what NGAP expects of the signalling transport (6), the order of the bits of a BIT STRING (9.0), and what the columns of the tables mean (9.1). The rest of 4.1 is in `answersWithTheOutcome` and `givesAppropriateCause`; the rest of 9.1 in the rules that read the tables, which cite it. -/
namespace FiveG.Ngap

/-! ## 4.1: the optional IEs of a response -/

/-- The optional IEs at the top of a response message, other than the Criticality Diagnostics IE, that no procedure text of clause 8 speaks of for this message: the text never says that they are included. Found by a script over the tables of 9.2 and the text of clause 8; every other optional IE of a response is named by the text of its procedure. -/
def neverIndicated : List (String × List String) := [("BROADCAST SESSION SETUP RESPONSE", ["MBS Session Setup Response Transfer"]),
  ("BROADCAST SESSION SETUP FAILURE", ["MBS Session Setup Failure Transfer"]), ("BROADCAST SESSION MODIFICATION RESPONSE", ["MBS Session Modification Response Transfer"]),
  ("BROADCAST SESSION MODIFICATION FAILURE", ["MBS Session Modification Failure Transfer"]), ("DISTRIBUTION SETUP FAILURE", ["MBS Area Session ID"]), ("MULTICAST SESSION UPDATE FAILURE", ["MBS Area Session ID"])]

/-- A response, the message of the successful or of the unsuccessful outcome of a procedure with two messages or more, includes an optional IE only if the text of its procedure says that it is included: none of those of `neverIndicated`. The Criticality Diagnostics IE is left to clause 10. -/
abbrev includesOnlyIndicatedIes : Rule Message where
  sources := [⟨"38.413", "4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ e ∈ neverIndicated, e.1 = x.name
  demands x := ∀ e ∈ neverIndicated, e.1 = x.name → ∀ n ∈ e.2, has x.ies n = false
  respected := { name := "DISTRIBUTION SETUP FAILURE", ies := [num "MBS Session ID" 1, group "MBS Distribution Setup Unsuccessful Transfer" [word "Cause" "Unspecified"], word "Cause" "Unspecified"] }
  broken := { name := "DISTRIBUTION SETUP FAILURE", ies := [num "MBS Session ID" 1, num "MBS Area Session ID" 2, group "MBS Distribution Setup Unsuccessful Transfer" [word "Cause" "Unspecified"], word "Cause" "Unspecified"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesOnlyIndicatedIes.watch : Watch includesOnlyIndicatedIes where read := observe messageSent

/-! ## 6: what NGAP expects of the signalling transport -/

/-- What the signalling transport of a node did for NGAP: `service` "notifies a break", when the signalling connection broke, whether NGAP was told; "delivers in sequence", whether it delivered the messages of a peer in the order in which they were sent.
From: 38.413 6 -/
structure TransportService where
  service : String
  given : Bool
deriving DecidableEq

/-- When the signalling connection breaks, the signalling transport notifies NGAP. -/
abbrev notifiesBrokenConnection : Rule TransportService where
  sources := [⟨"38.413", "6"⟩]
  strength := .must
  actors := ["signalling transport"]
  applies x := x.service = "notifies a break"
  demands x := x.given = true
  respected := ⟨"notifies a break", true⟩
  broken := ⟨"notifies a break", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "Whether the transport of a node tells its NGAP layer is inside the node; on the wire only the loss of the association shows."
def notifiesBrokenConnection.watch : Watch notifiesBrokenConnection where
  read := observe fun m => match m.telling "signalling connection breaks" with | some (_, a) => [⟨"notifies a break", a.yes⟩] | none => []

/-- The signalling connection delivers the NGAP messages in sequence: in the order in which their sender sent them. -/
abbrev deliversInSequence : Rule TransportService where
  sources := [⟨"38.413", "6"⟩]
  strength := .must
  actors := ["signalling transport"]
  applies x := x.service = "delivers in sequence"
  demands x := x.given = true
  respected := ⟨"delivers in sequence", true⟩
  broken := ⟨"delivers in sequence", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "A capture on one side shows the order of the packets there; the order in which the transport of the receiver hands them to NGAP is inside it."
def deliversInSequence.watch : Watch deliversInSequence where
  read := observe fun m => match m.telling "delivers in sequence" with | some (_, a) => [⟨"delivers in sequence", a.yes⟩] | none => []

/-! ## 9.0: the order of the bits -/

/-- A BIT STRING IE that a node sends, by its name, with the bits that the node said it holds, in the order that 9.0 gives, and the bits that it sent.
From: 38.413 9.0 -/
structure BitsSent where
  ie : String
  meant : List Bool
  sent : List Bool
deriving DecidableEq

/-- The IEs whose description says itself how their bits are placed: those of the UE Security Capabilities, which map bits of a NAS IE in their own way. -/
def ownBitOrder : List String := ["NR Encryption Algorithms", "NR Integrity Protection Algorithms", "E-UTRA Encryption Algorithms", "E-UTRA Integrity Protection Algorithms"]

/-- Where the description of the IE says nothing else, the first bit of a BIT STRING, the leftmost, is the most significant and the last one the least significant; a BIT STRING taken from another specification has as its first bit the first bit of that information. -/
abbrev bitsInTheirOrder : Rule BitsSent where
  sources := [⟨"38.413", "9.0"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.ie ∉ ownBitOrder
  demands x := x.sent = x.meant
  respected := ⟨"gNB ID", [false, true, false, true], [false, true, false, true]⟩
  broken := ⟨"gNB ID", [false, true, false, true], [true, false, true, false]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The binary digits of a number, the most significant first, on so many bits. -/
def msbFirst (n size : Nat) : List Bool := (List.range size).map fun i => n / 2 ^ (size - 1 - i) % 2 == 1
/-- What was said since the last message, of the bits of the next one. -/
def UeView.bitsSaid (u : UeView) : List Act :=
  let start := (u.last.head?.map (·.2.number)).getD 0
  (u.told.filter fun (n, a) => start < n && (a.what == "carries bits" || a.what == "carries a number")).map (·.2)
def bitsInTheirOrder.watch : Watch bitsInTheirOrder where
  read := observe fun m => match m.anySending with
    | some s => m.was.bitsSaid.flatMap fun a => let path := a.ies.map (·.name)
      (follow none none path s.message.ies).filterMap fun i => i.value.bits?.map fun b =>
        ⟨path.getLastD "", if a.what == "carries bits" then a.numbers.map (· == 1) else msbFirst (a.numbers.headD 0) b.length, b⟩
    | none => []

/-! ## 9.1: what the columns of a table mean -/

/-- An optional IE of the table of a message, at the top of the message, and whether the message that is sent includes it.
From: 38.413 9.1.1 -/
structure OptionalIe where
  message : String
  ie : String
  included : Bool
deriving DecidableEq

/-- An IE marked O may be included in the message, or left out. -/
abbrev mayIncludeOptionalIes : Rule OptionalIe where
  sources := [⟨"38.413", "9.1.1"⟩]
  strength := .may
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.message ∧ ∃ r ∈ t.rows, r.path = [x.ie] ∧ r.mandatory = false
  demands x := x.included = true
  respected := ⟨"HANDOVER FAILURE", "Criticality Diagnostics", true⟩
  broken := ⟨"HANDOVER FAILURE", "Criticality Diagnostics", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIncludeOptionalIes.watch : Watch mayIncludeOptionalIes where
  read := observe fun m => match m.anySending with
    | some s => (messageTables.filter (·.name == s.message.name)).flatMap fun t => t.rows.filterMap fun r => match r.path with
      | [n] => if r.mandatory then none else some ⟨t.name, n, (writtenAs n).any (has s.message.ies)⟩
      | _ => none
    | none => []

/-- The names of the table of a message that never have a criticality: "–" in every row with that name. -/
def withoutCriticality (t : MessageTable) (n : String) : Bool := t.rows.any (·.name == n) && t.rows.all fun r => r.name != n || r.criticality == none

/-- Where the criticality column of the table has "–", the message applies no criticality to the IE. -/
abbrev noCriticalityWhereNone : Rule Message where
  sources := [⟨"38.413", "9.1.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.criticality ≠ [] ∧ ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ c ∈ x.criticality, withoutCriticality t c.1 = false
  respected := simpleRelease
  broken := { simpleRelease with criticality := [("Message Type", .reject), ("PDU Session ID", .reject)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCriticalityWhereNone.watch : Watch noCriticalityWhereNone where read := observe messageSent

/-- The repetitions of an IE whose criticality is given for each one, EACH in the table, all have the same criticality value. -/
abbrev sameCriticalityForRepetitions : Rule Message where
  sources := [⟨"38.413", "9.1.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := ∃ c ∈ x.criticality, (x.criticality.filter (·.1 == c.1)).length > 1
  demands x := ∀ c ∈ x.criticality, ∀ d ∈ x.criticality, c.1 = d.1 → c.2 = d.2
  respected := { simpleRelease with criticality := [("Message Type", .reject), ("Item", .ignore), ("Item", .ignore)] }
  broken := { simpleRelease with criticality := [("Message Type", .reject), ("Item", .ignore), ("Item", .reject)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameCriticalityForRepetitions.watch : Watch sameCriticalityForRepetitions where read := observe messageSent

/-! ## A course where the principles are at work -/

/-- The number 140 is the interface of the gNB with AMF1: a setup where the gNB says the number of its gNB ID, a warning whose Message Identifier comes from TS 23.041, a reset, and a break of the signalling connection. The UE 141 has a handover that fails, and the MBS session 142 a distribution that fails. -/
def principlesScenario : List Event := inOrder (
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "AMF1" "AMF"] ++
  inNode "gNB" 140 [.carriesNumber ["Global RAN Node ID", "Global gNB ID", "gNB ID"] 5] ++
  [msg "gNB" "AMF1" "NG SETUP REQUEST" [group "Global RAN Node ID" [group "Global gNB ID" [num "PLMN Identity" 20895, bits "gNB ID" "0000000000000000000101"]], word "Default Paging DRX" "128"] [("Message Type", .reject), ("Global RAN Node ID", .reject)] 140,
    msg "AMF1" "gNB" "NG SETUP RESPONSE" [word "AMF Name" "AMF1", num "Relative AMF Capacity" 100, word "UE Retention Information" "ues-retained"] [] 140] ++
  inNode "AMF1" 140 [.carriesBits ["Message Identifier"] [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0]] ++
  [msg "AMF1" "gNB" "WRITE-REPLACE WARNING REQUEST" [bits "Message Identifier" "0001000100000010", bits "Serial Number" "0000000000000001", num "Repetition Period" 10, num "Number of Broadcasts Requested" 1] [] 140,
    msg "AMF1" "gNB" "NG RESET" [word "Cause" "O&M intervention", group "Part of NG interface" [list "UE-associated Logical NG-connection List" [[num "AMF UE NGAP ID" 70], [num "AMF UE NGAP ID" 71]]]]
      [("Message Type", .reject), ("UE-associated Logical NG-connection Item", .reject), ("UE-associated Logical NG-connection Item", .reject)] 140] ++
  inNode "gNB" 140 [.delivers "AMF1", .connectionBreaks "AMF1"] ++
  [msg "gNB" "AMF1" "HANDOVER FAILURE" [num "AMF UE NGAP ID" 70, word "Cause" "Unspecified"] [("Message Type", .reject), ("AMF UE NGAP ID", .ignore)] 141,
    msg "AMF1" "gNB" "DISTRIBUTION SETUP FAILURE" [num "MBS Session ID" 1, group "MBS Distribution Setup Unsuccessful Transfer" [word "Cause" "Unspecified"], word "Cause" "Unspecified"] [("Message Type", .reject)] 142])

def principlesSubject : Subject where
  title := "NGAP: principles of the procedures, the transport and the tables"
  members := [⟨includesOnlyIndicatedIes.watch⟩, ⟨notifiesBrokenConnection.watch⟩, ⟨deliversInSequence.watch⟩, ⟨bitsInTheirOrder.watch⟩, ⟨mayIncludeOptionalIes.watch⟩,
    ⟨noCriticalityWhereNone.watch⟩, ⟨sameCriticalityForRepetitions.watch⟩]
  scenario := principlesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
