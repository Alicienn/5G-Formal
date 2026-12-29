import FiveG.Ngap.State

/-! The messages of PDU session management and of the transport of NAS messages (38.413 9.2.1, 9.2.5), and who sends them. -/
namespace FiveG.Ngap

/-! ## The tables of 9.2.1 and 9.2.5 -/

/-- A row of the table of a message. `path`: the IE, or the list and then the IE in each of its items. `mandatory`: M, or a list with range 1. `criticality`: the Assigned Criticality, `none` when it is "-". `isList`: a list of PDU sessions, with 1 to 256 items.
From: 38.413 9.1 -/
structure IeRow where
  path : List String
  mandatory : Bool
  criticality : Option IeCriticality
  isList : Bool := false
deriving DecidableEq

/-- The table of a message, with its direction.
From: 38.413 9.2.1, 38.413 9.2.5 -/
structure MessageTable where
  name : String
  source : String
  target : String
  rows : List IeRow
deriving DecidableEq

def must_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], true, some c, false⟩
def may_ (name : String) (c : IeCriticality) : IeRow := ⟨[name], false, some c, false⟩
/-- A list of PDU sessions whose items have a PDU Session ID and this transfer. -/
def sessions_ (name transfer : String) (mandatory : Bool) (c : IeCriticality) : List IeRow := [⟨[name], mandatory, some c, true⟩, ⟨[name, "PDU Session ID"], true, none, false⟩, ⟨[name, transfer], true, none, false⟩]
/-- The Message Type and the two identifiers of the UE. -/
def heads_ (type ids : IeCriticality) : List IeRow := [must_ "Message Type" type, must_ "AMF UE NGAP ID" ids, must_ "RAN UE NGAP ID" ids]

def setupRequestTable : MessageTable := ⟨"PDU SESSION RESOURCE SETUP REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore, may_ "NAS-PDU" .reject] ++ sessions_ "PDU Session Resource Setup Request List" "PDU Session Resource Setup Request Transfer" true .reject ++
  [⟨["PDU Session Resource Setup Request List", "PDU Session NAS-PDU"], false, none, false⟩, ⟨["PDU Session Resource Setup Request List", "S-NSSAI"], true, none, false⟩,
    ⟨["PDU Session Resource Setup Request List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩, may_ "UE Aggregate Maximum Bit Rate" .ignore, may_ "UE Slice Maximum Bit Rate List" .ignore]⟩
def setupResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE SETUP RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Setup Response List" "PDU Session Resource Setup Response Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Setup List" "PDU Session Resource Setup Unsuccessful Transfer" false .ignore ++ [may_ "Criticality Diagnostics" .ignore, may_ "User Location Information" .ignore]⟩
def releaseCommandTable : MessageTable := ⟨"PDU SESSION RESOURCE RELEASE COMMAND", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore, may_ "NAS-PDU" .ignore] ++ sessions_ "PDU Session Resource to Release List" "PDU Session Resource Release Command Transfer" true .reject⟩
def releaseResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE RELEASE RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Released List" "PDU Session Resource Release Response Transfer" true .ignore ++ [may_ "User Location Information" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def modifyRequestTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", "AMF", "NG-RAN node",
  heads_ .reject .reject ++ [may_ "RAN Paging Priority" .ignore] ++ sessions_ "PDU Session Resource Modify Request List" "PDU Session Resource Modify Request Transfer" true .reject ++
  [⟨["PDU Session Resource Modify Request List", "NAS-PDU"], false, none, false⟩, ⟨["PDU Session Resource Modify Request List", "S-NSSAI"], false, some .reject, false⟩,
    ⟨["PDU Session Resource Modify Request List", "PDU Session Expected UE Activity Behaviour"], false, some .ignore, false⟩]⟩
def modifyResponseTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY RESPONSE", "NG-RAN node", "AMF",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Modify Response List" "PDU Session Resource Modify Response Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Modify List" "PDU Session Resource Modify Unsuccessful Transfer" false .ignore ++ [may_ "User Location Information" .ignore, may_ "Criticality Diagnostics" .ignore]⟩
def notifyTable : MessageTable := ⟨"PDU SESSION RESOURCE NOTIFY", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ sessions_ "PDU Session Resource Notify List" "PDU Session Resource Notify Transfer" false .reject ++
  sessions_ "PDU Session Resource Released List" "PDU Session Resource Notify Released Transfer" false .ignore ++ [may_ "User Location Information" .ignore]⟩
def modifyIndicationTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY INDICATION", "NG-RAN node", "AMF",
  heads_ .reject .reject ++ sessions_ "PDU Session Resource Modify Indication List" "PDU Session Resource Modify Indication Transfer" true .reject ++ [may_ "User Location Information" .ignore]⟩
def modifyConfirmTable : MessageTable := ⟨"PDU SESSION RESOURCE MODIFY CONFIRM", "AMF", "NG-RAN node",
  heads_ .reject .ignore ++ sessions_ "PDU Session Resource Modify Confirm List" "PDU Session Resource Modify Confirm Transfer" false .ignore ++
  sessions_ "PDU Session Resource Failed to Modify List" "PDU Session Resource Modify Indication Unsuccessful Transfer" false .ignore ++ [may_ "Criticality Diagnostics" .ignore]⟩
def initialUeTable : MessageTable := ⟨"INITIAL UE MESSAGE", "NG-RAN node", "AMF",
  [must_ "Message Type" .ignore, must_ "RAN UE NGAP ID" .reject, must_ "NAS-PDU" .reject, must_ "User Location Information" .reject, must_ "RRC Establishment Cause" .ignore, may_ "5G-S-TMSI" .reject, may_ "AMF Set ID" .ignore,
    may_ "UE Context Request" .ignore, may_ "Allowed NSSAI" .reject, may_ "Source to Target AMF Information Reroute" .ignore, may_ "Selected PLMN Identity" .ignore, may_ "IAB Node Indication" .reject, may_ "CE-mode-B Support Indicator" .reject,
    may_ "LTE-M Indication" .ignore, may_ "EDT Session" .ignore, may_ "Authenticated Indication" .ignore, may_ "NPN Access Information" .reject, may_ "RedCap Indication" .ignore, may_ "Selected NID" .ignore, may_ "Mobile IAB Node Indication" .reject,
    may_ "Partially Allowed NSSAI" .ignore, may_ "eRedCap Indication" .ignore, may_ "AUN3 Device Access Information" .ignore, may_ "GUAMI" .ignore, may_ "GUAMI Type" .ignore, may_ "Requested NSSAI" .ignore]⟩
def downlinkNasTable : MessageTable := ⟨"DOWNLINK NAS TRANSPORT", "AMF", "NG-RAN node",
  heads_ .ignore .reject ++ [may_ "Old AMF" .reject, may_ "RAN Paging Priority" .ignore, must_ "NAS-PDU" .reject, may_ "Mobility Restriction List" .ignore, may_ "Index to RAT/Frequency Selection Priority" .ignore, may_ "UE Aggregate Maximum Bit Rate" .ignore,
    may_ "Allowed NSSAI" .reject, may_ "SRVCC Operation Possible" .ignore, may_ "Enhanced Coverage Restriction" .ignore, may_ "Extended Connected Time" .ignore, may_ "UE Differentiation Information" .ignore, may_ "CE-mode-B Restricted" .ignore,
    may_ "UE Radio Capability" .ignore, may_ "UE Capability Info Request" .ignore, may_ "End Indication" .ignore, may_ "UE Radio Capability ID" .reject, may_ "Target NSSAI Information" .ignore, may_ "Masked IMEISV" .ignore,
    may_ "Partially Allowed NSSAI" .ignore, may_ "Mobile IAB Authorized" .ignore, may_ "Extended Old AMF" .ignore]⟩
def uplinkNasTable : MessageTable := ⟨"UPLINK NAS TRANSPORT", "NG-RAN node", "AMF",
  heads_ .ignore .reject ++ [must_ "NAS-PDU" .reject, must_ "User Location Information" .ignore, may_ "W-AGF Identity Information" .reject, may_ "TNGF Identity Information" .reject, may_ "TWIF Identity Information" .reject]⟩
def nonDeliveryTable : MessageTable := ⟨"NAS NON DELIVERY INDICATION", "NG-RAN node", "AMF", heads_ .ignore .reject ++ [must_ "NAS-PDU" .ignore, must_ "Cause" .ignore]⟩
def rerouteTable : MessageTable := ⟨"REROUTE NAS REQUEST", "AMF", "NG-RAN node",
  [must_ "Message Type" .reject, must_ "RAN UE NGAP ID" .reject, may_ "AMF UE NGAP ID" .ignore, must_ "NGAP Message" .reject, must_ "AMF Set ID" .reject, may_ "Allowed NSSAI" .reject, may_ "Source to Target AMF Information Reroute" .ignore, may_ "Partially Allowed NSSAI" .ignore]⟩

def messageTables : List MessageTable := [setupRequestTable, setupResponseTable, releaseCommandTable, releaseResponseTable, modifyRequestTable, modifyResponseTable, notifyTable, modifyIndicationTable, modifyConfirmTable,
  initialUeTable, downlinkNasTable, uplinkNasTable, nonDeliveryTable, rerouteTable]

/-- The IE is there: in the message, or in every item of the list. The Message Type is the name of the message. -/
def IeRow.isIn (r : IeRow) (l : List Ie) : Bool := match r.path with
  | ["Message Type"] => true
  | [x] => has l x
  | [x, y] => (itemsIn l x).all (has · y)
  | _ => false
/-- How many times it is there, at most in one item. -/
def IeRow.times (r : IeRow) (l : List Ie) : Nat := match r.path with
  | [x] => l.countP (·.name == x)
  | [x, y] => ((itemsIn l x).map fun i => i.countP (·.name == y)).foldl max 0
  | _ => 0

/-! ## Examples of messages -/

def ids : List Ie := [num "AMF UE NGAP ID" 70, num "RAN UE NGAP ID" 5]
def slice1 : Ie := raw "S-NSSAI" [1]
def slice2 : Ie := raw "S-NSSAI" [2, 0, 0, 1]
def location : Ie := group "User Location Information" [group "NR user location information" [num "NR CGI" 7, group "TAI" [num "PLMN Identity" 20895, num "TAC" 1]]]
def simpleRelease : Message := { name := release.request, ies := ids ++ [list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release"]]], criticality := [("Message Type", .reject), ("NAS-PDU", .ignore), ("PDU Session Resource to Release List", .reject)] }
def simpleInitial : Message := { name := initialUe, ies := [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [126, 0], location, word "RRC Establishment Cause" "mo-Signalling", word "UE Context Request" "requested"] }
def simpleReroute : Message := { name := rerouteNas, ies := [num "RAN UE NGAP ID" 5, group "NGAP Message" [group initialUe simpleInitial.ies], num "AMF Set ID" 9] }

/-! ## Who sends what -/

/-- A message on its way: its name, and what its sender and its receiver are.
From: 38.413 9.2 -/
structure Passage where
  message : String
  source : String
  target : String
deriving DecidableEq

def allMessageClauses : List Source := [⟨"38.413", "9.2.1.1"⟩, ⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩, ⟨"38.413", "9.2.1.9"⟩,
  ⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.4"⟩, ⟨"38.413", "9.2.5.5"⟩]

/-- Each message goes in its direction: a node of the kind that initiates the procedure, or responds, sends it to a node of the other kind. -/
abbrev sentInItsDirection : Rule Passage where
  sources := allMessageClauses ++ [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.6.3.2"⟩, ⟨"38.413", "8.6.4.2"⟩, ⟨"38.413", "8.6.5.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.message
  demands x := ∀ t ∈ messageTables, t.name = x.message → x.source = t.source ∧ x.target = t.target
  respected := ⟨"PDU SESSION RESOURCE SETUP REQUEST", "AMF", "NG-RAN node"⟩
  broken := ⟨"PDU SESSION RESOURCE NOTIFY", "AMF", "NG-RAN node"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- An ng-eNB is an NG-RAN node. -/
def NodeView.side (n : NodeView) : String := if n.isRan then "NG-RAN node" else n.kind
def sentInItsDirection.watch : Watch sentInItsDirection where
  read := observe fun m => match m.anySending with
    | some s => let a := (m.node s.source).side; let b := (m.node s.target).side; if a == "" || b == "" then [] else [⟨s.message.name, a, b⟩]
    | none => []

/-! ## What a message is made of -/

def messageSent (m : Moment) : List Message := (m.anySending.map (·.message)).toList

/-- Every IE with presence M is there, in the message and in each item of its lists; so is every list with range 1. -/
abbrev hasMandatoryIes : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.mandatory = true → r.isIn x.ies = true
  respected := simpleRelease
  broken := { simpleRelease with ies := [num "AMF UE NGAP ID" 70, list release.list [sessionItem 5 release.transfer [word "Cause" "Normal Release"]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hasMandatoryIes.watch : Watch hasMandatoryIes where read := observe messageSent

/-- Each IE of the table comes at most once, in the message or in an item, and a list of PDU sessions that is there has 1 to 256 items. -/
abbrev listsWithinRange : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ r ∈ t.rows, r.times x.ies ≤ 1 ∧ (r.isList = true → r.isIn x.ies = true → 1 ≤ (r.path.flatMap (itemsIn x.ies)).length ∧ (r.path.flatMap (itemsIn x.ies)).length ≤ 256)
  respected := simpleRelease
  broken := { simpleRelease with ies := ids ++ [list release.list []] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsWithinRange.watch : Watch listsWithinRange where read := observe messageSent

/-- Where the message gives the criticality of an IE, it is the Assigned Criticality of the table. -/
abbrev criticalityAsAssigned : Rule Message where
  sources := allMessageClauses
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.criticality ≠ [] ∧ ∃ t ∈ messageTables, t.name = x.name
  demands x := ∀ t ∈ messageTables, t.name = x.name → ∀ c ∈ x.criticality, ∀ r ∈ t.rows, r.path.getLast? = some c.1 → r.criticality ≠ none → r.criticality = some c.2
  respected := simpleRelease
  broken := { simpleRelease with criticality := [("PDU Session Resource to Release List", .ignore)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalityAsAssigned.watch : Watch criticalityAsAssigned where read := observe messageSent

/-- The IEs of 9.2.5.1 that are ENUMERATED in the table itself, with their values. -/
def enumeratedIes : List (String × List String) := [("UE Context Request", ["requested"]), ("IAB Node Indication", ["true"]), ("EDT Session", ["true"]), ("Authenticated Indication", ["true"]), ("Mobile IAB Node Indication", ["true"]),
  ("eRedCap Indication", ["true"]), ("GUAMI Type", ["native", "mapped"])]

abbrev enumeratedValues : Rule Message where
  sources := [⟨"38.413", "9.2.5.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.name = "INITIAL UE MESSAGE" ∧ ∃ e ∈ enumeratedIes, has x.ies e.1 = true
  demands x := ∀ e ∈ enumeratedIes, has x.ies e.1 = true → ∃ w ∈ e.2, wordIn x.ies e.1 = some w
  respected := simpleInitial
  broken := { simpleInitial with ies := [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [126, 0], location, word "RRC Establishment Cause" "mo-Signalling", word "GUAMI Type" "requested"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enumeratedValues.watch : Watch enumeratedValues where read := observe messageSent

/-- An OCTET STRING of a message that contains something: the message, the list of PDU sessions if it is in one, the name of the row and what it contains.
From: 38.413 9.2.1, 38.413 9.2.5 -/
structure ContainerRow where
  message : String
  list : String
  name : String
  contains : String
deriving DecidableEq

def containerRows : List ContainerRow :=
  [setup, modify, indication].flatMap (fun p => [⟨p.request, p.list, p.transfer, p.transfer⟩, ⟨p.response, p.okList, p.okTransfer, p.okTransfer⟩, ⟨p.response, p.failedList, p.failedTransfer, p.failedTransfer⟩]) ++
  [⟨release.request, release.list, release.transfer, release.transfer⟩, ⟨release.response, release.okList, release.okTransfer, release.okTransfer⟩, ⟨notify.request, notify.list, notify.transfer, notify.transfer⟩,
    ⟨notify.request, notify.failedList, notify.failedTransfer, notify.failedTransfer⟩, ⟨"UPLINK NAS TRANSPORT", "", "W-AGF Identity Information", "WAgfInfo"⟩, ⟨"UPLINK NAS TRANSPORT", "", "TNGF Identity Information", "TngfInfo"⟩,
    ⟨"UPLINK NAS TRANSPORT", "", "TWIF Identity Information", "TwifInfo"⟩, ⟨"REROUTE NAS REQUEST", "", "NGAP Message", "INITIAL UE MESSAGE"⟩]

/-- The IE holds what it has to contain: the IEs of the one with the same name, or one with that name. Octets that cannot be read as this are written `raw`. -/
def Ie.contains (i : Ie) (what : String) : Bool := i.value == .none_ && (i.name == what || i.parts.map (·.name) == [what])
def ContainerRow.found (r : ContainerRow) (m : Message) : List Ie := if m.name == r.message then follow none none [r.name] m.ies ++ (itemsIn m.ies r.list).flatMap (·.filter (·.name == r.name)) else []

/-- Each OCTET STRING contains the IE or the message that the table says. -/
abbrev containersHoldTheirContent : Rule Message where
  sources := [⟨"38.413", "9.2.1.1"⟩, ⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩, ⟨"38.413", "9.2.1.9"⟩, ⟨"38.413", "9.2.5.3"⟩, ⟨"38.413", "9.2.5.5"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ r ∈ containerRows, r.found x ≠ []
  demands x := ∀ r ∈ containerRows, ∀ i ∈ r.found x, i.contains r.contains = true
  respected := simpleReroute
  broken := { simpleReroute with ies := [num "RAN UE NGAP ID" 5, group "NGAP Message" [group downlinkNas []], num "AMF Set ID" 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containersHoldTheirContent.watch : Watch containersHoldTheirContent where read := observe messageSent

/-! ## What an IE stands for -/

/-- An IE that a node sends, and what the node knows of the thing that it stands for. `truth`: its true content, `none` if it does not hold.
From: 38.413 9.2.5 -/
structure Indicated where
  message : String
  sent : Ie
  truth : Option Ie
deriving DecidableEq

/-- The IEs whose Semantics description says what they indicate: the selected PLMN and NID for the non-3GPP access, an IAB node, the FN-RG authenticated by the access network, a UE that is a mobile IAB-node,
the S-NSSAIs permitted, or partially permitted, by the network, and those requested by the UE. -/
def indicationRows : List (String × List String) := [
  ("INITIAL UE MESSAGE", ["Selected PLMN Identity", "Selected NID", "IAB Node Indication", "Authenticated Indication", "Mobile IAB Node Indication", "Partially Allowed NSSAI", "Requested NSSAI"]),
  ("DOWNLINK NAS TRANSPORT", ["Allowed NSSAI", "Partially Allowed NSSAI"]), ("REROUTE NAS REQUEST", ["Partially Allowed NSSAI"])]

abbrev indicationsAreTrue : Rule Indicated where
  sources := [⟨"38.413", "9.2.5.1"⟩, ⟨"38.413", "9.2.5.2"⟩, ⟨"38.413", "9.2.5.5"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ r ∈ indicationRows, r.1 = x.message ∧ x.sent.name ∈ r.2
  demands x := x.truth = some x.sent
  respected := ⟨"INITIAL UE MESSAGE", word "IAB Node Indication" "true", some (word "IAB Node Indication" "true")⟩
  broken := ⟨"INITIAL UE MESSAGE", word "Authenticated Indication" "true", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicationsAreTrue.watch : Watch indicationsAreTrue where
  read := observe fun m => match m.anySending with
    | some s => each s.message.ies fun i => (m.was.act "truth" none none i.name).map fun (_, a) => ⟨s.message.name, i, a.ies.head?⟩
    | none => []

/-! ## UE-associated signalling, requests and responses -/

/-- A message about a UE that has a UE-associated logical NG-connection: the RAN UE NGAP ID and the AMF UE NGAP ID in the message, and those of the connection.
From: 38.413 8.1, 38.413 9.3.3.1, 38.413 9.3.3.2 -/
structure Identification where
  message : String
  given : Option Nat × Option Nat
  connection : Nat × Nat
deriving DecidableEq

def sessionMessages : List String := [setup, release, modify, indication, notify].flatMap fun p => [p.request, p.response]

/-- The procedures for PDU sessions use UE-associated signalling: their messages have the two identifiers of the connection of the UE. -/
abbrev usesUeAssociatedSignalling : Rule Identification where
  sources := [⟨"38.413", "8.2.1.1"⟩, ⟨"38.413", "8.2.2.1"⟩, ⟨"38.413", "8.2.3.1"⟩, ⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.5.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ sessionMessages
  demands x := x.given = (some x.connection.1, some x.connection.2)
  respected := ⟨"PDU SESSION RESOURCE NOTIFY", (some 5, some 70), (5, 70)⟩
  broken := ⟨"PDU SESSION RESOURCE NOTIFY", (some 5, some 71), (5, 70)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesUeAssociatedSignalling.watch : Watch usesUeAssociatedSignalling where
  read := observe fun m => match m.anySending, m.was.connection with
    | some s, some c => [⟨s.message.name, (numberIn s.message.ies "RAN UE NGAP ID", numberIn s.message.ies "AMF UE NGAP ID"), c⟩]
    | _, _ => []

/-- A response, and whether a request of its procedure waits for it.
From: 38.413 8.1 -/
structure ResponseSent where
  message : String
  waiting : Bool
deriving DecidableEq

/-- These messages are sent as a response to the request, or to confirm its outcome: only when there is one that waits for it. -/
abbrev respondsToARequest : Rule ResponseSent where
  sources := [⟨"38.413", "9.2.1.2"⟩, ⟨"38.413", "9.2.1.4"⟩, ⟨"38.413", "9.2.1.6"⟩, ⟨"38.413", "9.2.1.9"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["PDU SESSION RESOURCE SETUP RESPONSE", "PDU SESSION RESOURCE RELEASE RESPONSE", "PDU SESSION RESOURCE MODIFY RESPONSE", "PDU SESSION RESOURCE MODIFY CONFIRM"]
  demands x := x.waiting = true
  respected := ⟨"PDU SESSION RESOURCE SETUP RESPONSE", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY CONFIRM", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def respondsToARequest.watch : Watch respondsToARequest where
  read := observe fun m => each [setup, release, modify, indication] fun p => (m.sending p.response).map fun _ => ⟨p.response, (m.was.pending p).isSome⟩

/-- The PDU sessions that a message is about, and those established for the UE.
From: 38.413 8.2.2.1, 38.413 8.2.3.1 -/
structure SessionsNamed where
  message : String
  listed : List Nat
  established : List Nat
deriving DecidableEq

/-- Release, modification, notification and modification indication are about PDU sessions that are already established. -/
abbrev concernsEstablishedSessions : Rule SessionsNamed where
  sources := [⟨"38.413", "8.2.2.1"⟩, ⟨"38.413", "8.2.3.1"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.1"⟩, ⟨"38.413", "8.2.5.1"⟩, ⟨"38.413", "9.2.1.3"⟩, ⟨"38.413", "9.2.1.5"⟩, ⟨"38.413", "9.2.1.7"⟩, ⟨"38.413", "9.2.1.8"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ ["PDU SESSION RESOURCE RELEASE COMMAND", "PDU SESSION RESOURCE MODIFY REQUEST", "PDU SESSION RESOURCE NOTIFY", "PDU SESSION RESOURCE MODIFY INDICATION"]
  demands x := ∀ s ∈ x.listed, s ∈ x.established
  respected := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", [5], [5, 6]⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", [5, 7], [5, 6]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def concernsEstablishedSessions.watch : Watch concernsEstablishedSessions where
  read := observe fun m => each [release, modify, notify, indication] fun p => (m.sending p.request).map fun s =>
    ⟨p.request, s.message.sessionsIn p.list ++ (if p.failedList == notify.failedList then s.message.sessionsIn p.failedList else []), m.was.sessions.toList.filterMap fun (i, v) => if v.established then some i else none⟩

/-- A request, once its receiver has had the time that it needs: whether its response came.
From: 38.413 8.1 -/
structure RequestSettled where
  request : String
  answered : Bool
deriving DecidableEq

/-- The request is answered: the NG-RAN node, or the AMF for a modification indication, reports the result in the response of the procedure. -/
abbrev answersTheRequest : Rule RequestSettled where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.request ∈ ["PDU SESSION RESOURCE SETUP REQUEST", "PDU SESSION RESOURCE RELEASE COMMAND", "PDU SESSION RESOURCE MODIFY REQUEST", "PDU SESSION RESOURCE MODIFY INDICATION"]
  demands x := x.answered = true
  respected := ⟨"PDU SESSION RESOURCE SETUP REQUEST", true⟩
  broken := ⟨"PDU SESSION RESOURCE MODIFY REQUEST", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersTheRequest.watch : Watch answersTheRequest where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => each [setup, release, modify, indication] fun p => ((m.was.sent p.request).filter (·.target == n)).map fun _ => ⟨p.request, (m.was.pending p).isNone⟩
    | none => []

end FiveG.Ngap
