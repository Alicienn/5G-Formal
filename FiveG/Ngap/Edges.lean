import FiveG.Ngap.ExclusionSubjects

/-! What the clauses of 38.413 9.2 and 9.3 ask in the sentence that says what a message is for, and in the explanation of a range bound, beside the rules about their tables: a failure of a trace that did happen, the PLMN in the NG-RAN Trace ID of a CELL TRAFFIC TRACE, a broadcast session that exists, a report that was asked for,
and the number of connectivities of a split PDU session in this version.

How to write it: the PLMN of a trace reference is said by the NG-RAN node before the message, with its digits, as `isTrue_ (word tracePlmn "20895")`, MCC then MNC. -/
namespace FiveG.Ngap

/-! ## 9.2.10.2: a trace failure -/

/-- A TRACE FAILURE INDICATION, and whether the trace procedure or the trace of the UE had failed when the NG-RAN node sent it.
From: 38.413 9.2.10.2 -/
structure TraceFailureTold where
  failed : Bool
deriving DecidableEq

/-- The NG-RAN node sends a TRACE FAILURE INDICATION only to say that a Trace Start or a Deactivate Trace procedure has failed for the UE. -/
abbrev tellsOnlyARealTraceFailure : Rule TraceFailureTold where
  sources := [⟨"38.413", "9.2.10.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.failed = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceFailedFact : String := "a trace procedure or an ongoing trace has failed due to a handover or to multiple trace activations"
/-- Judged when the node said whether it had failed, or when the UE was never the subject of a trace: then nothing of a trace can have failed. -/
def tellsOnlyARealTraceFailure.watch : Watch tellsOnlyARealTraceFailure where
  read := observe fun m => match m.sending "TRACE FAILURE INDICATION" with
    | none => []
    | some _ => match m.was.act "is so" none none traceFailedFact with
      | some (_, a) => [⟨a.yes⟩]
      | none => if [traceStart, "DEACTIVATE TRACE", contextSetup.request, handoverRequest].all fun n => (m.was.sent n).isNone then [⟨false⟩] else []

/-! ## 9.2.10.4: the PLMN of a trace reference -/

/-- The first three octets of the NG-RAN Trace ID of a CELL TRAFFIC TRACE, and the digits of the PLMN of its Trace Reference: three of MCC, then two or three of MNC.
From: 38.413 9.2.10.4, 38.413 9.3.3.5 -/
structure TracePlmn where
  sent : List UInt8
  digits : List Nat
deriving DecidableEq

/-- The six digits that three octets hold for a PLMN: with an MNC of two digits, the filler 15 stands before the MNC. -/
def filledDigits (d : List Nat) : List Nat := if d.length = 5 then d.take 3 ++ 15 :: d.drop 3 else d

/-- The NG-RAN Trace ID of a CELL TRAFFIC TRACE begins with the PLMN of its Trace Reference, in the coding of the PLMN Identity: two digits in each of three octets, the first one in bits 4 to 1, MCC before MNC, and 1111 before an MNC of two digits. -/
abbrev tracePlmnCoded : Rule TracePlmn where
  sources := [⟨"38.413", "9.2.10.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.digits.length = 5 ∨ x.digits.length = 6
  demands x := plmnDigits x.sent = filledDigits x.digits
  respected := ⟨[2, 248, 89], [2, 0, 8, 9, 5]⟩
  broken := ⟨[32, 143, 149], [2, 0, 8, 9, 5]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tracePlmn : String := "PLMN of the Trace Reference"
def tracePlmnCoded.watch : Watch tracePlmnCoded where
  read := observe fun m => match m.sending "CELL TRAFFIC TRACE", m.was.act "truth" none none tracePlmn with
    | some s, some (_, a) => match octetsIn s.message.ies "NG-RAN Trace ID", a.ies.head?.bind (wordIn [·] tracePlmn) with
      | some o, some w => [⟨o.take 3, w.toList.map fun c => c.toNat - '0'.toNat⟩]
      | _, _ => []
    | _, _ => []

/-! ## 9.2.16.4, 9.2.16.7: the broadcast session of a request -/

/-- A request of the AMF about a broadcast MBS session, and whether the session was established at the NG-RAN node then.
From: 38.413 9.2.16.4, 38.413 9.2.16.7 -/
structure BroadcastAsked where
  message : String
  established : Bool
deriving DecidableEq

/-- The AMF asks an NG-RAN node to modify or to release a broadcast MBS session only if this session was established there before. -/
abbrev asksOfAnEstablishedBroadcast : Rule BroadcastAsked where
  sources := [⟨"38.413", "9.2.16.4"⟩, ⟨"38.413", "9.2.16.7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.message ∈ ["BROADCAST SESSION MODIFICATION REQUEST", "BROADCAST SESSION RELEASE REQUEST"]
  demands x := x.established = true
  respected := ⟨"BROADCAST SESSION MODIFICATION REQUEST", true⟩
  broken := ⟨"BROADCAST SESSION RELEASE REQUEST", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The session is established from the BROADCAST SESSION SETUP RESPONSE to the BROADCAST SESSION RELEASE RESPONSE. -/
def asksOfAnEstablishedBroadcast.watch : Watch asksOfAnEstablishedBroadcast where
  read := observe fun m => match m.anySending with
    | some s => if ["BROADCAST SESSION MODIFICATION REQUEST", "BROADCAST SESSION RELEASE REQUEST"].contains s.message.name then
        [⟨s.message.name, m.was.sentAt "BROADCAST SESSION RELEASE RESPONSE" < m.was.sentAt "BROADCAST SESSION SETUP RESPONSE"⟩] else []
    | none => []

/-! ## 9.2.18.4: a report that was asked for -/

/-- A TIMING SYNCHRONISATION STATUS REPORT, and whether the AMF had asked for the status before.
From: 38.413 9.2.18.4 -/
structure TimingReported where
  requested : Bool
deriving DecidableEq

/-- The NG-RAN node reports its timing synchronisation status only after the AMF has requested it, with a TIMING SYNCHRONISATION STATUS REQUEST for the same TSCTSF. -/
abbrev reportsTimingOnRequest : Rule TimingReported where
  sources := [⟨"38.413", "9.2.18.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.requested = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsTimingOnRequest.watch : Watch reportsTimingOnRequest where
  read := observe fun m => match m.sending "TIMING SYNCHRONISATION STATUS REPORT" with
    | some _ => [⟨(m.was.sent "TIMING SYNCHRONISATION STATUS REQUEST").isSome⟩]
    | none => []

/-! ## 9.3.2.1, 9.3.2.11, 9.3.2.12, 9.3.4.3, 9.3.4.11: split PDU sessions in this version -/

/-- The lists with one item for each connectivity of a split PDU session, or for each one beyond the first: the element, the list in it, and the most items that it has in this version. -/
def connectivityLists : List (String × String × Nat) := [("QoS Flow per TNL Information List", "QoS Flow per TNL Information List", 1), ("UP Transport Layer Information Pair List", "UP Transport Layer Information Pair List", 1),
  ("UP Transport Layer Information List", "UP Transport Layer Information List", 1), ("PDU Session Resource Modify Request Transfer", "UL NG-U UP TNL Modify List", 2), ("Handover Request Acknowledge Transfer", "Additional DL UP TNL Information for HO List", 1)]

/-- One of these lists that a node sends, with its number of items.
From: 38.413 9.3.2.1, 38.413 9.3.2.11, 38.413 9.3.2.12, 38.413 9.3.4.3, 38.413 9.3.4.11 -/
structure ConnectivityList where
  element : String
  list : String
  items : Nat
deriving DecidableEq

/-- A UE has at most two connectivities in this version. So a list with one item for each, UL NG-U UP TNL Modify List, has at most two items; a list with one item for each beyond the first has one: QoS Flow per TNL Information List, UP Transport Layer Information Pair List, UP Transport Layer Information List, and Additional DL UP TNL Information for HO List.
The ranges, up to four and up to three, leave room for later versions. -/
abbrev twoConnectivitiesInThisVersion : Rule ConnectivityList where
  sources := [⟨"38.413", "9.3.2.1"⟩, ⟨"38.413", "9.3.2.11"⟩, ⟨"38.413", "9.3.2.12"⟩, ⟨"38.413", "9.3.4.3"⟩, ⟨"38.413", "9.3.4.11"⟩]
  strength := .must
  actors := ["NG-RAN node", "SMF"]
  applies x := ∃ c ∈ connectivityLists, c.1 = x.element ∧ c.2.1 = x.list
  demands x := ∀ c ∈ connectivityLists, c.1 = x.element ∧ c.2.1 = x.list → x.items ≤ c.2.2
  respected := ⟨"PDU Session Resource Modify Request Transfer", "UL NG-U UP TNL Modify List", 2⟩
  broken := ⟨"QoS Flow per TNL Information List", "QoS Flow per TNL Information List", 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoConnectivitiesInThisVersion.watch : Watch twoConnectivitiesInThisVersion where
  read := observe fun m => (elementsSent m).flatMap fun e => (connectivityLists.filter fun c => c.1 == e.element && has e.content c.2.1).map fun c => ⟨e.element, c.2.1, (itemsIn e.content c.2.1).length⟩

/-! ## Scenario -/

/-- The AMF stops a trace of the UE 1 during a handover, and the gNB says that it failed, then reports a cell traffic trace; the SMF modifies both tunnels of a split PDU session and proposes an additional one. The number 200 is a broadcast session, 400 the reporting to a TSCTSF. -/
def edgesScenario : List Event := inOrder (
  theNodes [] [] [] ++ ran [.connection 5 70] ++ [toRan "DEACTIVATE TRACE" [raw "NG-RAN Trace ID" [2, 248, 89, 0, 0, 1, 0, 7]]] ++ ran [.isSo traceFailedFact] ++
  [toAmf "TRACE FAILURE INDICATION" [raw "NG-RAN Trace ID" [2, 248, 89, 0, 0, 1, 0, 7], word "Cause" "NG intra-system handover triggered"]] ++ ran [.isTrue_ (word tracePlmn "20895")] ++
  [toAmf "CELL TRAFFIC TRACE" [raw "NG-RAN Trace ID" [2, 248, 89, 0, 0, 1, 0, 7], num "NG-RAN CGI" 1, num "Trace Collection Entity IP Address" 4]] ++
  [toRan "PDU SESSION RESOURCE MODIFY REQUEST" [list "PDU Session Resource Modify Request List" [[num "PDU Session ID" 5, group "PDU Session Resource Modify Request Transfer"
    [list "UL NG-U UP TNL Modify List" [[num "UL NG-U UP TNL Information" 101, num "DL NG-U UP TNL Information" 201], [num "UL NG-U UP TNL Information" 102, num "DL NG-U UP TNL Information" 202]],
      list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 103]]]]]]] ++
  [toRanOn 200 "BROADCAST SESSION SETUP REQUEST" [mbs, slice1, num "MBS Service Area" 1, group "MBS Session Setup Request Transfer" [broadcastTransfer []]], toAmfOn 200 "BROADCAST SESSION SETUP RESPONSE" [mbs],
    toRanOn 200 broadcastChange [mbs, num "MBS Service Area" 2], toAmfOn 200 "BROADCAST SESSION MODIFICATION RESPONSE" [mbs], toRanOn 200 "BROADCAST SESSION RELEASE REQUEST" [mbs, word "Cause" "unspecified"]] ++
  [toRanOn 400 "TIMING SYNCHRONISATION STATUS REQUEST" [num "Routing ID" 9, word "RAN TSS Request Type" "start"], toAmfOn 400 "TIMING SYNCHRONISATION STATUS RESPONSE" [num "Routing ID" 9],
    toAmfOn 400 "TIMING SYNCHRONISATION STATUS REPORT" [num "Routing ID" 9, num "RAN Timing Synchronisation Status Information" 1, num "RAN TSS Scope" 1]])

def edgesSubject : Subject where
  title := "NGAP: messages sent for what they are for, and split PDU sessions in this version"
  members := [⟨tellsOnlyARealTraceFailure.watch⟩, ⟨tracePlmnCoded.watch⟩, ⟨asksOfAnEstablishedBroadcast.watch⟩, ⟨reportsTimingOnRequest.watch⟩, ⟨twoConnectivitiesInThisVersion.watch⟩]
  scenario := edgesScenario
  together := Or.inr (by decide +kernel)

-- the type of the list of 9.3.2.12 under the name of its row, with one item too many
example : twoConnectivitiesInThisVersion.watch.judge (inOrder (theNodes [] [] [] ++ [toRan "PDU SESSION RESOURCE MODIFY REQUEST" [list "PDU Session Resource Modify Request List" [[num "PDU Session ID" 5, group "PDU Session Resource Modify Request Transfer"
    [list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 103], [num "NG-U UP TNL Information" 104]]]]]]])) = [(4, false)] := by decide +kernel
-- the two other lists of 9.3.2, each with one item too many
example : twoConnectivitiesInThisVersion.watch.judge (inOrder (theNodes [] [] [] ++ [toAmf "PDU SESSION RESOURCE SETUP RESPONSE" [list "PDU Session Resource Setup Response List" [[num "PDU Session ID" 5, group "PDU Session Resource Setup Response Transfer"
    [list "Additional DL QoS Flow per TNL Information" [[group "QoS Flow per TNL Information" [num "UP Transport Layer Information" 1]], [group "QoS Flow per TNL Information" [num "UP Transport Layer Information" 2]]]]]]]])) = [(4, false)] := by decide +kernel
example : twoConnectivitiesInThisVersion.watch.judge (inOrder (theNodes [] [] [] ++ [toRan "PATH SWITCH REQUEST ACKNOWLEDGE" [list "PDU Session Resource Switched List" [[num "PDU Session ID" 5, group "Path Switch Request Acknowledge Transfer"
    [list "Additional NG-U UP TNL Information" [[num "UL NG-U UP TNL Information" 101], [num "UL NG-U UP TNL Information" 102]]]]]]])) = [(4, false)] := by decide +kernel
-- a handover with two additional endpoints
example : twoConnectivitiesInThisVersion.watch.judge (inOrder (theNodes [] [] [] ++ [toAmf handoverAcknowledge [list "PDU Session Resource Admitted List" [[num "PDU Session ID" 5, group "Handover Request Acknowledge Transfer"
    [list "Additional DL UP TNL Information for HO List" [[num "Additional DL NG-U UP TNL Information" 201], [num "Additional DL NG-U UP TNL Information" 202]]]]]]])) = [(4, false)] := by decide +kernel
-- a broadcast session that is not there, and a report that nobody asked for
example : asksOfAnEstablishedBroadcast.watch.judge (inOrder (theNodes [] [] [] ++ [toRanOn 200 "BROADCAST SESSION RELEASE REQUEST" [mbs]])) = [(4, false)] := by decide +kernel
example : reportsTimingOnRequest.watch.judge (inOrder (theNodes [] [] [] ++ [toAmfOn 400 "TIMING SYNCHRONISATION STATUS REPORT" [num "Routing ID" 9]])) = [(4, false)] := by decide +kernel

end FiveG.Ngap
