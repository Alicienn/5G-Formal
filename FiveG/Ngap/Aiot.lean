import FiveG.Ngap.InterfaceSubjects

/-! The procedures of A-IoT (38.413 8.20): inventory, inventory report, command, and release of the A-IoT session. The answers, the copied identifiers, the causes of the failures and what a node does because of a message are in the general rules of the interface; here are who exchanges these messages, the identifiers of the devices in a report, and the release of the session. -/
namespace FiveG.Ngap

/-- The messages of A-IoT, each with `true` if the A-IoT CN node sends it to the NG-RAN node, `false` if the NG-RAN node sends it to the A-IoT CN node. Their tables, with these directions, are `aiotTables`. -/
def aiotMessages : List (String × Bool) := [("INVENTORY REQUEST", true), ("INVENTORY RESPONSE", false), ("INVENTORY FAILURE", false), ("INVENTORY REPORT", false), ("COMMAND REQUEST", true),
  ("COMMAND RESPONSE", false), ("COMMAND FAILURE", false), ("AIOT SESSION RELEASE COMMAND", true), ("AIOT SESSION RELEASE COMPLETE", false), ("AIOT SESSION RELEASE REQUEST", false)]

/-- The procedures of A-IoT apply only where the NG-RAN node is a gNB: no message of A-IoT goes to or from an ng-eNB. The direction of each message is in `sentInItsDirection`; here the kinds are those that `nodeIs` gave, not the side. -/
abbrev aiotOnlyWithGnb : Rule Passage where
  sources := [⟨"38.413", "8.20.1.1"⟩, ⟨"38.413", "8.20.2.1"⟩, ⟨"38.413", "8.20.3.1"⟩, ⟨"38.413", "8.20.4.1"⟩, ⟨"38.413", "8.20.5.1"⟩, ⟨"38.413", "9.2.19.5"⟩, ⟨"38.413", "9.2.19.8"⟩, ⟨"38.413", "9.2.19.10"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.message ∈ aiotMessages.map (·.1)
  demands x := x.source ≠ "ng-eNB" ∧ x.target ≠ "ng-eNB"
  respected := ⟨"INVENTORY REPORT", "NG-RAN node", "AIOTF"⟩
  broken := ⟨"COMMAND REQUEST", "AMF", "ng-eNB"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read where both kinds were said. -/
def aiotOnlyWithGnb.watch : Watch aiotOnlyWithGnb where
  read := observe fun m => match m.anySending with
    | some s => if !aiotMessages.any (·.1 == s.message.name) then [] else
      let a := (m.node s.source).kind; let b := (m.node s.target).kind; if a == "" || b == "" then [] else [⟨s.message.name, a, b⟩]
    | none => []

/-- An INVENTORY REPORT, with the INVENTORY REQUEST that its sender received last: whether the request has the Follow on Command Indication IE set to "true", and for each Device Report Item of the report, whether it has a RAN A-IoT Device NGAP ID IE.
From: 38.413 8.20.1.2
Differs: FiveG.Ngap.CopiedIe, an IE of a request and of its answer, while this is about the items of the report -/
structure DeviceReports where
  followOn : Bool
  named : List Bool
deriving DecidableEq

/-- After an INVENTORY REQUEST that says that commands will follow, the NG-RAN node allocates a RAN A-IoT Device NGAP ID for each device that it reports, and includes it in each Device Report Item of the INVENTORY REPORT. -/
abbrev namesReportedDevices : Rule DeviceReports where
  sources := [⟨"38.413", "8.20.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.followOn = true ∧ x.named ≠ []
  demands x := ∀ b ∈ x.named, b = true
  respected := ⟨true, [true, true]⟩
  broken := ⟨true, [true, false]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The Device Report Items of an Inventory Report Transfer: the items of each Device Report List, in each item of the Reader Report List. -/
def deviceItems (l : List Ie) : List (List Ie) := (itemsIn (partsIn l "Inventory Report Transfer") "Reader Report List").flatMap fun r => itemsIn r "Device Report List"
def followsOn (l : List Ie) : Bool := wordIn (partsIn l "Inventory Request Transfer") "Follow on Command Indication" == some "true"
def namesReportedDevices.watch : Watch namesReportedDevices where
  read := observe fun m => match m.sending "INVENTORY REPORT" with
    | some r => match (m.was.sent "INVENTORY REQUEST").filter (·.target == r.source) with
      | some q => [⟨followsOn q.message.ies, (deviceItems r.message.ies).map (has · "RAN A-IoT Device NGAP ID")⟩]
      | none => []
    | none => []

/-- What leads the A-IoT CN node to release an A-IoT session, once it has had the time that it needs: `trigger`, the message that it received, and whether it then sent the AIOT SESSION RELEASE COMMAND for this session, with the same AIOTF Identifier and A-IoT Correlation Identifier.
From: 38.413 8.20.2.2, 38.413 8.20.5.2 -/
structure AiotRelease where
  trigger : String
  released : Bool
deriving DecidableEq

/-- The A-IoT CN node should start the A-IoT Session Release procedure for the session that the identifiers of the message name in two cases: after an INVENTORY REPORT that says that the inventory is complete, when no follow-on command remains to be sent, none was to be sent or all have been sent; and after an AIOT SESSION RELEASE REQUEST. -/
abbrev releasesTheAiotSession : Rule AiotRelease where
  sources := [⟨"38.413", "8.20.2.2"⟩, ⟨"38.413", "8.20.5.2"⟩]
  strength := .should
  actors := ["AMF", "AIOTF"]
  applies x := x.trigger ∈ ["INVENTORY REPORT", "AIOT SESSION RELEASE REQUEST"]
  demands x := x.released = true
  respected := ⟨"AIOT SESSION RELEASE REQUEST", true⟩
  broken := ⟨"INVENTORY REPORT", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFollowOn : String := "no follow-on command remains to be transmitted for the A-IoT session"
def completes (l : List Ie) : Bool := wordIn (partsIn l "Inventory Report Transfer") "Inventory Complete Indication" == some "true"
def sameSession (a b : List Ie) : Bool := aiotSession.all fun x => get a x == get b x
/-- The release command that the node sent after this message, for the same session. -/
def UeView.releasedAfter (u : UeView) (n : String) (s : SentMessage) : Bool :=
  (u.sent "AIOT SESSION RELEASE COMMAND").any fun c => c.source == n && s.number < c.number && sameSession c.message.ies s.message.ies
/-- Read at `settled` from the A-IoT CN node, for the last INVENTORY REPORT that it received, if the report says that the inventory is complete and the node said that no follow-on command remains, and for the last AIOT SESSION RELEASE REQUEST. -/
def releasesTheAiotSession.watch : Watch releasesTheAiotSession where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) =>
      let report := ((m.was.sent "INVENTORY REPORT").filter fun s => s.target == n && completes s.message.ies && m.was.saysSo noFollowOn).toList
      let asked := ((m.was.sent "AIOT SESSION RELEASE REQUEST").filter (·.target == n)).toList
      (report ++ asked).map fun s => ⟨s.message.name, m.was.releasedAfter n s⟩
    | none => []

/-! ## A course of A-IoT -/

def aiotIds (correlation : Nat) : List Ie := [num "AIOTF Identifier" 1, num "A-IoT Correlation Identifier" correlation]
def toGnbOn (about : Nat) (name : String) (ies : List Ie) (criticality : List (String × IeCriticality) := []) : Nat → Event := msg "AIOTF1" "gNB" name ies criticality about
def toAiotfOn (about : Nat) (name : String) (ies : List Ie) : Nat → Event := msg "gNB" "AIOTF1" name ies [] about
def readerReports : Ie := list "Reader Report List" [[num "Reader Index" 1, list "Device Report List" [[raw "A-IoT NAS PDU" [1, 2], num "RAN A-IoT Device NGAP ID" 1], [raw "A-IoT NAS PDU" [3], num "RAN A-IoT Device NGAP ID" 2]]]]
def inventoryAssistance : Ie := group "Inventory Assistance Information" [num "Expected D2R Message Size" 16]
/-- A transfer of A-IoT, with the A-IoT Correlation Identifier first. -/
def aiotTransfer (name : String) (correlation : Nat) (rest : List Ie) : Ie := group name (num "A-IoT Correlation Identifier" correlation :: rest)
def inventoryAsked (correlation : Nat) (followOn : Bool) : List Ie := aiotIds correlation ++ [aiotTransfer "Inventory Request Transfer" correlation ([group "A-IoT Device Identification Requested" [group "All Devices" []],
  group "Requested Service Area Information" [], inventoryAssistance] ++ (if followOn then [word "Follow on Command Indication" "true"] else []) ++ [group "A-IoT Security Information" [group "A-IoT RAND_n" [raw "RAND_AIOT_n" (List.replicate 16 0)]]])]
def commandAsked (correlation device : Nat) : List Ie := aiotIds correlation ++ [num "RAN A-IoT Device NGAP ID" device,
  aiotTransfer "Command Request Transfer" correlation [num "RAN A-IoT Device NGAP ID" device, raw "A-IoT NAS PDU" [9], group "Command Assistance Information" [num "Estimate of Expected D2R Message Size" 8]]]
def releaseOf (name : String) (correlation : Nat) (cause : List Ie) : List Ie := aiotIds correlation ++ [aiotTransfer name correlation cause]

/-- The number 130 is an A-IoT session of the AIOTF with the gNB: an inventory with commands that follow, its report, a command, and the release once the inventory is complete. On 131 the gNB asks for the release of a session; on 132 it cannot perform the inventory, and on 133 it cannot transmit a command. -/
def aiotScenario : List Event := inOrder (
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "AIOTF1" "AIOTF"] ++
  [toGnbOn 130 "INVENTORY REQUEST" (inventoryAsked 7 true) [("Message Type", .reject), ("AIOTF Identifier", .reject), ("A-IoT Correlation Identifier", .reject), ("Inventory Request Transfer", .reject)]] ++
  inNode "gNB" 130 [.succeeds "INVENTORY REQUEST", .uses inventoryAssistance "TS 38.300", .does "considers that commands will be transmitted to the A-IoT devices" "Follow on Command Indication"] ++
  [toAiotfOn 130 "INVENTORY RESPONSE" (aiotIds 7 ++ [aiotTransfer "Inventory Response Transfer" 7 []]),
    toAiotfOn 130 "INVENTORY REPORT" (aiotIds 7 ++ [aiotTransfer "Inventory Report Transfer" 7 [group "Global gNB ID" [num "PLMN Identity" 20895, bits "gNB ID" "0000000000000000000101"], readerReports, word "Inventory Complete Indication" "true"]])] ++
  inNode "AIOTF1" 130 [.uses readerReports "TS 23.369", .does "considers that the inventory of the A-IoT session is completed in the NG-RAN node" "Inventory Complete Indication"] ++
  [toGnbOn 130 "COMMAND REQUEST" (commandAsked 7 2)] ++ inNode "gNB" 130 [.succeeds "COMMAND REQUEST"] ++
  [toAiotfOn 130 "COMMAND RESPONSE" (aiotIds 7 ++ [num "RAN A-IoT Device NGAP ID" 2, aiotTransfer "Command Response Transfer" 7 [num "RAN A-IoT Device NGAP ID" 2, raw "A-IoT NAS PDU" [10]]])] ++
  inNode "AIOTF1" 130 [.isSo noFollowOn] ++ [toGnbOn 130 "AIOT SESSION RELEASE COMMAND" (releaseOf "AIOT Session Release Command Transfer" 7 [word "Cause" "Normal Release"])] ++
  inNode "gNB" 130 [.does "terminates all activities of the A-IoT session", .does "releases the context and the resources of the A-IoT session"] ++
  [toAiotfOn 130 "AIOT SESSION RELEASE COMPLETE" (releaseOf "AIOT Session Release Complete Transfer" 7 [])] ++ inNode "AIOTF1" 130 [.settled] ++ inNode "gNB" 130 [.settled] ++
  -- 131: the gNB asks for the release
  [toGnbOn 131 "INVENTORY REQUEST" (inventoryAsked 8 false)] ++ inNode "gNB" 131 [.succeeds "INVENTORY REQUEST"] ++
  [toAiotfOn 131 "INVENTORY RESPONSE" (aiotIds 8 ++ [aiotTransfer "Inventory Response Transfer" 8 []]), toAiotfOn 131 "AIOT SESSION RELEASE REQUEST" (releaseOf "AIOT Session Release Request Transfer" 8 [word "Cause" "Unspecified"]),
    toGnbOn 131 "AIOT SESSION RELEASE COMMAND" (releaseOf "AIOT Session Release Command Transfer" 8 [word "Cause" "Normal Release"])] ++
  inNode "gNB" 131 [.does "terminates all activities of the A-IoT session", .does "releases the context and the resources of the A-IoT session"] ++
  [toAiotfOn 131 "AIOT SESSION RELEASE COMPLETE" (releaseOf "AIOT Session Release Complete Transfer" 8 [])] ++ inNode "AIOTF1" 131 [.settled] ++
  -- 132 and 133: failures
  [toGnbOn 132 "INVENTORY REQUEST" (inventoryAsked 9 false)] ++ inNode "gNB" 132 [.succeeds "INVENTORY REQUEST" false, .fits ["Radio resources not available"]] ++
  [toAiotfOn 132 "INVENTORY FAILURE" (aiotIds 9 ++ [aiotTransfer "Inventory Failure Transfer" 9 [word "Cause" "Radio resources not available"], word "Cause" "Radio resources not available"])] ++ inNode "gNB" 132 [.settled] ++
  [toGnbOn 133 "COMMAND REQUEST" (commandAsked 10 4)] ++ inNode "gNB" 133 [.succeeds "COMMAND REQUEST" false, .fits ["Unspecified"]] ++
  [toAiotfOn 133 "COMMAND FAILURE" (aiotIds 10 ++ [num "RAN A-IoT Device NGAP ID" 4, aiotTransfer "Command Failure Transfer" 10 [num "RAN A-IoT Device NGAP ID" 4, word "Cause" "Unspecified"], word "Cause" "Unspecified"])] ++
  inNode "gNB" 133 [.settled])

def aiotSubject : Subject where
  title := "NGAP: A-IoT"
  members := [⟨aiotOnlyWithGnb.watch⟩, ⟨namesReportedDevices.watch⟩, ⟨releasesTheAiotSession.watch⟩, ⟨usesNonUeAssociatedSignalling.watch⟩, ⟨respondsToARequest.watch⟩,
    ⟨answersTheRequest.watch⟩, ⟨answersWithTheOutcome.watch⟩, ⟨givesAppropriateCause.watch⟩, ⟨copiesFromRequest.watch⟩, ⟨actsOnInterfaceMessage.watch⟩,
    ⟨amfActsOnInterfaceMessage.watch⟩, ⟨mayUseInterfaceIes.watch⟩, ⟨considersAiotSupport.watch⟩, ⟨sentInItsDirection.watch⟩, ⟨hasMandatoryIes.watch⟩,
    ⟨listsWithinRange.watch⟩, ⟨criticalityAsAssigned.watch⟩, ⟨containersHoldTheirContent.watch⟩]
  scenario := aiotScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
