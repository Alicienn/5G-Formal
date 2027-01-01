import FiveG.F1ap.Procedures

/-! F1AP, what the tables of rows of `Procedures.lean` cannot say: which message answers which one, what comes first on a new interface, and the list that answers the list of a RESET. One more kind of event:
* `connects`: the first TNL association of an F1-C interface instance between two nodes has become operational. What is sent on it before is not judged, and a course that does not say it is not judged at all. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie Message num list group putText getText)

/-- The first TNL association of an F1-C interface instance between this node and that one becomes operational. -/
def connects (number time : Nat) (node peer : String) : Event := .inside number time node "connects" (putText peer)

/-! ## 8.1 List of F1AP Elementary procedures -/

/-- A procedure with an answer, of Class 1: the message that starts it, and those that can answer it, for a success first and then for a failure.
From: 38.473 8.1 -/
structure AnsweredProcedure where
  name : String
  initiating : String
  answers : List String
deriving DecidableEq

def answeredProcedures : List AnsweredProcedure := [
  ⟨"Reset", "RESET", ["RESET ACKNOWLEDGE"]⟩,
  ⟨"F1 Setup", "F1 SETUP REQUEST", ["F1 SETUP RESPONSE", "F1 SETUP FAILURE"]⟩,
  ⟨"gNB-DU Configuration Update", "GNB-DU CONFIGURATION UPDATE", ["GNB-DU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-DU CONFIGURATION UPDATE FAILURE"]⟩,
  ⟨"gNB-CU Configuration Update", "GNB-CU CONFIGURATION UPDATE", ["GNB-CU CONFIGURATION UPDATE ACKNOWLEDGE", "GNB-CU CONFIGURATION UPDATE FAILURE"]⟩,
  ⟨"UE Context Setup", "UE CONTEXT SETUP REQUEST", ["UE CONTEXT SETUP RESPONSE", "UE CONTEXT SETUP FAILURE"]⟩,
  ⟨"UE Context Release (gNB-CU initiated)", "UE CONTEXT RELEASE COMMAND", ["UE CONTEXT RELEASE COMPLETE"]⟩,
  ⟨"UE Context Modification (gNB-CU initiated)", "UE CONTEXT MODIFICATION REQUEST", ["UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE"]⟩,
  ⟨"UE Context Modification Required (gNB-DU initiated)", "UE CONTEXT MODIFICATION REQUIRED", ["UE CONTEXT MODIFICATION CONFIRM", "UE CONTEXT MODIFICATION REFUSE"]⟩,
  ⟨"Write-Replace Warning", "WRITE-REPLACE WARNING REQUEST", ["WRITE-REPLACE WARNING RESPONSE"]⟩,
  ⟨"PWS Cancel", "PWS CANCEL REQUEST", ["PWS CANCEL RESPONSE"]⟩,
  ⟨"gNB-DU Resource Coordination", "GNB-DU RESOURCE COORDINATION REQUEST", ["GNB-DU RESOURCE COORDINATION RESPONSE"]⟩,
  ⟨"F1 Removal", "F1 REMOVAL REQUEST", ["F1 REMOVAL RESPONSE", "F1 REMOVAL FAILURE"]⟩,
  ⟨"BAP Mapping Configuration", "BAP MAPPING CONFIGURATION", ["BAP MAPPING CONFIGURATION ACKNOWLEDGE", "BAP MAPPING CONFIGURATION FAILURE"]⟩,
  ⟨"GNB-DU Resource Configuration", "GNB-DU RESOURCE CONFIGURATION", ["GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", "GNB-DU RESOURCE CONFIGURATION FAILURE"]⟩,
  ⟨"IAB TNL Address Allocation", "IAB TNL ADDRESS REQUEST", ["IAB TNL ADDRESS RESPONSE", "IAB TNL ADDRESS FAILURE"]⟩,
  ⟨"IAB UP Configuration Update", "IAB UP CONFIGURATION UPDATE REQUEST", ["IAB UP CONFIGURATION UPDATE RESPONSE", "IAB UP CONFIGURATION UPDATE FAILURE"]⟩,
  ⟨"Resource Status Reporting Initiation", "RESOURCE STATUS REQUEST", ["RESOURCE STATUS RESPONSE", "RESOURCE STATUS FAILURE"]⟩,
  ⟨"Positioning Measurement", "POSITIONING MEASUREMENT REQUEST", ["POSITIONING MEASUREMENT RESPONSE", "POSITIONING MEASUREMENT FAILURE"]⟩,
  ⟨"Positioning Information Exchange", "POSITIONING INFORMATION REQUEST", ["POSITIONING INFORMATION RESPONSE", "POSITIONING INFORMATION FAILURE"]⟩,
  ⟨"TRP Information Exchange", "TRP INFORMATION REQUEST", ["TRP INFORMATION RESPONSE", "TRP INFORMATION FAILURE"]⟩,
  ⟨"Positioning Activation", "POSITIONING ACTIVATION REQUEST", ["POSITIONING ACTIVATION RESPONSE", "POSITIONING ACTIVATION FAILURE"]⟩,
  ⟨"E-CID Measurement Initiation", "E-CID MEASUREMENT INITIATION REQUEST", ["E-CID MEASUREMENT INITIATION RESPONSE", "E-CID MEASUREMENT INITIATION FAILURE"]⟩,
  ⟨"Broadcast Context Setup", "BROADCAST CONTEXT SETUP REQUEST", ["BROADCAST CONTEXT SETUP RESPONSE", "BROADCAST CONTEXT SETUP FAILURE"]⟩,
  ⟨"Broadcast Context Release", "BROADCAST CONTEXT RELEASE COMMAND", ["BROADCAST CONTEXT RELEASE COMPLETE"]⟩,
  ⟨"Broadcast Context Modification", "BROADCAST CONTEXT MODIFICATION REQUEST", ["BROADCAST CONTEXT MODIFICATION RESPONSE", "BROADCAST CONTEXT MODIFICATION FAILURE"]⟩,
  ⟨"Multicast Context Setup", "MULTICAST CONTEXT SETUP REQUEST", ["MULTICAST CONTEXT SETUP RESPONSE", "MULTICAST CONTEXT SETUP FAILURE"]⟩,
  ⟨"Multicast Context Release", "MULTICAST CONTEXT RELEASE COMMAND", ["MULTICAST CONTEXT RELEASE COMPLETE"]⟩,
  ⟨"Multicast Context Modification", "MULTICAST CONTEXT MODIFICATION REQUEST", ["MULTICAST CONTEXT MODIFICATION RESPONSE", "MULTICAST CONTEXT MODIFICATION FAILURE"]⟩,
  ⟨"Multicast Distribution Setup", "MULTICAST DISTRIBUTION SETUP REQUEST", ["MULTICAST DISTRIBUTION SETUP RESPONSE", "MULTICAST DISTRIBUTION SETUP FAILURE"]⟩,
  ⟨"Multicast Distribution Release", "MULTICAST DISTRIBUTION RELEASE COMMAND", ["MULTICAST DISTRIBUTION RELEASE COMPLETE"]⟩,
  ⟨"PDC Measurement Initiation", "PDC MEASUREMENT INITIATION REQUEST", ["PDC MEASUREMENT INITIATION RESPONSE", "PDC MEASUREMENT INITIATION FAILURE"]⟩,
  ⟨"PRS Configuration Exchange", "PRS CONFIGURATION REQUEST", ["PRS CONFIGURATION RESPONSE", "PRS CONFIGURATION FAILURE"]⟩,
  ⟨"Measurement Preconfiguration", "MEASUREMENT PRECONFIGURATION REQUIRED", ["MEASUREMENT PRECONFIGURATION CONFIRM", "MEASUREMENT PRECONFIGURATION REFUSE"]⟩,
  ⟨"Timing Synchronisation Status", "TIMING SYNCHRONISATION STATUS REQUEST", ["TIMING SYNCHRONISATION STATUS RESPONSE", "TIMING SYNCHRONISATION STATUS FAILURE"]⟩,
  ⟨"Multicast Context Notification", "MULTICAST CONTEXT NOTIFICATION INDICATION", ["MULTICAST CONTEXT NOTIFICATION CONFIRM", "MULTICAST CONTEXT NOTIFICATION REFUSE"]⟩,
  ⟨"Multicast Common Configuration", "MULTICAST COMMON CONFIGURATION REQUEST", ["MULTICAST COMMON CONFIGURATION RESPONSE", "MULTICAST COMMON CONFIGURATION REFUSE"]⟩,
  ⟨"DU-CU CSI-RS Coordination", "DU-CU CSI-RS COORDINATION REQUEST", ["DU-CU CSI-RS COORDINATION RESPONSE"]⟩,
  ⟨"CU-DU CSI-RS Coordination", "CU-DU CSI-RS COORDINATION REQUEST", ["CU-DU CSI-RS COORDINATION RESPONSE"]⟩]

/-- A message that answers in one of these procedures, and the initiating messages that its sender had received from the other node about the same thing, and that no message had answered.
Differs: FiveG.F1ap.Reply, it is for every message and not for one name; FiveG.Pfcp.Answering, that one is of PFCP
From: 38.473 8.1 -/
structure Answering where
  message : String
  asked : List String
deriving DecidableEq

def answeringFrom (asked : List ((String × String × Nat) × String)) : List Event → List (Nat × Answering)
  | [] => []
  | .inside .. :: r => answeringFrom asked r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, _) =>
        let mine := asked.filter (·.1 == (p.src, p.dst, about))
        let started := (answeredProcedures.filter (·.answers.contains n)).map (·.initiating)
        if !started.isEmpty then (p.number, ⟨n, mine.map (·.2)⟩) :: answeringFrom (asked.filter fun a => a.1 != (p.src, p.dst, about) || !started.contains a.2) r
        else if answeredProcedures.any (·.initiating == n) then answeringFrom (((p.dst, p.src, about), n) :: asked.filter (· != ((p.dst, p.src, about), n))) r
        else answeringFrom asked r
      | none => answeringFrom asked r
    else answeringFrom asked r

/-- A message that answers in a Class 1 procedure comes after the message that starts this procedure, and only once for it. -/
abbrev answersTheInitiatingMessage : Rule Answering where
  sources := [⟨"38.473", "8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := answeredProcedures.any (·.answers.contains x.message) = true
  demands x := answeredProcedures.any (fun p => p.answers.contains x.message && x.asked.contains p.initiating) = true
  respected := ⟨"F1 SETUP RESPONSE", ["F1 SETUP REQUEST"]⟩
  broken := ⟨"F1 SETUP RESPONSE", ["RESET"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersTheInitiatingMessage.watch : Watch answersTheInitiatingMessage where read := answeringFrom []

/-! ## 8.2.3.1 General of F1 Setup -/

/-- The first F1AP message that two nodes exchange on an F1-C interface instance, after its first TNL association has become operational.
Differs: FiveG.Ngap.FirstMessage, it is for F1 and begins with the TNL association
From: 38.473 8.2.3.1 -/
structure FirstOnInterface where
  message : String
deriving DecidableEq

def firstFrom (waiting : List (String × String)) : List Event → List (Nat × FirstOnInterface)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what == "connects" then
      match getText data with
      | some (peer, _) => firstFrom ((node, peer) :: waiting) r
      | none => firstFrom waiting r
    else firstFrom waiting r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" && waiting.any fun w => w == (p.src, p.dst) || w == (p.dst, p.src) then
      match headOf p.data with
      | some (_, n, _) => (p.number, ⟨n⟩) :: firstFrom (waiting.filter fun w => w != (p.src, p.dst) && w != (p.dst, p.src)) r
      | none => firstFrom waiting r
    else firstFrom waiting r

/-- The F1 Setup is the first F1AP procedure on an F1-C interface instance, once a TNL association is operational. -/
abbrev setupComesFirst : Rule FirstOnInterface where
  sources := [⟨"38.473", "8.2.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.message = "F1 SETUP REQUEST"
  respected := ⟨"F1 SETUP REQUEST"⟩
  broken := ⟨"GNB-DU CONFIGURATION UPDATE"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupComesFirst.watch : Watch setupComesFirst where read := firstFrom []

/-! ## 8.2.1.2.1 and 8.2.1.2.2 Reset, from the gNB-CU and from the gNB-DU -/

/-- The items of the UE-associated logical F1-connection lists at these places: in the RESET, or in the answer. -/
def connectionItems : List Ie → List (List Ie)
  | [] => []
  | i :: r => (if i.name == "UE-associated logical F1-connection list" then i.parts.map (·.parts) else []) ++ connectionItems r
/-- What the RESET lists, in its order: the watch puts the RESET behind the IEs of the answer. -/
def resetConnections (x : MessageSent "RESET ACKNOWLEDGE") : List (List Ie) := connectionItems ((named "RESET" x.ies).flatMap fun m => (named "Part of F1 interface" m.parts).flatMap (·.parts))
def acknowledgedConnections (x : MessageSent "RESET ACKNOWLEDGE") : List (List Ie) := connectionItems x.ies
/-- The second list has an item for each item of the first one, in the same order, with the UE F1AP IDs that this one has; an item of the first list that is empty can be left out. -/
def answersInOrder : List (List Ie) → List (List Ie) → Bool
  | [], given => given.isEmpty
  | asked :: r, [] => asked.isEmpty && answersInOrder r []
  | asked :: r, item :: given => if asked.isEmpty && !item.isEmpty then answersInOrder r (item :: given) else asked.all (item.contains ·) && answersInOrder r given

/-- The RESET ACKNOWLEDGE lists the UE associations of the RESET, those that the node does not know too, in the order of the RESET, each with the UE F1AP IDs that the RESET gives for it. -/
abbrev acknowledgesEachConnection : Rule (MessageSent "RESET ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.1.2.1"⟩, ⟨"38.473", "8.2.1.2.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := resetConnections x ≠ []
  demands x := answersInOrder (resetConnections x) (acknowledgedConnections x) = true
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]], group "RESET" [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]]]]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 8], [num "gNB-CU UE F1AP ID" 7]], group "RESET" [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [num "gNB-CU UE F1AP ID" 8]]]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesEachConnection.watch : Watch acknowledgesEachConnection where read := fun l => sentAfter "RESET ACKNOWLEDGE" l (earlier := ["RESET"])

/-- An item of the RESET without any identifier can be left out of the RESET ACKNOWLEDGE. -/
abbrev omitsEmptyConnections : Rule (MessageSent "RESET ACKNOWLEDGE") where
  sources := [⟨"38.473", "8.2.1.2.1"⟩, ⟨"38.473", "8.2.1.2.2"⟩]
  strength := .may
  actors := ["gNB-DU", "gNB-CU"]
  applies x := (resetConnections x).any (·.isEmpty) = true
  demands x := (acknowledgedConnections x).countP (·.isEmpty) < (resetConnections x).countP (·.isEmpty)
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7]], group "RESET" [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], []]]]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], []], group "RESET" [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], []]]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def omitsEmptyConnections.watch : Watch omitsEmptyConnections where read := fun l => sentAfter "RESET ACKNOWLEDGE" l (earlier := ["RESET"])

end FiveG.F1ap
