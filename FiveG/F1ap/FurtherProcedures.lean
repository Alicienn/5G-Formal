import FiveG.F1ap.PurposesMeasurements
import FiveG.F1ap.Purposes
import FiveG.F1ap.ProceduresInterworking
import FiveG.F1ap.ProceduresInterworkingSubjects
import FiveG.F1ap.ProceduresMulticast
import FiveG.F1ap.ProceduresMulticastSubjects
import FiveG.F1ap.ProceduresUeEvents
import FiveG.F1ap.ProceduresUeEventsSubjects
import FiveG.F1ap.ProceduresUeSetup
import FiveG.F1ap.ProceduresUeSetupSubjects

/-! F1AP, procedures of 38.473 clause 8: what the first readings found missing beside the rules of each procedure. Most of it is the same demand in several procedures, so that one rule goes over a table: an IE that has a use in one case only and does not come in another, a failure message that is due in a case, an answer that goes from the gNB-DU to the gNB-CU. The rest is what the node that starts a procedure does itself. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie Message num word raw bits group list getNat)

/-! ## IEs that come in one case only: 8.2.3.2, 8.2.4.2, 8.2.10.2, 8.4.2.2 -/

/-- A message, and the IEs that it does not have in a case. `earlier`: the messages that the condition looks back at.
From: 38.473 8.1 -/
structure SpareIes where
  message : String
  earlier : List String := []
  rows : List Inclusion

/-- The interface is not one of the NG-RAN. -/
def outsideNgRan : When := .not (.fact "the interface is one of the NG-RAN, not of an en-gNB")
/-- The request that started the measurements has 0 for this measurement in its Report Characteristics, the first bit being number 1. -/
def notAskedFor (bit : Nat) : When := .top (.inside "RESOURCE STATUS REQUEST" (.not (.bit "Report Characteristics" bit)))

/-- The messages of these clauses, each with the IEs that it does not have in a case. -/
def spareIes : List SpareIes := [
  ⟨"F1 SETUP REQUEST", [], [
    { ie := ["gNB-DU Served Cells List", "Served Cell Information", "RANAC"], when := outsideNgRan, yes := false },
    { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], when := outsideNgRan, yes := false },
    { ie := ["gNB-DU Served Cells List", "Served Cell Information", "Supported MBS FSA ID List"], when := outsideNgRan, yes := false }]⟩,
  ⟨"F1 SETUP RESPONSE", [], [
    { ie := ["Cells to be Activated List", "Available PLMN List"], when := outsideNgRan, yes := false },
    { ie := ["Cells to be Activated List", "Extended Available PLMN List"], when := outsideNgRan, yes := false },
    { ie := ["Cells to be Activated List", "Available SNPN ID List"], when := outsideNgRan, yes := false }]⟩,
  ⟨"GNB-DU CONFIGURATION UPDATE", [], ["Served Cells To Add List", "Served Cells To Modify List"].flatMap fun cells => [
    { ie := [cells, "Served Cell Information", "RANAC"], when := outsideNgRan, yes := false },
    { ie := [cells, "Served Cell Information", "Broadcast PLMN Identity Info List", "RANAC"], when := outsideNgRan, yes := false },
    { ie := [cells, "Served Cell Information", "Supported MBS FSA ID List"], when := outsideNgRan, yes := false }]⟩,
  ⟨"RESOURCE STATUS UPDATE", ["RESOURCE STATUS REQUEST"], [
    { ie := ["Cell Measurement Result", "Radio Resource Status"], when := notAskedFor 1, yes := false },
    { ie := ["TNL Capacity Indicator"], when := notAskedFor 2, yes := false },
    { ie := ["Cell Measurement Result", "Composite Available Capacity Group"], when := notAskedFor 3, yes := false },
    { ie := ["Hardware Load Indicator"], when := notAskedFor 4, yes := false },
    { ie := ["Cell Measurement Result", "Number of Active UEs"], when := notAskedFor 5, yes := false },
    { ie := ["Cell Measurement Result", "NR-U Channel List"], when := notAskedFor 6, yes := false },
    { ie := ["Node Associated Info Result", "Energy Cost"], when := notAskedFor 7, yes := false }]⟩,
  ⟨"DL RRC MESSAGE TRANSFER", [], [
    { ie := ["Redirected RRC message"], when := .not (.is "UE Context not retrievable" ["true"]), yes := false },
    { ie := ["PLMN Assistance Info for Network Sharing"], when := .not (.is "UE Context not retrievable" ["true"]), yes := false },
    { ie := ["PLMN Index NR Assistance Info for Network Sharing"], when := .not (.is "UE Context not retrievable" ["true"]), yes := false }]⟩]

/-- A message of this list, by its name, with what its sender knew.
From: 38.473 8.1 -/
structure SparingMessage where
  message : String
  sent : MessageSent "message with IEs for one case"
deriving DecidableEq

def sparingMessages (es : List Event) : List (Nat × SparingMessage) := spareIes.flatMap fun r => (sentAfter r.message es r.earlier).map fun (n, x) => (n, ⟨r.message, { source := x.source, target := x.target, ies := x.ies, criticality := x.criticality, facts := x.facts }⟩)
/-- The rows of its message. -/
def SparingMessage.rows (x : SparingMessage) : List Inclusion := (spareIes.filter (·.message == x.message)).flatMap (·.rows)

/-- An IE that the clause gives for one case is not in the message in another: what is for the NG-RAN not on the interface of an en-gNB, a measurement not without the bit that asks for it, the help for a redirected UE not when its context can be retrieved. -/
abbrev iesForOneCaseStayOut : Rule SparingMessage where
  sources := [⟨"38.473", "8.2.3.2"⟩, ⟨"38.473", "8.2.4.2"⟩, ⟨"38.473", "8.2.10.2"⟩, ⟨"38.473", "8.4.2.2"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := x.sent.includes x.rows ≠ []
  demands x := ∀ right ∈ x.sent.includes x.rows, right = true
  respected := ⟨"DL RRC MESSAGE TRANSFER", { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 1, num "RRC-Container" 7] }⟩
  broken := ⟨"DL RRC MESSAGE TRANSFER", { source := "gNB-CU", target := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "SRB ID" 1, num "RRC-Container" 7, num "Redirected RRC message" 7] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iesForOneCaseStayOut.watch : Watch iesForOneCaseStayOut where read := sparingMessages

/-! ## Failure messages that are due: 8.3.1.3, 8.3.4.3, 8.13.9.3 -/

/-- A case in which a request is answered by a failure message, and not by the other answer.
From: 38.473 8.1 -/
structure FailureCase where
  request : String
  response : String
  failure : String
  when : When

/-- The cases of these clauses. That nothing at all can be done is a case of the rules of each procedure. -/
def failureCases : List FailureCase := [
  ⟨"UE CONTEXT SETUP REQUEST", "UE CONTEXT SETUP RESPONSE", "UE CONTEXT SETUP FAILURE", .not (.fact "it can accept the SpCell ID")⟩,
  ⟨"UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", .both (.has "SpCell ID") (.not (.fact "it can accept the SpCell ID"))⟩,
  ⟨"UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", .both (.inside "Conditional Intra-DU Mobility Information" (.is "CHO Trigger" ["CHO-initiation", "CHO-replace"])) (.not (.has "SpCell ID"))⟩,
  ⟨"UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", .both (.both (.has "LTM Information Modify") (.not (.has "SpCell ID"))) (.not (.inside "LTM Information Modify" (.has "CSI Resource Configuration")))⟩,
  ⟨"UE CONTEXT MODIFICATION REQUEST", "UE CONTEXT MODIFICATION RESPONSE", "UE CONTEXT MODIFICATION FAILURE", .fact "it cannot accept the message for mobility because an LTM command has been triggered to the UE"⟩,
  ⟨"POSITIONING INFORMATION REQUEST", "POSITIONING INFORMATION RESPONSE", "POSITIONING INFORMATION FAILURE", .both (.has "Requested SRS Transmission Characteristics") (.not (.fact "it can configure an SRS transmission for the UE"))⟩]

/-- What a node does with a request of this list.
From: 38.473 8.1 -/
structure RequestAnswered where
  request : String
  act : Conduct "request that can fail"
deriving DecidableEq

def requestsAnswered (es : List Event) : List (Nat × RequestAnswered) := (failureCases.map (·.request)).eraseDups.flatMap fun r => (conduct r es).map fun (n, x) => (n, ⟨r, { node := x.node, ies := x.ies, found := x.found, deed := x.deed }⟩)
/-- The cases of the list that are met here. -/
def RequestAnswered.met (x : RequestAnswered) : List FailureCase := failureCases.filter fun c => c.request == x.request && c.when.holds x.act.ies (factsAt [] [] x.act.found) x.act.ies == some true && (x.act.deed.what == "sends " ++ c.failure || x.act.deed.what == "sends " ++ c.response)

/-- In each case of the list, the gNB-DU answers with the failure message and not with the response. -/
abbrev failureIsSentInItsCase : Rule RequestAnswered where
  sources := [⟨"38.473", "8.3.1.3"⟩, ⟨"38.473", "8.3.4.3"⟩, ⟨"38.473", "8.13.9.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.met ≠ []
  demands x := ∀ c ∈ x.met, x.act.deed.yes = (x.act.deed.what == "sends " ++ c.failure)
  respected := ⟨"UE CONTEXT MODIFICATION REQUEST", { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Conditional Intra-DU Mobility Information" [word "CHO Trigger" "CHO-replace"]], deed := { what := "sends UE CONTEXT MODIFICATION FAILURE" } }⟩
  broken := ⟨"UE CONTEXT MODIFICATION REQUEST", { node := "gNB-DU", ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Conditional Intra-DU Mobility Information" [word "CHO Trigger" "CHO-replace"]], deed := { what := "sends UE CONTEXT MODIFICATION RESPONSE" } }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsSentInItsCase.watch : Watch failureIsSentInItsCase where read := requestsAnswered

/-- A Potential SpCell List without an item tells the gNB-CU that it should take none of the candidate cells as acceptable to the gNB-DU. -/
abbrev emptyPotentialListMeansNone : Rule (Conduct "UE CONTEXT SETUP FAILURE") where
  sources := [⟨"38.473", "8.3.1.3"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.deed.what = "assumes that the gNB-DU can accept none of the cells of the Candidate SpCell List" ∧ (named "Potential SpCell List" x.ies).any (·.parts.isEmpty) = true
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" []], deed := { what := "assumes that the gNB-DU can accept none of the cells of the Candidate SpCell List" } }
  broken := { node := "gNB-CU", ies := [num "gNB-CU UE F1AP ID" 7, num "Cause" 7, list "Potential SpCell List" []], deed := { what := "assumes that the gNB-DU can accept none of the cells of the Candidate SpCell List", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyPotentialListMeansNone.watch : Watch emptyPotentialListMeansNone where read := conduct "UE CONTEXT SETUP FAILURE"

/-! ## Answers of the gNB-DU to the gNB-CU: 8.5.1.2, 8.10.1.2, 8.10.2.2, 8.10.4.2 -/

/-- The answers of these clauses. -/
def answersOfTheGnbDu : List String := ["WRITE-REPLACE WARNING RESPONSE", "BAP MAPPING CONFIGURATION ACKNOWLEDGE", "GNB-DU RESOURCE CONFIGURATION ACKNOWLEDGE", "IAB UP CONFIGURATION UPDATE RESPONSE"]

/-- A message with one of these names, with the kinds of the two nodes.
From: 38.473 8.1
Differs: FiveG.Ngap.Passage, a message on its way between an NG-RAN node and an AMF, whose rules are about NGAP -/
structure PassedAnswer where
  message : String
  source : String
  target : String
deriving DecidableEq

def passedAnswers (es : List Event) : List (Nat × PassedAnswer) := answersOfTheGnbDu.flatMap fun m => (sentAfter m es).map fun (n, x) => (n, ⟨m, x.source, x.target⟩)

/-- The gNB-DU sends these answers, to the gNB-CU. -/
abbrev answersGoToTheGnbCu : Rule PassedAnswer where
  sources := [⟨"38.473", "8.5.1.2"⟩, ⟨"38.473", "8.10.1.2"⟩, ⟨"38.473", "8.10.2.2"⟩, ⟨"38.473", "8.10.4.2"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.message ∈ answersOfTheGnbDu
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := ⟨"WRITE-REPLACE WARNING RESPONSE", "gNB-DU", "gNB-CU"⟩
  broken := ⟨"WRITE-REPLACE WARNING RESPONSE", "gNB-CU", "gNB-DU"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersGoToTheGnbCu.watch : Watch answersGoToTheGnbCu where read := passedAnswers

/-! ## What the node that starts a procedure does itself: 8.2.1.2, 8.2.8.2 -/

/-- What a node does, or does not do, after it has sent a message that starts a procedure: the message, whether the response of the other node had come, and what the node had found.
Differs: FiveG.F1ap.Conduct, which is what the receiver of a message does
From: 38.473 8.1 -/
structure StarterConduct where
  node : String
  message : String
  answered : Bool := false
  found : List KnownFact := []
  deed : KnownFact
deriving DecidableEq

/-- The key of an event about a message that the node has sent itself: what it does is written `does … "own RESET"`, what it finds `finds … "own RESET"`. -/
def ownOf (message : String) : String := "own " ++ message

/-- `open_`: the messages of this name that were sent, each with what it is about, its sender, whether it is answered, and what the sender found since. -/
def starterConductFrom (message response : String) (open_ : List ((Nat × String) × Bool × List KnownFact)) : List Event → List (Nat × StarterConduct)
  | [] => []
  | .inside number _ node what data :: r =>
    match factIn data with
    | some (about, f) =>
      if what == "does: " ++ ownOf message then
        ((open_.find? (·.1 == (about, node))).map fun o => (number, { node := kindOf node, message, answered := o.2.1, found := o.2.2, deed := f })).toList ++ starterConductFrom message response open_ r
      else if what == "finds: " ++ ownOf message then starterConductFrom message response (open_.map fun o => if o.1 == (about, node) then (o.1, o.2.1, f :: o.2.2) else o) r
      else starterConductFrom message response open_ r
    | none => starterConductFrom message response open_ r
  | .packet p :: r =>
    match headOf p.data with
    | some (about, n, _) =>
      if p.proto != "f1ap-ies" then starterConductFrom message response open_ r
      else if n == message then starterConductFrom message response (((about, p.src), false, []) :: open_.filter (·.1 != (about, p.src))) r
      else if n == response then starterConductFrom message response (open_.map fun o => if o.1 == (about, p.dst) then (o.1, true, o.2.2) else o) r
      else starterConductFrom message response open_ r
    | none => starterConductFrom message response open_ r

/-- A RESET aborts the other procedures on the interface: the node that has sent it aborts them too, and not only the one that has received it. -/
abbrev resetAbortsAtItsSenderToo : Rule StarterConduct where
  sources := [⟨"38.473", "8.2.1.2.1"⟩, ⟨"38.473", "8.2.1.2.2"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := x.message = "RESET" ∧ x.deed.what = "aborts this other procedure" ∧ (When.fact "another procedure than a Reset is going on over the same interface for one of these UE associations").holds [] x.found [] = some true
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", message := "RESET", found := [{ what := "another procedure than a Reset is going on over the same interface for one of these UE associations" }], deed := { what := "aborts this other procedure" } }
  broken := { node := "gNB-CU", message := "RESET", found := [{ what := "another procedure than a Reset is going on over the same interface for one of these UE associations" }], deed := { what := "aborts this other procedure", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetAbortsAtItsSenderToo.watch : Watch resetAbortsAtItsSenderToo where read := starterConductFrom "RESET" "RESET ACKNOWLEDGE" []

/-- The node that asks for the removal of the interface keeps the TNL association and the resources until the F1 REMOVAL RESPONSE has come. -/
abbrev removalWaitsForItsResponse : Rule StarterConduct where
  sources := [⟨"38.473", "8.2.8.2"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := x.message = "F1 REMOVAL REQUEST" ∧ x.answered = false ∧ x.deed.what ∈ ["starts to remove the TNL association with the other node, if it applies", "removes all the resources of this interface instance"]
  demands x := x.deed.yes = false
  respected := { node := "gNB-DU", message := "F1 REMOVAL REQUEST", deed := { what := "removes all the resources of this interface instance", yes := false } }
  broken := { node := "gNB-DU", message := "F1 REMOVAL REQUEST", deed := { what := "removes all the resources of this interface instance" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalWaitsForItsResponse.watch : Watch removalWaitsForItsResponse where read := starterConductFrom "F1 REMOVAL REQUEST" "F1 REMOVAL RESPONSE" []

/-! ## 8.2.8.1 The node that accepts the removal -/

/-- The rows of the rule below. -/
def f1RemovalRequestErasureRows : List Duty := [
  { deed := "erases the configuration data of the application that it has for this interface", when := .fact "it can accept the removal of the interface instance" }]

/-- The removal erases the data in both nodes: the one that accepts it too. -/
abbrev removalErasesAtTheOtherNodeToo : Rule (Conduct "F1 REMOVAL REQUEST") where
  sources := [⟨"38.473", "8.2.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.asked f1RemovalRequestErasureRows ≠ []
  demands x := ∀ yes ∈ x.asked f1RemovalRequestErasureRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [], found := [{ what := "it can accept the removal of the interface instance" }], deed := { what := "erases the configuration data of the application that it has for this interface" } }
  broken := { node := "gNB-CU", ies := [], found := [{ what := "it can accept the removal of the interface instance" }], deed := { what := "erases the configuration data of the application that it has for this interface", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalErasesAtTheOtherNodeToo.watch : Watch removalErasesAtTheOtherNodeToo where read := conduct "F1 REMOVAL REQUEST"

/-! ## What a message says: 8.3.10.1, 8.3.11.1, 8.14.10.2 -/

/-- The rows of the rule below. -/
def cellSwitchNotificationPurposeRows : List Telling := [
  { fact := "the cell switch command to the UE is initiated" },
  { ie := ["LTM Cell Switch Information"], fact := "the TCI states in it are those that are selected for the UE" }]

/-- By the CU-DU CELL SWITCH NOTIFICATION the gNB-CU tells that the command to the UE is initiated, and which TCI states are selected. -/
abbrev cellSwitchNotificationHasItsPurpose : Rule (MessageSent "CU-DU CELL SWITCH NOTIFICATION") where
  sources := [⟨"38.473", "8.3.10.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells cellSwitchNotificationPurposeRows ≠ []
  demands x := ∀ right ∈ x.tells cellSwitchNotificationPurposeRows, right = true
  respected := cuDuCellSwitchNotificationAtWork
  broken := cuDuCellSwitchNotificationAtWork.denying "the cell switch command to the UE is initiated"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellSwitchNotificationHasItsPurpose.watch : Watch cellSwitchNotificationHasItsPurpose where read := sentAfter "CU-DU CELL SWITCH NOTIFICATION"

/-- The rows of the rule below. -/
def mobilityInitiationPurposeRows : List Telling := [
  { fact := "it triggers the cell switch command, the early synchronisation or both for the UE" }]

/-- A CU-DU MOBILITY INITIATION REQUEST is there to trigger the cell switch command, the early synchronisation or both. That it is the second one with conditional LTM is another rule. -/
abbrev mobilityInitiationHasItsPurpose : Rule (MessageSent "CU-DU MOBILITY INITIATION REQUEST") where
  sources := [⟨"38.473", "8.3.11.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells mobilityInitiationPurposeRows ≠ []
  demands x := ∀ right ∈ x.tells mobilityInitiationPurposeRows, right = true
  respected := { cuDuMobilityInitiationRequestAtWork with facts := { what := "it triggers the cell switch command, the early synchronisation or both for the UE" } :: cuDuMobilityInitiationRequestAtWork.facts }
  broken := { cuDuMobilityInitiationRequestAtWork with facts := { what := "it triggers the cell switch command, the early synchronisation or both for the UE", yes := false } :: cuDuMobilityInitiationRequestAtWork.facts }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityInitiationHasItsPurpose.watch : Watch mobilityInitiationHasItsPurpose where read := sentAfter "CU-DU MOBILITY INITIATION REQUEST"

/-- The rows of the rule below. -/
def multicastDistributionCompletenessRows : List Telling := [
  { ie := ["Multicast F1-U Context To Be Setup List"], fact := "every MRB that the gNB-DU has accepted for the MBS session is in the list" }]

/-- The MULTICAST DISTRIBUTION SETUP REQUEST leaves out none of the MRBs that the gNB-DU has accepted for the session. -/
abbrev multicastDistributionHasEveryMrb : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "8.14.10.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells multicastDistributionCompletenessRows ≠ []
  demands x := ∀ right ∈ x.tells multicastDistributionCompletenessRows, right = true
  respected := { multicastDistributionSetupRequestAtWork with facts := { what := "every MRB that the gNB-DU has accepted for the MBS session is in the list", ie := ["Multicast F1-U Context To Be Setup List"] } :: multicastDistributionSetupRequestAtWork.facts }
  broken := { multicastDistributionSetupRequestAtWork with facts := { what := "every MRB that the gNB-DU has accepted for the MBS session is in the list", yes := false, ie := ["Multicast F1-U Context To Be Setup List"] } :: multicastDistributionSetupRequestAtWork.facts }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionHasEveryMrb.watch : Watch multicastDistributionHasEveryMrb where read := sentAfter "MULTICAST DISTRIBUTION SETUP REQUEST"

/-! ## With what the messages are for -/

def cuDuMobilityInitiationRequestPurpose_with_mobilityInitiationHasItsPurpose : Agree cuDuMobilityInitiationRequestPurpose mobilityInitiationHasItsPurpose := ⟨{ mobilityInitiationHasItsPurpose.respected with facts := mobilityInitiationHasItsPurpose.respected.facts ++ [{ what := "the gNB-CU triggers a cell switch command for the UE, an early synchronisation for it, or both" }] }, by decide +kernel⟩
def multicastDistributionSetupRequestPurpose_with_multicastDistributionHasEveryMrb : Agree multicastDistributionSetupRequestPurpose multicastDistributionHasEveryMrb := ⟨{ multicastDistributionHasEveryMrb.respected with facts := multicastDistributionHasEveryMrb.respected.facts ++ [{ what := "the gNB-DU asks for a Multicast F1-U Context to be set up" }] }, by decide +kernel⟩

/-! ## Courses -/

/-- The interface from its setup to its removal: a setup without what is for the NG-RAN, a BAP mapping, a reset of one UE, and the removal. -/
def furtherInterfaceCourse : List Event := [
  knows 1 1 "gNB-DU1" 0 "F1 SETUP REQUEST" { what := "the interface is one of the NG-RAN, not of an en-gNB", yes := false },
  sends 2 2 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "Transaction ID" 1, num "gNB-DU ID" 7, list "gNB-DU Served Cells List" [[group "Served Cell Information" [num "NR CGI" 7]]], num "gNB-DU RRC version" 7] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 0 { name := "BAP MAPPING CONFIGURATION ACKNOWLEDGE", ies := [num "Transaction ID" 2] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Cause" 7, group "F1 interface" [word "Reset All" "Reset all"]] },
  finds 5 5 "gNB-CU1" 0 (ownOf "RESET") { what := "another procedure than a Reset is going on over the same interface for one of these UE associations" },
  does 6 6 "gNB-CU1" 0 (ownOf "RESET") { what := "aborts this other procedure" },
  sends 7 7 "gNB-DU1" "gNB-CU1" 0 { name := "F1 REMOVAL REQUEST", ies := [num "Transaction ID" 3] },
  does 8 8 "gNB-DU1" 0 (ownOf "F1 REMOVAL REQUEST") { what := "removes all the resources of this interface instance", yes := false },
  finds 9 9 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "it can accept the removal of the interface instance" },
  does 10 10 "gNB-CU1" 0 "F1 REMOVAL REQUEST" { what := "erases the configuration data of the application that it has for this interface" },
  sends 11 11 "gNB-CU1" "gNB-DU1" 0 { name := "F1 REMOVAL RESPONSE", ies := [num "Transaction ID" 3] },
  does 12 12 "gNB-DU1" 0 (ownOf "F1 REMOVAL REQUEST") { what := "removes all the resources of this interface instance" }]
def furtherInterfaceSubject : Subject where
  title := "F1AP procedures: IEs for one case, answers of the gNB-DU, and what the starter of a procedure does"
  members := [⟨iesForOneCaseStayOut.watch⟩, ⟨answersGoToTheGnbCu.watch⟩, ⟨resetAbortsAtItsSenderToo.watch⟩, ⟨removalWaitsForItsResponse.watch⟩, ⟨removalErasesAtTheOtherNodeToo.watch⟩]
  scenario := furtherInterfaceCourse
  together := Or.inr (by decide +kernel)

/-- A UE whose SpCell the gNB-DU refuses, then another that changes its cell, and a multicast session. -/
def furtherUeCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "SpCell ID" 7, list "Candidate SpCell List" [[num "Candidate SpCell ID" 8]]] },
  finds 2 2 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "it can accept the SpCell ID", yes := false },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT SETUP FAILURE", ies := [num "gNB-CU UE F1AP ID" 1, num "Cause" 7, list "Potential SpCell List" []] },
  does 4 4 "gNB-CU1" 1 "UE CONTEXT SETUP FAILURE" { what := "assumes that the gNB-DU can accept none of the cells of the Candidate SpCell List" },
  knows 5 5 "gNB-CU1" 2 "CU-DU MOBILITY INITIATION REQUEST" { what := "it triggers the cell switch command, the early synchronisation or both for the UE" },
  sends 6 6 "gNB-CU1" "gNB-DU1" 2 { name := "CU-DU MOBILITY INITIATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 2, num "gNB-DU UE F1AP ID" 2] },
  knows 7 7 "gNB-CU1" 2 "CU-DU CELL SWITCH NOTIFICATION" { what := "the cell switch command to the UE is initiated" },
  sends 8 8 "gNB-CU1" "gNB-DU1" 2 { name := "CU-DU CELL SWITCH NOTIFICATION", ies := [num "gNB-CU UE F1AP ID" 2, num "gNB-DU UE F1AP ID" 2, num "Cell ID" 7] },
  knows 9 9 "gNB-DU1" 3 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "every MRB that the gNB-DU has accepted for the MBS session is in the list", ie := ["Multicast F1-U Context To Be Setup List"] },
  sends 10 10 "gNB-DU1" "gNB-CU1" 3 { name := "MULTICAST DISTRIBUTION SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]] }]
def furtherUeSubject : Subject where
  title := "F1AP procedures: failures that are due, and what the messages of a cell switch and of a multicast distribution say"
  members := [⟨failureIsSentInItsCase.watch⟩, ⟨emptyPotentialListMeansNone.watch⟩, ⟨mobilityInitiationHasItsPurpose.watch⟩, ⟨cellSwitchNotificationHasItsPurpose.watch⟩, ⟨multicastDistributionHasEveryMrb.watch⟩]
  scenario := furtherUeCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed -/

theorem resetAbortsAtItsSenderTooOrRemovalWaitsForItsResponse : Apart resetAbortsAtItsSenderToo removalWaitsForItsResponse := ⟨fun x h k => by have e := h.1.symm.trans k.1; simp at e⟩
theorem removalErasesAtTheOtherNodeTooOrF1RemovalRequestHandling : Apart removalErasesAtTheOtherNodeToo f1RemovalRequestHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩
theorem removalErasesAtTheOtherNodeTooOrF1RemovalRequestHandlingAllowed : Apart removalErasesAtTheOtherNodeToo f1RemovalRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩
theorem removalErasesAtTheOtherNodeTooOrF1RemovalRequestHandlingUnsuccessfully : Apart removalErasesAtTheOtherNodeToo f1RemovalRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩
theorem emptyPotentialListMeansNoneOrUeContextSetupFailureHandlingAdvisedUnsuccessfully : Apart emptyPotentialListMeansNone ueContextSetupFailureHandlingAdvisedUnsuccessfully := ⟨fun x h k => by
  obtain ⟨b, hb, cb⟩ := kept_of_ne_nil k
  simp only [ueContextSetupFailureHandlingAdvisedUnsuccessfullyRows, List.mem_singleton] at hb; subst hb
  simp [Duty.calls, h.1] at cb⟩

end FiveG.F1ap
