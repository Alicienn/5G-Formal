import FiveG.Xnap.Interface

/-! XnAP, setup, update, reset and removal of the interface, and activation of cells: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def xnSetupRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "XN SETUP REQUEST" { what := "this is the application data of the sender for an Xn-C interface instance" },
    knows 4 4 "gNB1" 0 "XN SETUP REQUEST" { what := "these are the TAs that are supported, with their characteristics", ie := ["TAI Support List"] },
    sends 5 5 "gNB1" "gNB2" 0 xnSetupRequestExample.message,
    knows 6 6 "gNB2" 0 "XN SETUP RESPONSE" { what := "this is the application data of the sender for an Xn-C interface instance" },
    knows 7 7 "gNB2" 0 "XN SETUP RESPONSE" { what := "these are the TAs that are supported, with their characteristics", ie := ["TAI Support List"] },
    sends 8 8 "gNB2" "gNB1" 0 xnSetupResponseExample.message,
    sends 9 9 "gNB1" "gNB2" 0 xnSetupRequestExample.message,
    sends 10 10 "gNB2" "gNB1" 0 { name := "XN SETUP RESPONSE", ies := [num "Global NG-RAN Node ID" 7, num "TAI Support List" 7, list "List of Served Cells NR" [[num "Served Cell Information NR" 7, num "Served Cell Specific Info Request" 7]]] },
    does 11 11 "gNB1" 0 "XN SETUP RESPONSE" { what := "uses the IE", yes := false, ie := ["List of Served Cells NR", "Served Cell Specific Info Request"], place := [1] },
    sends 12 12 "gNB1" "gNB2" 0 xnSetupRequestExample.message,
    knows 13 13 "gNB2" 0 "XN SETUP FAILURE" { what := "the Xn Setup has failed" },
    sends 14 14 "gNB2" "gNB1" 0 xnSetupFailureExample.message]
def xnSetupRequestSubject : Subject where
  title := "XnAP: XN SETUP REQUEST, XN SETUP RESPONSE, XN SETUP FAILURE"
  members := [⟨xnSetupRequestPassage.watch⟩, ⟨xnSetupRequestComposition.watch⟩, ⟨xnSetupRequestSaysWhatIsSo.watch⟩, ⟨xnSetupResponsePassage.watch⟩, ⟨xnSetupResponseComposition.watch⟩, ⟨xnSetupResponseSaysWhatIsSo.watch⟩, ⟨xnSetupResponseUse.watch⟩, ⟨xnSetupResponseAnswers.watch⟩, ⟨xnSetupFailurePassage.watch⟩, ⟨xnSetupFailureComposition.watch⟩, ⟨xnSetupFailureSaysWhatIsSo.watch⟩, ⟨xnSetupFailureAnswers.watch⟩]
  scenario := xnSetupRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def ngRanNodeConfigurationUpdateCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "NG-RAN NODE CONFIGURATION UPDATE" { what := "this is updated information of the sender for an Xn-C interface instance" },
    knows 4 4 "gNB1" 0 "NG-RAN NODE CONFIGURATION UPDATE" { what := "these are cells with a modified coverage", ie := ["Coverage Modification List"] },
    sends 5 5 "gNB1" "gNB2" 0 ngRanNodeConfigurationUpdateExample.message,
    knows 6 6 "gNB2" 0 "NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE" { what := "the sender acknowledges the update of the information for a TNL association" },
    sends 7 7 "gNB2" "gNB1" 0 ngRanNodeConfigurationUpdateAcknowledgeExample.message,
    sends 8 8 "gNB1" "gNB2" 0 ngRanNodeConfigurationUpdateExample.message,
    knows 9 9 "gNB2" 0 "NG-RAN NODE CONFIGURATION UPDATE FAILURE" { what := "the NG-RAN node Configuration Update has failed" },
    sends 10 10 "gNB2" "gNB1" 0 ngRanNodeConfigurationUpdateFailureExample.message]
def ngRanNodeConfigurationUpdateSubject : Subject where
  title := "XnAP: NG-RAN NODE CONFIGURATION UPDATE, NG-RAN NODE CONFIGURATION UPDATE ACKNOWLEDGE, NG-RAN NODE CONFIGURATION UPDATE FAILURE"
  members := [⟨ngRanNodeConfigurationUpdatePassage.watch⟩, ⟨ngRanNodeConfigurationUpdateComposition.watch⟩, ⟨ngRanNodeConfigurationUpdateIesInTheirCase.watch⟩, ⟨ngRanNodeConfigurationUpdateSaysWhatIsSo.watch⟩, ⟨ngRanNodeConfigurationUpdateAcknowledgePassage.watch⟩, ⟨ngRanNodeConfigurationUpdateAcknowledgeComposition.watch⟩, ⟨ngRanNodeConfigurationUpdateAcknowledgeSaysWhatIsSo.watch⟩, ⟨ngRanNodeConfigurationUpdateAcknowledgeAnswers.watch⟩, ⟨ngRanNodeConfigurationUpdateFailurePassage.watch⟩, ⟨ngRanNodeConfigurationUpdateFailureComposition.watch⟩, ⟨ngRanNodeConfigurationUpdateFailureSaysWhatIsSo.watch⟩, ⟨ngRanNodeConfigurationUpdateFailureAnswers.watch⟩]
  scenario := ngRanNodeConfigurationUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def cellActivationRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "CELL ACTIVATION REQUEST" { what := "the sender asks to activate again cells or SSB beams, one or more, that were switched off before" },
    knows 4 4 "gNB1" 0 "CELL ACTIVATION REQUEST" { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] },
    sends 5 5 "gNB1" "gNB2" 0 cellActivationRequestExample.message,
    knows 6 6 "gNB2" 0 "CELL ACTIVATION RESPONSE" { what := "cells, one or more, that were switched off before are activated" },
    knows 7 7 "gNB2" 0 "CELL ACTIVATION RESPONSE" { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] },
    sends 8 8 "gNB2" "gNB1" 0 cellActivationResponseExample.message,
    sends 9 9 "gNB1" "gNB2" 0 cellActivationRequestExample.message,
    knows 10 10 "gNB2" 0 "CELL ACTIVATION FAILURE" { what := "the activation of the cells has failed" },
    knows 11 11 "gNB2" 0 "CELL ACTIVATION FAILURE" { what := "the NG-RAN node1 allocated this ID", ie := ["Activation ID"] },
    sends 12 12 "gNB2" "gNB1" 0 cellActivationFailureExample.message]
def cellActivationRequestSubject : Subject where
  title := "XnAP: CELL ACTIVATION REQUEST, CELL ACTIVATION RESPONSE, CELL ACTIVATION FAILURE"
  members := [⟨cellActivationRequestPassage.watch⟩, ⟨cellActivationRequestComposition.watch⟩, ⟨cellActivationRequestSaysWhatIsSo.watch⟩, ⟨cellActivationResponsePassage.watch⟩, ⟨cellActivationResponseComposition.watch⟩, ⟨cellActivationResponseSaysWhatIsSo.watch⟩, ⟨cellActivationResponseAnswers.watch⟩, ⟨cellActivationFailurePassage.watch⟩, ⟨cellActivationFailureComposition.watch⟩, ⟨cellActivationFailureSaysWhatIsSo.watch⟩, ⟨cellActivationFailureAnswers.watch⟩]
  scenario := cellActivationRequestCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def resetRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "RESET REQUEST" { what := "the sender asks for the Xn interface to be reset" },
    sends 4 4 "gNB1" "gNB2" 0 resetRequestExample.message,
    knows 5 5 "gNB2" 0 "RESET RESPONSE" { what := "this is the response to a request to reset the Xn interface" },
    sends 6 6 "gNB2" "gNB1" 0 resetResponseExample.message]
def resetRequestSubject : Subject where
  title := "XnAP: RESET REQUEST, RESET RESPONSE"
  members := [⟨resetRequestPassage.watch⟩, ⟨resetRequestComposition.watch⟩, ⟨resetRequestSaysWhatIsSo.watch⟩, ⟨resetResponsePassage.watch⟩, ⟨resetResponseComposition.watch⟩, ⟨resetResponseSaysWhatIsSo.watch⟩, ⟨resetResponseAnswers.watch⟩]
  scenario := resetRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def errorIndicationCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "ERROR INDICATION" { what := "an error was detected in the NG-RAN node" },
    sends 4 4 "gNB1" "gNB2" 0 errorIndicationExample.message]
def errorIndicationSubject : Subject where
  title := "XnAP: ERROR INDICATION"
  members := [⟨errorIndicationPassage.watch⟩, ⟨errorIndicationComposition.watch⟩, ⟨errorIndicationSaysWhatIsSo.watch⟩]
  scenario := errorIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def xnRemovalRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "XN REMOVAL REQUEST" { what := "the sender starts the removal of the interface instance" },
    sends 4 4 "gNB1" "gNB2" 0 xnRemovalRequestExample.message,
    knows 5 5 "gNB2" 0 "XN REMOVAL RESPONSE" { what := "the sender acknowledges that the removal of the interface instance begins" },
    sends 6 6 "gNB2" "gNB1" 0 xnRemovalResponseExample.message,
    sends 7 7 "gNB1" "gNB2" 0 xnRemovalRequestExample.message,
    knows 8 8 "gNB2" 0 "XN REMOVAL FAILURE" { what := "the sender cannot accept the removal of the interface instance" },
    sends 9 9 "gNB2" "gNB1" 0 xnRemovalFailureExample.message]
def xnRemovalRequestSubject : Subject where
  title := "XnAP: XN REMOVAL REQUEST, XN REMOVAL RESPONSE, XN REMOVAL FAILURE"
  members := [⟨xnRemovalRequestPassage.watch⟩, ⟨xnRemovalRequestComposition.watch⟩, ⟨xnRemovalRequestSaysWhatIsSo.watch⟩, ⟨xnRemovalResponsePassage.watch⟩, ⟨xnRemovalResponseComposition.watch⟩, ⟨xnRemovalResponseSaysWhatIsSo.watch⟩, ⟨xnRemovalResponseAnswers.watch⟩, ⟨xnRemovalFailurePassage.watch⟩, ⟨xnRemovalFailureComposition.watch⟩, ⟨xnRemovalFailureSaysWhatIsSo.watch⟩, ⟨xnRemovalFailureAnswers.watch⟩]
  scenario := xnRemovalRequestCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
