import FiveG.Xnap.DataCollection

/-! XnAP, data collection, OD-SIB1, CLI and SCG failures: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.Xnap

open FiveG.Ngap (num word raw below group list)

/-- The request and its answers, one after the other. -/
def dataCollectionRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "DATA COLLECTION REQUEST" { what := "the reporting of the information of this message is to start, with the parameters that it gives" },
    knows 4 4 "gNB1" 0 "DATA COLLECTION REQUEST" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 5 5 "gNB1" "gNB2" 0 dataCollectionRequestExample.message,
    sends 6 6 "gNB1" "gNB2" 0 { name := "DATA COLLECTION REQUEST", ies := [num "NG-RAN node1 Measurement ID" 1, word "Registration Request for Data Collection" "start", word "Report Characteristics for Data Collection" "10000000000000000000000000000000"] },
    does 7 7 "gNB2" 0 "DATA COLLECTION REQUEST" { what := "takes account of a bit after the sixteenth one", yes := false, ie := ["Report Characteristics for Data Collection"] },
    knows 8 8 "gNB2" 0 "DATA COLLECTION RESPONSE" { what := "the reporting has started with success for all the measurement objects that it includes, or for a part of them" },
    knows 9 9 "gNB2" 0 "DATA COLLECTION RESPONSE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 10 10 "gNB2" "gNB1" 0 dataCollectionResponseExample.message,
    sends 11 11 "gNB1" "gNB2" 0 dataCollectionRequestExample.message,
    sends 12 12 "gNB2" "gNB1" 0 { name := "DATA COLLECTION RESPONSE", ies := [num "NG-RAN node1 Measurement ID" 1, num "NG-RAN node2 Measurement ID" 1, list "Node Measurement Initiation Result List" [[word "Node Measurement Failed Report Characteristics" "10000000000000000000000000000000", num "Cause" 7]]] },
    does 13 13 "gNB1" 0 "DATA COLLECTION RESPONSE" { what := "takes account of a bit after the twelfth one", yes := false, ie := ["Node Measurement Initiation Result List", "Node Measurement Failed Report Characteristics"], place := [1] },
    sends 14 14 "gNB1" "gNB2" 0 dataCollectionRequestExample.message,
    knows 15 15 "gNB2" 0 "DATA COLLECTION FAILURE" { what := "the reporting cannot start for any object that was asked for" },
    knows 16 16 "gNB2" 0 "DATA COLLECTION FAILURE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 17 17 "gNB2" "gNB1" 0 dataCollectionFailureExample.message]
def dataCollectionRequestSubject : Subject where
  title := "XnAP: DATA COLLECTION REQUEST, DATA COLLECTION RESPONSE, DATA COLLECTION FAILURE"
  members := [⟨dataCollectionRequestPassage.watch⟩, ⟨dataCollectionRequestComposition.watch⟩, ⟨dataCollectionRequestIesInTheirCase.watch⟩, ⟨dataCollectionRequestSaysWhatIsSo.watch⟩, ⟨dataCollectionRequestUse.watch⟩, ⟨dataCollectionResponsePassage.watch⟩, ⟨dataCollectionResponseComposition.watch⟩, ⟨dataCollectionResponseSaysWhatIsSo.watch⟩, ⟨dataCollectionResponseUse.watch⟩, ⟨dataCollectionResponseAnswers.watch⟩, ⟨dataCollectionFailurePassage.watch⟩, ⟨dataCollectionFailureComposition.watch⟩, ⟨dataCollectionFailureSaysWhatIsSo.watch⟩, ⟨dataCollectionFailureAnswers.watch⟩]
  scenario := dataCollectionRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def dataCollectionUpdateCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node2"],
    acts 2 2 "gNB2" 0 ["NG-RAN node1"],
    knows 3 3 "gNB1" 0 "DATA COLLECTION UPDATE" { what := "this is the information that was asked for" },
    knows 4 4 "gNB1" 0 "DATA COLLECTION UPDATE" { what := "the NG-RAN node1 allocated this ID", ie := ["NG-RAN node1 Measurement ID"] },
    sends 5 5 "gNB1" "gNB2" 0 dataCollectionUpdateExample.message]
def dataCollectionUpdateSubject : Subject where
  title := "XnAP: DATA COLLECTION UPDATE"
  members := [⟨dataCollectionUpdatePassage.watch⟩, ⟨dataCollectionUpdateComposition.watch⟩, ⟨dataCollectionUpdateIesInTheirCase.watch⟩, ⟨dataCollectionUpdateSaysWhatIsSo.watch⟩]
  scenario := dataCollectionUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The request and its answers, one after the other. -/
def odSib1ConfigurationProvisionRequestCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "OD-SIB1 CONFIGURATION PROVISION REQUEST" { what := "the sender asks to start or to stop the provision of an OD-SIB1 configuration" },
    sends 4 4 "gNB1" "gNB2" 0 odSib1ConfigurationProvisionRequestExample.message,
    knows 5 5 "gNB2" 0 "OD-SIB1 CONFIGURATION PROVISION RESPONSE" { what := "NG-RAN node2 will provide the OD-SIB1 configuration as NG-RAN node1 asked" },
    sends 6 6 "gNB2" "gNB1" 0 odSib1ConfigurationProvisionResponseExample.message,
    sends 7 7 "gNB1" "gNB2" 0 odSib1ConfigurationProvisionRequestExample.message,
    knows 8 8 "gNB2" 0 "OD-SIB1 CONFIGURATION PROVISION FAILURE" { what := "NG-RAN node2 cannot provide the OD-SIB1 configuration as NG-RAN node1 asked" },
    sends 9 9 "gNB2" "gNB1" 0 odSib1ConfigurationProvisionFailureExample.message]
def odSib1ConfigurationProvisionRequestSubject : Subject where
  title := "XnAP: OD-SIB1 CONFIGURATION PROVISION REQUEST, OD-SIB1 CONFIGURATION PROVISION RESPONSE, OD-SIB1 CONFIGURATION PROVISION FAILURE"
  members := [⟨odSib1ConfigurationProvisionRequestPassage.watch⟩, ⟨odSib1ConfigurationProvisionRequestComposition.watch⟩, ⟨odSib1ConfigurationProvisionRequestContentAsSaid.watch⟩, ⟨odSib1ConfigurationProvisionRequestSaysWhatIsSo.watch⟩, ⟨odSib1ConfigurationProvisionResponsePassage.watch⟩, ⟨odSib1ConfigurationProvisionResponseComposition.watch⟩, ⟨odSib1ConfigurationProvisionResponseSaysWhatIsSo.watch⟩, ⟨odSib1ConfigurationProvisionResponseAnswers.watch⟩, ⟨odSib1ConfigurationProvisionFailurePassage.watch⟩, ⟨odSib1ConfigurationProvisionFailureComposition.watch⟩, ⟨odSib1ConfigurationProvisionFailureSaysWhatIsSo.watch⟩, ⟨odSib1ConfigurationProvisionFailureAnswers.watch⟩]
  scenario := odSib1ConfigurationProvisionRequestCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def odSib1ConfigurationProvisionStatusUpdateCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node2"],
    acts 2 2 "gNB2" 0 ["NG-RAN node1"],
    knows 3 3 "gNB1" 0 "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE" { what := "the provision of an OD-SIB1 configuration, admitted before, is being stopped" },
    knows 4 4 "gNB1" 0 "OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE" { what := "this is the status of the transmission of the OD-SIB1 configuration", ie := ["Provision Status"] },
    sends 5 5 "gNB1" "gNB2" 0 odSib1ConfigurationProvisionStatusUpdateExample.message]
def odSib1ConfigurationProvisionStatusUpdateSubject : Subject where
  title := "XnAP: OD-SIB1 CONFIGURATION PROVISION STATUS UPDATE"
  members := [⟨odSib1ConfigurationProvisionStatusUpdatePassage.watch⟩, ⟨odSib1ConfigurationProvisionStatusUpdateComposition.watch⟩, ⟨odSib1ConfigurationProvisionStatusUpdateSaysWhatIsSo.watch⟩]
  scenario := odSib1ConfigurationProvisionStatusUpdateCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def cliIndicationCourse : List Event := [
    acts 1 1 "gNB1" 0 ["NG-RAN node1"],
    acts 2 2 "gNB2" 0 ["NG-RAN node2"],
    knows 3 3 "gNB1" 0 "CLI INDICATION" { what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" },
    sends 4 4 "gNB1" "gNB2" 0 cliIndicationExample.message]
def cliIndicationSubject : Subject where
  title := "XnAP: CLI INDICATION"
  members := [⟨cliIndicationPassage.watch⟩, ⟨cliIndicationComposition.watch⟩, ⟨cliIndicationSaysWhatIsSo.watch⟩]
  scenario := cliIndicationCourse
  together := Or.inr (by decide +kernel)

/-- The message, and what its two nodes know and do. -/
def scgFailureIndicationCourse : List Event := [
    acts 1 1 "gNB1" 1 ["NG-RAN node1"],
    acts 2 2 "gNB2" 1 ["NG-RAN node2"],
    knows 3 3 "gNB1" 1 "SCG FAILURE INDICATION" { what := "an SCG failure occurred while a CHO with a candidate SCG was configured" },
    knows 4 4 "gNB1" 1 "SCG FAILURE INDICATION" { what := "the candidate target NG-RAN node allocated this ID", ie := ["Target NG-RAN node UE XnAP ID"] },
    sends 5 5 "gNB1" "gNB2" 1 scgFailureIndicationExample.message]
def scgFailureIndicationSubject : Subject where
  title := "XnAP: SCG FAILURE INDICATION"
  members := [⟨scgFailureIndicationPassage.watch⟩, ⟨scgFailureIndicationComposition.watch⟩, ⟨scgFailureIndicationContentAsSaid.watch⟩, ⟨scgFailureIndicationSaysWhatIsSo.watch⟩]
  scenario := scgFailureIndicationCourse
  together := Or.inr (by decide +kernel)

end FiveG.Xnap
