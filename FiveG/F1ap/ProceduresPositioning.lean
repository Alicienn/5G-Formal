import FiveG.F1ap.Procedures

/-! F1AP, the positioning measurements, the assistance information and the information on TRPs: what 38.473 asks in each of these procedures. Each clause has its own rows, one for each thing that it says, and the rules over them; the kinds of rows, and how a course tells what no message shows, are in `Procedures.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 8.13.1.1 General of Positioning Assistance Information Control -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningAssistanceInformationControlSignallingInGeneral : Rule (Signalled "Positioning Assistance Information Control") where
  sources := [⟨"38.473", "8.13.1.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING ASSISTANCE INFORMATION CONTROL", []⟩
  broken := ⟨"POSITIONING ASSISTANCE INFORMATION CONTROL", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlSignallingInGeneral.watch : Watch positioningAssistanceInformationControlSignallingInGeneral where read := signalled "Positioning Assistance Information Control" ["POSITIONING ASSISTANCE INFORMATION CONTROL"]

/-! ## 8.13.1.2 Successful Operation of Positioning Assistance Information Control -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningAssistanceInformationControlAtWork : MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, group "Positioning Assistance Information" [group "Assistance Information" []]] }

/-- The gNB-CU sends a POSITIONING ASSISTANCE INFORMATION CONTROL to the gNB-DU, which starts the procedure. -/
abbrev positioningAssistanceInformationControlPasses : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "8.13.1.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningAssistanceInformationControlAtWork
  broken := { positioningAssistanceInformationControlAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlPasses.watch : Watch positioningAssistanceInformationControlPasses where read := sentAfter "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- The rows of the rule below. -/
def positioningAssistanceInformationControlHandlingRows : List Duty := [
  { ie := ["Positioning Assistance Information"], deed := "puts it in the place of all the positioning assistance information that it had received before" },
  { ie := ["Positioning Assistance Information"], deed := "configures with it the broadcast of the positioning assistance information, as in TS 38.455" },
  { ie := ["Positioning Broadcast Cells"], deed := "considers that the procedure concerns only these cells", ifSupported := true },
  { ie := ["Routing ID"], deed := "stores it", ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a POSITIONING ASSISTANCE INFORMATION CONTROL. -/
abbrev positioningAssistanceInformationControlHandling : Rule (Conduct "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "8.13.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningAssistanceInformationControlHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningAssistanceInformationControlHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [raw "Positioning Assistance Information" [1]], deed := { what := "puts it in the place of all the positioning assistance information that it had received before", ie := ["Positioning Assistance Information"] } }
  broken := { node := "gNB-DU", ies := [raw "Positioning Assistance Information" [1]], deed := { what := "puts it in the place of all the positioning assistance information that it had received before", yes := false, ie := ["Positioning Assistance Information"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlHandling.watch : Watch positioningAssistanceInformationControlHandling where read := conduct "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- The rows of the rule below. -/
def positioningAssistanceInformationControlHandlingAllowedRows : List Duty := [
  { ie := ["Broadcast"], deed := "starts to broadcast the positioning assistance information", when := .both (.is "Broadcast" ["start"]) (.has "Positioning Assistance Information") },
  { ie := ["Broadcast"], deed := "stops to broadcast the positioning assistance information", when := .is "Broadcast" ["stop"] }]

/-- What the gNB-DU may do with a POSITIONING ASSISTANCE INFORMATION CONTROL. -/
abbrev positioningAssistanceInformationControlHandlingAllowed : Rule (Conduct "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "8.13.1.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked positioningAssistanceInformationControlHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [raw "Positioning Assistance Information" [1], word "Broadcast" "start"], deed := { what := "starts to broadcast the positioning assistance information", ie := ["Broadcast"] } }
  broken := { node := "gNB-DU", ies := [raw "Positioning Assistance Information" [1], word "Broadcast" "start"], deed := { what := "starts to broadcast the positioning assistance information", yes := false, ie := ["Broadcast"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlHandlingAllowed.watch : Watch positioningAssistanceInformationControlHandlingAllowed where read := conduct "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- The rows of the rule below. -/
def positioningAssistanceInformationFeedbackIncludesRows : List Inclusion := [
  { ie := ["Routing ID"], when := .both (.inside "POSITIONING ASSISTANCE INFORMATION CONTROL" (.has "Routing ID")) (.fact "the feedback is on the broadcast that this control message asked for"), ifSupported := true }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningAssistanceInformationFeedbackAtWork : MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, group "Positioning Assistance Information Failure List" [group "Assistance Information Failure List" []], num "Positioning Broadcast Cells" 7, raw "Routing ID" [1], group "POSITIONING ASSISTANCE INFORMATION CONTROL" [num "Transaction ID" 7, raw "Routing ID" [1]]], facts := [{ what := "what the Positioning Assistance Information Failure List IE says is about these cells", ie := ["Positioning Broadcast Cells"] }, { what := "the feedback is on the broadcast that this control message asked for", ie := ["Routing ID"] }, { what := "supports it", ie := ["Routing ID"] }] }

/-- The IEs that the gNB-DU writes in a POSITIONING ASSISTANCE INFORMATION FEEDBACK, or leaves out, in each case. -/
abbrev positioningAssistanceInformationFeedbackIncludes : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "8.13.1.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes positioningAssistanceInformationFeedbackIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes positioningAssistanceInformationFeedbackIncludesRows, right = true
  respected := positioningAssistanceInformationFeedbackAtWork
  broken := positioningAssistanceInformationFeedbackAtWork.lacking [["Routing ID"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackIncludes.watch : Watch positioningAssistanceInformationFeedbackIncludes where read := fun l => sentAfter "POSITIONING ASSISTANCE INFORMATION FEEDBACK" l (earlier := ["POSITIONING ASSISTANCE INFORMATION CONTROL"])

/-! ## 8.13.1.3 Abnormal Conditions of Positioning Assistance Information Control -/

/-- The rows of the rule below. -/
def positioningAssistanceInformationControlHandlingAbnormallyRows : List Duty := [
  { ie := ["Broadcast"], deed := "considers that the procedure has failed", when := .both (.is "Broadcast" ["start"]) (.not (.has "Positioning Assistance Information")) },
  { deed := "considers that the procedure has failed", when := .not (.has "Broadcast") }]

/-- What the gNB-DU does, and does not do, with a POSITIONING ASSISTANCE INFORMATION CONTROL. -/
abbrev positioningAssistanceInformationControlHandlingAbnormally : Rule (Conduct "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "8.13.1.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningAssistanceInformationControlHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningAssistanceInformationControlHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [word "Broadcast" "start"], deed := { what := "considers that the procedure has failed", ie := ["Broadcast"] } }
  broken := { node := "gNB-DU", ies := [word "Broadcast" "start"], deed := { what := "considers that the procedure has failed", yes := false, ie := ["Broadcast"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlHandlingAbnormally.watch : Watch positioningAssistanceInformationControlHandlingAbnormally where read := conduct "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-! ## 8.13.2.1 General of Positioning Assistance Information Feedback -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningAssistanceInformationFeedbackSignallingInGeneral : Rule (Signalled "Positioning Assistance Information Feedback") where
  sources := [⟨"38.473", "8.13.2.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING ASSISTANCE INFORMATION FEEDBACK", []⟩
  broken := ⟨"POSITIONING ASSISTANCE INFORMATION FEEDBACK", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackSignallingInGeneral.watch : Watch positioningAssistanceInformationFeedbackSignallingInGeneral where read := signalled "Positioning Assistance Information Feedback" ["POSITIONING ASSISTANCE INFORMATION FEEDBACK"]

/-! ## 8.13.2.2 Successful Operation of Positioning Assistance Information Feedback -/

/-- The gNB-DU sends a POSITIONING ASSISTANCE INFORMATION FEEDBACK to the gNB-CU, which starts the procedure. -/
abbrev positioningAssistanceInformationFeedbackPasses : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "8.13.2.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningAssistanceInformationFeedbackAtWork
  broken := { positioningAssistanceInformationFeedbackAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackPasses.watch : Watch positioningAssistanceInformationFeedbackPasses where read := sentAfter "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- The rows of the rule below. -/
def positioningAssistanceInformationFeedbackHandlingRows : List Duty := [
  { ie := ["Positioning Assistance Information Failure List"], deed := "considers that the gNB-DU could not configure the broadcast of the information that the list names" },
  { ie := ["Positioning Broadcast Cells"], deed := "considers that the feedback is for these cells" }]

/-- What the gNB-CU does, and does not do, with a POSITIONING ASSISTANCE INFORMATION FEEDBACK. -/
abbrev positioningAssistanceInformationFeedbackHandling : Rule (Conduct "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "8.13.2.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked positioningAssistanceInformationFeedbackHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningAssistanceInformationFeedbackHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [raw "Positioning Assistance Information Failure List" [1]], deed := { what := "considers that the gNB-DU could not configure the broadcast of the information that the list names", ie := ["Positioning Assistance Information Failure List"] } }
  broken := { node := "gNB-CU", ies := [raw "Positioning Assistance Information Failure List" [1]], deed := { what := "considers that the gNB-DU could not configure the broadcast of the information that the list names", yes := false, ie := ["Positioning Assistance Information Failure List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackHandling.watch : Watch positioningAssistanceInformationFeedbackHandling where read := conduct "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- The rows of the rule below. -/
def positioningAssistanceInformationFeedbackHandlingAllowedRows : List Duty := [
  { ie := ["Routing ID"], deed := "uses it to find the broadcast of positioning assistance information to which the feedback belongs" }]

/-- What the gNB-CU may do with a POSITIONING ASSISTANCE INFORMATION FEEDBACK. -/
abbrev positioningAssistanceInformationFeedbackHandlingAllowed : Rule (Conduct "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "8.13.2.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked positioningAssistanceInformationFeedbackHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [raw "Routing ID" [1]], deed := { what := "uses it to find the broadcast of positioning assistance information to which the feedback belongs", ie := ["Routing ID"] } }
  broken := { node := "gNB-CU", ies := [raw "Routing ID" [1]], deed := { what := "uses it to find the broadcast of positioning assistance information to which the feedback belongs", yes := false, ie := ["Routing ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackHandlingAllowed.watch : Watch positioningAssistanceInformationFeedbackHandlingAllowed where read := conduct "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-! ## 8.13.3.1 General of Positioning Measurement -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningMeasurementRequestSignallingInGeneral : Rule (Signalled "Positioning Measurement") where
  sources := [⟨"38.473", "8.13.3.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING MEASUREMENT REQUEST", []⟩
  broken := ⟨"POSITIONING MEASUREMENT REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestSignallingInGeneral.watch : Watch positioningMeasurementRequestSignallingInGeneral where read := signalled "Positioning Measurement" ["POSITIONING MEASUREMENT REQUEST", "POSITIONING MEASUREMENT RESPONSE", "POSITIONING MEASUREMENT FAILURE"]

/-! ## 8.13.3.2 Successful Operation of Positioning Measurement -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementRequestAtWork : MessageSent "POSITIONING MEASUREMENT REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7, num "NR CGI" 7]], word "Positioning Report Characteristics" "Periodic", word "Positioning Measurement Periodicity" "extended", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "UL SRS-TDCT", num "Timing Reporting Granularity Factor" 1, below "Timing Reporting Granularity Factor Extended" 6, num "Channel Response Information" 7]], word "Measurement Beam Information Request" "true", word "Measurement Periodicity Extended" "160ms", num "Response Time" 7, num "Measurement Characteristics Request Indicator" 7, word "Positioning Measurement Amount" "0"], facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", ie := ["TRP Measurement Request List", "NR CGI"], place := [1] }, { what := "it is the factor of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor"], place := [1] }, { what := "a value -n stands for kminusn of TS 38.133", ie := ["Positioning Measurement Quantities", "Timing Reporting Granularity Factor Extended"], place := [1] }, { what := "the periodic reporting has no end", ie := ["Positioning Measurement Amount"] }, { what := "it is a TRP from which measurements are asked", ie := ["TRP Measurement Request List", "TRP ID"], place := [1] }] }

/-- The gNB-CU sends a POSITIONING MEASUREMENT REQUEST to the gNB-DU, which starts the procedure. -/
abbrev positioningMeasurementRequestPasses : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementRequestAtWork
  broken := { positioningMeasurementRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestPasses.watch : Watch positioningMeasurementRequestPasses where read := sentAfter "POSITIONING MEASUREMENT REQUEST"

/-- The rows of the rule below. -/
def positioningMeasurementRequestTellsRows : List Telling := [
  { ie := ["TRP Measurement Request List", "TRP ID"], fact := "it is a TRP from which measurements are asked" }]

/-- What the gNB-CU says by a POSITIONING MEASUREMENT REQUEST, or by an IE in it, is so. -/
abbrev positioningMeasurementRequestTells : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells positioningMeasurementRequestTellsRows ≠ []
  demands x := ∀ right ∈ x.tells positioningMeasurementRequestTellsRows, right = true
  respected := positioningMeasurementRequestAtWork
  broken := positioningMeasurementRequestAtWork.denying "it is a TRP from which measurements are asked"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestTells.watch : Watch positioningMeasurementRequestTells where read := sentAfter "POSITIONING MEASUREMENT REQUEST"

/-- The rows of the rule below. -/
def positioningMeasurementRequestHandlingRows : List Duty := [
  { ie := ["TRP Measurement Request List"], deed := "configures by the information of the message the positioning measurements of these TRPs", when := .not (.fact "the LMF Measurement ID is that of a positioning measurement that goes on") },
  { deed := "sends POSITIONING MEASUREMENT RESPONSE", when := .both (.fact "at least one of the requested measurements has succeeded for at least one of the TRPs") (.not (.fact "the LMF Measurement ID is that of a positioning measurement that goes on")) },
  { deed := "sends POSITIONING MEASUREMENT RESPONSE", when := .not (.fact "at least one of the requested measurements has succeeded for at least one of the TRPs"), yes := false },
  { deed := "sends POSITIONING MEASUREMENT RESPONSE", when := .fact "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false },
  { ie := ["System Frame Number"], deed := "considers that it tells the time at which the SRS transmission is activated", ifSupported := true },
  { ie := ["Slot Number"], deed := "considers that it tells the time at which the SRS transmission is activated", ifSupported := true },
  { ie := ["Measurement Characteristics Request Indicator"], deed := "takes into account the characteristics that it asks for when it configures the measurements", ifSupported := true },
  { ie := ["Measurement Characteristics Request Indicator"], deed := "gives this information in the POSITIONING MEASUREMENT RESPONSE", when := .fact "the information that it asks for is available", ifSupported := true },
  { ie := ["TRP Measurement Request List", "Number of TRP Rx TEGs"], deed := "measures by it, for this TRP, the same SRS resource with different TRP Rx TEGs, and reports the UL-RTOA, the gNB Rx-Tx time differences or both", ifSupported := true },
  { ie := ["TRP Measurement Request List", "Number of TRP RxTx TEGs"], deed := "measures by it, for this TRP, the same SRS resource with different TRP RxTx TEGs and the same TRP Tx TEG, and reports the gNB Rx-Tx time differences", ifSupported := true },
  { ie := ["Time Window Information Measurement List"], deed := "considers that the positioning measurements are to be made inside these time windows, as in TS 38.305", ifSupported := true },
  { ie := ["Positioning Report Characteristics"], deed := "initiates the measurements, and then starts the Positioning Measurement Report procedure for them again and again, with the period that is asked for", when := .both (.is "Positioning Report Characteristics" ["Periodic"]) (.not (.fact "the LMF Measurement ID is that of a positioning measurement that goes on")) },
  { ie := ["Response Time"], deed := "returns the results in the POSITIONING MEASUREMENT RESPONSE within this time", when := .is "Positioning Report Characteristics" ["OnDemand"], ifSupported := true },
  { ie := ["Positioning Measurement Amount"], deed := "takes it into account when it sends the POSITIONING MEASUREMENT REPORT messages", when := .is "Positioning Report Characteristics" ["Periodic"], ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT REQUEST. -/
abbrev positioningMeasurementRequestHandling : Rule (Conduct "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false, ie := ["TRP Measurement Request List"] }], deed := { what := "configures by the information of the message the positioning measurements of these TRPs", ie := ["TRP Measurement Request List"] } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false, ie := ["TRP Measurement Request List"] }], deed := { what := "configures by the information of the message the positioning measurements of these TRPs", yes := false, ie := ["TRP Measurement Request List"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestHandling.watch : Watch positioningMeasurementRequestHandling where read := conduct "POSITIONING MEASUREMENT REQUEST"

/-- The rows of the rule below. -/
def positioningMeasurementRequestHandlingAllowedRows : List Duty := [
  { ie := ["Measurement Time Occasion"], deed := "takes it as the number of occasions to measure SRS in one instance of a measurement" }]

/-- What the gNB-DU may do with a POSITIONING MEASUREMENT REQUEST. -/
abbrev positioningMeasurementRequestHandlingAllowed : Rule (Conduct "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementRequestHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]], word "Measurement Time Occasion" "o1"], deed := { what := "takes it as the number of occasions to measure SRS in one instance of a measurement", ie := ["Measurement Time Occasion"] } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]], word "Measurement Time Occasion" "o1"], deed := { what := "takes it as the number of occasions to measure SRS in one instance of a measurement", yes := false, ie := ["Measurement Time Occasion"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestHandlingAllowed.watch : Watch positioningMeasurementRequestHandlingAllowed where read := conduct "POSITIONING MEASUREMENT REQUEST"

/-- The rows of the rule below. -/
def positioningMeasurementResponseIncludesRows : List Inclusion := [
  { ie := ["Positioning Measurement Result List"], when := .inside "POSITIONING MEASUREMENT REQUEST" (.is "Positioning Report Characteristics" ["OnDemand"]) },
  { ie := ["Positioning Measurement Result List"], when := .inside "POSITIONING MEASUREMENT REQUEST" (.is "Positioning Report Characteristics" ["Periodic"]), yes := false },
  { ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Beam Information"], when := .top (.inside "POSITIONING MEASUREMENT REQUEST" (.has "Measurement Beam Information Request")), ifSupported := true }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementResponseAtWork : MessageSent "POSITIONING MEASUREMENT RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, group "POSITIONING MEASUREMENT REQUEST" [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "Periodic", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]]], facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }] }

/-- The IEs that the gNB-DU writes in a POSITIONING MEASUREMENT RESPONSE, or leaves out, in each case. -/
abbrev positioningMeasurementResponseIncludes : Rule (MessageSent "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.includes positioningMeasurementResponseIncludesRows ≠ []
  demands x := ∀ right ∈ x.includes positioningMeasurementResponseIncludesRows, right = true
  respected := positioningMeasurementResponseAtWork
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7]], group "POSITIONING MEASUREMENT REQUEST" [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "Periodic", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]]], facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponseIncludes.watch : Watch positioningMeasurementResponseIncludes where read := fun l => sentAfter "POSITIONING MEASUREMENT RESPONSE" l (earlier := ["POSITIONING MEASUREMENT REQUEST"])

/-- The rows of the rule below. -/
def positioningMeasurementResponseHandlingRows : List Duty := [
  { deed := "considers that the gNB-DU has ended this reporting", when := .inside "POSITIONING MEASUREMENT REQUEST" (.is "Positioning Report Characteristics" ["OnDemand"]) }]

/-- What the gNB-CU does, and does not do, with a POSITIONING MEASUREMENT RESPONSE. -/
abbrev positioningMeasurementResponseHandling : Rule (Conduct "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked positioningMeasurementResponseHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementResponseHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7]], group "POSITIONING MEASUREMENT REQUEST" [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]]], deed := { what := "considers that the gNB-DU has ended this reporting" } }
  broken := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7]], group "POSITIONING MEASUREMENT REQUEST" [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]]], deed := { what := "considers that the gNB-DU has ended this reporting", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponseHandling.watch : Watch positioningMeasurementResponseHandling where read := fun l => conduct "POSITIONING MEASUREMENT RESPONSE" l (earlier := ["POSITIONING MEASUREMENT REQUEST"])

/-- The rows of the rule below. -/
def positioningMeasurementResponseHandlingAllowedRows : List Duty := [
  { ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Quality"], deed := "uses it for the signalling that follows" },
  { ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Quality", "Angle Measurement Quality", "Zenith Quality"], deed := "uses it for the signalling that follows" }]

/-- What the gNB-CU may do with a POSITIONING MEASUREMENT RESPONSE. -/
abbrev positioningMeasurementResponseHandlingAllowed : Rule (Conduct "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "8.13.3.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked positioningMeasurementResponseHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[list "Positioning Measurement Result" [[num "UL Angle of Arrival" 7, num "Time Stamp" 7, num "Measurement Quality" 7]], num "TRP ID" 7]]], deed := { what := "uses it for the signalling that follows", ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Quality"], place := [1, 1] } }
  broken := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[list "Positioning Measurement Result" [[num "UL Angle of Arrival" 7, num "Time Stamp" 7, num "Measurement Quality" 7]], num "TRP ID" 7]]], deed := { what := "uses it for the signalling that follows", yes := false, ie := ["Positioning Measurement Result List", "Positioning Measurement Result", "Measurement Quality"], place := [1, 1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponseHandlingAllowed.watch : Watch positioningMeasurementResponseHandlingAllowed where read := conduct "POSITIONING MEASUREMENT RESPONSE"

/-! ## 8.13.3.3 Unsuccessful Operation of Positioning Measurement -/

/-- The rows of the rule below. -/
def positioningMeasurementRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends POSITIONING MEASUREMENT FAILURE", when := .both (.not (.fact "it can configure at least one of the requested measurements for at least one of the TRPs")) (.not (.fact "the LMF Measurement ID is that of a positioning measurement that goes on")) },
  { deed := "sends POSITIONING MEASUREMENT FAILURE", when := .both (.fact "it can configure at least one of the requested measurements for at least one of the TRPs") (.not (.fact "the LMF Measurement ID is that of a positioning measurement that goes on")), yes := false }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT REQUEST. -/
abbrev positioningMeasurementRequestHandlingUnsuccessfully : Rule (Conduct "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "it can configure at least one of the requested measurements for at least one of the TRPs", yes := false }, { what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false }], deed := { what := "sends POSITIONING MEASUREMENT FAILURE" } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "it can configure at least one of the requested measurements for at least one of the TRPs", yes := false }, { what := "the LMF Measurement ID is that of a positioning measurement that goes on", yes := false }], deed := { what := "sends POSITIONING MEASUREMENT FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestHandlingUnsuccessfully.watch : Watch positioningMeasurementRequestHandlingUnsuccessfully where read := conduct "POSITIONING MEASUREMENT REQUEST"

/-! ## 8.13.3.4 Abnormal Conditions of Positioning Measurement -/

/-- The rows of the rule below. -/
def positioningMeasurementRequestHandlingAbnormallyRows : List Duty := [
  { ie := ["LMF Measurement ID"], deed := "considers that the procedure has failed, and starts the local error handling", when := .fact "the LMF Measurement ID is that of a positioning measurement that goes on" }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT REQUEST. -/
abbrev positioningMeasurementRequestHandlingAbnormally : Rule (Conduct "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "8.13.3.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementRequestHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementRequestHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "the LMF Measurement ID is that of a positioning measurement that goes on", ie := ["LMF Measurement ID"] }], deed := { what := "considers that the procedure has failed, and starts the local error handling", ie := ["LMF Measurement ID"] } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "TRP Measurement Request List" [[num "TRP ID" 7]], word "Positioning Report Characteristics" "OnDemand", list "Positioning Measurement Quantities" [[word "Positioning Measurement Type" "gNB RX-TX"]]], found := [{ what := "the LMF Measurement ID is that of a positioning measurement that goes on", ie := ["LMF Measurement ID"] }], deed := { what := "considers that the procedure has failed, and starts the local error handling", yes := false, ie := ["LMF Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestHandlingAbnormally.watch : Watch positioningMeasurementRequestHandlingAbnormally where read := conduct "POSITIONING MEASUREMENT REQUEST"

/-! ## 8.13.4.1 General of Positioning Measurement Report -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningMeasurementReportSignallingInGeneral : Rule (Signalled "Positioning Measurement Report") where
  sources := [⟨"38.473", "8.13.4.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING MEASUREMENT REPORT", []⟩
  broken := ⟨"POSITIONING MEASUREMENT REPORT", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportSignallingInGeneral.watch : Watch positioningMeasurementReportSignallingInGeneral where read := signalled "Positioning Measurement Report" ["POSITIONING MEASUREMENT REPORT"]

/-! ## 8.13.4.2 Successful Operation of Positioning Measurement Report -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementReportAtWork : MessageSent "POSITIONING MEASUREMENT REPORT" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, list "Positioning Measurement Result List" [[num "Positioning Measurement Result" 7, num "TRP ID" 7, num "NR CGI" 7]]], facts := [{ what := "the TRP that the TRP ID IE gives is in this cell", ie := ["Positioning Measurement Result List", "NR CGI"], place := [1] }, { what := "the results are those of the measurement configuration to which the report belongs", ie := ["Positioning Measurement Result List"] }] }

/-- The gNB-DU sends a POSITIONING MEASUREMENT REPORT to the gNB-CU, which starts the procedure. -/
abbrev positioningMeasurementReportPasses : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.13.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementReportAtWork
  broken := { positioningMeasurementReportAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportPasses.watch : Watch positioningMeasurementReportPasses where read := sentAfter "POSITIONING MEASUREMENT REPORT"

/-- The rows of the rule below. -/
def positioningMeasurementReportTellsRows : List Telling := [
  { ie := ["Positioning Measurement Result List"], fact := "the results are those of the measurement configuration to which the report belongs" }]

/-- What the gNB-DU says by a POSITIONING MEASUREMENT REPORT, or by an IE in it, is so. -/
abbrev positioningMeasurementReportTells : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "8.13.4.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells positioningMeasurementReportTellsRows ≠ []
  demands x := ∀ right ∈ x.tells positioningMeasurementReportTellsRows, right = true
  respected := positioningMeasurementReportAtWork
  broken := positioningMeasurementReportAtWork.denying "the results are those of the measurement configuration to which the report belongs"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportTells.watch : Watch positioningMeasurementReportTells where read := sentAfter "POSITIONING MEASUREMENT REPORT"

/-! ## 8.13.5.1 General of Positioning Measurement Abort -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningMeasurementAbortSignallingInGeneral : Rule (Signalled "Positioning Measurement Abort") where
  sources := [⟨"38.473", "8.13.5.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING MEASUREMENT ABORT", []⟩
  broken := ⟨"POSITIONING MEASUREMENT ABORT", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortSignallingInGeneral.watch : Watch positioningMeasurementAbortSignallingInGeneral where read := signalled "Positioning Measurement Abort" ["POSITIONING MEASUREMENT ABORT"]

/-! ## 8.13.5.2 Successful Operation of Positioning Measurement Abort -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementAbortAtWork : MessageSent "POSITIONING MEASUREMENT ABORT" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1] }

/-- The gNB-CU sends a POSITIONING MEASUREMENT ABORT to the gNB-DU, which starts the procedure. -/
abbrev positioningMeasurementAbortPasses : Rule (MessageSent "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "8.13.5.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementAbortAtWork
  broken := { positioningMeasurementAbortAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortPasses.watch : Watch positioningMeasurementAbortPasses where read := sentAfter "POSITIONING MEASUREMENT ABORT"

/-- The rows of the rule below. -/
def positioningMeasurementAbortHandlingRows : List Duty := [
  { ie := ["RAN Measurement ID"], deed := "ends this measurement", when := .fact "it can identify the measurement that was requested before" }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT ABORT. -/
abbrev positioningMeasurementAbortHandling : Rule (Conduct "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "8.13.5.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementAbortHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementAbortHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] }], deed := { what := "ends this measurement", ie := ["RAN Measurement ID"] } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] }], deed := { what := "ends this measurement", yes := false, ie := ["RAN Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortHandling.watch : Watch positioningMeasurementAbortHandling where read := conduct "POSITIONING MEASUREMENT ABORT"

/-- The rows of the rule below. -/
def positioningMeasurementAbortHandlingAllowedRows : List Duty := [
  { ie := ["RAN Measurement ID"], deed := "releases the resources that it had allocated for this measurement", when := .fact "it can identify the measurement that was requested before" }]

/-- What the gNB-DU may do with a POSITIONING MEASUREMENT ABORT. -/
abbrev positioningMeasurementAbortHandlingAllowed : Rule (Conduct "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "8.13.5.2"⟩]
  strength := .may
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementAbortHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] }], deed := { what := "releases the resources that it had allocated for this measurement", ie := ["RAN Measurement ID"] } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", ie := ["RAN Measurement ID"] }], deed := { what := "releases the resources that it had allocated for this measurement", yes := false, ie := ["RAN Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortHandlingAllowed.watch : Watch positioningMeasurementAbortHandlingAllowed where read := conduct "POSITIONING MEASUREMENT ABORT"

/-! ## 8.13.5.4 Abnormal Conditions of Positioning Measurement Abort -/

/-- The rows of the rule below.
Differs: FiveG.F1ap.pdcMeasurementTerminationCommandHandlingAbnormallyRows, it is about another message or comes from another clause -/
def positioningMeasurementAbortHandlingAbnormallyRows : List Duty := [
  { deed := "ignores the message", when := .not (.fact "it can identify the measurement that was requested before") }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT ABORT. -/
abbrev positioningMeasurementAbortHandlingAbnormally : Rule (Conduct "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "8.13.5.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementAbortHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementAbortHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", yes := false }], deed := { what := "ignores the message" } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the measurement that was requested before", yes := false }], deed := { what := "ignores the message", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortHandlingAbnormally.watch : Watch positioningMeasurementAbortHandlingAbnormally where read := conduct "POSITIONING MEASUREMENT ABORT"

/-! ## 8.13.6.1 General of Positioning Measurement Failure Indication -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningMeasurementFailureIndicationSignallingInGeneral : Rule (Signalled "Positioning Measurement Failure Indication") where
  sources := [⟨"38.473", "8.13.6.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING MEASUREMENT FAILURE INDICATION", []⟩
  broken := ⟨"POSITIONING MEASUREMENT FAILURE INDICATION", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationSignallingInGeneral.watch : Watch positioningMeasurementFailureIndicationSignallingInGeneral where read := signalled "Positioning Measurement Failure Indication" ["POSITIONING MEASUREMENT FAILURE INDICATION"]

/-- The rows of the rule below. -/
def positioningMeasurementFailureIndicationTellsInGeneralRows : List Telling := [
  { ie := ["RAN Measurement ID"], fact := "the measurement was requested with the Positioning Measurement procedure and can no longer be reported" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementFailureIndicationAtWork : MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7], facts := [{ what := "the positioning measurements asked for before can no longer be reported" }, { what := "the measurement was requested with the Positioning Measurement procedure and can no longer be reported", ie := ["RAN Measurement ID"] }] }

/-- What the gNB-DU says by a POSITIONING MEASUREMENT FAILURE INDICATION, or by an IE in it, is so. -/
abbrev positioningMeasurementFailureIndicationTellsInGeneral : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.6.1"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells positioningMeasurementFailureIndicationTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells positioningMeasurementFailureIndicationTellsInGeneralRows, right = true
  respected := positioningMeasurementFailureIndicationAtWork
  broken := positioningMeasurementFailureIndicationAtWork.denying "the measurement was requested with the Positioning Measurement procedure and can no longer be reported"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationTellsInGeneral.watch : Watch positioningMeasurementFailureIndicationTellsInGeneral where read := sentAfter "POSITIONING MEASUREMENT FAILURE INDICATION"

/-! ## 8.13.6.2 Successful Operation of Positioning Measurement Failure Indication -/

/-- The gNB-DU sends a POSITIONING MEASUREMENT FAILURE INDICATION to the gNB-CU, which starts the procedure. -/
abbrev positioningMeasurementFailureIndicationPasses : Rule (MessageSent "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.6.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies _ := True
  demands x := x.source = "gNB-DU" ∧ x.target = "gNB-CU"
  respected := positioningMeasurementFailureIndicationAtWork
  broken := { positioningMeasurementFailureIndicationAtWork with source := "gNB-CU", target := "gNB-DU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationPasses.watch : Watch positioningMeasurementFailureIndicationPasses where read := sentAfter "POSITIONING MEASUREMENT FAILURE INDICATION"

/-- The rows of the rule below. -/
def positioningMeasurementFailureIndicationHandlingRows : List Duty := [
  { ie := ["RAN Measurement ID"], deed := "considers that the gNB-DU has ended these positioning measurements" }]

/-- What the gNB-CU does, and does not do, with a POSITIONING MEASUREMENT FAILURE INDICATION. -/
abbrev positioningMeasurementFailureIndicationHandling : Rule (Conduct "POSITIONING MEASUREMENT FAILURE INDICATION") where
  sources := [⟨"38.473", "8.13.6.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.asked positioningMeasurementFailureIndicationHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementFailureIndicationHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended these positioning measurements", ie := ["RAN Measurement ID"] } }
  broken := { node := "gNB-CU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1, num "Cause" 7], deed := { what := "considers that the gNB-DU has ended these positioning measurements", yes := false, ie := ["RAN Measurement ID"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementFailureIndicationHandling.watch : Watch positioningMeasurementFailureIndicationHandling where read := conduct "POSITIONING MEASUREMENT FAILURE INDICATION"

/-! ## 8.13.7.1 General of Positioning Measurement Update -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev positioningMeasurementUpdateSignallingInGeneral : Rule (Signalled "Positioning Measurement Update") where
  sources := [⟨"38.473", "8.13.7.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"POSITIONING MEASUREMENT UPDATE", []⟩
  broken := ⟨"POSITIONING MEASUREMENT UPDATE", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdateSignallingInGeneral.watch : Watch positioningMeasurementUpdateSignallingInGeneral where read := signalled "Positioning Measurement Update" ["POSITIONING MEASUREMENT UPDATE"]

/-- The rows of the rule below. -/
def positioningMeasurementUpdateTellsInGeneralRows : List Telling := [
  { fact := "the measurements that it changes are periodic positioning measurements of the gNB-DU" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def positioningMeasurementUpdateAtWork : MessageSent "POSITIONING MEASUREMENT UPDATE" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], facts := [{ what := "the measurements that it changes are periodic positioning measurements of the gNB-DU" }] }

/-- What the gNB-CU says by a POSITIONING MEASUREMENT UPDATE, or by an IE in it, is so. -/
abbrev positioningMeasurementUpdateTellsInGeneral : Rule (MessageSent "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "8.13.7.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.tells positioningMeasurementUpdateTellsInGeneralRows ≠ []
  demands x := ∀ right ∈ x.tells positioningMeasurementUpdateTellsInGeneralRows, right = true
  respected := positioningMeasurementUpdateAtWork
  broken := positioningMeasurementUpdateAtWork.denying "the measurements that it changes are periodic positioning measurements of the gNB-DU"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdateTellsInGeneral.watch : Watch positioningMeasurementUpdateTellsInGeneral where read := sentAfter "POSITIONING MEASUREMENT UPDATE"

/-! ## 8.13.7.2 Successful Operation of Positioning Measurement Update -/

/-- The gNB-CU sends a POSITIONING MEASUREMENT UPDATE to the gNB-DU, which starts the procedure. -/
abbrev positioningMeasurementUpdatePasses : Rule (MessageSent "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "8.13.7.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := positioningMeasurementUpdateAtWork
  broken := { positioningMeasurementUpdateAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdatePasses.watch : Watch positioningMeasurementUpdatePasses where read := sentAfter "POSITIONING MEASUREMENT UPDATE"

/-- The rows of the rule below. -/
def positioningMeasurementUpdateHandlingRows : List Duty := [
  { deed := "overwrites with the message the measurement configuration that it had received for these measurements", when := .fact "it can identify the positioning measurements" },
  { ie := ["TRP Measurement Update List", "Number of TRP Rx TEGs"], deed := "clears what it had stored of this information, and stores the new one", when := .fact "it can identify the positioning measurements" },
  { ie := ["TRP Measurement Update List", "Number of TRP RxTx TEGs"], deed := "clears what it had stored of this information, and stores the new one", when := .fact "it can identify the positioning measurements" },
  { ie := ["Measurement Characteristics Request Indicator"], deed := "clears what it had stored of this information, and stores the new one", when := .fact "it can identify the positioning measurements" },
  { ie := ["Measurement Time Occasion"], deed := "clears what it had stored of this information, and stores the new one", when := .fact "it can identify the positioning measurements" }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT UPDATE. -/
abbrev positioningMeasurementUpdateHandling : Rule (Conduct "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "8.13.7.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementUpdateHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementUpdateHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the positioning measurements" }], deed := { what := "overwrites with the message the measurement configuration that it had received for these measurements" } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the positioning measurements" }], deed := { what := "overwrites with the message the measurement configuration that it had received for these measurements", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdateHandling.watch : Watch positioningMeasurementUpdateHandling where read := conduct "POSITIONING MEASUREMENT UPDATE"

/-! ## 8.13.7.4 Abnormal Conditions of Positioning Measurement Update -/

/-- The rows of the rule below. -/
def positioningMeasurementUpdateHandlingAbnormallyRows : List Duty := [
  { deed := "considers that the procedure has failed, and starts the local error handling", when := .not (.fact "it can identify the positioning measurements") }]

/-- What the gNB-DU does, and does not do, with a POSITIONING MEASUREMENT UPDATE. -/
abbrev positioningMeasurementUpdateHandlingAbnormally : Rule (Conduct "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "8.13.7.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked positioningMeasurementUpdateHandlingAbnormallyRows ≠ []
  demands x := ∀ yes ∈ x.asked positioningMeasurementUpdateHandlingAbnormallyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the positioning measurements", yes := false }], deed := { what := "considers that the procedure has failed, and starts the local error handling" } }
  broken := { node := "gNB-DU", ies := [num "LMF Measurement ID" 1, num "RAN Measurement ID" 1], found := [{ what := "it can identify the positioning measurements", yes := false }], deed := { what := "considers that the procedure has failed, and starts the local error handling", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdateHandlingAbnormally.watch : Watch positioningMeasurementUpdateHandlingAbnormally where read := conduct "POSITIONING MEASUREMENT UPDATE"

/-! ## 8.13.8.1 General of TRP Information Exchange -/

/-- The messages of the procedure name no UE and no MBS session: they use the signalling that belongs to none. -/
abbrev trpInformationRequestSignallingInGeneral : Rule (Signalled "TRP Information Exchange") where
  sources := [⟨"38.473", "8.13.8.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies _ := True
  demands x := x.identifiers = []
  respected := ⟨"TRP INFORMATION REQUEST", []⟩
  broken := ⟨"TRP INFORMATION REQUEST", ["gNB-CU UE F1AP ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestSignallingInGeneral.watch : Watch trpInformationRequestSignallingInGeneral where read := signalled "TRP Information Exchange" ["TRP INFORMATION REQUEST", "TRP INFORMATION RESPONSE", "TRP INFORMATION FAILURE"]

/-! ## 8.13.8.2 Successful Operation of TRP Information Exchange -/

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def trpInformationRequestAtWork : MessageSent "TRP INFORMATION REQUEST" :=
  { source := "gNB-CU", target := "gNB-DU", ies := [num "Transaction ID" 7, list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]] }

/-- The gNB-CU sends a TRP INFORMATION REQUEST to the gNB-DU, which starts the procedure. -/
abbrev trpInformationRequestPasses : Rule (MessageSent "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.8.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies _ := True
  demands x := x.source = "gNB-CU" ∧ x.target = "gNB-DU"
  respected := trpInformationRequestAtWork
  broken := { trpInformationRequestAtWork with source := "gNB-DU", target := "gNB-CU" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestPasses.watch : Watch trpInformationRequestPasses where read := sentAfter "TRP INFORMATION REQUEST"

/-- The rows of the rule below. -/
def trpInformationRequestHandlingRows : List Duty := [
  { deed := "sends TRP INFORMATION RESPONSE", when := .fact "it can provide some of the requested information" },
  { deed := "sends TRP INFORMATION RESPONSE", when := .not (.fact "it can provide some of the requested information"), yes := false },
  { ie := ["TRP Information Type List", "TRP Information Type Item"], deed := "derives the location of the mobile TRP as TS 23.273 says, and gives it in the TRP INFORMATION RESPONSE as Mobile TRP Location Information", when := .is "TRP Information Type Item" ["mobile TRP location info"], ifSupported := true }]

/-- What the gNB-DU does, and does not do, with a TRP INFORMATION REQUEST. -/
abbrev trpInformationRequestHandling : Rule (Conduct "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.8.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked trpInformationRequestHandlingRows ≠ []
  demands x := ∀ yes ∈ x.asked trpInformationRequestHandlingRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]], found := [{ what := "it can provide some of the requested information" }], deed := { what := "sends TRP INFORMATION RESPONSE" } }
  broken := { node := "gNB-DU", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]], found := [{ what := "it can provide some of the requested information" }], deed := { what := "sends TRP INFORMATION RESPONSE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestHandling.watch : Watch trpInformationRequestHandling where read := conduct "TRP INFORMATION REQUEST"

/-- The rows of the rule below. -/
def trpInformationResponseTellsRows : List Telling := [
  { ie := ["TRP Information List"], fact := "it has the TRP information that was requested" }]

/-- A message with the IEs that the rows of the clauses speak of, and what its sender knew. -/
def trpInformationResponseAtWork : MessageSent "TRP INFORMATION RESPONSE" :=
  { source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, list "TRP Information List" [[num "TRP Information" 7]], group "TRP INFORMATION REQUEST" [num "Transaction ID" 7, list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]]], facts := [{ what := "it has the TRP information that was requested", ie := ["TRP Information List"] }, { what := "it has the requested information for all the TRPs of the TRP list of the request", ie := ["TRP Information List"] }, { what := "it has the requested information for all the TRPs that the gNB-DU hosts", ie := ["TRP Information List"] }] }

/-- What the gNB-DU says by a TRP INFORMATION RESPONSE, or by an IE in it, is so. -/
abbrev trpInformationResponseTells : Rule (MessageSent "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "8.13.8.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.tells trpInformationResponseTellsRows ≠ []
  demands x := ∀ right ∈ x.tells trpInformationResponseTellsRows, right = true
  respected := trpInformationResponseAtWork
  broken := trpInformationResponseAtWork.denying "it has the TRP information that was requested"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponseTells.watch : Watch trpInformationResponseTells where read := sentAfter "TRP INFORMATION RESPONSE"

/-- The rows of the rule below. -/
def trpInformationResponseShouldTellRows : List Telling := [
  { ie := ["TRP Information List"], fact := "it has the requested information for all the TRPs of the TRP list of the request", when := .inside "TRP INFORMATION REQUEST" (.has "TRP list") },
  { ie := ["TRP Information List"], fact := "it has the requested information for all the TRPs that the gNB-DU hosts", when := .inside "TRP INFORMATION REQUEST" (.not (.has "TRP list")) }]

/-- What the gNB-DU says by a TRP INFORMATION RESPONSE, or by an IE in it, is so. -/
abbrev trpInformationResponseShouldTell : Rule (MessageSent "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "8.13.8.2"⟩]
  strength := .should
  actors := ["gNB-DU"]
  applies x := x.tells trpInformationResponseShouldTellRows ≠ []
  demands x := ∀ right ∈ x.tells trpInformationResponseShouldTellRows, right = true
  respected := trpInformationResponseAtWork
  broken := trpInformationResponseAtWork.denying "it has the requested information for all the TRPs that the gNB-DU hosts"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponseShouldTell.watch : Watch trpInformationResponseShouldTell where read := fun l => sentAfter "TRP INFORMATION RESPONSE" l (earlier := ["TRP INFORMATION REQUEST"])

/-- The rows of the rule below. -/
def trpInformationResponseHandlingAllowedRows : List Duty := [
  { ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Muting"], deed := "uses it for the signalling that follows" },
  { ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Resource List", "SSB"], deed := "uses this information on the QCL for the signalling that follows" },
  { ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Resource List", "DL-PRS"], deed := "uses this information on the QCL for the signalling that follows" },
  { ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "Aggregated PRS Resource Set List"], deed := "uses it for the signalling that follows" },
  { ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "Geographical Coordinates", "DL-PRS Resource Coordinates"], deed := "uses it for the signalling that follows" },
  { ie := ["TRP Information List", "TRP Information", "Mobile IAB-MT UE ID"], deed := "uses it for the signalling that follows" }]

/-- What the gNB-CU may do with a TRP INFORMATION RESPONSE. -/
abbrev trpInformationResponseHandlingAllowed : Rule (Conduct "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "8.13.8.2"⟩]
  strength := .may
  actors := ["gNB-CU"]
  applies x := x.asked trpInformationResponseHandlingAllowedRows ≠ []
  demands x := x.deed.yes = true
  respected := { node := "gNB-CU", ies := [list "TRP Information List" [[group "TRP Information" [num "TRP ID" 7, list "TRP Information Type Response List" [[group "PRS Configuration" [list "PRS Resource Set List" [[num "PRS Resource Set ID" 1, word "Subcarrier Spacing" "kHz15", num "PRS bandwidth" 1, num "Start PRB" 1, num "Point A" 1, word "Comb Size" "2", word "CP Type" "normal", word "Resource Set Periodicity" "4", num "Resource Set Slot Offset" 1, word "Resource Repetition Factor" "rf1", word "Resource Time Gap" "tg1", word "Resource Number of Symbols" "n2", group "PRS Muting" [], num "PRS Resource Transmit Power" 1, list "PRS Resource List" [[num "PRS Resource ID" 1, num "Sequence ID" 1, num "RE Offset" 1, num "Resource Slot Offset" 1, num "Resource Symbol Offset" 1]]]]]]]]]]], deed := { what := "uses it for the signalling that follows", ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Muting"], place := [1, 1, 1] } }
  broken := { node := "gNB-CU", ies := [list "TRP Information List" [[group "TRP Information" [num "TRP ID" 7, list "TRP Information Type Response List" [[group "PRS Configuration" [list "PRS Resource Set List" [[num "PRS Resource Set ID" 1, word "Subcarrier Spacing" "kHz15", num "PRS bandwidth" 1, num "Start PRB" 1, num "Point A" 1, word "Comb Size" "2", word "CP Type" "normal", word "Resource Set Periodicity" "4", num "Resource Set Slot Offset" 1, word "Resource Repetition Factor" "rf1", word "Resource Time Gap" "tg1", word "Resource Number of Symbols" "n2", group "PRS Muting" [], num "PRS Resource Transmit Power" 1, list "PRS Resource List" [[num "PRS Resource ID" 1, num "Sequence ID" 1, num "RE Offset" 1, num "Resource Slot Offset" 1, num "Resource Symbol Offset" 1]]]]]]]]]]], deed := { what := "uses it for the signalling that follows", yes := false, ie := ["TRP Information List", "TRP Information", "TRP Information Type Response List", "PRS Configuration", "PRS Resource Set List", "PRS Muting"], place := [1, 1, 1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponseHandlingAllowed.watch : Watch trpInformationResponseHandlingAllowed where read := conduct "TRP INFORMATION RESPONSE"

/-! ## 8.13.8.3 Unsuccessful Operation of TRP Information Exchange -/

/-- The rows of the rule below. -/
def trpInformationRequestHandlingUnsuccessfullyRows : List Duty := [
  { deed := "sends TRP INFORMATION FAILURE", when := .not (.fact "it can provide some of the requested information") },
  { deed := "sends TRP INFORMATION FAILURE", when := .fact "it can provide some of the requested information", yes := false }]

/-- What the gNB-DU does, and does not do, with a TRP INFORMATION REQUEST. -/
abbrev trpInformationRequestHandlingUnsuccessfully : Rule (Conduct "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "8.13.8.3"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.asked trpInformationRequestHandlingUnsuccessfullyRows ≠ []
  demands x := ∀ yes ∈ x.asked trpInformationRequestHandlingUnsuccessfullyRows, x.deed.yes = yes
  respected := { node := "gNB-DU", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]], found := [{ what := "it can provide some of the requested information", yes := false }], deed := { what := "sends TRP INFORMATION FAILURE" } }
  broken := { node := "gNB-DU", ies := [list "TRP Information Type List" [[word "TRP Information Type Item" "nr pci"]]], found := [{ what := "it can provide some of the requested information", yes := false }], deed := { what := "sends TRP INFORMATION FAILURE", yes := false } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestHandlingUnsuccessfully.watch : Watch trpInformationRequestHandlingUnsuccessfully where read := conduct "TRP INFORMATION REQUEST"

end FiveG.F1ap
