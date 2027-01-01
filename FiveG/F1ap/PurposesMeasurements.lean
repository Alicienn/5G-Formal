import FiveG.F1ap.BroadcastTables
import FiveG.F1ap.DistributionTables
import FiveG.F1ap.MeasurementsTables
import FiveG.F1ap.MulticastTables
import FiveG.F1ap.PositioningTables
import FiveG.F1ap.SrsPositioningTables
import FiveG.F1ap.TimingTables

/-! F1AP, what a message of 38.473 clause 9.2 is for, as the first sentence of its clause says: positioning, broadcast, multicast, time, QoE and CLI. Each rule is the same one over the row, or the two rows, of its own clause, so that a correction of a row touches no other clause. The messages whose clause has its meaning among the rules of its message are not here. -/
namespace FiveG.F1ap

/-- What POSITIONING ASSISTANCE INFORMATION CONTROL is for, by 9.2.12.1. -/
def positioningAssistanceInformationControlPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is assistance information for positioning" }]

/-- By sending POSITIONING ASSISTANCE INFORMATION CONTROL, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningAssistanceInformationControlPurpose : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION CONTROL") where
  sources := [⟨"38.473", "9.2.12.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningAssistanceInformationControlPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningAssistanceInformationControlPurposeRows, s.2 = s.1
  respected := { positioningAssistanceInformationControlExample with facts := positioningAssistanceInformationControlExample.facts ++ [{ what := "this is assistance information for positioning" }] }
  broken := { positioningAssistanceInformationControlExample with facts := [{ what := "this is assistance information for positioning", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationControlPurpose.watch : Watch positioningAssistanceInformationControlPurpose where read := sent "POSITIONING ASSISTANCE INFORMATION CONTROL"

/-- What POSITIONING ASSISTANCE INFORMATION FEEDBACK is for, by 9.2.12.2. -/
def positioningAssistanceInformationFeedbackPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the feedback of the gNB-DU on the broadcast of assistance information for positioning" }]

/-- By sending POSITIONING ASSISTANCE INFORMATION FEEDBACK, the gNB-DU says what the message is for, and it is so. -/
abbrev positioningAssistanceInformationFeedbackPurpose : Rule (MessageSent "POSITIONING ASSISTANCE INFORMATION FEEDBACK") where
  sources := [⟨"38.473", "9.2.12.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningAssistanceInformationFeedbackPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningAssistanceInformationFeedbackPurposeRows, s.2 = s.1
  respected := { positioningAssistanceInformationFeedbackExample with facts := positioningAssistanceInformationFeedbackExample.facts ++ [{ what := "this is the feedback of the gNB-DU on the broadcast of assistance information for positioning" }] }
  broken := { positioningAssistanceInformationFeedbackExample with facts := [{ what := "this is the feedback of the gNB-DU on the broadcast of assistance information for positioning", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningAssistanceInformationFeedbackPurpose.watch : Watch positioningAssistanceInformationFeedbackPurpose where read := sent "POSITIONING ASSISTANCE INFORMATION FEEDBACK"

/-- What POSITIONING MEASUREMENT REQUEST is for, by 9.2.12.3. -/
def positioningMeasurementRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to configure a positioning measurement" }]

/-- By sending POSITIONING MEASUREMENT REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningMeasurementRequestPurpose : Rule (MessageSent "POSITIONING MEASUREMENT REQUEST") where
  sources := [⟨"38.473", "9.2.12.3"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningMeasurementRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementRequestPurposeRows, s.2 = s.1
  respected := { positioningMeasurementRequestExample with facts := positioningMeasurementRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to configure a positioning measurement" }] }
  broken := { positioningMeasurementRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to configure a positioning measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementRequestPurpose.watch : Watch positioningMeasurementRequestPurpose where read := sent "POSITIONING MEASUREMENT REQUEST"

/-- What POSITIONING MEASUREMENT RESPONSE is for, by 9.2.12.4. -/
def positioningMeasurementResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "these are positioning measurements that the gNB-DU reports in its answer" }]

/-- By sending POSITIONING MEASUREMENT RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev positioningMeasurementResponsePurpose : Rule (MessageSent "POSITIONING MEASUREMENT RESPONSE") where
  sources := [⟨"38.473", "9.2.12.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementResponsePurposeRows, s.2 = s.1
  respected := { positioningMeasurementResponseExample with facts := positioningMeasurementResponseExample.facts ++ [{ what := "these are positioning measurements that the gNB-DU reports in its answer" }] }
  broken := { positioningMeasurementResponseExample with facts := [{ what := "these are positioning measurements that the gNB-DU reports in its answer", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementResponsePurpose.watch : Watch positioningMeasurementResponsePurpose where read := sent "POSITIONING MEASUREMENT RESPONSE"

/-- What POSITIONING MEASUREMENT REPORT is for, by 9.2.12.6. -/
def positioningMeasurementReportPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "these are positioning measurements for the target UE that the gNB-DU reports" }]

/-- By sending POSITIONING MEASUREMENT REPORT, the gNB-DU says what the message is for, and it is so. -/
abbrev positioningMeasurementReportPurpose : Rule (MessageSent "POSITIONING MEASUREMENT REPORT") where
  sources := [⟨"38.473", "9.2.12.6"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningMeasurementReportPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementReportPurposeRows, s.2 = s.1
  respected := { positioningMeasurementReportExample with facts := positioningMeasurementReportExample.facts ++ [{ what := "these are positioning measurements for the target UE that the gNB-DU reports" }] }
  broken := { positioningMeasurementReportExample with facts := [{ what := "these are positioning measurements for the target UE that the gNB-DU reports", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementReportPurpose.watch : Watch positioningMeasurementReportPurpose where read := sent "POSITIONING MEASUREMENT REPORT"

/-- What POSITIONING MEASUREMENT ABORT is for, by 9.2.12.7. -/
def positioningMeasurementAbortPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to abort a positioning measurement" }]

/-- By sending POSITIONING MEASUREMENT ABORT, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningMeasurementAbortPurpose : Rule (MessageSent "POSITIONING MEASUREMENT ABORT") where
  sources := [⟨"38.473", "9.2.12.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningMeasurementAbortPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementAbortPurposeRows, s.2 = s.1
  respected := { positioningMeasurementAbortExample with facts := positioningMeasurementAbortExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to abort a positioning measurement" }] }
  broken := { positioningMeasurementAbortExample with facts := [{ what := "the gNB-CU asks the gNB-DU to abort a positioning measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementAbortPurpose.watch : Watch positioningMeasurementAbortPurpose where read := sent "POSITIONING MEASUREMENT ABORT"

/-- What POSITIONING MEASUREMENT UPDATE is for, by 9.2.12.9. -/
def positioningMeasurementUpdatePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU updates a measurement that was configured before" }]

/-- By sending POSITIONING MEASUREMENT UPDATE, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningMeasurementUpdatePurpose : Rule (MessageSent "POSITIONING MEASUREMENT UPDATE") where
  sources := [⟨"38.473", "9.2.12.9"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningMeasurementUpdatePurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningMeasurementUpdatePurposeRows, s.2 = s.1
  respected := { positioningMeasurementUpdateExample with facts := positioningMeasurementUpdateExample.facts ++ [{ what := "the gNB-CU updates a measurement that was configured before" }] }
  broken := { positioningMeasurementUpdateExample with facts := [{ what := "the gNB-CU updates a measurement that was configured before", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningMeasurementUpdatePurpose.watch : Watch positioningMeasurementUpdatePurpose where read := sent "POSITIONING MEASUREMENT UPDATE"

/-- What TRP INFORMATION REQUEST is for, by 9.2.12.10. -/
def trpInformationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for information on TRPs that the gNB-DU hosts" }]

/-- By sending TRP INFORMATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev trpInformationRequestPurpose : Rule (MessageSent "TRP INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.10"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said trpInformationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said trpInformationRequestPurposeRows, s.2 = s.1
  respected := { trpInformationRequestExample with facts := trpInformationRequestExample.facts ++ [{ what := "the gNB-CU asks for information on TRPs that the gNB-DU hosts" }] }
  broken := { trpInformationRequestExample with facts := [{ what := "the gNB-CU asks for information on TRPs that the gNB-DU hosts", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationRequestPurpose.watch : Watch trpInformationRequestPurpose where read := sent "TRP INFORMATION REQUEST"

/-- What TRP INFORMATION RESPONSE is for, by 9.2.12.11. -/
def trpInformationResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information of the gNB-DU on TRPs" }]

/-- By sending TRP INFORMATION RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev trpInformationResponsePurpose : Rule (MessageSent "TRP INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.11"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said trpInformationResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said trpInformationResponsePurposeRows, s.2 = s.1
  respected := { trpInformationResponseExample with facts := trpInformationResponseExample.facts ++ [{ what := "this is information of the gNB-DU on TRPs" }] }
  broken := { trpInformationResponseExample with facts := [{ what := "this is information of the gNB-DU on TRPs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trpInformationResponsePurpose.watch : Watch trpInformationResponsePurpose where read := sent "TRP INFORMATION RESPONSE"

/-- What POSITIONING INFORMATION REQUEST is for, by 9.2.12.13. -/
def positioningInformationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the UE needs to be configured to transmit SRS for an uplink positioning measurement" },
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU for the SRS configuration" }]

/-- By sending POSITIONING INFORMATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningInformationRequestPurpose : Rule (MessageSent "POSITIONING INFORMATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.13"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningInformationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningInformationRequestPurposeRows, s.2 = s.1
  respected := { positioningInformationRequestExample with facts := positioningInformationRequestExample.facts ++ [{ what := "the UE needs to be configured to transmit SRS for an uplink positioning measurement" }, { what := "the gNB-CU asks the gNB-DU for the SRS configuration" }] }
  broken := { positioningInformationRequestExample with facts := [{ what := "the UE needs to be configured to transmit SRS for an uplink positioning measurement", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationRequestPurpose.watch : Watch positioningInformationRequestPurpose where read := sent "POSITIONING INFORMATION REQUEST"

/-- What POSITIONING INFORMATION RESPONSE is for, by 9.2.12.14. -/
def positioningInformationResponsePurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the information on the SRS that is configured" }]

/-- By sending POSITIONING INFORMATION RESPONSE, the gNB-DU says what the message is for, and it is so. -/
abbrev positioningInformationResponsePurpose : Rule (MessageSent "POSITIONING INFORMATION RESPONSE") where
  sources := [⟨"38.473", "9.2.12.14"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said positioningInformationResponsePurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningInformationResponsePurposeRows, s.2 = s.1
  respected := { positioningInformationResponseExample with facts := positioningInformationResponseExample.facts ++ [{ what := "this is the information on the SRS that is configured" }] }
  broken := { positioningInformationResponseExample with facts := [{ what := "this is the information on the SRS that is configured", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningInformationResponsePurpose.watch : Watch positioningInformationResponsePurpose where read := sent "POSITIONING INFORMATION RESPONSE"

/-- What POSITIONING ACTIVATION REQUEST is for, by 9.2.12.16. -/
def positioningActivationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU has the gNB-DU activate or trigger the UL SRS transmission of the UE" }]

/-- By sending POSITIONING ACTIVATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningActivationRequestPurpose : Rule (MessageSent "POSITIONING ACTIVATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.16"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningActivationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningActivationRequestPurposeRows, s.2 = s.1
  respected := { positioningActivationRequestExample with facts := positioningActivationRequestExample.facts ++ [{ what := "the gNB-CU has the gNB-DU activate or trigger the UL SRS transmission of the UE" }] }
  broken := { positioningActivationRequestExample with facts := [{ what := "the gNB-CU has the gNB-DU activate or trigger the UL SRS transmission of the UE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningActivationRequestPurpose.watch : Watch positioningActivationRequestPurpose where read := sent "POSITIONING ACTIVATION REQUEST"

/-- What POSITIONING DEACTIVATION is for, by 9.2.12.19. -/
def positioningDeactivationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU has the receiver deactivate the UL SRS transmission of the UE, or release all of its transmission" }]

/-- By sending POSITIONING DEACTIVATION, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningDeactivationPurpose : Rule (MessageSent "POSITIONING DEACTIVATION") where
  sources := [⟨"38.473", "9.2.12.19"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningDeactivationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningDeactivationPurposeRows, s.2 = s.1
  respected := { positioningDeactivationExample with facts := positioningDeactivationExample.facts ++ [{ what := "the gNB-CU has the receiver deactivate the UL SRS transmission of the UE, or release all of its transmission" }] }
  broken := { positioningDeactivationExample with facts := [{ what := "the gNB-CU has the receiver deactivate the UL SRS transmission of the UE, or release all of its transmission", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningDeactivationPurpose.watch : Watch positioningDeactivationPurpose where read := sent "POSITIONING DEACTIVATION"

/-- What E-CID MEASUREMENT INITIATION REQUEST is for, by 9.2.12.20. -/
def eCidMeasurementInitiationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU starts E-CID measurements" }]

/-- By sending E-CID MEASUREMENT INITIATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev eCidMeasurementInitiationRequestPurpose : Rule (MessageSent "E-CID MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.20"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eCidMeasurementInitiationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementInitiationRequestPurposeRows, s.2 = s.1
  respected := { eCidMeasurementInitiationRequestExample with facts := eCidMeasurementInitiationRequestExample.facts ++ [{ what := "the gNB-CU starts E-CID measurements" }] }
  broken := { eCidMeasurementInitiationRequestExample with facts := [{ what := "the gNB-CU starts E-CID measurements", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementInitiationRequestPurpose.watch : Watch eCidMeasurementInitiationRequestPurpose where read := sent "E-CID MEASUREMENT INITIATION REQUEST"

/-- What E-CID MEASUREMENT TERMINATION COMMAND is for, by 9.2.12.25. -/
def eCidMeasurementTerminationCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU ends the E-CID measurement that was asked for" }]

/-- By sending E-CID MEASUREMENT TERMINATION COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev eCidMeasurementTerminationCommandPurpose : Rule (MessageSent "E-CID MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.12.25"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said eCidMeasurementTerminationCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said eCidMeasurementTerminationCommandPurposeRows, s.2 = s.1
  respected := { eCidMeasurementTerminationCommandExample with facts := eCidMeasurementTerminationCommandExample.facts ++ [{ what := "the gNB-CU ends the E-CID measurement that was asked for" }] }
  broken := { eCidMeasurementTerminationCommandExample with facts := [{ what := "the gNB-CU ends the E-CID measurement that was asked for", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCidMeasurementTerminationCommandPurpose.watch : Watch eCidMeasurementTerminationCommandPurpose where read := sent "E-CID MEASUREMENT TERMINATION COMMAND"

/-- What PRS CONFIGURATION REQUEST is for, by 9.2.12.27. -/
def prsConfigurationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to configure or to update PRS transmissions" }]

/-- By sending PRS CONFIGURATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev prsConfigurationRequestPurpose : Rule (MessageSent "PRS CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.12.27"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said prsConfigurationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said prsConfigurationRequestPurposeRows, s.2 = s.1
  respected := { prsConfigurationRequestExample with facts := prsConfigurationRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to configure or to update PRS transmissions" }] }
  broken := { prsConfigurationRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to configure or to update PRS transmissions", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsConfigurationRequestPurpose.watch : Watch prsConfigurationRequestPurpose where read := sent "PRS CONFIGURATION REQUEST"

/-- What MEASUREMENT PRECONFIGURATION REQUIRED is for, by 9.2.12.30. -/
def measurementPreconfigurationRequiredPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "it gives the PRS configuration of several TRPs" },
  { ie := [], written := .whole, fact := "the gNB-CU asks for a measurement gap or a PRS processing window of the UE to be configured" }]

/-- By sending MEASUREMENT PRECONFIGURATION REQUIRED, the gNB-CU says what the message is for, and it is so. -/
abbrev measurementPreconfigurationRequiredPurpose : Rule (MessageSent "MEASUREMENT PRECONFIGURATION REQUIRED") where
  sources := [⟨"38.473", "9.2.12.30"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said measurementPreconfigurationRequiredPurposeRows ≠ []
  demands x := ∀ s ∈ x.said measurementPreconfigurationRequiredPurposeRows, s.2 = s.1
  respected := { measurementPreconfigurationRequiredExample with facts := measurementPreconfigurationRequiredExample.facts ++ [{ what := "it gives the PRS configuration of several TRPs" }, { what := "the gNB-CU asks for a measurement gap or a PRS processing window of the UE to be configured" }] }
  broken := { measurementPreconfigurationRequiredExample with facts := [{ what := "it gives the PRS configuration of several TRPs", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementPreconfigurationRequiredPurpose.watch : Watch measurementPreconfigurationRequiredPurpose where read := sent "MEASUREMENT PRECONFIGURATION REQUIRED"

/-- What MEASUREMENT ACTIVATION is for, by 9.2.12.33. -/
def measurementActivationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to activate or to deactivate for the UE the preconfigured measurement gap or PRS processing window" }]

/-- By sending MEASUREMENT ACTIVATION, the gNB-CU says what the message is for, and it is so. -/
abbrev measurementActivationPurpose : Rule (MessageSent "MEASUREMENT ACTIVATION") where
  sources := [⟨"38.473", "9.2.12.33"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said measurementActivationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said measurementActivationPurposeRows, s.2 = s.1
  respected := { measurementActivationExample with facts := measurementActivationExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to activate or to deactivate for the UE the preconfigured measurement gap or PRS processing window" }] }
  broken := { measurementActivationExample with facts := [{ what := "the gNB-CU asks the gNB-DU to activate or to deactivate for the UE the preconfigured measurement gap or PRS processing window", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementActivationPurpose.watch : Watch measurementActivationPurpose where read := sent "MEASUREMENT ACTIVATION"

/-- What POSITIONING SYSTEM INFORMATION DELIVERY COMMAND is for, by 9.2.12.34. -/
def positioningSystemInformationDeliveryCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to broadcast the positioning SI message that it indicates" }]

/-- By sending POSITIONING SYSTEM INFORMATION DELIVERY COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev positioningSystemInformationDeliveryCommandPurpose : Rule (MessageSent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND") where
  sources := [⟨"38.473", "9.2.12.34"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said positioningSystemInformationDeliveryCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said positioningSystemInformationDeliveryCommandPurposeRows, s.2 = s.1
  respected := { positioningSystemInformationDeliveryCommandExample with facts := positioningSystemInformationDeliveryCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to broadcast the positioning SI message that it indicates" }] }
  broken := { positioningSystemInformationDeliveryCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to broadcast the positioning SI message that it indicates", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningSystemInformationDeliveryCommandPurpose.watch : Watch positioningSystemInformationDeliveryCommandPurpose where read := sent "POSITIONING SYSTEM INFORMATION DELIVERY COMMAND"

/-- What SRS INFORMATION RESERVATION NOTIFICATION is for, by 9.2.12.35. -/
def srsInformationReservationNotificationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU notifies the gNB-DU to reserve or to release SRS resources in a Validity Area" }]

/-- By sending SRS INFORMATION RESERVATION NOTIFICATION, the gNB-CU says what the message is for, and it is so. -/
abbrev srsInformationReservationNotificationPurpose : Rule (MessageSent "SRS INFORMATION RESERVATION NOTIFICATION") where
  sources := [⟨"38.473", "9.2.12.35"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said srsInformationReservationNotificationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said srsInformationReservationNotificationPurposeRows, s.2 = s.1
  respected := { srsInformationReservationNotificationExample with facts := srsInformationReservationNotificationExample.facts ++ [{ what := "the gNB-CU notifies the gNB-DU to reserve or to release SRS resources in a Validity Area" }] }
  broken := { srsInformationReservationNotificationExample with facts := [{ what := "the gNB-CU notifies the gNB-DU to reserve or to release SRS resources in a Validity Area", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srsInformationReservationNotificationPurpose.watch : Watch srsInformationReservationNotificationPurpose where read := sent "SRS INFORMATION RESERVATION NOTIFICATION"

/-- What BROADCAST CONTEXT SETUP REQUEST is for, by 9.2.13.1. -/
def broadcastContextSetupRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for an MBS session context to be set up for a broadcast session" },
  { ie := [], written := .whole, fact := "the gNB-CU establishes an MBS-associated logical F1-connection for the broadcast session" }]

/-- By sending BROADCAST CONTEXT SETUP REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev broadcastContextSetupRequestPurpose : Rule (MessageSent "BROADCAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.13.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said broadcastContextSetupRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said broadcastContextSetupRequestPurposeRows, s.2 = s.1
  respected := { broadcastContextSetupRequestExample with facts := broadcastContextSetupRequestExample.facts ++ [{ what := "the gNB-CU asks for an MBS session context to be set up for a broadcast session" }, { what := "the gNB-CU establishes an MBS-associated logical F1-connection for the broadcast session" }] }
  broken := { broadcastContextSetupRequestExample with facts := [{ what := "the gNB-CU asks for an MBS session context to be set up for a broadcast session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextSetupRequestPurpose.watch : Watch broadcastContextSetupRequestPurpose where read := sent "BROADCAST CONTEXT SETUP REQUEST"

/-- What BROADCAST CONTEXT RELEASE COMMAND is for, by 9.2.13.4. -/
def broadcastContextReleaseCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to release the broadcast context of this broadcast service" }]

/-- By sending BROADCAST CONTEXT RELEASE COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev broadcastContextReleaseCommandPurpose : Rule (MessageSent "BROADCAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.13.4"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said broadcastContextReleaseCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said broadcastContextReleaseCommandPurposeRows, s.2 = s.1
  respected := { broadcastContextReleaseCommandExample with facts := broadcastContextReleaseCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to release the broadcast context of this broadcast service" }] }
  broken := { broadcastContextReleaseCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to release the broadcast context of this broadcast service", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseCommandPurpose.watch : Watch broadcastContextReleaseCommandPurpose where read := sent "BROADCAST CONTEXT RELEASE COMMAND"

/-- What BROADCAST CONTEXT RELEASE REQUEST is for, by 9.2.13.5a. -/
def broadcastContextReleaseRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU to trigger the Broadcast Context Release procedure" }]

/-- By sending BROADCAST CONTEXT RELEASE REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev broadcastContextReleaseRequestPurpose : Rule (MessageSent "BROADCAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.13.5a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastContextReleaseRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said broadcastContextReleaseRequestPurposeRows, s.2 = s.1
  respected := { broadcastContextReleaseRequestExample with facts := broadcastContextReleaseRequestExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU to trigger the Broadcast Context Release procedure" }] }
  broken := { broadcastContextReleaseRequestExample with facts := [{ what := "the gNB-DU asks the gNB-CU to trigger the Broadcast Context Release procedure", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextReleaseRequestPurpose.watch : Watch broadcastContextReleaseRequestPurpose where read := sent "BROADCAST CONTEXT RELEASE REQUEST"

/-- What BROADCAST CONTEXT MODIFICATION REQUEST is for, by 9.2.13.6. -/
def broadcastContextModificationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to modify information of the broadcast context" }]

/-- By sending BROADCAST CONTEXT MODIFICATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev broadcastContextModificationRequestPurpose : Rule (MessageSent "BROADCAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.13.6"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said broadcastContextModificationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said broadcastContextModificationRequestPurposeRows, s.2 = s.1
  respected := { broadcastContextModificationRequestExample with facts := broadcastContextModificationRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to modify information of the broadcast context" }] }
  broken := { broadcastContextModificationRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to modify information of the broadcast context", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastContextModificationRequestPurpose.watch : Watch broadcastContextModificationRequestPurpose where read := sent "BROADCAST CONTEXT MODIFICATION REQUEST"

/-- What BROADCAST TRANSPORT RESOURCE REQUEST is for, by 9.2.13.9. -/
def broadcastTransportResourceRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU to establish the F1-U resources of the broadcast session" }]

/-- By sending BROADCAST TRANSPORT RESOURCE REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev broadcastTransportResourceRequestPurpose : Rule (MessageSent "BROADCAST TRANSPORT RESOURCE REQUEST") where
  sources := [⟨"38.473", "9.2.13.9"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said broadcastTransportResourceRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said broadcastTransportResourceRequestPurposeRows, s.2 = s.1
  respected := { broadcastTransportResourceRequestExample with facts := broadcastTransportResourceRequestExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU to establish the F1-U resources of the broadcast session" }] }
  broken := { broadcastTransportResourceRequestExample with facts := [{ what := "the gNB-DU asks the gNB-CU to establish the F1-U resources of the broadcast session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastTransportResourceRequestPurpose.watch : Watch broadcastTransportResourceRequestPurpose where read := sent "BROADCAST TRANSPORT RESOURCE REQUEST"

/-- What MULTICAST GROUP PAGING is for, by 9.2.14.1. -/
def multicastGroupPagingPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to page UEs by their multicast group" }]

/-- By sending MULTICAST GROUP PAGING, the gNB-CU says what the message is for, and it is so. -/
abbrev multicastGroupPagingPurpose : Rule (MessageSent "MULTICAST GROUP PAGING") where
  sources := [⟨"38.473", "9.2.14.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastGroupPagingPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastGroupPagingPurposeRows, s.2 = s.1
  respected := { multicastGroupPagingExample with facts := multicastGroupPagingExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to page UEs by their multicast group" }] }
  broken := { multicastGroupPagingExample with facts := [{ what := "the gNB-CU asks the gNB-DU to page UEs by their multicast group", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastGroupPagingPurpose.watch : Watch multicastGroupPagingPurpose where read := sent "MULTICAST GROUP PAGING"

/-- What MULTICAST CONTEXT SETUP REQUEST is for, by 9.2.14.2. -/
def multicastContextSetupRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks for an MBS session context to be set up for a multicast session" },
  { ie := [], written := .whole, fact := "the gNB-CU establishes an MBS-associated logical F1-connection for the multicast session" }]

/-- By sending MULTICAST CONTEXT SETUP REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev multicastContextSetupRequestPurpose : Rule (MessageSent "MULTICAST CONTEXT SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.2"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastContextSetupRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastContextSetupRequestPurposeRows, s.2 = s.1
  respected := { multicastContextSetupRequestExample with facts := multicastContextSetupRequestExample.facts ++ [{ what := "the gNB-CU asks for an MBS session context to be set up for a multicast session" }, { what := "the gNB-CU establishes an MBS-associated logical F1-connection for the multicast session" }] }
  broken := { multicastContextSetupRequestExample with facts := [{ what := "the gNB-CU asks for an MBS session context to be set up for a multicast session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextSetupRequestPurpose.watch : Watch multicastContextSetupRequestPurpose where read := sent "MULTICAST CONTEXT SETUP REQUEST"

/-- What MULTICAST CONTEXT RELEASE COMMAND is for, by 9.2.14.5. -/
def multicastContextReleaseCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to release the multicast context of this multicast service" }]

/-- By sending MULTICAST CONTEXT RELEASE COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev multicastContextReleaseCommandPurpose : Rule (MessageSent "MULTICAST CONTEXT RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastContextReleaseCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastContextReleaseCommandPurposeRows, s.2 = s.1
  respected := { multicastContextReleaseCommandExample with facts := multicastContextReleaseCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to release the multicast context of this multicast service" }] }
  broken := { multicastContextReleaseCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to release the multicast context of this multicast service", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseCommandPurpose.watch : Watch multicastContextReleaseCommandPurpose where read := sent "MULTICAST CONTEXT RELEASE COMMAND"

/-- What MULTICAST CONTEXT RELEASE REQUEST is for, by 9.2.14.6a. -/
def multicastContextReleaseRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU to trigger the Multicast Context Release procedure" }]

/-- By sending MULTICAST CONTEXT RELEASE REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev multicastContextReleaseRequestPurpose : Rule (MessageSent "MULTICAST CONTEXT RELEASE REQUEST") where
  sources := [⟨"38.473", "9.2.14.6a"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastContextReleaseRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastContextReleaseRequestPurposeRows, s.2 = s.1
  respected := { multicastContextReleaseRequestExample with facts := multicastContextReleaseRequestExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU to trigger the Multicast Context Release procedure" }] }
  broken := { multicastContextReleaseRequestExample with facts := [{ what := "the gNB-DU asks the gNB-CU to trigger the Multicast Context Release procedure", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextReleaseRequestPurpose.watch : Watch multicastContextReleaseRequestPurpose where read := sent "MULTICAST CONTEXT RELEASE REQUEST"

/-- What MULTICAST CONTEXT MODIFICATION REQUEST is for, by 9.2.14.7. -/
def multicastContextModificationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to modify information of the multicast context" }]

/-- By sending MULTICAST CONTEXT MODIFICATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev multicastContextModificationRequestPurpose : Rule (MessageSent "MULTICAST CONTEXT MODIFICATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.7"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastContextModificationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastContextModificationRequestPurposeRows, s.2 = s.1
  respected := { multicastContextModificationRequestExample with facts := multicastContextModificationRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to modify information of the multicast context" }] }
  broken := { multicastContextModificationRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to modify information of the multicast context", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastContextModificationRequestPurpose.watch : Watch multicastContextModificationRequestPurpose where read := sent "MULTICAST CONTEXT MODIFICATION REQUEST"

/-- What MULTICAST DISTRIBUTION SETUP REQUEST is for, by 9.2.14.10. -/
def multicastDistributionSetupRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks for a Multicast F1-U Context to be set up" }]

/-- By sending MULTICAST DISTRIBUTION SETUP REQUEST, the gNB-DU says what the message is for, and it is so. -/
abbrev multicastDistributionSetupRequestPurpose : Rule (MessageSent "MULTICAST DISTRIBUTION SETUP REQUEST") where
  sources := [⟨"38.473", "9.2.14.10"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastDistributionSetupRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionSetupRequestPurposeRows, s.2 = s.1
  respected := { multicastDistributionSetupRequestExample with facts := multicastDistributionSetupRequestExample.facts ++ [{ what := "the gNB-DU asks for a Multicast F1-U Context to be set up" }] }
  broken := { multicastDistributionSetupRequestExample with facts := [{ what := "the gNB-DU asks for a Multicast F1-U Context to be set up", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionSetupRequestPurpose.watch : Watch multicastDistributionSetupRequestPurpose where read := sent "MULTICAST DISTRIBUTION SETUP REQUEST"

/-- What MULTICAST DISTRIBUTION RELEASE COMMAND is for, by 9.2.14.13. -/
def multicastDistributionReleaseCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU asks the gNB-CU to release the Multicast F1-U Context of this multicast MBS session" }]

/-- By sending MULTICAST DISTRIBUTION RELEASE COMMAND, the gNB-DU says what the message is for, and it is so. -/
abbrev multicastDistributionReleaseCommandPurpose : Rule (MessageSent "MULTICAST DISTRIBUTION RELEASE COMMAND") where
  sources := [⟨"38.473", "9.2.14.13"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said multicastDistributionReleaseCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastDistributionReleaseCommandPurposeRows, s.2 = s.1
  respected := { multicastDistributionReleaseCommandExample with facts := multicastDistributionReleaseCommandExample.facts ++ [{ what := "the gNB-DU asks the gNB-CU to release the Multicast F1-U Context of this multicast MBS session" }] }
  broken := { multicastDistributionReleaseCommandExample with facts := [{ what := "the gNB-DU asks the gNB-CU to release the Multicast F1-U Context of this multicast MBS session", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastDistributionReleaseCommandPurpose.watch : Watch multicastDistributionReleaseCommandPurpose where read := sent "MULTICAST DISTRIBUTION RELEASE COMMAND"

/-- What MULTICAST COMMON CONFIGURATION REQUEST is for, by 9.2.14.18. -/
def multicastCommonConfigurationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to configure common items in the gNB-DU" }]

/-- By sending MULTICAST COMMON CONFIGURATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev multicastCommonConfigurationRequestPurpose : Rule (MessageSent "MULTICAST COMMON CONFIGURATION REQUEST") where
  sources := [⟨"38.473", "9.2.14.18"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said multicastCommonConfigurationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said multicastCommonConfigurationRequestPurposeRows, s.2 = s.1
  respected := { multicastCommonConfigurationRequestExample with facts := multicastCommonConfigurationRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to configure common items in the gNB-DU" }] }
  broken := { multicastCommonConfigurationRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to configure common items in the gNB-DU", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastCommonConfigurationRequestPurpose.watch : Watch multicastCommonConfigurationRequestPurpose where read := sent "MULTICAST COMMON CONFIGURATION REQUEST"

/-- What PDC MEASUREMENT INITIATION REQUEST is for, by 9.2.15.1. -/
def pdcMeasurementInitiationRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU starts PDC measurements" }]

/-- By sending PDC MEASUREMENT INITIATION REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev pdcMeasurementInitiationRequestPurpose : Rule (MessageSent "PDC MEASUREMENT INITIATION REQUEST") where
  sources := [⟨"38.473", "9.2.15.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pdcMeasurementInitiationRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementInitiationRequestPurposeRows, s.2 = s.1
  respected := { pdcMeasurementInitiationRequestExample with facts := pdcMeasurementInitiationRequestExample.facts ++ [{ what := "the gNB-CU starts PDC measurements" }] }
  broken := { pdcMeasurementInitiationRequestExample with facts := [{ what := "the gNB-CU starts PDC measurements", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementInitiationRequestPurpose.watch : Watch pdcMeasurementInitiationRequestPurpose where read := sent "PDC MEASUREMENT INITIATION REQUEST"

/-- What PDC MEASUREMENT TERMINATION COMMAND is for, by 9.2.15.5. -/
def pdcMeasurementTerminationCommandPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to end a periodical PDC measurement that is under way" }]

/-- By sending PDC MEASUREMENT TERMINATION COMMAND, the gNB-CU says what the message is for, and it is so. -/
abbrev pdcMeasurementTerminationCommandPurpose : Rule (MessageSent "PDC MEASUREMENT TERMINATION COMMAND") where
  sources := [⟨"38.473", "9.2.15.5"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said pdcMeasurementTerminationCommandPurposeRows ≠ []
  demands x := ∀ s ∈ x.said pdcMeasurementTerminationCommandPurposeRows, s.2 = s.1
  respected := { pdcMeasurementTerminationCommandExample with facts := pdcMeasurementTerminationCommandExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to end a periodical PDC measurement that is under way" }] }
  broken := { pdcMeasurementTerminationCommandExample with facts := [{ what := "the gNB-CU asks the gNB-DU to end a periodical PDC measurement that is under way", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdcMeasurementTerminationCommandPurpose.watch : Watch pdcMeasurementTerminationCommandPurpose where read := sent "PDC MEASUREMENT TERMINATION COMMAND"

/-- What QOE INFORMATION TRANSFER is for, by 9.2.16.1. -/
def qoeInformationTransferPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is information that has to do with RAN visible QoE" }]

/-- By sending QOE INFORMATION TRANSFER, the gNB-CU says what the message is for, and it is so. -/
abbrev qoeInformationTransferPurpose : Rule (MessageSent "QOE INFORMATION TRANSFER") where
  sources := [⟨"38.473", "9.2.16.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said qoeInformationTransferPurposeRows ≠ []
  demands x := ∀ s ∈ x.said qoeInformationTransferPurposeRows, s.2 = s.1
  respected := { qoeInformationTransferExample with facts := qoeInformationTransferExample.facts ++ [{ what := "this is information that has to do with RAN visible QoE" }] }
  broken := { qoeInformationTransferExample with facts := [{ what := "this is information that has to do with RAN visible QoE", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferPurpose.watch : Watch qoeInformationTransferPurpose where read := sent "QOE INFORMATION TRANSFER"

/-- What QOE INFORMATION TRANSFER CONTROL is for, by 9.2.16.2. -/
def qoeInformationTransferControlPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-DU controls by it the transfer of QoE information" }]

/-- By sending QOE INFORMATION TRANSFER CONTROL, the gNB-DU says what the message is for, and it is so. -/
abbrev qoeInformationTransferControlPurpose : Rule (MessageSent "QOE INFORMATION TRANSFER CONTROL") where
  sources := [⟨"38.473", "9.2.16.2"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said qoeInformationTransferControlPurposeRows ≠ []
  demands x := ∀ s ∈ x.said qoeInformationTransferControlPurposeRows, s.2 = s.1
  respected := { qoeInformationTransferControlExample with facts := qoeInformationTransferControlExample.facts ++ [{ what := "the gNB-DU controls by it the transfer of QoE information" }] }
  broken := { qoeInformationTransferControlExample with facts := [{ what := "the gNB-DU controls by it the transfer of QoE information", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qoeInformationTransferControlPurpose.watch : Watch qoeInformationTransferControlPurpose where read := sent "QOE INFORMATION TRANSFER CONTROL"

/-- What TIMING SYNCHRONISATION STATUS REQUEST is for, by 9.2.17.1. -/
def timingSynchronisationStatusRequestPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "the gNB-CU asks the gNB-DU to start or to stop reporting the status of the RAN timing synchronisation" }]

/-- By sending TIMING SYNCHRONISATION STATUS REQUEST, the gNB-CU says what the message is for, and it is so. -/
abbrev timingSynchronisationStatusRequestPurpose : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REQUEST") where
  sources := [⟨"38.473", "9.2.17.1"⟩]
  strength := .must
  actors := ["gNB-CU"]
  applies x := x.said timingSynchronisationStatusRequestPurposeRows ≠ []
  demands x := ∀ s ∈ x.said timingSynchronisationStatusRequestPurposeRows, s.2 = s.1
  respected := { timingSynchronisationStatusRequestExample with facts := timingSynchronisationStatusRequestExample.facts ++ [{ what := "the gNB-CU asks the gNB-DU to start or to stop reporting the status of the RAN timing synchronisation" }] }
  broken := { timingSynchronisationStatusRequestExample with facts := [{ what := "the gNB-CU asks the gNB-DU to start or to stop reporting the status of the RAN timing synchronisation", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusRequestPurpose.watch : Watch timingSynchronisationStatusRequestPurpose where read := sent "TIMING SYNCHRONISATION STATUS REQUEST"

/-- What TIMING SYNCHRONISATION STATUS REPORT is for, by 9.2.17.4. -/
def timingSynchronisationStatusReportPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "this is the status of the RAN timing synchronisation that the gNB-DU reports" }]

/-- By sending TIMING SYNCHRONISATION STATUS REPORT, the gNB-DU says what the message is for, and it is so. -/
abbrev timingSynchronisationStatusReportPurpose : Rule (MessageSent "TIMING SYNCHRONISATION STATUS REPORT") where
  sources := [⟨"38.473", "9.2.17.4"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.said timingSynchronisationStatusReportPurposeRows ≠ []
  demands x := ∀ s ∈ x.said timingSynchronisationStatusReportPurposeRows, s.2 = s.1
  respected := { timingSynchronisationStatusReportExample with facts := timingSynchronisationStatusReportExample.facts ++ [{ what := "this is the status of the RAN timing synchronisation that the gNB-DU reports" }] }
  broken := { timingSynchronisationStatusReportExample with facts := [{ what := "this is the status of the RAN timing synchronisation that the gNB-DU reports", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timingSynchronisationStatusReportPurpose.watch : Watch timingSynchronisationStatusReportPurpose where read := sent "TIMING SYNCHRONISATION STATUS REPORT"

/-- What CLI INDICATION is for, by 9.2.18.1. -/
def cliIndicationPurposeRows : List MessageMeaning := [
  { ie := [], written := .whole, fact := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" }]

/-- By sending CLI INDICATION, the node that sends it says what the message is for, and it is so. -/
abbrev cliIndicationPurpose : Rule (MessageSent "CLI INDICATION") where
  sources := [⟨"38.473", "9.2.18.1"⟩]
  strength := .must
  actors := ["gNB-DU", "gNB-CU"]
  applies x := x.said cliIndicationPurposeRows ≠ []
  demands x := ∀ s ∈ x.said cliIndicationPurposeRows, s.2 = s.1
  respected := { cliIndicationExample with facts := cliIndicationExample.facts ++ [{ what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration" }] }
  broken := { cliIndicationExample with facts := [{ what := "these are results of the CLI measurements, or the sender needs information on the SRS resource configuration", yes := false }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cliIndicationPurpose.watch : Watch cliIndicationPurpose where read := sent "CLI INDICATION"

end FiveG.F1ap
