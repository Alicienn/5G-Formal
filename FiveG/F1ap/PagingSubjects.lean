import FiveG.F1ap.Paging

/-! F1AP, paging, traces, radio information, access and mobility, reference time: the rules by procedure, each with a course where all of them are at work. Node names and conventions are those of `Events.lean`. -/
namespace FiveG.F1ap

/-- One message of each kind. -/
def pagingCourse : List Event := [
    knows 1 1 "gNB-CU1" 1 "PAGING" { what := "it is the smaller one of the RAN UE Paging DRX and of the CN UE Paging DRX", ie := ["Paging DRX"] },
    knows 2 2 "gNB-CU1" 1 "PAGING" { what := "the SSB beam with this index is recommended for the paging", ie := ["Paging Cell List", "Recommended SSBs List", "SSB Index"], place := [1, 1] },
    knows 3 3 "gNB-CU1" 1 "PAGING" { what := "it is the RAN paging cycle of TS 38.304", ie := ["RAN UE Paging DRX"] },
    knows 4 4 "gNB-CU1" 1 "PAGING" { what := "it is the UE specific paging cycle of TS 38.304", ie := ["CN UE Paging DRX"] },
    sends 5 5 "gNB-CU1" "gNB-DU1" 1 pagingExample.message,
    does 6 6 "gNB-DU1" 1 "PAGING" { what := "uses the IE", yes := false, ie := ["Extended UE Identity Index Value"] },
    sends 7 7 "gNB-CU1" "gNB-DU1" 1 traceStartExample.message,
    knows 8 8 "gNB-CU1" 1 "DEACTIVATE TRACE" { what := "it is the Trace ID that the Trace Activation IE gave", ie := ["Trace ID"] },
    sends 9 9 "gNB-CU1" "gNB-DU1" 1 deactivateTraceExample.message,
    knows 10 10 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "its first 6 octets are the Trace Reference of TS 32.422, with the PLMN encoded as in 9.3.1.14, and its last 2 octets the Trace Recording Session Reference", ie := ["Trace ID"] },
    knows 11 11 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "it is for the reporting by files of TS 32.422", ie := ["Trace Collection Entity IP Address"] },
    knows 12 12 "gNB-DU1" 1 "CELL TRAFFIC TRACE" { what := "it is for the reporting by streaming of TS 32.422, and replaces the Trace Collection Entity IP Address", ie := ["Trace Collection Entity URI"] },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 cellTrafficTraceExample.message,
    does 14 14 "gNB-CU1" 1 "CELL TRAFFIC TRACE" { what := "uses the IE", yes := false, ie := ["Trace Collection Entity IP Address"] }]
def pagingSubject : Subject where
  title := "F1AP: PAGING, TRACE START, DEACTIVATE TRACE, CELL TRAFFIC TRACE"
  members := [⟨pagingPassage.watch⟩, ⟨pagingComposition.watch⟩, ⟨pagingIesInTheirCase.watch⟩, ⟨pagingSaysWhatIsSo.watch⟩, ⟨pagingUse.watch⟩, ⟨traceStartPassage.watch⟩, ⟨traceStartComposition.watch⟩, ⟨deactivateTracePassage.watch⟩, ⟨deactivateTraceComposition.watch⟩, ⟨deactivateTraceSaysWhatIsSo.watch⟩, ⟨cellTrafficTracePassage.watch⟩, ⟨cellTrafficTraceComposition.watch⟩, ⟨cellTrafficTraceSaysWhatIsSo.watch⟩, ⟨cellTrafficTraceUseAdvised.watch⟩]
  scenario := pagingCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def duCuRadioInformationTransferCourse : List Event := [
    sends 1 1 "gNB-DU1" "gNB-CU1" 1 duCuRadioInformationTransferExample.message,
    sends 2 2 "gNB-CU1" "gNB-DU1" 1 cuDuRadioInformationTransferExample.message,
    knows 3 3 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "the gNB-DU responsible for the LTM failure is not the one that served the UE at the time of this failure" },
    knows 4 4 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "the source gNB-DU allocated this C-RNTI", ie := ["RLF Report Information List", "C-RNTI"], place := [1] },
    knows 5 5 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "this is the cell of the re-establishment or of the recovery", ie := ["Failure Reporting without RLF report", "Re-establishment or Recovery cell ID"] },
    knows 6 6 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "this is the gNB-DU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
    knows 7 7 "gNB-CU1" 1 "ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] },
    sends 8 8 "gNB-CU1" "gNB-DU1" 1 accessAndMobilityIndicationExample.message,
    knows 9 9 "gNB-DU1" 1 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this is the gNB-CU UE F1AP ID", ie := ["MRO for LTM Information", "gNB-CU or gNB-DU UE F1AP ID"] },
    knows 10 10 "gNB-DU1" 1 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the recovery beam, or the one that is QCLed with the CSI-RS resources of the successful beam failure recovery", ie := ["MRO for LTM Information", "BFR SSB Index"] },
    knows 11 11 "gNB-DU1" 1 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "it is the SSB of the beam of the re-establishment or of the recovery, after the failure of an LTM cell switch", ie := ["MRO for LTM Information", "Target SSB Index after Cell Switch Failure"] },
    knows 12 12 "gNB-DU1" 1 "DU-CU ACCESS AND MOBILITY INDICATION" { what := "this TA value of TS 38.213 was used in the successful random access, when the LTM was recovered or the connection re-established in the same cell after the failure of a cell switch", ie := ["MRO for LTM Information", "TA Information"] },
    sends 13 13 "gNB-DU1" "gNB-CU1" 1 duCuAccessAndMobilityIndicationExample.message]
def duCuRadioInformationTransferSubject : Subject where
  title := "F1AP: DU-CU RADIO INFORMATION TRANSFER, CU-DU RADIO INFORMATION TRANSFER, ACCESS AND MOBILITY INDICATION, DU-CU ACCESS AND MOBILITY INDICATION"
  members := [⟨duCuRadioInformationTransferPassage.watch⟩, ⟨duCuRadioInformationTransferComposition.watch⟩, ⟨cuDuRadioInformationTransferPassage.watch⟩, ⟨cuDuRadioInformationTransferComposition.watch⟩, ⟨accessAndMobilityIndicationPassage.watch⟩, ⟨accessAndMobilityIndicationComposition.watch⟩, ⟨accessAndMobilityIndicationIesInTheirCase.watch⟩, ⟨accessAndMobilityIndicationContentAsSaid.watch⟩, ⟨accessAndMobilityIndicationSaysWhatIsSo.watch⟩, ⟨duCuAccessAndMobilityIndicationPassage.watch⟩, ⟨duCuAccessAndMobilityIndicationComposition.watch⟩, ⟨duCuAccessAndMobilityIndicationSaysWhatIsSo.watch⟩]
  scenario := duCuRadioInformationTransferCourse
  together := Or.inr (by decide +kernel)

/-- One message of each kind. -/
def referenceTimeInformationReportingControlCourse : List Event := [
    sends 1 1 "gNB-CU1" "gNB-DU1" 1 referenceTimeInformationReportingControlExample.message,
    sends 2 2 "gNB-DU1" "gNB-CU1" 1 referenceTimeInformationReportExample.message]
def referenceTimeInformationReportingControlSubject : Subject where
  title := "F1AP: REFERENCE TIME INFORMATION REPORTING CONTROL, REFERENCE TIME INFORMATION REPORT"
  members := [⟨referenceTimeInformationReportingControlPassage.watch⟩, ⟨referenceTimeInformationReportingControlComposition.watch⟩, ⟨referenceTimeInformationReportPassage.watch⟩, ⟨referenceTimeInformationReportComposition.watch⟩]
  scenario := referenceTimeInformationReportingControlCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
