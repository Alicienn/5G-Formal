import FiveG.Mac.ReportSubjects
import FiveG.Mac.UplinkSubjects
import FiveG.Mac.DownlinkSubjects

/-! Pairs of rules of 38.321 5.3 to 5.6 that no rule example brings together: a situation where both are respected (`Agree`), or a proof that they never meet (`Apart`). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Situations -/

/-- A new transmission where most rules of multiplexing and assembly are at work: two logical channels served in both allocations, one with additionalPriority, the source MAC entity of a DAPS handover with DAPS DRBs only,
a Timing Advance Report, a BSR and a Single Entry PHR, a segmented RLC SDU and padding. `kind` is the grant (`cRnti` or `configuredGrant`); with `withPadding` the BSR is a Padding BSR in a Long Truncated BSR instead of a Regular BSR in a Long BSR. -/
def fullTx (kind : String) (withPadding : Bool) : Reaction .newTransmission :=
  let info := txInfo kind "PCell" "PCell HARQ 0" 1 14 0 false (if kind == configuredGrant then 0 else -1) (-1) (-1) 100 [dapsSource]
  { m := { facts := [configured priorityWord [3] "LCH1", configured additionalPriority [1] "LCH1", configured "priorityAdjustmentThreshold" [10] "LCH1", discardTimeOf "LCH1" 4,
                     configured "prioritisedBitRate" [8] "LCH1", configured "bucketSizeDuration" [5] "LCH1", bjOf "LCH1" 30, elapsedOf "LCH1" 2, dataOf "LCH1" 60, configured "logicalChannelGroup" [0] "LCH1", dapsDrb "LCH1",
                     configured priorityWord [2] "LCH2", configured "prioritisedBitRate" [5] "LCH2", configured "bucketSizeDuration" [4] "LCH2", bjOf "LCH2" 5, elapsedOf "LCH2" 1, dataOf "LCH2" 30, configured "logicalChannelGroup" [1] "LCH2", dapsDrb "LCH2",
                     fits bsrCe, fits phrCe, fits taReport, pendingFact phrWord, pendingFact taReportWord, firstSinceReset]
                  ++ (if withPadding then [pendingFact paddingBsrWord, paddingBits 24, sizeOf shortBsr 16, sizeOf longBsr 40] else [pendingFact regularBsr "LCH1"]) },
    act := info, cause := info,
    did := [sets "Bj" 40 "LCH1", sets "Bj" 10 "LCH2", considers pdcpSdu adjustable "LCH1", appliesPriority additionalPriority "LCH1", selectsLc "LCH1", selectsLc "LCH2", includes taReportCe]
      ++ (if withPadding then [] else [includesBsr regularBsr longBsr [0, 1]])
      ++ [includes "MAC CE for Single Entry PHR", serves "LCH1" 40 1, serves "LCH2" 10 1, sets "Bj" 0 "LCH1", sets "Bj" 0 "LCH2", appliesPriority priorityWord "LCH1", serves "LCH2" 20 2, segments "LCH1" 20 50 20, serves "LCH1" 20 2]
      ++ (if withPadding then [includesPaddingBsr longTruncated [1, 0]] else []) ++ [includes padding, generatesPdu "PCell HARQ 0"] }

/-- UL grants that can accommodate all pending data but neither the BSR MAC CE nor the PHR MAC CE, during an SDT procedure, with a Regular BSR, a PHR and an SR for the BSR pending. -/
def tightGrants : Reaction .srCheck :=
  { m := { facts := [pendingFact regularBsr "LCH1", pendingFact phrWord, sdtOngoing, pendingSr "BSR" "LCH1" "SR0"] }, act := accommodatesBut [bsrWordCe, phrCe], cause := accommodatesBut [bsrWordCe, phrCe],
    did := [cancelsReport regularBsr "LCH1", cancelsReport phrWord, cancelsSr (srFor "BSR" "LCH1")] }

/-- A transmitted MAC PDU with a Long BSR and a Timing Advance Report MAC CE, while a Regular BSR, its SR, a Timing Advance report and a Random Access procedure for the SR are pending. -/
def fullPdu : Reaction .pduSent :=
  { m := { ongoing := true, facts := [pendingFact regularBsr "LCH1", pendingSr "BSR" "LCH1" "SR0", raForSr "BSR" "LCH1", pendingFact taReportWord] }, act := pduSent cRnti [bsrItem longBsr, taReport], cause := pduSent cRnti [bsrItem longBsr, taReport],
    did := [cancelsReport regularBsr "LCH1", cancelsSr (srFor "BSR" "LCH1"), cancelsReport taReportWord, stopsRa] }

/-- A retransmission on a grant for the CS-RNTI, and the MAC RAR grant of a new transmission, each with REPETITION_NUMBER from lower layers. -/
def repeatedRetx : Reaction .harqGrant :=
  { harqRetransmission.respected with m := { harqRetransmission.respected.m with facts := known "REPETITION_NUMBER from lower layers" 1 :: harqRetransmission.respected.m.facts }, did := harqRetransmission.respected.did ++ [sets repetitionNumber 1] }
def repeatedRar : Reaction .harqGrant :=
  { raGrantProcess.respected with m := { raGrantProcess.respected.m with facts := known "REPETITION_NUMBER from lower layers" 1 :: raGrantProcess.respected.m.facts }, did := raGrantProcess.respected.did ++ [sets repetitionNumber 1] }

/-- A configured grant whose HARQ Process ID comes from the formula, configured with cg-SDT-RetransmissionTimer, whose process holds a MAC PDU of another configuration of the same TBS. -/
def sdtRetxOccasion : Reaction .ulConfigured :=
  { cgProcessId.respected with m := { cgProcessId.respected.m with facts := [configured cgSdtRetxTimer [] "CG0", storedFrom "PCell HARQ 3" "CG1", configured "TBS" [100] "CG0", configured "TBS" [100] "CG1"] ++ cgProcessId.respected.m.facts } }

/-- A grant for the CS-RNTI with NDI 1 for new data. -/
def csNewData : Reaction .ulGrant :=
  { csGrantNdi1.respected with act := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1 [newData], did := csGrantNdi1.respected.did ++ [starts retxBsrTimer] }

/-- A MAC PDU with both a Regular BSR in a Long BSR and a Padding BSR, each in the format its rule asks. -/
def twoBsrs : Reaction .newTransmission := { fullTx cRnti true with did := (fullTx cRnti false).did ++ [includesPaddingBsr longTruncated [1, 0]] }

/-- The selection of a HARQ process with cg-RetransmissionTimer, the process holding a MAC PDU of another configuration of the same TBS. -/
def retxOtherConfig : Reaction .ulConfigured :=
  { cgRetxSelection.respected with m := { cgRetxSelection.respected.m with facts := [storedFrom "PCell HARQ 1" "CG1", configured "TBS" [100] "CG0", configured "TBS" [100] "CG1"] ++ cgRetxSelection.respected.m.facts } }

/-- Downlink assignments for the C-RNTI while the cg-SDT-RetransmissionTimer of the HARQ process of the initial CG-SDT transmission runs: after an assignment for the CS-RNTI on the process, and after one for the C-RNTI with NDI 0. -/
def stopsAfterCs : Reaction .dlAssignment :=
  { dlForcedToggle.respected with m := { dlForcedToggle.respected.m with facts := sdtProcess "PCell HARQ 1" :: dlForcedToggle.respected.m.facts, timers := [(cgSdtRetxTimer, "PCell HARQ 1")] } }
def stopsAfterNdi : Reaction .dlAssignment :=
  { dlNdiComparison.respected with m := { dlNdiComparison.respected.m with facts := sdtProcess "PCell HARQ 1" :: dlNdiComparison.respected.m.facts, timers := [(cgSdtRetxTimer, "PCell HARQ 1")] } }

/-- A grant for new data on the C-RNTI after a configured grant on the same process. -/
def toggledNewData : Reaction .ulGrant :=
  let g := ulGrantOn cRnti "PCell" "PCell HARQ 0" 0 [newData]
  { ulForcedToggle.respected with act := g, cause := g, did := ulForcedToggle.respected.did ++ [starts retxBsrTimer] }

/-! ## Rules that meet -/

def additionalPriorityUse_with_bjUpdate : Agree additionalPriorityUse bjUpdate := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_bsrGeneration : Agree additionalPriorityUse bsrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_ceOrdering : Agree additionalPriorityUse ceOrdering := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_dapsSelection : Agree additionalPriorityUse dapsSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_equalPriority : Agree additionalPriorityUse equalPriority := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_firstAllocation : Agree additionalPriorityUse firstAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_lcSelection : Agree additionalPriorityUse lcSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_notOnlyPadding : Agree additionalPriorityUse notOnlyPadding := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_oneBsr : Agree additionalPriorityUse oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_oneReportEach : Agree additionalPriorityUse oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_paddingBsrFormat : Agree additionalPriorityUse paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def additionalPriorityUse_with_phrAfterReport : Agree additionalPriorityUse phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_phrFirstResource : Agree additionalPriorityUse phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_phrGeneration : Agree additionalPriorityUse phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_phrValues : Agree additionalPriorityUse phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_priorityAdjustable : Agree additionalPriorityUse priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_regularBsrFormat : Agree additionalPriorityUse regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_reportGeneration : Agree additionalPriorityUse reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_secondAllocation : Agree additionalPriorityUse secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def additionalPriorityUse_with_skipUplink : Agree additionalPriorityUse skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def bjUpdate_with_bsrGeneration : Agree bjUpdate bsrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_ceOrdering : Agree bjUpdate ceOrdering := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_dapsSelection : Agree bjUpdate dapsSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_equalPriority : Agree bjUpdate equalPriority := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_firstAllocation : Agree bjUpdate firstAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_lcSelection : Agree bjUpdate lcSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_notOnlyPadding : Agree bjUpdate notOnlyPadding := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_oneBsr : Agree bjUpdate oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_oneReportEach : Agree bjUpdate oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_paddingBsrFormat : Agree bjUpdate paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def bjUpdate_with_phrAfterReport : Agree bjUpdate phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_phrFirstResource : Agree bjUpdate phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_phrGeneration : Agree bjUpdate phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_phrValues : Agree bjUpdate phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_priorityAdjustable : Agree bjUpdate priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_regularBsrFormat : Agree bjUpdate regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_reportGeneration : Agree bjUpdate reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_secondAllocation : Agree bjUpdate secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def bjUpdate_with_skipUplink : Agree bjUpdate skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def bsrCancelMay_with_phrSdtCancel : Agree bsrCancelMay phrSdtCancel := ⟨tightGrants, by decide +kernel⟩
def bsrCancelMay_with_srCancelOnEvent : Agree bsrCancelMay srCancelOnEvent := ⟨tightGrants, by decide +kernel⟩
def bsrCancelOnPdu_with_raStopMay : Agree bsrCancelOnPdu raStopMay := ⟨fullPdu, by decide +kernel⟩
def bsrCancelOnPdu_with_reportCancelOnPdu : Agree bsrCancelOnPdu reportCancelOnPdu := ⟨fullPdu, by decide +kernel⟩
def bsrCancelOnPdu_with_srCancelOnPdu : Agree bsrCancelOnPdu srCancelOnPdu := ⟨fullPdu, by decide +kernel⟩
def bsrGeneration_with_ceOrdering : Agree bsrGeneration ceOrdering := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_dapsSelection : Agree bsrGeneration dapsSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_equalPriority : Agree bsrGeneration equalPriority := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_firstAllocation : Agree bsrGeneration firstAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_lcSelection : Agree bsrGeneration lcSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_notOnlyPadding : Agree bsrGeneration notOnlyPadding := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_oneReportEach : Agree bsrGeneration oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_paddingBsrFormat : Agree bsrGeneration paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def bsrGeneration_with_phrAfterReport : Agree bsrGeneration phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_phrFirstResource : Agree bsrGeneration phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_phrGeneration : Agree bsrGeneration phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_phrValues : Agree bsrGeneration phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_priorityAdjustable : Agree bsrGeneration priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_reportGeneration : Agree bsrGeneration reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_secondAllocation : Agree bsrGeneration secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def bsrGeneration_with_skipUplink : Agree bsrGeneration skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def bundleLimits_with_harqRetransmission : Agree bundleLimits harqRetransmission := ⟨repeatedRetx, by decide +kernel⟩
def bundleLimits_with_raGrantProcess : Agree bundleLimits raGrantProcess := ⟨repeatedRar, by decide +kernel⟩
def ceOrdering_with_dapsSelection : Agree ceOrdering dapsSelection := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_oneBsr : Agree ceOrdering oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_oneBsr : Agree equalPriority oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_oneReportEach : Agree ceOrdering oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_paddingBsrFormat : Agree ceOrdering paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def ceOrdering_with_phrAfterReport : Agree ceOrdering phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_phrFirstResource : Agree ceOrdering phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_phrGeneration : Agree ceOrdering phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_phrValues : Agree ceOrdering phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_priorityAdjustable : Agree ceOrdering priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_regularBsrFormat : Agree ceOrdering regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_reportGeneration : Agree ceOrdering reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_secondAllocation : Agree ceOrdering secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def ceOrdering_with_skipUplink : Agree ceOrdering skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def cgProcessId_with_retxSameTbs : Agree cgProcessId retxSameTbs := ⟨sdtRetxOccasion, by decide +kernel⟩
def cgRetxSelection_with_cgUciToggle : Agree cgRetxSelection cgUciToggle := ⟨retxOtherConfig, by decide +kernel⟩
def cgRetxSelection_with_retxSameTbs : Agree cgRetxSelection retxSameTbs := ⟨retxOtherConfig, by decide +kernel⟩
def csGrantNdi1_with_retxBsrRestart : Agree csGrantNdi1 retxBsrRestart := ⟨csNewData, by decide +kernel⟩
def dapsSelection_with_equalPriority : Agree dapsSelection equalPriority := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_firstAllocation : Agree dapsSelection firstAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_notOnlyPadding : Agree dapsSelection notOnlyPadding := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_oneBsr : Agree dapsSelection oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_oneReportEach : Agree dapsSelection oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_paddingBsrFormat : Agree dapsSelection paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def dapsSelection_with_phrAfterReport : Agree dapsSelection phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_phrFirstResource : Agree dapsSelection phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_phrGeneration : Agree dapsSelection phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_phrValues : Agree dapsSelection phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_priorityAdjustable : Agree dapsSelection priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_regularBsrFormat : Agree dapsSelection regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_reportGeneration : Agree dapsSelection reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_secondAllocation : Agree dapsSelection secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def dapsSelection_with_skipUplink : Agree dapsSelection skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def dlForcedToggle_with_dlStopsTimers : Agree dlForcedToggle dlStopsTimers := ⟨stopsAfterCs, by decide +kernel⟩
def dlNdiComparison_with_dlStopsTimers : Agree dlNdiComparison dlStopsTimers := ⟨stopsAfterNdi, by decide +kernel⟩
def equalPriority_with_firstAllocation : Agree equalPriority firstAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_oneReportEach : Agree equalPriority oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_paddingBsrFormat : Agree equalPriority paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def equalPriority_with_phrAfterReport : Agree equalPriority phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_phrFirstResource : Agree equalPriority phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_phrGeneration : Agree equalPriority phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_phrValues : Agree equalPriority phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_priorityAdjustable : Agree equalPriority priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_regularBsrFormat : Agree equalPriority regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_reportGeneration : Agree equalPriority reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def equalPriority_with_skipUplink : Agree equalPriority skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def firstAllocation_with_notOnlyPadding : Agree firstAllocation notOnlyPadding := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_oneBsr : Agree firstAllocation oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_oneReportEach : Agree firstAllocation oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_paddingBsrFormat : Agree firstAllocation paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def firstAllocation_with_phrAfterReport : Agree firstAllocation phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_phrFirstResource : Agree firstAllocation phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_phrGeneration : Agree firstAllocation phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_phrValues : Agree firstAllocation phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_priorityAdjustable : Agree firstAllocation priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_regularBsrFormat : Agree firstAllocation regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_reportGeneration : Agree firstAllocation reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_secondAllocation : Agree firstAllocation secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def firstAllocation_with_skipUplink : Agree firstAllocation skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def fullSegment_with_maximiseData : Agree fullSegment maximiseData := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_oneReportEach : Agree lcSelection oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_paddingBsrFormat : Agree lcSelection paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def lcSelection_with_phrAfterReport : Agree lcSelection phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_phrFirstResource : Agree lcSelection phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_phrGeneration : Agree lcSelection phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_phrValues : Agree lcSelection phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_priorityAdjustable : Agree lcSelection priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_regularBsrFormat : Agree lcSelection regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_reportGeneration : Agree lcSelection reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def lcSelection_with_skipUplink : Agree lcSelection skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def maximiseData_with_noNeedlessSegment : Agree maximiseData noNeedlessSegment := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_oneBsr : Agree notOnlyPadding oneBsr := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_oneReportEach : Agree notOnlyPadding oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_paddingBsrFormat : Agree notOnlyPadding paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def notOnlyPadding_with_phrAfterReport : Agree notOnlyPadding phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_phrFirstResource : Agree notOnlyPadding phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_phrGeneration : Agree notOnlyPadding phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_phrValues : Agree notOnlyPadding phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_priorityAdjustable : Agree notOnlyPadding priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_regularBsrFormat : Agree notOnlyPadding regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_reportGeneration : Agree notOnlyPadding reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def notOnlyPadding_with_skipUplink : Agree notOnlyPadding skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def oneBsr_with_oneReportEach : Agree oneBsr oneReportEach := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_phrAfterReport : Agree oneBsr phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_phrFirstResource : Agree oneBsr phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_phrGeneration : Agree oneBsr phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_phrValues : Agree oneBsr phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_priorityAdjustable : Agree oneBsr priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_reportGeneration : Agree oneBsr reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneBsr_with_secondAllocation : Agree oneBsr secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_paddingBsrFormat : Agree oneReportEach paddingBsrFormat := ⟨(fullTx cRnti true), by decide +kernel⟩
def oneReportEach_with_phrAfterReport : Agree oneReportEach phrAfterReport := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_phrFirstResource : Agree oneReportEach phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_phrGeneration : Agree oneReportEach phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_phrValues : Agree oneReportEach phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_priorityAdjustable : Agree oneReportEach priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_regularBsrFormat : Agree oneReportEach regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_secondAllocation : Agree oneReportEach secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def oneReportEach_with_skipUplink : Agree oneReportEach skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def paddingBsrFormat_with_phrAfterReport : Agree paddingBsrFormat phrAfterReport := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_phrFirstResource : Agree paddingBsrFormat phrFirstResource := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_phrGeneration : Agree paddingBsrFormat phrGeneration := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_phrValues : Agree paddingBsrFormat phrValues := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_priorityAdjustable : Agree paddingBsrFormat priorityAdjustable := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_regularBsrFormat : Agree paddingBsrFormat regularBsrFormat := ⟨twoBsrs, by decide +kernel⟩
def paddingBsrFormat_with_reportGeneration : Agree paddingBsrFormat reportGeneration := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_secondAllocation : Agree paddingBsrFormat secondAllocation := ⟨(fullTx cRnti true), by decide +kernel⟩
def paddingBsrFormat_with_skipUplink : Agree paddingBsrFormat skipUplink := ⟨(fullTx configuredGrant true), by decide +kernel⟩
def phrAfterReport_with_phrFirstResource : Agree phrAfterReport phrFirstResource := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrAfterReport_with_priorityAdjustable : Agree phrAfterReport priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrAfterReport_with_regularBsrFormat : Agree phrAfterReport regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrAfterReport_with_reportGeneration : Agree phrAfterReport reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrAfterReport_with_secondAllocation : Agree phrAfterReport secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrAfterReport_with_skipUplink : Agree phrAfterReport skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def phrFirstResource_with_phrGeneration : Agree phrFirstResource phrGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_phrValues : Agree phrFirstResource phrValues := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_priorityAdjustable : Agree phrFirstResource priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_regularBsrFormat : Agree phrFirstResource regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_reportGeneration : Agree phrFirstResource reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_secondAllocation : Agree phrFirstResource secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrFirstResource_with_skipUplink : Agree phrFirstResource skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def phrGeneration_with_priorityAdjustable : Agree phrGeneration priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrGeneration_with_regularBsrFormat : Agree phrGeneration regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrGeneration_with_reportGeneration : Agree phrGeneration reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrGeneration_with_secondAllocation : Agree phrGeneration secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrGeneration_with_skipUplink : Agree phrGeneration skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def phrSdtCancel_with_srCancelOnEvent : Agree phrSdtCancel srCancelOnEvent := ⟨tightGrants, by decide +kernel⟩
def phrValues_with_priorityAdjustable : Agree phrValues priorityAdjustable := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrValues_with_regularBsrFormat : Agree phrValues regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrValues_with_reportGeneration : Agree phrValues reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrValues_with_secondAllocation : Agree phrValues secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def phrValues_with_skipUplink : Agree phrValues skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def priorityAdjustable_with_regularBsrFormat : Agree priorityAdjustable regularBsrFormat := ⟨(fullTx cRnti false), by decide +kernel⟩
def priorityAdjustable_with_reportGeneration : Agree priorityAdjustable reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def priorityAdjustable_with_secondAllocation : Agree priorityAdjustable secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def priorityAdjustable_with_skipUplink : Agree priorityAdjustable skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def raStopMay_with_reportCancelOnPdu : Agree raStopMay reportCancelOnPdu := ⟨fullPdu, by decide +kernel⟩
def raStopMay_with_srCancelOnPdu : Agree raStopMay srCancelOnPdu := ⟨fullPdu, by decide +kernel⟩
def regularBsrFormat_with_reportGeneration : Agree regularBsrFormat reportGeneration := ⟨(fullTx cRnti false), by decide +kernel⟩
def regularBsrFormat_with_secondAllocation : Agree regularBsrFormat secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def regularBsrFormat_with_skipUplink : Agree regularBsrFormat skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def reportCancelOnPdu_with_srCancelOnPdu : Agree reportCancelOnPdu srCancelOnPdu := ⟨fullPdu, by decide +kernel⟩
def reportGeneration_with_secondAllocation : Agree reportGeneration secondAllocation := ⟨(fullTx cRnti false), by decide +kernel⟩
def reportGeneration_with_skipUplink : Agree reportGeneration skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩
def retxBsrRestart_with_ulForcedToggle : Agree retxBsrRestart ulForcedToggle := ⟨toggledNewData, by decide +kernel⟩
def secondAllocation_with_skipUplink : Agree secondAllocation skipUplink := ⟨(fullTx configuredGrant false), by decide +kernel⟩

/-! ## Rules that never meet -/

theorem harqNewTransmission_apart_harqRetransmission : Apart harqNewTransmission harqRetransmission := ⟨fun x h k => by simp_all⟩
theorem harqRetransmission_apart_raGrantProcess : Apart harqRetransmission raGrantProcess := ⟨fun x h k => by simp_all [Reaction.isNew]⟩
theorem cgProcessId_apart_cgRetxSelection : Apart cgProcessId cgRetxSelection := ⟨fun x h k => by simp_all⟩
theorem cgProcessId_apart_cgUciToggle : Apart cgProcessId cgUciToggle := ⟨fun x h k => by simp_all⟩
theorem csGrantNdi1_apart_ulForcedToggle : Apart csGrantNdi1 ulForcedToggle := ⟨fun x h k => by simp_all [csRnti, cRnti]⟩
theorem csGrantNdi1_apart_ulNdiComparison : Apart csGrantNdi1 ulNdiComparison := ⟨fun x h k => by simp_all [csRnti, cRnti]⟩
theorem ulForcedToggle_apart_ulNdiComparison : Apart ulForcedToggle ulNdiComparison := ⟨fun x h k => by simp_all⟩
theorem spsActivated_apart_spsDeactivated : Apart spsActivated spsDeactivated := ⟨fun x h k => by simp_all⟩
theorem dlCsNotToggled_apart_spsActivated : Apart dlCsNotToggled spsActivated := ⟨fun x h k => by simp_all⟩
theorem dlCsNotToggled_apart_spsDeactivated : Apart dlCsNotToggled spsDeactivated := ⟨fun x h k => by simp_all⟩
theorem dlForcedToggle_apart_dlNdiComparison : Apart dlForcedToggle dlNdiComparison := ⟨fun x h k => by simp_all⟩
theorem srOverGrants_apart_srWithoutPucch : Apart srOverGrants srWithoutPucch := ⟨fun x h k => by simp_all [Reaction.eligible]⟩
theorem srPrioritized_apart_srWithoutPucch : Apart srPrioritized srWithoutPucch := ⟨fun x h k => by simp_all [Reaction.eligible]⟩
theorem srSignalling_apart_srWithoutPucch : Apart srSignalling srWithoutPucch := ⟨fun x h k => by simp_all [Reaction.eligible]⟩
/-- A G-CS-RNTI is not a G-RNTI. -/
theorem gCsNotG (r : String) (h : isGCsRnti r = true) : isGRnti r = false := by simp_all [isGCsRnti]
/-- An RNTI of the CS-RNTI branch of 5.3.1 is not one of its first branch. -/
theorem csNotDynamic (m : Memory) (r : String) (h : csDl r = true) : dynamicDl m r = false := by
  unfold csDl at h; unfold dynamicDl
  cases e : isGCsRnti r
  · simp only [e, Bool.or_false, beq_iff_eq] at h; subst h
    have g : isGRnti "CS-RNTI" = false := by decide +kernel
    simp [g, csRnti, cRnti, tcRnti]
  · have g := gCsNotG r e
    have c1 : (r == cRnti) = false := by
      cases h1 : (r == cRnti)
      · rfl
      · simp only [beq_iff_eq] at h1; subst h1; exact absurd e (by decide +kernel)
    have c2 : (r == tcRnti) = false := by
      cases h1 : (r == tcRnti)
      · rfl
      · simp only [beq_iff_eq] at h1; subst h1; exact absurd e (by decide +kernel)
    simp [c1, c2, g]
theorem dlCsNotToggled_apart_dlForcedToggle : Apart dlCsNotToggled dlForcedToggle := ⟨fun x h k => by have := csNotDynamic x.m x.rnti h.1; simp_all⟩
theorem dlCsNotToggled_apart_dlStopsTimers : Apart dlCsNotToggled dlStopsTimers := ⟨fun x h k => by have := csNotDynamic x.m x.rnti h.1; simp_all⟩
theorem dlForcedToggle_apart_spsActivated : Apart dlForcedToggle spsActivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all⟩
theorem dlForcedToggle_apart_spsDeactivated : Apart dlForcedToggle spsDeactivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all⟩
theorem dlStopsTimers_apart_spsActivated : Apart dlStopsTimers spsActivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all⟩
theorem dlStopsTimers_apart_spsDeactivated : Apart dlStopsTimers spsDeactivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all⟩
theorem dlCsNotToggled_apart_dlNdiComparison : Apart dlCsNotToggled dlNdiComparison := ⟨fun x h k => by have := csNotDynamic x.m x.rnti h.1; simp_all [dynamicDl]⟩
theorem dlNdiComparison_apart_spsActivated : Apart dlNdiComparison spsActivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all [dynamicDl]⟩
theorem dlNdiComparison_apart_spsDeactivated : Apart dlNdiComparison spsDeactivated := ⟨fun x h k => by have := csNotDynamic x.m x.rnti k.1; simp_all [dynamicDl]⟩
/-- A G-RNTI is not a name that is not one. -/
theorem notLiteral (r s : String) (h : isGRnti r = true) (hs : isGRnti s = false) : (r == s) = false := by
  by_cases e : r = s
  · subst e; simp_all
  · simp [e]
/-- An assignment read for broadcast is for neither branch of 5.3.1 for unicast and multicast. -/
theorem broadcastNotUnicast (x : Reaction .dlAssignment) (h : broadcastRead x = true) : dynamicDl x.m x.rnti = false ∧ csDl x.rnti = false := by
  have a1 : isGRnti "SI-RNTI" = false := by decide +kernel
  have a2 : isGRnti "MCCH-RNTI" = false := by decide +kernel
  have a3 : isGRnti "Multicast MCCH-RNTI" = false := by decide +kernel
  have b1 : isGCsRnti "SI-RNTI" = false := by decide +kernel
  have b2 : isGCsRnti "MCCH-RNTI" = false := by decide +kernel
  have b3 : isGCsRnti "Multicast MCCH-RNTI" = false := by decide +kernel
  unfold broadcastRead at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with (⟨_, h⟩ | ⟨_, h | h⟩) | ⟨⟨_, g⟩, n⟩
  · rw [h]; simp [dynamicDl, csDl, siRnti, cRnti, tcRnti, csRnti, a1, b1]
  · rw [h]; simp [dynamicDl, csDl, mcchRnti, cRnti, tcRnti, csRnti, a2, b2]
  · rw [h]; simp [dynamicDl, csDl, multicastMcchRnti, cRnti, tcRnti, csRnti, a3, b3]
  · refine ⟨?_, ?_⟩
    · simp [dynamicDl, g, n, notLiteral _ cRnti g (by decide +kernel), notLiteral _ tcRnti g (by decide +kernel)]
    · simp [csDl, isGCsRnti, g, notLiteral _ csRnti g (by decide +kernel)]
theorem broadcastReads_apart_dlDelivery : Apart broadcastReads dlDelivery := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_dlCsNotToggled : Apart broadcastReads dlCsNotToggled := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_dlForcedToggle : Apart broadcastReads dlForcedToggle := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_dlStopsTimers : Apart broadcastReads dlStopsTimers := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_spsActivated : Apart broadcastReads spsActivated := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_spsDeactivated : Apart broadcastReads spsDeactivated := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all⟩
theorem broadcastReads_apart_dlNdiComparison : Apart broadcastReads dlNdiComparison := ⟨fun x h k => by have := broadcastNotUnicast x h; simp_all [dynamicDl]⟩

end FiveG.Mac
