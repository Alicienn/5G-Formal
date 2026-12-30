import FiveG.Mac.ReportCourses

/-! Subjects of multiplexing and assembly, the Scheduling Request and the reports carried on the UL-SCH, each with one course of events where all their rules are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def lcpSubject : Subject where
  title := "Logical channel prioritization and multiplexing"
  members := [⟨bjInit.watch⟩, ⟨bjUpdate.watch⟩, ⟨multiplexing.watch⟩, ⟨lcSelection.watch⟩, ⟨dapsSelection.watch⟩, ⟨priorityAdjustable.watch⟩, ⟨additionalPriorityUse.watch⟩, ⟨firstAllocation.watch⟩,
    ⟨secondAllocation.watch⟩, ⟨equalPriority.watch⟩, ⟨noNeedlessSegment.watch⟩, ⟨fullSegment.watch⟩, ⟨maximiseData.watch⟩, ⟨notOnlyPadding.watch⟩, ⟨skipUplink.watch⟩, ⟨ceOrdering.watch⟩, ⟨ceOverSidelink.watch⟩]
  scenario := lcpCourse
  together := Or.inr (by decide +kernel)

def srSubject : Subject where
  title := "Scheduling Request"
  members := [⟨srCounterReset.watch⟩, ⟨srConfiguration.watch⟩, ⟨srCancelOnPdu.watch⟩, ⟨srCancelOnEvent.watch⟩, ⟨srWithoutPucch.watch⟩, ⟨srPrioritized.watch⟩, ⟨srOverGrants.watch⟩, ⟨srSignalling.watch⟩,
    ⟨raStopMay.watch⟩, ⟨raStopOnlyIf.watch⟩]
  scenario := srCourse
  together := Or.inr (by decide +kernel)

def bsrSubject : Subject where
  title := "Buffer Status Reporting"
  members := [⟨bsrTrigger.watch⟩, ⟨srDelay.watch⟩, ⟨bsrSr.watch⟩, ⟨regularBsrFormat.watch⟩, ⟨paddingBsrFormat.watch⟩, ⟨bsrGeneration.watch⟩, ⟨oneBsr.watch⟩, ⟨retxBsrRestart.watch⟩,
    ⟨bsrCancelOnPdu.watch⟩, ⟨bsrCancelMay.watch⟩, ⟨bsrCancelOnlyIf.watch⟩]
  scenario := bsrCourse
  together := Or.inr (by decide +kernel)

def otherReportsSubject : Subject where
  title := "Pre-emptive BSR, Timing Advance reporting and Delay Status Reporting"
  members := [⟨preemptiveTriggerMay.watch⟩, ⟨preemptiveOnlyIf.watch⟩, ⟨reportGeneration.watch⟩, ⟨reportSrWithoutResources.watch⟩, ⟨oneReportEach.watch⟩, ⟨reportCancelOnPdu.watch⟩, ⟨tarTrigger.watch⟩, ⟨dsrTriggerCancel.watch⟩]
  scenario := otherReportsCourse
  together := Or.inr (by decide +kernel)

def phrSubject : Subject where
  title := "Power Headroom Reporting"
  members := [⟨phrTrigger.watch⟩, ⟨phrFirstResource.watch⟩, ⟨phrGeneration.watch⟩, ⟨phrValues.watch⟩, ⟨phrAfterReport.watch⟩, ⟨phrSdtCancel.watch⟩]
  scenario := phrCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
