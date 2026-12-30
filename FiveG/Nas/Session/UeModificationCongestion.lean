import FiveG.Nas.Session.Vocabulary

/-! The rules of the UE-requested PDU session modification refused for congestion: T3396, T3584 and T3585 (24.501 6.4.2.4.2). -/
namespace FiveG.Nas

def ignoresReattemptAtCongestionCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage], [smMessageIs releaseRejectName], [ignores "Re-attempt indicator IE", ignores "5GSM congestion re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage], [smMessageIs releaseRejectName], [ignores "Re-attempt indicator IE"]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage], [smMessageIs releaseRejectName], [ignores "RATC and EPLMNC bits of the Re-attempt indicator IE"])]

/-- With #26 and a back-off timer value the UE ignores the Re-attempt indicator IE and the 5GSM congestion re-attempt indicator IE; with #67, the first; with #69, its RATC and EPLMNC bits. -/
abbrev ignoresReattemptAtCongestion : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresReattemptAtCongestionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (smMessageIs releaseRejectName, false)], deed := ignores "Re-attempt indicator IE", done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (smMessageIs releaseRejectName, false)], deed := ignores "Re-attempt indicator IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReattemptAtCongestion.watch : Watch ignoresReattemptAtCongestion where read := fun es => onlyAbout (ignoresReattemptAtCongestionCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def takesCongestionBackOffCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [smMessageIs releaseRejectName], [startsAsReceived t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [startsAsReceived t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [smMessageIs releaseRejectName], [deactivates t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", runsForSession t3396], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated"], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [deactivates t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3396], [smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", runsForSession t3396], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [stops t3396]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [smMessageIs releaseRejectName], [startsAsReceived t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [startsAsReceived t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3584], [smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [smMessageIs releaseRejectName], [deactivates t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", runsForSession t3584], [dnnProvided, smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated"], [dnnProvided, smMessageIs releaseRejectName], [deactivates t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3584], [smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", runsForSession t3584], [dnnProvided, smMessageIs releaseRejectName], [stops t3584]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", sliceProvided, runsForSession t3585], [emergencySession, smMessageIs releaseRejectName], [stops t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", sliceProvided], [emergencySession, smMessageIs releaseRejectName], [startsAsReceived t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [stops t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [startsAsReceived t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", sliceProvided, runsForSession t3585], [emergencySession, smMessageIs releaseRejectName], [stops t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", sliceProvided], [emergencySession, smMessageIs releaseRejectName], [deactivates t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", runsForSession t3585], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [stops t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated"], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [deactivates t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "zero", sliceProvided, runsForSession t3585], [smMessageIs releaseRejectName], [stops t3585]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "zero", runsForSession t3585], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [stops t3585])]

/-- The back-off timer value of a reject with #26 is for T3396, with #67 for T3584, with #69 for T3585. The UE stops this timer when it runs for what it gave at the establishment, in any of its reaches; then starts it with the value, or holds it deactivated; a zero value only stops it. The timer of no DNN, or for T3585 any, is left to a PDU session that was not established as an emergency one, except for T3584 deactivated or zero. -/
abbrev takesCongestionBackOff : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesCongestionBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true), (smMessageIs releaseRejectName, false)], deed := stops t3396, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true), (smMessageIs releaseRejectName, false)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesCongestionBackOff.watch : Watch takesCongestionBackOff where read := fun es => onlyAbout (takesCongestionBackOffCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def takesUnforwardedBackOffCases : List StepCase :=
  [([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession], [startsAsReceived t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided, emergencySession], [deactivates t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession], [startsAsReceived t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided, emergencySession], [deactivates t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3396], [dnnProvided, emergencySession], [stops t3396]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [dnnProvided, emergencySession], [stops t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession], [startsAsReceived t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3584], [dnnProvided], [stops t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided], [deactivates t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3584], [dnnProvided], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [dnnProvided, emergencySession], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencySession], [startsAsReceived t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3584], [dnnProvided], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided], [deactivates t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3584], [dnnProvided], [stops t3584]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", sliceProvided, runsForSession t3585], [emergencySession], [stops t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", sliceProvided], [emergencySession], [startsAsReceived t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [sliceProvided, emergencySession], [startsAsReceived t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", sliceProvided, runsForSession t3585], [emergencySession], [stops t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", sliceProvided], [emergencySession], [deactivates t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "deactivated"], [sliceProvided, emergencySession], [deactivates t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, runsForSession t3585], [], [stops t3585]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", sliceProvided, runsForSession t3585], [emergencySession], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", sliceProvided], [emergencySession], [startsAsReceived t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [sliceProvided, emergencySession], [startsAsReceived t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated", sliceProvided, runsForSession t3585], [emergencySession], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated", sliceProvided], [emergencySession], [deactivates t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [sliceProvided, emergencySession], [deactivates t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, runsForSession t3585], [], [stops t3585]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3585], [sliceProvided, emergencySession], [stops t3585])]

/-- The same with the back-off timer value of 5GMM, when the request, or CIoT user data, was not forwarded for DNN based congestion control (T3396), S-NSSAI and DNN based (T3584), or S-NSSAI only based (T3585). -/
abbrev takesUnforwardedBackOff : Rule (Step getsSmNotForwarded) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesUnforwardedBackOffCases
  demands x := x.done = true
  respected := { facts := [(notForwardedBecause dnnCongestion, true), (withModificationRequestSent, true), (backOffFrom5gmm, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := true }
  broken := { facts := [(notForwardedBecause dnnCongestion, true), (withModificationRequestSent, true), (backOffFrom5gmm, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesUnforwardedBackOff.watch : Watch takesUnforwardedBackOff where read := fun es => onlyAbout (takesUnforwardedBackOffCases.flatMap (·.2.2)) (ueSteps getsSmNotForwarded .whole es)

def noCiotWhileCongestedCases : List StepCase :=
  [([blockedBy t3585], [highPriority], [initiates ciotTransportProc]),
   ([blockedBy t3396, snpnMode], [highPriority], [initiates ciotTransportProc])]

/-- While T3585 runs or is deactivated for the S-NSSAI given at the establishment, or none, and in an SNPN while T3396 does for the DNN or none, the UE sends no CIoT user data via the control plane for such a PDU session; a UE of high priority access has the exceptions of 6.2.7 and 6.2.8. -/
abbrev noCiotWhileCongested : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCiotWhileCongestedCases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3585, true), (highPriority, false)], deed := initiates ciotTransportProc, done := false }
  broken := { facts := [(blockedBy t3585, true), (highPriority, false)], deed := initiates ciotTransportProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCiotWhileCongested.watch : Watch noCiotWhileCongested where read := fun es => onlyAbout (noCiotWhileCongestedCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayAskAgainAfterCongestionCases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided], [smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 26, backOffInMessage, backOffValueIs "zero"], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", sliceProvided, dnnProvided], [smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", sliceProvided], [dnnProvided, emergencySession, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", sliceProvided], [dnnProvided, smMessageIs releaseRejectName], [initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", dnnProvided], [sliceProvided, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero"], [sliceProvided, dnnProvided, emergencySession, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67, backOffInMessage, backOffValueIs "zero"], [sliceProvided, dnnProvided, smMessageIs releaseRejectName], [initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "zero", sliceProvided], [smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 69, backOffInMessage, backOffValueIs "zero"], [sliceProvided, emergencySession, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([smMessageIs modificationRejectName, smCauseIs 26], [backOffInMessage, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs modificationRejectName, smCauseIs 67], [backOffInMessage, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs modificationRejectName, smCauseIs 69], [backOffInMessage, smMessageIs releaseRejectName], [initiates establishmentProc, initiates ueModificationProc])]

/-- After a zero value the UE may send again an establishment or modification request, and CIoT user data via the control plane, for what it gave at the establishment, save the request for no DNN of an emergency PDU session and, for T3584 with an S-NSSAI and a DNN, the CIoT user data; without back-off timer value it may send again the establishment or modification request, as 6.2.7 and 6.2.8 say. -/
abbrev mayAskAgainAfterCongestion : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainAfterCongestionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "zero", true), (dnnProvided, true), (smMessageIs releaseRejectName, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "zero", true), (dnnProvided, true), (smMessageIs releaseRejectName, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainAfterCongestion.watch : Watch mayAskAgainAfterCongestion where read := fun es => onlyAbout (mayAskAgainAfterCongestionCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def mayAskAgainAfterUnforwardedCases : List StepCase :=
  [([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", dnnProvided], [], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero"], [dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause dnnCongestion, withModificationRequestSent], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided], [], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause ciotCongestion, backOffFrom5gmm, backOffValueIs "zero"], [dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause ciotCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, dnnProvided], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [dnnProvided], [initiates ciotTransportProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", dnnProvided], [sliceProvided], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, dnnProvided], [initiates ciotTransportProc]),
   ([notForwardedBecause sliceDnnCongestion, withModificationRequestSent], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, dnnProvided], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [dnnProvided], [initiates ciotTransportProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided], [sliceProvided], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, dnnProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotSliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, dnnProvided], [initiates ciotTransportProc]),
   ([notForwardedBecause ciotSliceDnnCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause sliceCongestion, withModificationRequestSent], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided], [], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause ciotSliceCongestion, backOffFrom5gmm, backOffValueIs "zero"], [sliceProvided, emergencySession], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([notForwardedBecause ciotSliceCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc])]

/-- The same after a zero value of 5GMM, or none, when the request or CIoT user data was not forwarded for congestion control. -/
abbrev mayAskAgainAfterUnforwarded : Rule (Step getsSmNotForwarded) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainAfterUnforwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedBecause dnnCongestion, true), (withModificationRequestSent, true), (backOffFrom5gmm, true), (backOffValueIs "zero", true), (dnnProvided, true)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(notForwardedBecause dnnCongestion, true), (withModificationRequestSent, true), (backOffFrom5gmm, true), (backOffValueIs "zero", true), (dnnProvided, true)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainAfterUnforwarded.watch : Watch mayAskAgainAfterUnforwarded where read := fun es => onlyAbout (mayAskAgainAfterUnforwardedCases.flatMap (·.2.2)) (ueSteps getsSmNotForwarded .whole es)

def emergencyDespiteCongestionCases : List StepCase :=
  [([emergencyRequest, blockedBy t3396], [], [emergencyEstablishment]),
   ([emergencyRequest, blockedBy t3584], [], [emergencyEstablishment]),
   ([emergencyRequest, blockedBy t3585], [], [emergencyEstablishment])]

/-- While T3396, T3584 or T3585 runs or is deactivated, the UE may still start a PDU session establishment for emergency services. -/
abbrev emergencyDespiteCongestion : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase emergencyDespiteCongestionCases
  demands x := x.done = true
  respected := { facts := [(emergencyRequest, true), (blockedBy t3396, true)], deed := emergencyEstablishment, done := true }
  broken := { facts := [(emergencyRequest, true), (blockedBy t3396, true)], deed := emergencyEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDespiteCongestion.watch : Watch emergencyDespiteCongestion where read := fun es => onlyAbout (emergencyDespiteCongestionCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def retriesAfterCongestionCases : List StepCase :=
  [([expiredTimer t3396, singleRegistration, networkSupportsN26, establishedInS1, sentModificationAfterS1], [], [initiates ueModificationProc]),
   ([expiredTimer t3584, singleRegistration, networkSupportsN26, establishedInS1, sentModificationAfterS1], [sliceProvided], [initiates ueModificationProc]),
   ([expiredTimer t3585, singleRegistration, networkSupportsN26, establishedInS1, sentModificationAfterS1], [sliceProvided], [initiates ueModificationProc])]

/-- In single-registration mode with N26, a modification sent for a PDN connection made in S1 mode after the change to N1 mode and held back by T3396 of its DNN or none, or by T3584 or T3585 of no S-NSSAI, is started again when the timer expires. -/
abbrev retriesAfterCongestion : Rule (Step backOffEnds) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retriesAfterCongestionCases
  demands x := x.done = true
  respected := { facts := [(expiredTimer t3396, true), (singleRegistration, true), (networkSupportsN26, true), (establishedInS1, true), (sentModificationAfterS1, true)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(expiredTimer t3396, true), (singleRegistration, true), (networkSupportsN26, true), (establishedInS1, true), (sentModificationAfterS1, true)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retriesAfterCongestion.watch : Watch retriesAfterCongestion where read := fun es => onlyAbout (retriesAfterCongestionCases.flatMap (·.2.2)) (ueSteps backOffEnds .whole es)

def establishesInNewNetworkCases : List StepCase :=
  [([heldOnlyInOld t3584], [], [initiates establishmentProc]),
   ([heldOnlyInOld t3585], [], [initiates establishmentProc]),
   ([snpnMode, t3585OnlyInOldEquivalents], [], [initiates establishmentProc])]

/-- After a change of PLMN or SNPN, a T3584 or T3585 of the registered network left that does not hold in the new one lets the UE ask there for the establishment of the same S-NSSAI and DNN, or S-NSSAI; so does a T3585 of all the equivalent SNPNs left in a new SNPN that is not equivalent. -/
abbrev establishesInNewNetwork : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase establishesInNewNetworkCases
  demands x := x.done = true
  respected := { facts := [(heldOnlyInOld t3584, true)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(heldOnlyInOld t3584, true)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishesInNewNetwork.watch : Watch establishesInNewNetwork where read := fun es => onlyAbout (establishesInNewNetworkCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

end FiveG.Nas
