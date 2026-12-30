import FiveG.Nas.Session.EstablishmentVocabulary

/-! How T3396, T3584 and T3585 are stopped, started or deactivated when the PDU session establishment is rejected with #26, #67 or #69, or not forwarded because of congestion control (24.501 6.4.1.4.2). -/
namespace FiveG.Nas

def takesCongestionBackOffAtRejectCases : List StepCase :=
  [([smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencyRequest], [startsAsReceived t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "deactivated"], [dnnProvided, emergencyRequest], [deactivates t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "zero", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [dnnProvided, emergencyRequest], [stops t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencyRequest], [startsAsReceived t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", runsForSession t3584], [], [stops t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "deactivated"], [dnnProvided, emergencyRequest], [deactivates t3584]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "zero", runsForSession t3584], [], [stops t3584]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [emergencyRequest], [stops t3585]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [emergencyRequest], [startsAsReceived t3585]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", runsForSession t3585], [emergencyRequest], [stops t3585]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "deactivated"], [emergencyRequest], [deactivates t3585]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "zero", sliceProvided, runsForSession t3585], [], [stops t3585]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "zero", runsForSession t3585], [sliceProvided, emergencyRequest], [stops t3585])]

/-- With #26 and a Back-off timer value IE the value is for T3396, with #67 for T3584, with #69 for T3585. A value neither zero nor deactivated stops the timer running for what the UE gave at the establishment, in any of its reaches, and starts it with the value; a deactivated one stops it and holds it deactivated; a zero one stops it. T3396 is for the DNN given, or no DNN; T3584 for the S-NSSAI or none and the DNN or none given; T3585 for the S-NSSAI given, or none. For a request of type initial emergency request or existing emergency PDU session, the timer of no DNN, or for T3585 the timer itself, is left alone, except that a deactivated or zero T3584 is stopped for any combination, and a zero T3585 for the S-NSSAI given. -/
abbrev takesCongestionBackOffAtReject : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesCongestionBackOffAtRejectCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := true }
  broken := { facts := [(smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesCongestionBackOffAtReject.watch : Watch takesCongestionBackOffAtReject where read := fun es => onlyAbout (takesCongestionBackOffAtRejectCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def takesCongestionBackOffNotForwardedCases : List StepCase :=
  [([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencyRequest], [startsAsReceived t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided, emergencyRequest], [deactivates t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero", dnnProvided, runsForSession t3396], [], [stops t3396]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3396], [dnnProvided, emergencyRequest], [stops t3396]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [], [stops t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [dnnProvided, emergencyRequest], [stops t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", dnnProvided], [], [startsAsReceived t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [dnnProvided, emergencyRequest], [startsAsReceived t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3584], [], [stops t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated", dnnProvided], [], [deactivates t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [dnnProvided, emergencyRequest], [deactivates t3584]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3584], [], [stops t3584]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [emergencyRequest], [stops t3585]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "neither zero nor deactivated"], [emergencyRequest], [startsAsReceived t3585]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated", runsForSession t3585], [emergencyRequest], [stops t3585]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "deactivated"], [emergencyRequest], [deactivates t3585]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero", sliceProvided, runsForSession t3585], [], [stops t3585]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero", runsForSession t3585], [sliceProvided, emergencyRequest], [stops t3585])]

/-- Told with a back-off timer value that the request was not forwarded because of DNN based congestion control, the value is for T3396; of S-NSSAI and DNN based congestion control, for T3584; of S-NSSAI only based congestion control, for T3585. A value neither zero nor deactivated stops the timer running for what the UE gave at the establishment, in any of its reaches, and starts it with the value; a deactivated one stops it and holds it deactivated; a zero one stops it. T3396 is for the DNN given, or no DNN; T3584 for the S-NSSAI or none and the DNN or none given; T3585 for the S-NSSAI given, or none. For a request of type initial emergency request or existing emergency PDU session, the timer of no DNN, or for T3585 the timer itself, is left alone, except that a deactivated or zero T3584 is stopped for any combination, and a zero T3585 for the S-NSSAI given. -/
abbrev takesCongestionBackOffNotForwarded : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesCongestionBackOffNotForwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := true }
  broken := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesCongestionBackOffNotForwarded.watch : Watch takesCongestionBackOffNotForwarded where read := fun es => onlyAbout (takesCongestionBackOffNotForwardedCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

def ignoresReattemptNotForwardedCases : List StepCase :=
  [([notForwardedFor dnnCongestion, backOffFrom5gmm], [], [ignores "5GSM congestion re-attempt indicator IE", ignores "Re-attempt indicator IE"]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm], [], [ignores "Re-attempt indicator IE"]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm], [], [ignores "Re-attempt indicator IE"])]

/-- It then ignores the 5GSM congestion re-attempt indicator and the Re-attempt indicator IE for DNN based congestion control, and the Re-attempt indicator IE for the other two. -/
abbrev ignoresReattemptNotForwarded : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresReattemptNotForwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, true)], deed := ignores "5GSM congestion re-attempt indicator IE", done := true }
  broken := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, true)], deed := ignores "5GSM congestion re-attempt indicator IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReattemptNotForwarded.watch : Watch ignoresReattemptNotForwarded where read := fun es => onlyAbout (ignoresReattemptNotForwardedCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

def mayAskAgainNotForwardedCases : List StepCase :=
  [([notForwardedFor dnnCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedFor sliceDnnCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedFor sliceCongestion], [backOffFrom5gmm], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedFor dnnCongestion, backOffFrom5gmm, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedFor sliceDnnCongestion, backOffFrom5gmm, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([notForwardedFor sliceCongestion, backOffFrom5gmm, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc])]

/-- Without back-off timer value, or with a zero one, it may ask again for a PDU session establishment or modification for the same DNN, S-NSSAI or their absence. -/
abbrev mayAskAgainNotForwarded : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainNotForwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(notForwardedFor dnnCongestion, true), (backOffFrom5gmm, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainNotForwarded.watch : Watch mayAskAgainNotForwarded where read := fun es => onlyAbout (mayAskAgainNotForwardedCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

end FiveG.Nas
