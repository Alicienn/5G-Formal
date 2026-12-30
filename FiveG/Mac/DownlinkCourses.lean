import FiveG.Mac.Downlink

/-! The courses of events of the subjects in `DownlinkSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A UE receives on the PCell: an assignment for the C-RNTI after one for the CS-RNTI on the same process, its transport block and MAC PDU, then assignments compared with the last NDI, for the CS-RNTI, an SPS activation, a configured downlink assignment and its deactivation. -/
def downlinkCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, feedbackCell "PCell"), (.fact, previousDl "PCell HARQ 0" csRnti), (.fact, sdtProcess "PCell HARQ 1"),
  (.fact, lastNdi "PCell HARQ 1" 1), (.fact, known "numberOfSlotsPerFrame" 20 "PCell"), (.fact, configured "periodicity" [10] "SPS0"), (.fact, configured "nrofHARQ-Processes" [4] "SPS0"),
  (.cause, { verb := "receives a Timing Advance Command" }), (.deed, starts timeAlignmentTimer "TAG0"), (.deed, starts cgSdtRetxTimer "PCell HARQ 1"),
  (.cause, dlAssignment cRnti "PCell" "PCell HARQ 0" 1), (.deed, considers ndi toggled "PCell HARQ 0"), (.deed, stops cgSdtRetxTimer "PCell HARQ 1"), (.deed, delivers dlInfo "PCell" "PCell HARQ 0"),
  (.cause, receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded]), (.deed, allocates "PCell HARQ 0"), (.deed, considers transmission newTx "PCell HARQ 0"), (.deed, attemptsDecode "PCell HARQ 0"),
  (.deed, indicates demuxEntity decodedPdu "PCell HARQ 0"), (.deed, instructs acknowledgement "PCell HARQ 0"),
  (.cause, demuxPdu cRnti [4]), (.deed, performs "6.1.2"), (.deed, performs "6.1.5a"), (.deed, indicates upper macSdu "" [4]),
  (.cause, dlAssignment cRnti "PCell" "PCell HARQ 1" 0), (.deed, considers ndi toggled "PCell HARQ 1"), (.deed, delivers dlInfo "PCell" "PCell HARQ 1"),
  (.cause, receivesTb "PCell" "PCell HARQ 1" cRnti [ndiToggled]), (.deed, allocates "PCell HARQ 1"), (.deed, considers transmission newTx "PCell HARQ 1"), (.deed, attemptsDecode "PCell HARQ 1"),
  (.deed, instructs replaceSoft "PCell HARQ 1"), (.deed, instructs acknowledgement "PCell HARQ 1"),
  (.cause, dlAssignment csRnti "PCell" "PCell HARQ 1" 1), (.deed, considers ndi notToggled "PCell HARQ 1"), (.deed, delivers dlInfo "PCell" "PCell HARQ 1"),
  (.cause, receivesTb "PCell" "PCell HARQ 1" csRnti [decoded]), (.deed, allocates "PCell HARQ 1"), (.deed, considers transmission retx "PCell HARQ 1"), (.deed, instructs combine "PCell HARQ 1"),
  (.deed, indicates demuxEntity decodedPdu "PCell HARQ 1"), (.deed, instructs acknowledgement "PCell HARQ 1"),
  (.cause, dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation]), (.deed, keepsConfigured "downlink assignment" "PCell"), (.deed, initialisesConfigured configuredAssignment "PCell"),
  (.cause, configuredDl "PCell" "SPS0" 10 3 false), (.deed, sets harqProcessId 2 "PCell"), (.deed, instructs receiveConfigured "PCell"), (.deed, considers ndi toggled "PCell HARQ 2"),
  (.deed, delivers configuredDlInfo "PCell" "PCell HARQ 2"),
  (.cause, dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation]), (.deed, clears configuredAssignment "PCell"), (.deed, instructs spsAck "PCell")]

/-- A UE in RRC_INACTIVE reads the BCCH, the PCH and the BCH, and a MAC PDU for a G-RNTI of MBS multicast with a subPDU of an LCID it does not have. -/
def broadcastCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, needs "BCCH"), (.fact, needs "PCH"), (.fact, needs "BCH"), (.fact, lcidConfigured 4), (.fact, multicastMtch (gRnti "1")),
  (.cause, dlAssignment siRnti "PCell" "" (-1)), (.deed, delivers broadcastInfo "PCell" broadcastProcess),
  (.cause, receivesTb "PCell" broadcastProcess siRnti [firstBySchedule, decoded]), (.deed, allocates broadcastProcess), (.deed, considers transmission newTx broadcastProcess), (.deed, attemptsDecode broadcastProcess),
  (.deed, indicates upper decodedPdu broadcastProcess),
  (.cause, pchAssignment true), (.deed, attemptsDecode "PCH"), (.deed, indicates upper decodedPdu "PCH"),
  (.cause, bchReceived true), (.deed, attemptsDecode "BCH"), (.deed, indicates upper decodedPdu "BCH"),
  (.cause, demuxPdu (gRnti "1") [4, 9]), (.deed, performs "6.1.2"), (.deed, performs "6.1.5a"), (.deed, discardsSubPdu 9), (.deed, indicates upper macSdu "" [4])]

end FiveG.Mac
