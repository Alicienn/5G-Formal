import FiveG.NrRrc.CapTransfer
import FiveG.NrRrc.FailDetection
import FiveG.NrRrc.ReconfNetwork

/-! The transfer of information that RRC carries for others, and of messages cut in segments (38.331 5.7.1, 5.7.1a, 5.7.2, 5.7.2a, 5.7.2b, 5.7.6 and 5.7.7). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc inSib1)

/-! ## The downlink -/

def dlInformationTransfer := "DLInformationTransfer"
def infoF1c := "dedicatedInfoF1c"
/-- Causes, for both sides: there is NAS dedicated information to transfer, this PDU, and no other message takes it; there is F1-C related information of an IAB-node to transfer. -/
def infoNasToSend (pdu : String) : Act := askedByUpper "transfer of NAS dedicated information" pdu
def infoF1cToSend (info : String) : Act := meetsInRrc "F1-C related information to transfer" info
def infoNeedsNas : SiCase := fun x => x.after (infoNasToSend x.cause.value)
def infoNeedsF1c : SiCase := fun x => x.after (infoF1cToSend x.cause.value)
/-- The UE is in RRC_CONNECTED, or in RRC_INACTIVE during SDT. -/
def infoReachable : SiCase := fun x => x.inState connectedState || (x.inState inactiveState && x.is sdtOngoing)
/-- The network sends DLInformationTransfer whenever it has NAS dedicated information for a UE in RRC_CONNECTED, or in RRC_INACTIVE during SDT, or F1-C related information for an IAB-node whose IAB-MT is in RRC_CONNECTED. The message holds this information. The network does not send it for these needs in another state, nor F1-C information to a UE that is no IAB-MT. -/
abbrev infoDownlink : Rule (RrcDeed [submission dlInformationTransfer]) where
  sources := [⟨"38.331", "5.7.1.1"⟩, ⟨"38.331", "5.7.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := infoNeedsNas (x.retag []) = true ∨ infoNeedsF1c (x.retag []) = true
  demands x := x.done = ((infoNeedsNas (x.retag []) && infoReachable (x.retag [])) || (infoNeedsF1c (x.retag []) && x.is iabMt && x.inState connectedState)) ∧ (x.done = true → x.sent.get (if infoNeedsNas (x.retag []) then generalNasMessage else infoF1c) = some x.cause.value)
  respected := siOn (infoNasToSend "7e00") (submitsRrc { name := dlInformationTransfer, fields := [(generalNasMessage, "7e00")] }) [inRrc inactiveState, sdtOngoing]
  broken := siOn (infoNasToSend "7e00") (submitsRrc { name := dlInformationTransfer, fields := [(generalNasMessage, "7e00")] }) [inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoDownlink.watch : Watch infoDownlink where read := rrcDeeds [submission dlInformationTransfer]

/-- The steps on a field of DLInformationTransfer. -/
def infoTime := "referenceTimeInfo"
def infoTellsTime := informsUpper "reference time"
def infoTellsDelay (source : String) : Act := informsUpper "propagation delay" source
def infoDetails := "clockQualityDetailsLevel"
def infoNpnHere : SiCase := fun x => siNpnCase x
def infoReferenceTime : SiCase := siField infoTime
def infoUncertain : SiCase := fun x => x.message.has infoTime && x.message.has "uncertainty"
def infoDownlinkCases : List (Act × SiCase) :=
  [(forwardsUpper generalNasMessage, siField generalNasMessage), (carriesOut "computation of the reference time from time, referenceSFN and, if included, timeInfoType", infoReferenceTime), (carriesOut "computation of the uncertainty of the reference time from uncertainty", infoUncertain), (infoTellsTime, infoReferenceTime),
   (informsUpper "uncertainty of the reference time", infoUncertain), (ignores "all further referenceTimeInfo in SIB9", infoReferenceTime), (applying "referenceTimeInfo of SIB9", siField "sib9Fallback"),
   (carriesOut "computation of the propagation delay from the Rx-Tx time differences of the UE and of the gNB", siField "rxTxTimeDiff-gNB"), (infoTellsDelay "from the Rx-Tx time differences", siField "rxTxTimeDiff-gNB"), (infoTellsDelay "from the accumulated Timing Advance commands", fun x => x.message.says "ta-PDC" "activate"),
   (setsValue "storedEventID of VarTSS-Info" "eventID-TSS", siField infoDetails), (carriesOut "derivation of the global gNB identity of the first NPN-IdentityInfo of NPN-IdentityInfoList in SIB1, with its gNB-ID-Length, its cellIdentity and the PLMN of its first NPN identity", fun x => x.message.has infoDetails && infoNpnHere x),
   (carriesOut "derivation of the global gNB identity of the first PLMN-IdentityInfo of PLMN-IdentityInfoList in SIB1, with its gNB-ID-Length, its cellIdentity and its first PLMN", fun x => x.message.has infoDetails && !infoNpnHere x), (setsValue "storedGlobalGnbID of VarTSS-Info" "global gNB identity derived from SIB1", siField infoDetails),
   (forwardsUpper infoDetails, siField infoDetails), (carriesOut "forwarding of dedicatedInfoF1c to the collocated IAB-DU", fun x => x.is iabMt && x.message.has infoF1c)]
/-- On DLInformationTransfer, the UE does each of these in its case, and not otherwise. It forwards dedicatedNAS-Message to upper layers.
    With referenceTimeInfo, it works out the reference time from time, referenceSFN and timeInfoType, and its uncertainty if included, tells upper layers of them, and from then on ignores the referenceTimeInfo of SIB9; with sib9Fallback, it applies the one of SIB9.
    With rxTxTimeDiff-gNB, it works out the propagation delay from this difference and its own, and tells upper layers; with ta-PDC set to activate, it tells them of the delay that the accumulated Timing Advance commands give.
    With clockQualityDetailsLevel, it stores eventID-TSS as storedEventID of VarTSS-Info; derives the gNB identity and the PLMN from SIB1, from the first entry of NPN-IdentityInfoList if it is NPN capable in an NPN-only cell, of PLMN-IdentityInfoList otherwise; stores the global gNB identity as storedGlobalGnbID; and forwards the level to upper layers.
    An IAB-MT forwards dedicatedInfoF1c to the collocated IAB-DU. -/
abbrev infoObeysDownlink : Rule (RrcDeed (infoDownlinkCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got dlInformationTransfer = true ∧ siInCases x infoDownlinkCases
  demands x := x.done = siDue x infoDownlinkCases
  respected := gets { name := dlInformationTransfer, fields := [(infoTime, present)] } infoTellsTime
  broken := gets { name := dlInformationTransfer, fields := [("ta-PDC", "deactivate")] } (infoTellsDelay "from the accumulated Timing Advance commands")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoObeysDownlink.watch : Watch infoObeysDownlink where read := rrcDeeds (infoDownlinkCases.map (·.1))

/-- Fact: the UE has received referenceTimeInfo in a DLInformationTransfer, and no sib9Fallback since. -/
def infoHasOwnTime := fact "having received referenceTimeInfo in DLInformationTransfer, and no sib9Fallback since"
/-- After a referenceTimeInfo in DLInformationTransfer, the UE gives upper layers no reference time that comes from SIB9. -/
abbrev infoIgnoresSib9 : Rule (RrcDeed [infoTellsTime]) where
  sources := [⟨"38.331", "5.7.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB9" = true ∧ x.is infoHasOwnTime
  demands x := x.done = false
  respected := siOn (siAcquired "SIB9" [(infoTime, present)]) infoTellsTime [infoHasOwnTime] false
  broken := siOn (siAcquired "SIB9" [(infoTime, present)]) infoTellsTime [infoHasOwnTime]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoIgnoresSib9.watch : Watch infoIgnoresSib9 where read := rrcDeeds [infoTellsTime]

/-! ## The downlink of MR-DC -/

def infoDcchNr := "dl-DCCH-MessageNR"
def infoDcchEutra := "dl-DCCH-MessageEUTRA"
/-- The messages that DLInformationTransferMRDC may hold, in the order in which the text looks for them, with what the UE then does. -/
def infoHeld : List (String × String × Act) :=
  [(infoDcchNr, rrcReconfiguration, actsAs "5.3.5.3"), (infoDcchNr, rrcRelease, actsAs "5.3.8"), (infoDcchNr, mobilityFromNRCommand, actsAs "5.4.3.3"),
   (infoDcchEutra, "RRCConnectionReconfiguration", actsAs "36.331 5.3.5.4"), (infoDcchEutra, "RRCConnectionRelease", actsAs "36.331 5.3.8"), (infoDcchEutra, "MobilityFromEUTRACommand", actsAs "36.331 5.4.3.3")]
def infoHeldCases : List (Act × SiCase) := infoHeld.zipIdx.map fun ((f, m, d), i) => (d, fun x => x.message.says f m && !(infoHeld.take i).any fun (g, n, _) => x.message.says g n)
/-- On DLInformationTransferMRDC, the UE carries out the procedure of the message that it holds, and no other: an RRCReconfiguration as 5.3.5.3 says, an RRCRelease as 5.3.8, a MobilityFromNRCommand as 5.4.3.3; of E-UTRA, an RRCConnectionReconfiguration, an RRCConnectionRelease or a MobilityFromEUTRACommand as 36.331 5.3.5.4, 5.3.8 and 5.4.3.3 say. -/
abbrev infoObeysMrdc : Rule (RrcDeed (infoHeldCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.1a.1"⟩, ⟨"38.331", "5.7.1a.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got dlInformationTransferMrdc = true ∧ siInCases x infoHeldCases
  demands x := x.done = siDue x infoHeldCases
  respected := gets { name := dlInformationTransferMrdc, fields := [(infoDcchNr, rrcRelease)] } (actsAs "5.3.8")
  broken := gets { name := dlInformationTransferMrdc, fields := [(infoDcchNr, rrcRelease)] } (actsAs "5.3.5.3")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoObeysMrdc.watch : Watch infoObeysMrdc where read := rrcDeeds (infoHeldCases.map (·.1))

/-- Cause, for the network: it has an RRC message to send to a UE in fast MCG link recovery. -/
def infoRecovering := meetsInRrc "RRC message to transfer during fast MCG link recovery"
/-- The network sends DLInformationTransferMRDC whenever it has an RRC message for the UE during fast MCG link recovery, with this message in dl-DCCH-MessageNR or dl-DCCH-MessageEUTRA. -/
abbrev infoSendsMrdc : Rule (RrcDeed [submission dlInformationTransferMrdc]) where
  sources := [⟨"38.331", "5.7.1a.1"⟩, ⟨"38.331", "5.7.1a.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.cause = infoRecovering
  demands x := x.done = true ∧ (x.sent.has infoDcchNr || x.sent.has infoDcchEutra) = true
  respected := siOn infoRecovering (submitsRrc { name := dlInformationTransferMrdc, fields := [(infoDcchNr, rrcReconfiguration)] })
  broken := siOn infoRecovering (submitsRrc { name := dlInformationTransferMrdc })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSendsMrdc.watch : Watch infoSendsMrdc where read := rrcDeeds [submission dlInformationTransferMrdc]

/-! ## The uplink -/

/-- Fact: split SRB2 is established. -/
def infoSplitSrb2 := fact "with split SRB2 established"
def infoUplinkDue : SiCase := fun x => (infoNeedsNas x && infoReachable x) || (infoNeedsF1c x && x.is iabMt && x.inState connectedState && (x.is srb2Up || x.is infoSplitSrb2))
def infoUplinkFields : List FailField := [(generalNasMessage, infoNeedsNas, fun x => some x.cause.value), (infoF1c, infoNeedsF1c, fun x => some x.cause.value)]
/-- A UE in RRC_CONNECTED, or in RRC_INACTIVE during SDT, submits ULInformationTransfer to lower layers whenever it has a NAS PDU from upper layers to transfer, in dedicatedNAS-Message. An IAB-MT in RRC_CONNECTED does so whenever there is F1-C related information to transfer, in dedicatedInfoF1c, but only if SRB2 or split SRB2 is established. For these needs, neither sends the message in another case, nor with the field of the other need. -/
abbrev infoUplink : Rule (RrcDeed [submission ulInformationTransfer]) where
  sources := [⟨"38.331", "5.7.2.1"⟩, ⟨"38.331", "5.7.2.2"⟩, ⟨"38.331", "5.7.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoNeedsNas (x.retag []) = true ∨ infoNeedsF1c (x.retag []) = true
  demands x := x.done = infoUplinkDue (x.retag []) ∧ (x.done = true → failHolds x infoUplinkFields = true)
  respected := siOn (infoNasToSend "7e00") (submitsRrc { name := ulInformationTransfer, fields := [(generalNasMessage, "7e00")] }) [inRrc connectedState]
  broken := siOn (infoF1cToSend "f1") (submitsRrc { name := ulInformationTransfer, fields := [(infoF1c, "f1")] }) [inRrc connectedState, iabMt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUplink.watch : Watch infoUplink where read := rrcDeeds [submission ulInformationTransfer]

/-- Cause: the PDCP entity of this SRB is re-established, or released and added again. Fact: on this SRB, or on any SRB, the UE has submitted ULInformationTransfer messages whose delivery lower layers have not confirmed; they only have dedicatedInfoF1c. -/
def infoPdcpAgain (srb : String) : Act := meetsInRrc "PDCP re-establishment or release and addition on an SRB" srb
def infoUnconfirmed (srb : String) : Act := { verb := "has unconfirmed ULInformationTransfer messages on", name := srb }
def infoOnlyF1c := fact "with only dedicatedInfoF1c in the unconfirmed ULInformationTransfer messages"
def infoMayBeLost := informsUpper "possible failure to deliver the information of ULInformationTransfer"
/-- The UE tells upper layers that the information of its ULInformationTransfer messages may not have been delivered when lower layers have not confirmed their delivery and a radio link failure occurs before AS security is started, or the PDCP entity of the SRB where they were submitted is re-established or released and added. It does not if delivery was confirmed, nor if the messages only have dedicatedInfoF1c. -/
abbrev infoTellsLoss : Rule (RrcDeed [infoMayBeLost]) where
  sources := [⟨"38.331", "5.7.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := failMcgRlf (x.retag []) = true ∨ x.after (infoPdcpAgain x.cause.value) = true
  demands x := x.done = (x.isNot infoOnlyF1c && if x.after (infoPdcpAgain x.cause.value) then x.is (infoUnconfirmed x.cause.value) else x.isNot asSecurityOn && x.known.any fun a => a.verb == (infoUnconfirmed "").verb)
  respected := siOn (infoPdcpAgain "SRB2") infoMayBeLost [asSecurityOn, infoUnconfirmed "SRB2"]
  broken := siOn (infoPdcpAgain "SRB2") infoMayBeLost [asSecurityOn, infoUnconfirmed "SRB1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTellsLoss.watch : Watch infoTellsLoss where read := rrcDeeds [infoMayBeLost]

/-! ## The uplink of MR-DC and of another RAT -/

/-- Cause: there is MR-DC dedicated information to transfer, of this RAT: "NR" or "E-UTRA". Facts: a reconfiguration of NR or E-UTRA is under way, whose complete message takes this information; the UE executes an intra-SN CPC. -/
def infoMrdcToSend (rat : String) : Act := meetsInRrc "MR-DC dedicated information to transfer" rat
def infoReconfiguring := fact "in a connection reconfiguration involving an NR or E-UTRA reconfiguration"
def infoIntraSnCpc := fact "executing an intra-SN CPC"
def infoMrdcFields : List FailField := [("ul-DCCH-MessageNR", fun x => x.cause.value == "NR", failAny), ("ul-DCCH-MessageEUTRA", fun x => x.cause.value == "E-UTRA", failAny)]
/-- A UE in RRC_CONNECTED submits ULInformationTransferMRDC whenever it has MR-DC dedicated information to transfer, with this information in ul-DCCH-MessageNR if it is of NR, and otherwise in ul-DCCH-MessageEUTRA. It does not use it during a reconfiguration that involves NR or E-UTRA, where the information goes with RRCReconfigurationComplete, except when it executes an intra-SN CPC. -/
abbrev infoUplinkMrdc : Rule (RrcDeed [submission ulInformationTransferMrdc]) where
  sources := [⟨"38.331", "5.7.2a.1"⟩, ⟨"38.331", "5.7.2a.2"⟩, ⟨"38.331", "5.7.2a.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoMrdcToSend x.cause.value) = true
  demands x := x.done = (x.inState connectedState && (x.isNot infoReconfiguring || x.is infoIntraSnCpc)) ∧ (x.done = true → failHolds x infoMrdcFields = true)
  respected := siOn (infoMrdcToSend "NR") (submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", measurementReport)] }) [inRrc connectedState]
  broken := siOn (infoMrdcToSend "NR") (submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", measurementReport)] }) [inRrc connectedState, infoReconfiguring]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUplinkMrdc.watch : Watch infoUplinkMrdc where read := rrcDeeds [submission ulInformationTransferMrdc]

def ulInformationTransferIrat := "ULInformationTransferIRAT"
/-- Cause: there is information of LTE on V2X sidelink communication to transfer, as 36.331 says, in this message of E-UTRA. -/
def infoIratToSend (message : String) : Act := meetsInRrc "dedicated E-UTRA information on V2X sidelink communication to transfer" message
/-- A UE in RRC_CONNECTED submits ULInformationTransferIRAT whenever it has dedicated information of E-UTRA to transfer as 36.331 says, with the message of E-UTRA on V2X sidelink communication in ul-DCCH-MessageEUTRA: a MeasurementReport, a SidelinkUEInformation or a UEAssistanceInformation, set as 36.331 5.5.5, 5.10.2 and 5.6.10 say. -/
abbrev infoUplinkIrat : Rule (RrcDeed [submission ulInformationTransferIrat]) where
  sources := [⟨"38.331", "5.7.2b.1"⟩, ⟨"38.331", "5.7.2b.2"⟩, ⟨"38.331", "5.7.2b.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoIratToSend x.cause.value) = true
  demands x := x.done = x.inState connectedState ∧ (x.done = true → x.sent.get "ul-DCCH-MessageEUTRA" = some x.cause.value)
  respected := siOn (infoIratToSend "SidelinkUEInformation") (submitsRrc { name := ulInformationTransferIrat, fields := [("ul-DCCH-MessageEUTRA", "SidelinkUEInformation")] }) [inRrc connectedState]
  broken := siOn (infoIratToSend "SidelinkUEInformation") (submitsRrc { name := ulInformationTransferIrat }) [inRrc connectedState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoUplinkIrat.watch : Watch infoUplinkIrat where read := rrcDeeds [submission ulInformationTransferIrat]

/-! ## Segments in downlink -/

def dlDedicatedMessageSegment := "DLDedicatedMessageSegment"
/-- Cause: an encoded RRC message, of this name, is ready to be sent. Fact: it is larger than the largest PDCP SDU of 38.323. -/
def infoReady (message : String) : Act := meetsInRrc "encoded RRC message to send" message
def infoTooLarge := fact "with an encoded RRC message larger than the maximum size of a PDCP SDU"
/-- The network cuts a downlink message in segments, sent in DLDedicatedMessageSegment, whenever its encoding exceeds the maximum size of a PDCP SDU. -/
abbrev infoCutsDownlink : Rule (RrcDeed [submission dlDedicatedMessageSegment]) where
  sources := [⟨"38.331", "5.7.6.1"⟩, ⟨"38.331", "5.7.6.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.after (infoReady x.cause.value) = true
  demands x := x.done = x.is infoTooLarge
  respected := siOn (infoReady rrcReconfiguration) (submitsRrc { name := dlDedicatedMessageSegment }) [infoTooLarge]
  broken := siOn (infoReady rrcReconfiguration) (submitsRrc { name := dlDedicatedMessageSegment }) [infoTooLarge] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoCutsDownlink.watch : Watch infoCutsDownlink where read := rrcDeeds [submission dlDedicatedMessageSegment]

/-- Facts: with the segment that it receives, the UE has all those of the message; they make an RRCReconfiguration, or an RRCResume. -/
def infoAllHere := fact "having all segments of the message with the DLDedicatedMessageSegment received"
def infoSegmentsOf (message : String) : Act := { verb := "receives the segments of", name := message }
def infoSegmentCases : List (Act × SiCase) :=
  [(storing "segment of rrc-MessageSegmentContainer", siAlways), (carriesOut "assembly of the message from the received segments", siAll [infoAllHere]), (actsAs "5.3.5.3", siAll [infoAllHere, infoSegmentsOf rrcReconfiguration]), (actsAs "5.3.13.4", siAll [infoAllHere, infoSegmentsOf rrcResume]),
   (discarding "stored segments of segmented RRC messages (5.7.6.3)", siAll [infoAllHere])]
/-- On DLDedicatedMessageSegment, the UE stores the segment of rrc-MessageSegmentContainer. Once it has all the segments of the message, and only then, it assembles the message, processes it, as 5.3.5.3 says for RRCReconfiguration and 5.3.13.4 for RRCResume, and discards the segments. -/
abbrev infoAssembles : Rule (RrcDeed (infoSegmentCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got dlDedicatedMessageSegment = true ∧ siInCases x infoSegmentCases
  demands x := x.done = siDue x infoSegmentCases
  respected := gets { name := dlDedicatedMessageSegment } (actsAs "5.3.13.4") [infoAllHere, infoSegmentsOf rrcResume]
  broken := gets { name := dlDedicatedMessageSegment } (actsAs "5.3.13.4") [infoSegmentsOf rrcResume]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAssembles.watch : Watch infoAssembles where read := rrcDeeds (infoSegmentCases.map (·.1))

/-! ## Segments in uplink -/

/-- Facts: the UE is capable of the segmentation of uplink RRC messages; the network has enabled it for this message: with rrc-SegAllowed or rrc-MaxCapaSegAllowed for UECapabilityInformation, with rrc-SegAllowedSRB4 or rrc-SegAllowedSRB5 for MeasurementReportAppLayer. -/
def infoCanSegment := supporting "segmentation of uplink RRC messages"
def infoSegEnabled (message : String) : Act := configuredWith "segmentation of uplink RRC messages" message
def measurementReportAppLayer := "MeasurementReportAppLayer"
def infoSegmentable := [ueCapabilityInformation, measurementReportAppLayer]
/-- A UE in RRC_CONNECTED that is capable of it cuts an uplink message in segments when its encoding is larger than the maximum size of a PDCP SDU and the network has enabled the segmentation for it, and in no other case. -/
abbrev infoCutsUplink : Rule (RrcDeed (infoSegmentable.map infoSegmentation)) where
  sources := [⟨"38.331", "5.7.7.1"⟩, ⟨"38.331", "5.7.7.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoReady x.deed.value
  demands x := x.done = (x.inState connectedState && x.is infoCanSegment && x.is infoTooLarge && x.is (infoSegEnabled x.deed.value))
  respected := siOn (infoReady measurementReportAppLayer) (infoSegmentation measurementReportAppLayer) [inRrc connectedState, infoCanSegment, infoTooLarge, infoSegEnabled measurementReportAppLayer]
  broken := siOn (infoReady measurementReportAppLayer) (infoSegmentation measurementReportAppLayer) [inRrc connectedState, infoCanSegment, infoTooLarge]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoCutsUplink.watch : Watch infoCutsUplink where read := rrcDeeds (infoSegmentable.map infoSegmentation)

/-- Fact: the encoded message takes at least `least` segments, each of at most the maximum size of a PDCP SDU, and the network allows at most `most`. -/
def infoSegmentKind := "message to cut in segments"
def infoSegmented (least most : Nat) : Act := measHolds infoSegmentKind "" [] [("least", least), ("most", most)]
def infoSegmentRight {l : List Act} (x : RrcDeed l) : Bool :=
  let held := measHeld x infoSegmentKind ""
  let least := (held.number "least").getD 0
  let place := x.earlier.countP fun a => a.name == ulDedicatedMessageSegment && a.verb == (submitsRrc {}).verb
  x.done && place < least && least ≤ (held.number "most").getD 0 && x.sent.number "segmentNumber" == some place && x.sent.number "segment in rrc-MessageSegmentContainer" == some place &&
  x.sent.get "rrc-MessageSegmentType" == some (if place + 1 == least then "lastSegment" else "notLastSegment")
/-- Cutting a message, the UE makes as few segments as the maximum size of a PDCP SDU allows, and no more than the network allows. It submits them as ULDedicatedMessageSegment messages in ascending order: segmentNumber is 0 in the first and one more in each of the following, rrc-MessageSegmentContainer has the segment of this number, and rrc-MessageSegmentType is lastSegment in the last one and notLastSegment in the others. -/
abbrev infoSegments : Rule (RrcDeed [submission ulDedicatedMessageSegment]) where
  sources := [⟨"38.331", "5.7.7.2"⟩, ⟨"38.331", "5.7.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoSegmentable.any (fun m => x.didEarlier (infoSegmentation m)) = true ∧ measHas x infoSegmentKind "" = true
  demands x := infoSegmentRight x = true
  respected := siAfterDeeds (siOn (infoReady ueCapabilityInformation) (submitsRrc { name := ulDedicatedMessageSegment, fields := [("rrc-MessageSegmentType", "notLastSegment")], numbers := [("segmentNumber", 0), ("segment in rrc-MessageSegmentContainer", 0)] }) [infoSegmented 2 16]) [infoSegmentation ueCapabilityInformation]
  broken := siAfterDeeds (siOn (infoReady ueCapabilityInformation) (submitsRrc { name := ulDedicatedMessageSegment, fields := [("rrc-MessageSegmentType", "lastSegment")], numbers := [("segmentNumber", 1), ("segment in rrc-MessageSegmentContainer", 1)] }) [infoSegmented 2 16]) [infoSegmentation ueCapabilityInformation]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSegments.watch : Watch infoSegments where read := rrcDeeds [submission ulDedicatedMessageSegment]

/-! ## The subjects -/

def infoNetworkSubject : Subject where
  title := "Information transfer and segments: the network"
  members := [⟨infoDownlink.watch⟩, ⟨infoSendsMrdc.watch⟩, ⟨infoCutsDownlink.watch⟩]
  scenario := FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [inRrc connectedState] ++ uponCause (infoNasToSend "7e00") [submitsRrc { name := dlInformationTransfer, fields := [(generalNasMessage, "7e00")] }] ++
    uponCause infoRecovering [submitsRrc { name := dlInformationTransferMrdc, fields := [(infoDcchNr, rrcRelease)] }] ++ uponCause (infoReady rrcResume) [] [submission dlDedicatedMessageSegment])
  together := Or.inr (by decide +kernel)
/-- A UE gets the time, sends a NAS message and learns that it may be lost; another, in recovery, is reconfigured by way of the SCG. -/
def infoTransferScenario : List Event := siCourse
  [siPlay (receivesRrc { name := dlInformationTransfer, fields := [(infoTime, present), (generalNasMessage, "7e")] }) [inRrc connectedState] infoDownlinkCases ++ knowing [infoHasOwnTime] ++ uponCause (siAcquired "SIB9" [(infoTime, present)]) [] [infoTellsTime] ++
   uponCause (infoNasToSend "7e01") [submitsRrc { name := ulInformationTransfer, fields := [(generalNasMessage, "7e01")] }] ++ siPlain (infoPdcpAgain "SRB2") [infoUnconfirmed "SRB2"] [infoMayBeLost],
   siPlay (receivesRrc { name := dlInformationTransferMrdc, fields := [(infoDcchNr, rrcReconfiguration)] }) [inRrc connectedState] infoHeldCases]
def infoTransferSubject : Subject where
  title := "Information transfer: the UE"
  members := [⟨infoObeysDownlink.watch⟩, ⟨infoIgnoresSib9.watch⟩, ⟨infoObeysMrdc.watch⟩, ⟨infoUplink.watch⟩, ⟨infoTellsLoss.watch⟩]
  scenario := infoTransferScenario
  together := Or.inr (by decide +kernel)

/-- A UE sends information of MR-DC and of E-UTRA, receives an RRCReconfiguration in two segments, and sends its capabilities in two. -/
def infoOthersScenario : List Event := siCourse
  [siPlain (infoMrdcToSend "NR") [inRrc connectedState] [submitsRrc { name := ulInformationTransferMrdc, fields := [("ul-DCCH-MessageNR", measurementReport)] }] ++ uponCause (infoIratToSend "UEAssistanceInformation") [submitsRrc { name := ulInformationTransferIrat, fields := [("ul-DCCH-MessageEUTRA", "UEAssistanceInformation")] }] ++
   siPlay (receivesRrc { name := dlDedicatedMessageSegment }) [infoAllHere, infoSegmentsOf rrcReconfiguration] infoSegmentCases,
   siPlain (infoReady ueCapabilityInformation) [inRrc connectedState, infoCanSegment, infoTooLarge, infoSegEnabled ueCapabilityInformation, infoSegmented 2 16]
   ([infoSegmentation ueCapabilityInformation] ++ [(0, "notLastSegment"), (1, "lastSegment")].map fun (n, t) => submitsRrc { name := ulDedicatedMessageSegment, fields := [("rrc-MessageSegmentType", t)], numbers := [("segmentNumber", n), ("segment in rrc-MessageSegmentContainer", n)] })]
def infoOthersSubject : Subject where
  title := "Messages in other messages and in segments"
  members := [⟨infoUplinkMrdc.watch⟩, ⟨infoUplinkIrat.watch⟩, ⟨infoAssembles.watch⟩, ⟨infoCutsUplink.watch⟩, ⟨infoSegments.watch⟩]
  scenario := infoOthersScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
