import FiveG.NrRrc.ReleaseSuspend
import FiveG.NrRrc.FailMcgInfo
import FiveG.NrRrc.InfoIdle
import FiveG.NrRrc.MeasEvents
import FiveG.NrRrc.SiAcquisition
import FiveG.NrRrc.ResumeInitiation

/-! What the phone reports or does by itself in smaller procedures of 38.331: the IAB Other Information (5.7.12), the relaxation of RLM and BFD (5.7.13), the UE Positioning Assistance Information (5.7.14), the pathloss reference for the TA validation (5.7.17), the satellite switch with resynchronization (5.7.19) and the SRS for positioning in a validity area (5.7.20). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

/-! ## IAB Other Information -/

/-- Cause: the IAB-MT uses the procedure for this, "request" or "report" of IP addresses. Fact: it has to ask for, or report, addresses or prefixes of this kind for this usage. A stored value, `infoIabKey`, is the number of addresses asked for, or the addresses or the prefix reported. -/
def infoIabUse (what : String) : Act := meetsInRrc "need for the IAB Other Information procedure" what
def infoIabKinds := ["IPv4 addresses", "IPv6 addresses", "IPv6 address prefixes"]
def infoIabUsages := ["all traffic", "F1-C traffic", "F1-U traffic", "non-F1 traffic"]
def infoIabHas (kind usage : String) : Act := { verb := "has to ask for, or to report,", name := kind, value := usage }
def infoIabKey (kind usage : String) : String := kind ++ " for " ++ usage
/-- The kind is asked for or reported for this usage; prefixes count only when there is no IPv6 address to ask for or to report. -/
def infoIabCounts (use kind usage : String) : SiCase := fun x =>
  x.cause == infoIabUse use && x.is (infoIabHas kind usage) && (kind != "IPv6 address prefixes" || infoIabUsages.all fun u => x.isNot (infoIabHas "IPv6 addresses" u))
/-- The lists of the message, with the name of the field of each usage, in the order of `infoIabUsages`. -/
def infoIabLists : List (String × String × String × List String) :=
  let asks := ["all-Traffic", "f1-C-Traffic", "f1-U-Traffic", "non-F1-Traffic"]
  let tells := ["all-Traffic-IAB-IP-Address", "f1-C-Traffic-IP-Address", "f1-U-Traffic-IP-Address", "non-F1-Traffic-IP-Address"]
  [("request", "IPv4 addresses", "iab-IPv4-AddressNumReq", asks), ("request", "IPv6 addresses", "iab-IPv6-AddressNumReq", asks), ("request", "IPv6 address prefixes", "iab-IPv6-AddressPrefixReq", asks),
   ("report", "IPv4 addresses", "iab-IPv4-AddressReport", tells), ("report", "IPv6 addresses", "iab-IPv6-AddressReport", tells), ("report", "IPv6 address prefixes", "iab-IPv6-PrefixReport", tells)]
def infoIabFields : List FailField := infoIabLists.flatMap fun (use, kind, list, fields) =>
  (fields.zip infoIabUsages).map fun (f, usage) => (resumeEntryOf f list, infoIabCounts use kind usage, if use == "request" && kind == "IPv6 address prefixes" then failSays "true" else failFrom (infoIabKey kind usage))
def infoIabCauses : List Act := ["request", "report"].map infoIabUse
/-- IABOtherInformation has, by usage, that is for all traffic, F1-C, F1-U or non-F1 traffic, what the IAB-MT asks for or reports, and nothing else. In a request: in iab-IPv4-AddressNumReq the number of IPv4 addresses; in iab-IPv6-AddressNumReq the number of IPv6 addresses, or, only if it asks for none, iab-IPv6-AddressPrefixReq set to true. In a report: the IPv4 addresses in iab-IPv4-AddressReport; the IPv6 addresses in iab-IPv6-AddressReport, or, only if it reports none, the IPv6 prefix in iab-IPv6-PrefixReport. -/
abbrev infoIabContent : Rule (RrcDeed [FiveG.NrIdle.kind (capCompiles { name := iabOtherInformation }), submission iabOtherInformation]) where
  sources := [⟨"38.331", "5.7.12.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoIabCauses.contains x.cause = true ∧ x.done = true
  demands x := failToldHolds x infoIabFields = true
  respected := siWithValues (siOn (infoIabUse "request") (submitsRrc { name := iabOtherInformation, fields := [("f1-C-Traffic of iab-IPv4-AddressNumReq", "2")] }) [iabMt, infoIabHas "IPv4 addresses" "F1-C traffic"]) [(infoIabKey "IPv4 addresses" "F1-C traffic", "2")]
  broken := siOn (infoIabUse "request") (submitsRrc { name := iabOtherInformation, fields := [("all-Traffic of iab-IPv6-AddressPrefixReq", "true")] }) [iabMt, infoIabHas "IPv6 addresses" "all traffic", infoIabHas "IPv6 address prefixes" "all traffic"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoIabContent.watch : Watch infoIabContent where read := rrcDeeds [FiveG.NrIdle.kind (capCompiles { name := iabOtherInformation }), submission iabOtherInformation]

/-- Fact: the procedure is towards the IAB-donor-CU in the SN. -/
def infoIabToSn := fact "with the IAB Other Information procedure towards the IAB-donor-CU in the SN"
def infoIabBySn : SiCase := fun x => reconfInEnDc x || (reconfInNrDc x && x.is infoIabToSn)
def infoIabVia (way : String) : Act := { verb := "submits IABOtherInformation via", name := way }
def infoIabWayCases : List (Act × SiCase) :=
  [(infoIabVia "SRB3", fun x => x.is iabMt && infoIabBySn x && failHasSrb3 x), (infoIabVia "the E-UTRA MCG, in a ULInformationTransferMRDC of 36.331", fun x => x.is iabMt && infoIabBySn x && !failHasSrb3 x && reconfInEnDc x),
   (infoIabVia "the NR MCG, in a ULInformationTransferMRDC", fun x => x.is iabMt && infoIabBySn x && !failHasSrb3 x && !reconfInEnDc x), (submission iabOtherInformation, fun x => x.is iabMt && (!infoIabBySn x || failHasSrb3 x))]
/-- To ask the IAB-donor-CU for IP addresses, or to tell it those of the collocated IAB-DU, an IAB-MT, and no other UE, sends IABOtherInformation, by one way. In (NG)EN-DC, and in NR-DC when the procedure is towards the IAB-donor-CU in the SN: via SRB3 if it is configured; otherwise inside a ULInformationTransferMRDC, by the E-UTRA MCG as 36.331 says in (NG)EN-DC, by the NR MCG as 5.7.2a.3 says in NR-DC. In the other cases it submits the message to lower layers. -/
abbrev infoIabWay : Rule (RrcDeed (infoIabWayCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.12.1"⟩, ⟨"38.331", "5.7.12.2"⟩, ⟨"38.331", "5.7.12.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoIabCauses.contains x.cause = true ∧ siInCases x infoIabWayCases
  demands x := x.done = siDue x infoIabWayCases
  respected := siOn (infoIabUse "report") (infoIabVia "SRB3") [iabMt, generalNrScgOfLte, established "SRB3"]
  broken := siOn (infoIabUse "report") (infoIabVia "SRB3") [iabMt, generalNrScg, established "SRB3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoIabWay.watch : Watch infoIabWay where read := rrcDeeds (infoIabWayCases.map (·.1))

/-! ## The relaxation of RLM and BFD -/

/-- Facts, each about a serving cell, "RLM" or "BFD" being the function: the criterion of low mobility is configured; that of good serving cell quality is configured for the function; each of them is met. The short DRX cycle is at most 80 ms and the long one is longer than 80 ms. -/
def infoLowMobility := configuredWith "lowMobilityEvaluationConnected"
def infoGoodCell (function : String) : Act := configuredWith ("goodServingCellEvaluation" ++ function)
def infoMeetsLow := fact "meeting the relaxed measurement criterion for low mobility"
def infoMeetsGood (function : String) : Act := { verb := "meets the relaxed measurement criterion for good serving cell quality for", name := function }
def infoMixedDrx := fact "with a short DRX cycle of at most 80 ms and a long DRX cycle of more than 80 ms"
def infoRelaxes (function : String) : Act := carriesOut ("relaxed measurements, as 38.133 says, for " ++ function)
def infoRelaxKinds : List Act := ["RLM", "BFD"].map infoRelaxes
/-- The relaxation is allowed for the function of the deed. -/
def infoMayRelaxNow {l : List Act} (x : RrcDeed l) : Bool := ["RLM", "BFD"].any fun f =>
  FiveG.NrIdle.kind x.deed == infoRelaxes f && x.is (reconfOn (infoGoodCell f) (reconfItem x)) && x.is (reconfOn (infoMeetsGood f) (reconfItem x)) && (x.isNot (reconfOn infoLowMobility (reconfItem x)) || x.is (reconfOn infoMeetsLow (reconfItem x)))
/-- The UE may relax RLM, or BFD, by the requirements of 38.133, where the criterion of good serving cell quality is configured for it and met, and, if the criterion of low mobility is configured too, when both are met. With a short DRX cycle of at most 80 ms and a long one of more than 80 ms, this permission includes the time while drx-ShortCycleTimer runs; the text does not say that it ends with this time. -/
abbrev infoMayRelax : Rule (RrcDeed infoRelaxKinds) where
  sources := [⟨"38.331", "5.7.13.0"⟩]
  strength := .may
  actors := ["UE"]
  applies x := infoMayRelaxNow x = true
  demands x := x.done = true
  respected := siOn (meetsInRrc "measurement occasion") (reconfOn (infoRelaxes "RLM") "PCell") [reconfOn (infoGoodCell "RLM") "PCell", reconfOn (infoMeetsGood "RLM") "PCell"]
  broken := siOn (meetsInRrc "measurement occasion") (reconfOn (infoRelaxes "RLM") "PCell") [reconfOn (infoGoodCell "RLM") "PCell", reconfOn (infoMeetsGood "RLM") "PCell"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoMayRelax.watch : Watch infoMayRelax where read := rrcDeeds infoRelaxKinds

/-- Where these criteria are not configured so, or not met, the UE does not relax them. -/
abbrev infoRelaxesOnlyThen : Rule (RrcDeed infoRelaxKinds) where
  sources := [⟨"38.331", "5.7.13.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoMayRelaxNow x = false
  demands x := x.done = false
  respected := siOn (meetsInRrc "measurement occasion") (reconfOn (infoRelaxes "BFD") "PCell") [reconfOn (infoGoodCell "RLM") "PCell", reconfOn (infoMeetsGood "RLM") "PCell"] false
  broken := siOn (meetsInRrc "measurement occasion") (reconfOn (infoRelaxes "RLM") "PCell") [reconfOn (infoGoodCell "RLM") "PCell", reconfOn (infoMeetsGood "RLM") "PCell", reconfOn infoLowMobility "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoRelaxesOnlyThen.watch : Watch infoRelaxesOnlyThen where read := rrcDeeds infoRelaxKinds

theorem infoMayRelax_apart_infoRelaxesOnlyThen : Apart infoMayRelax infoRelaxesOnlyThen := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k)⟩
def infoTellsRelaxation := initiates "5.7.4" "change of the relaxation state of RLM or BFD"
/-- With these DRX cycles, the UE does not report a change of its relaxation state that comes from the start or the stop of drx-ShortCycleTimer. -/
abbrev infoSilentOnDrx : Rule (RrcDeed [infoTellsRelaxation]) where
  sources := [⟨"38.331", "5.7.13.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = starts "drx-ShortCycleTimer" ∨ x.cause = stops "drx-ShortCycleTimer") ∧ x.is infoMixedDrx = true
  demands x := x.done = false
  respected := siOn (stops "drx-ShortCycleTimer") infoTellsRelaxation [infoMixedDrx] false
  broken := siOn (stops "drx-ShortCycleTimer") infoTellsRelaxation [infoMixedDrx]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSilentOnDrx.watch : Watch infoSilentOnDrx where read := rrcDeeds [infoTellsRelaxation]

/-- Cause: the UE evaluates this criterion on a cell. The terms, in hundredths of a dB, are facts of the turn. -/
def infoLowName := "criterion of low mobility"
def infoGoodNames := ["good serving cell quality for RLM", "good serving cell quality for BFD"]
def infoWeighs (criterion : String) : Act := meetsInRrc "evaluation of a relaxed measurement criterion" criterion
def infoCriterion := considering "the relaxed measurement criterion" "fulfilled"
def infoTerm {l : List Act} (x : RrcDeed l) (name : String) : Int := (measTermOf x name).getD 0
/-- The criterion of low mobility is fulfilled when SS-RSRPRef less SS-RSRP is below SSearchDeltaP-Connected, both being L3 RSRP of the SpCell on SSB. The one of good serving cell quality is fulfilled, for RLM or for BFD, when the downlink quality on the configured RLM-RS, or BFD-RS, is better than Qin of 38.133 plus X, the offset of goodServingCellEvaluationRLM, or BFD, for this cell. Otherwise it is not. -/
abbrev infoCriteria : Rule (RrcDeed [infoCriterion]) where
  sources := [⟨"38.331", "5.7.13.1"⟩, ⟨"38.331", "5.7.13.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (infoLowName :: infoGoodNames).any (fun c => x.cause == infoWeighs c) = true
  demands x := x.done = if x.cause == infoWeighs infoLowName then decide (infoTerm x "SS-RSRPRef" - infoTerm x "SS-RSRP" < infoTerm x "SSearchDeltaP-Connected") else decide (infoTerm x "Qin" + infoTerm x "X" < infoTerm x "downlink quality")
  respected := siOn (infoWeighs infoLowName) infoCriterion [measTerm "SS-RSRPRef" (-9000), measTerm "SS-RSRP" (-9200), measTerm "SSearchDeltaP-Connected" 300]
  broken := siOn (infoWeighs infoLowName) infoCriterion [measTerm "SS-RSRPRef" (-9000), measTerm "SS-RSRP" (-9300), measTerm "SSearchDeltaP-Connected" 300]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoCriteria.watch : Watch infoCriteria where read := rrcDeeds [infoCriterion]

/-- Causes: what makes the UE set the reference, or look whether to set it. The first needs nothing more, the next two need the low mobility criterion configured. -/
def infoRefConfigured := meetsInRrc "low mobility criterion configuration received"
def infoRefAccess := meetsInRrc "random access of the cell group completed after a reconfigurationWithSync in its spCellConfig"
def infoRefRachLess := toldByLower "RACH-less handover or LTM cell switch completed for the cell group"
def infoRefMeasured := meetsInRrc "new L3 RSRP of the SpCell based on SSB"
def infoRefLate := meetsInRrc "relaxed measurement criterion for low mobility not met for TSearchDeltaP-Connected"
def infoSetsRef := setsValue "SS-RSRPRef" "current SS-RSRP of the SpCell"
def infoRefDue : SiCase := fun x => [infoRefConfigured, infoRefLate].contains x.cause || ([infoRefAccess, infoRefRachLess].contains x.cause && x.is infoLowMobility) || (x.cause == infoRefMeasured && decide (0 < infoTerm x "SS-RSRP" - infoTerm x "SS-RSRPRef"))
/-- The UE sets SS-RSRPRef to the current SS-RSRP of the SpCell when it receives the configuration of the criterion of low mobility; while this is configured, when the random access of the cell group is completed after a reconfigurationWithSync in its spCellConfig, and when lower layers indicate that a RACH-less handover or an LTM cell switch is completed for it; when SS-RSRP exceeds SS-RSRPRef; and when the criterion has not been met for TSearchDeltaP-Connected. It does not when SS-RSRP does not exceed it, nor on these completions without the configuration. -/
abbrev infoReference : Rule (RrcDeed ([(infoSetsRef, infoRefDue)].map (·.1))) where
  sources := [⟨"38.331", "5.7.13.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := [infoRefConfigured, infoRefAccess, infoRefRachLess, infoRefMeasured, infoRefLate].contains x.cause = true ∧ siInCases x [(infoSetsRef, infoRefDue)]
  demands x := x.done = siDue x [(infoSetsRef, infoRefDue)]
  respected := siOn infoRefMeasured infoSetsRef [measTerm "SS-RSRPRef" (-9000), measTerm "SS-RSRP" (-8900)]
  broken := siOn infoRefMeasured infoSetsRef [measTerm "SS-RSRPRef" (-9000), measTerm "SS-RSRP" (-9100)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoReference.watch : Watch infoReference where read := rrcDeeds ([(infoSetsRef, infoRefDue)].map (·.1))

/-! ## UE Positioning Assistance Information -/

def uePositioningAssistanceInfo := "UEPositioningAssistanceInfo"
def infoTegSupport := supporting "association between SRS resources for positioning and the UE Tx TEG ID"
/-- Fact: ue-TxTEG-RequestUL-TDOA-Config of RRCReconfiguration is configured with this, "periodicReporting" or "oneShot". Others: the procedure goes on; the message of a oneShot configuration was sent. Causes: an association changes; a configured period ends; there is an occasion to start. -/
def infoTegWith (kind : String) : Act := configuredWith "ue-TxTEG-RequestUL-TDOA-Config" kind
def infoTegOn := fact "with the UE Positioning Assistance Information procedure initiated"
def infoTegSent := fact "having sent the UEPositioningAssistanceInfo of its oneShot configuration"
def infoTegReady := meetsInRrc "configuration to provide the association of SRS resources and UE Tx TEG IDs"
def infoTegChange := meetsInRrc "change of the association of SRS resources and a UE Tx TEG ID"
def infoTegPeriod := meetsInRrc "expiry of a configured period of ue-TxTEG-RequestUL-TDOA-Config"
def infoTegStarts := initiates "5.7.14"
def infoTegAble : SiCase := fun x => x.cause == infoTegReady && x.inState connectedState && x.is infoTegSupport
/-- A UE in RRC_CONNECTED that can provide the association between its SRS resources for positioning and its UE Tx TEG IDs may start the UE Positioning Assistance Information when it is configured to provide it. -/
abbrev infoTegMay : Rule (RrcDeed [infoTegStarts]) where
  sources := [⟨"38.331", "5.7.14.1"⟩, ⟨"38.331", "5.7.14.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := infoTegAble (x.retag []) = true
  demands x := x.done = true
  respected := siOn infoTegReady infoTegStarts [inRrc connectedState, infoTegSupport]
  broken := siOn infoTegReady infoTegStarts [inRrc connectedState, infoTegSupport] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTegMay.watch : Watch infoTegMay where read := rrcDeeds [infoTegStarts]

/-- It starts it in no other state, and not without this capability. -/
abbrev infoTegOnly : Rule (RrcDeed [infoTegStarts]) where
  sources := [⟨"38.331", "5.7.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := infoTegAble (x.retag []) = false
  demands x := x.done = false
  respected := siOn infoTegReady infoTegStarts [inRrc connectedState] false
  broken := siOn infoTegReady infoTegStarts [inRrc inactiveState, infoTegSupport]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTegOnly.watch : Watch infoTegOnly where read := rrcDeeds [infoTegStarts]

theorem infoTegMay_apart_infoTegOnly : Apart infoTegMay infoTegOnly := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k)⟩
def infoTegGoes : SiCase := fun x => x.is infoTegOn || x.didEarlier infoTegStarts
def infoTegPeriodic : SiCase := fun x => infoTegGoes x && x.is (infoTegWith "periodicReporting")
def infoTegOnce : SiCase := fun x => infoTegGoes x && x.isNot (infoTegWith "periodicReporting") && x.is (infoTegWith "oneShot") && x.cause == infoTegReady && x.isNot infoTegSent
def infoTegCases : List (Act × SiCase) :=
  [(storing "ue-TxTEG-Association of each ue-TxTEG-ID, with nr-TimeStamp", fun x => infoTegPeriodic x && x.cause == infoTegChange), (carriesOut "identification of the ue-TxTEG-Association of each ue-TxTEG-ID, with nr-TimeStamp", infoTegOnce), (submission uePositioningAssistanceInfo, fun x => (infoTegPeriodic x && x.cause == infoTegPeriod) || infoTegOnce x)]
/-- Once the procedure is started, with periodicReporting the UE stores each change of association, for each ue-TxTEG-ID with nr-TimeStamp, and submits UEPositioningAssistanceInfo to lower layers whenever a configured period ends. With oneShot instead, it identifies the association for each ue-TxTEG-ID with nr-TimeStamp, and submits the message once, and not again. -/
abbrev infoTegSends : Rule (RrcDeed (infoTegCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.14.1"⟩, ⟨"38.331", "5.7.14.2"⟩, ⟨"38.331", "5.7.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := [infoTegReady, infoTegChange, infoTegPeriod].contains x.cause = true ∧ siInCases x infoTegCases
  demands x := x.done = siDue x infoTegCases
  respected := siOn infoTegPeriod (submitsNamed uePositioningAssistanceInfo) [infoTegOn, infoTegWith "periodicReporting"]
  broken := siOn infoTegReady (submitsNamed uePositioningAssistanceInfo) [infoTegOn, infoTegWith "oneShot", infoTegSent]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTegSends.watch : Watch infoTegSends where read := rrcDeeds (infoTegCases.map (·.1))

/-- The message has the associations in ue-TxTEG-AssociationList. -/
abbrev infoTegList : Rule (RrcDeed [submission uePositioningAssistanceInfo]) where
  sources := [⟨"38.331", "5.7.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.sent.has "ue-TxTEG-AssociationList" = true
  respected := siOn infoTegPeriod (submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-AssociationList", present)] })
  broken := siOn infoTegPeriod (submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-TimingErrorMarginValue", "2")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTegList.watch : Watch infoTegList where read := rrcDeeds [submission uePositioningAssistanceInfo]

/-- It may also have one ue-TxTEG-TimingErrorMarginValue. -/
abbrev infoTegMargin : Rule (RrcDeed [submission uePositioningAssistanceInfo]) where
  sources := [⟨"38.331", "5.7.14.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.sent.has "ue-TxTEG-TimingErrorMarginValue" = true
  demands x := x.done = true ∧ (x.sent.all "ue-TxTEG-TimingErrorMarginValue").length = 1
  respected := siOn infoTegPeriod (submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-AssociationList", present), ("ue-TxTEG-TimingErrorMarginValue", "2")] })
  broken := siOn infoTegPeriod (submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-TimingErrorMarginValue", "2"), ("ue-TxTEG-TimingErrorMarginValue", "3")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoTegMargin.watch : Watch infoTegMargin where read := rrcDeeds [submission uePositioningAssistanceInfo]

def infoTegList_with_infoTegMargin : Agree infoTegList infoTegMargin := ⟨siOn infoTegPeriod (submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-AssociationList", present), ("ue-TxTEG-TimingErrorMarginValue", "2")] }), by decide +kernel⟩

/-! ## The pathloss reference -/

/-- Cause: lower layers ask for the reference, for SRS for positioning or for CG-SDT. Fact: the highest beam measurement quantity value is above absThreshSS-BlocksConsolidation. -/
def infoPathloss (for_ : String) : Act := toldByLower "request for the pathloss reference for the TA validation in RRC_INACTIVE" for_
def infoBeamAbove := fact "with its highest beam value above absThreshSS-BlocksConsolidation"
def infoBeamNumber := "nrofSS-BlocksToAverage"
def infoPathlossIs (value : String) : Act := setsValue "downlink pathloss reference RSRP for the TA validation" value
def infoAverages : SiCase := siAll [configuredWith infoBeamNumber, configuredWith infoThreshold, infoBeamAbove]
def infoPathlossCases : List (Act × SiCase) :=
  [(siAcquires "SIB2", siNone [siHolds "SIB2"]), (infoPathlossIs "highest beam measurement quantity value", fun x => !infoAverages x), (infoPathlossIs "linear average of the power values of the highest beam values above absThreshSS-BlocksConsolidation, nrofSS-BlocksToAverage at most", infoAverages)]
/-- When lower layers ask, in RRC_INACTIVE, for the pathloss reference for the TA validation, for SRS for positioning or for CG-SDT, the UE acquires SIB2 if its stored version is not valid. The reference is the linear average of the power values of the highest beam measurement quantity values above absThreshSS-BlocksConsolidation, nrofSS-BlocksToAverage at most, if both parameters are there and the highest value is above this threshold; otherwise it is the highest beam value. The values are those of 38.215. -/
abbrev infoPathlossReference : Rule (RrcDeed (infoPathlossCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (infoPathloss x.cause.value) = true ∧ x.inState inactiveState = true ∧ siInCases x infoPathlossCases
  demands x := x.done = siDue x infoPathlossCases
  respected := siOn (infoPathloss "CG-SDT") (infoPathlossIs "highest beam measurement quantity value") [inRrc inactiveState, configuredWith infoBeamNumber]
  broken := siOn (infoPathloss "CG-SDT") (infoPathlossIs "highest beam measurement quantity value") [inRrc inactiveState, configuredWith infoBeamNumber, configuredWith infoThreshold, infoBeamAbove]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoPathlossReference.watch : Watch infoPathlossReference where read := rrcDeeds (infoPathlossCases.map (·.1))

/-! ## The satellite switch with resynchronization -/

def infoSatField := "SatSwitchWithReSync"
def infoHardSwitch := supporting "hard satellite switch with resynchronization"
def infoSoftSwitch := supporting "soft satellite switch with resynchronization"
def infoSatSwitch := initiates "5.7.19"
/-- On a SIB19 with SatSwitchWithReSync and t-Service, a UE in RRC_CONNECTED that is capable of the hard satellite switch with resynchronization starts this procedure; on another SIB19, in another state or without this capability it does not. -/
abbrev infoSatStarts : Rule (RrcDeed [infoSatSwitch]) where
  sources := [⟨"38.331", "5.7.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "SIB19" = true
  demands x := x.done = (x.message.has infoSatField && x.message.has "t-Service" && x.inState connectedState && x.is infoHardSwitch)
  respected := siOn (siAcquired "SIB19" [(infoSatField, present), ("t-Service", "90")]) infoSatSwitch [inRrc connectedState, infoHardSwitch]
  broken := siOn (siAcquired "SIB19" [(infoSatField, present)]) infoSatSwitch [inRrc connectedState, infoHardSwitch]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSatStarts.watch : Watch infoSatStarts where read := rrcDeeds [infoSatSwitch]

/-- Causes: the time of this field of SIB19 is reached, "t-ServiceStart" or "t-Service". Facts: the procedure goes on; the UE is already synchronized to the DL of the SpCell of the new satellite. -/
def infoSatTime (field : String) : Act := meetsInRrc "time indicated in SIB19" field
def infoSatOn := fact "with the satellite switch with resynchronization initiated"
def infoSatSynced := fact "synchronized to the downlink of the SpCell of the satellite of SatSwitchWithReSync"
def infoSatEarly := carriesOut "start of the acquisition of DL synchronization with the SpCell of the satellite of SatSwitchWithReSync, as 38.133 says"
def infoSatLate : SiCase := fun x => x.is infoSatOn && x.cause == infoSatTime "t-Service"
def infoSatCases : List (Act × SiCase) :=
  [(infoSatEarly, fun x => x.is infoSatOn && x.cause == infoSatTime "t-ServiceStart" && x.is infoSoftSwitch), (stops t430, fun x => infoSatLate x && x.runs t430), (tellsLower "loss of UL synchronisation due to the satellite switch with resynchronization", infoSatLate),
   (carriesOut "synchronization to the downlink of the SpCell of the satellite of SatSwitchWithReSync", fun x => infoSatLate x && x.isNot infoSatSynced), (starts t430, infoSatLate), (setsValue t430 "ntn-UlSyncValidityDuration, from the subframe of epochTime, of ntn-Config in SatSwitchWithReSync", infoSatLate)]
/-- In this procedure, a UE that also supports the soft switch starts to acquire the DL synchronization with the SpCell of the new satellite between the times of t-ServiceStart, if SIB19 has it, and of t-Service; here that is said at the first of them. At the time of t-Service, the UE stops T430 if it runs, tells lower layers that the UL synchronisation is lost because of the switch, synchronizes to the DL of the SpCell of the satellite of SatSwitchWithReSync if it has not done so before, and starts T430 with ntn-UlSyncValidityDuration, from the subframe of epochTime, of the ntn-Config there. Outside this procedure the two times make it do none of this. -/
abbrev infoSatSwitches : Rule (RrcDeed (infoSatCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.cause = infoSatTime "t-Service" ∨ x.cause = infoSatTime "t-ServiceStart") ∧ siInCases x infoSatCases
  demands x := x.done = siDue x infoSatCases
  respected := siOn (infoSatTime "t-Service") (starts t430) [infoSatOn]
  broken := siOn (infoSatTime "t-ServiceStart") infoSatEarly [infoSatOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSatSwitches.watch : Watch infoSatSwitches where read := rrcDeeds (infoSatCases.map (·.1))

/-- When it then obtains the UL synchronisation, it tells lower layers. -/
abbrev infoSatObtained : Rule (RrcDeed [siUplinkBack]) where
  sources := [⟨"38.331", "5.7.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siUplinkObtained = true ∧ x.is infoSatOn = true
  demands x := x.done = true
  respected := siOn siUplinkObtained siUplinkBack [infoSatOn]
  broken := siOn siUplinkObtained siUplinkBack [infoSatOn] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSatObtained.watch : Watch infoSatObtained where read := rrcDeeds [siUplinkBack]

def infoSatObtained_with_siRegainsUplink : Agree infoSatObtained siRegainsUplink := ⟨siOn siUplinkObtained siUplinkBack [inRrc connectedState, siUplinkWasLost, siSib19Since, infoSatOn], by decide +kernel⟩

/-! ## SRS for positioning in a validity area -/

/-- Facts: the UE sent an RRCResumeRequest with the resumeCause srs-PosConfigOrActivationReq, which the RRCRelease answers; the cell where it camps is in an srs-PosConfigValidityArea of the list. -/
def infoSrsAsked := fact "having sent an RRCResumeRequest with the resumeCause srs-PosConfigOrActivationReq"
def infoSrsArea := fact "camped on a cell of an srs-PosConfigValidityArea of srs-PosRRC-InactiveValidityAreaPreConfigList"
def infoSrsCase : SiCase := siAll [configuredWith releaseSrsPreList, infoSrsAsked, infoSrsArea]
/-- On an RRCRelease that answers an RRCResumeRequest with the resumeCause srs-PosConfigOrActivationReq, a UE configured with srs-PosRRC-InactiveValidityAreaPreConfigList that camps on a cell of one of its areas applies the SRS for positioning preconfigured there for this area, and has lower layers start the transmission. Without one of these conditions, this release does not make it do so. -/
abbrev infoSrsInArea : Rule (RrcDeed ([(applying "preconfigured SRS for positioning of the area of the cell", infoSrsCase), (asksLower "initiate the transmission of SRS for positioning", infoSrsCase)].map (·.1))) where
  sources := [⟨"38.331", "5.7.20"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcRelease = true ∧ siInCases x [(applying "preconfigured SRS for positioning of the area of the cell", infoSrsCase), (asksLower "initiate the transmission of SRS for positioning", infoSrsCase)]
  demands x := x.done = siDue x [(applying "preconfigured SRS for positioning of the area of the cell", infoSrsCase), (asksLower "initiate the transmission of SRS for positioning", infoSrsCase)]
  respected := siOn (receivesRrc { name := rrcRelease }) (asksLower "initiate the transmission of SRS for positioning") [configuredWith releaseSrsPreList, infoSrsAsked, infoSrsArea]
  broken := siOn (receivesRrc { name := rrcRelease }) (asksLower "initiate the transmission of SRS for positioning") [configuredWith releaseSrsPreList, infoSrsAsked]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoSrsInArea.watch : Watch infoSrsInArea where read := rrcDeeds ([(applying "preconfigured SRS for positioning of the area of the cell", infoSrsCase), (asksLower "initiate the transmission of SRS for positioning", infoSrsCase)].map (·.1))

/-! ## The subjects -/

/-- An IAB-MT asks for two IPv4 addresses, and reports an IPv6 prefix via SRB3. -/
def infoIabScenario : List Event := siCourse
  [siPlain (infoIabUse "request") [inRrc connectedState, iabMt, infoIabHas "IPv4 addresses" "F1-C traffic"] [submitsRrc { name := iabOtherInformation, fields := [("f1-C-Traffic of iab-IPv4-AddressNumReq", "2")] }] [infoIabVia "SRB3"] [(infoIabKey "IPv4 addresses" "F1-C traffic", "2")],
   siPlain (infoIabUse "report") [inRrc connectedState, iabMt, generalNrScgOfLte, established "SRB3", infoIabHas "IPv6 address prefixes" "all traffic"] [infoIabVia "SRB3", submitsRrc { name := iabOtherInformation, fields := [("all-Traffic-IAB-IP-Address of iab-IPv6-PrefixReport", "2001:db8::")] }] [] [(infoIabKey "IPv6 address prefixes" "all traffic", "2001:db8::")]]
def infoIabSubject : Subject where
  title := "IAB Other Information"
  members := [⟨infoIabContent.watch⟩, ⟨infoIabWay.watch⟩]
  scenario := infoIabScenario
  together := Or.inr (by decide +kernel)

/-- A UE is configured with the criteria, meets both and relaxes RLM. -/
def infoRelaxationScenario : List Event := siCourse
  [siPlain infoRefConfigured [inRrc connectedState, infoLowMobility, reconfOn infoLowMobility "PCell", reconfOn (infoGoodCell "RLM") "PCell", infoMixedDrx] [infoSetsRef] ++ siPlain (infoWeighs infoLowName) [measTerm "SS-RSRPRef" (-9000), measTerm "SS-RSRP" (-9100), measTerm "SSearchDeltaP-Connected" 300] [infoCriterion] ++
   siPlain (starts "drx-ShortCycleTimer") [reconfOn infoMeetsLow "PCell", reconfOn (infoMeetsGood "RLM") "PCell", timerRuns "drx-ShortCycleTimer"] [reconfOn (infoRelaxes "RLM") "PCell"] [reconfOn (infoRelaxes "BFD") "PCell", infoTellsRelaxation]]
def infoRelaxationSubject : Subject where
  title := "Relaxation of RLM and BFD"
  members := [⟨infoMayRelax.watch⟩, ⟨infoRelaxesOnlyThen.watch⟩, ⟨infoSilentOnDrx.watch⟩, ⟨infoCriteria.watch⟩, ⟨infoReference.watch⟩]
  scenario := infoRelaxationScenario
  together := Or.inr (by decide +kernel)

/-- A UE reports its TEG associations; one in RRC_INACTIVE derives a pathloss reference, then gets its SRS for positioning; one switches satellite. -/
def infoSmallScenario : List Event := siCourse
  [siPlain infoTegReady [inRrc connectedState, infoTegSupport, infoTegWith "periodicReporting"] [infoTegStarts] ++ siPlain infoTegPeriod [infoTegOn] [submitsRrc { name := uePositioningAssistanceInfo, fields := [("ue-TxTEG-AssociationList", present), ("ue-TxTEG-TimingErrorMarginValue", "2")] }],
   siPlay (infoPathloss "CG-SDT") [inRrc inactiveState, configuredWith releaseSrsPreList, infoSrsAsked, infoSrsArea] infoPathlossCases ++ siPlain infoTegReady [] [] [infoTegStarts] ++ siPlain (receivesRrc { name := rrcRelease }) [] [applying "preconfigured SRS for positioning of the area of the cell", asksLower "initiate the transmission of SRS for positioning"],
   siPlain (siAcquired "SIB19" [(infoSatField, present), ("t-Service", "90")]) [inRrc connectedState, infoHardSwitch] [infoSatSwitch] ++ siPlay (infoSatTime "t-Service") [infoSatOn] infoSatCases ++ uponCause siUplinkObtained [siUplinkBack]]
def infoSmallSubject : Subject where
  title := "Positioning assistance, pathloss reference, satellite switch and SRS in an area"
  members := [⟨infoTegMay.watch⟩, ⟨infoTegOnly.watch⟩, ⟨infoTegSends.watch⟩, ⟨infoTegList.watch⟩, ⟨infoTegMargin.watch⟩, ⟨infoPathlossReference.watch⟩, ⟨infoSatStarts.watch⟩, ⟨infoSatSwitches.watch⟩, ⟨infoSatObtained.watch⟩, ⟨infoSrsInArea.watch⟩]
  scenario := infoSmallScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
