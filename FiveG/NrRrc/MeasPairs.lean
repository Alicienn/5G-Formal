import FiveG.NrRrc.MeasReportParts
import FiveG.NrRrc.MeasTiming
import FiveG.NrRrc.MeasNetwork

/-! Rules on measurements that never apply together, and situations where two of them do. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact expires)

/-- A report that these rules look at comes after the activation of AS security. -/
theorem measIsReport_secured {l : List Act} (x : RrcDeed l) (h : measIsReport x = true) : x.is asSecurityOn = true := by
  simp only [measIsReport, Bool.and_eq_true] at h; exact h.2
theorem generalReportsAfterSecurity_apart_measBeamsReported : Apart generalReportsAfterSecurity measBeamsReported := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportServing : Apart generalReportsAfterSecurity measReportServing := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportBest : Apart generalReportsAfterSecurity measReportBest := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportScgNr : Apart generalReportsAfterSecurity measReportScgNr := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportScgLte : Apart generalReportsAfterSecurity measReportScgLte := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportEntering : Apart generalReportsAfterSecurity measReportEntering := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportSftd : Apart generalReportsAfterSecurity measReportSftd := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportPlace : Apart generalReportsAfterSecurity measReportPlace := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportServingRelay : Apart generalReportsAfterSecurity measReportServingRelay := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportRssi : Apart generalReportsAfterSecurity measReportRssi := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportDelays : Apart generalReportsAfterSecurity measReportDelays := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportAltitude : Apart generalReportsAfterSecurity measReportAltitude := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportCli : Apart generalReportsAfterSecurity measReportCli := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportPools : Apart generalReportsAfterSecurity measReportPools := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportRxTx : Apart generalReportsAfterSecurity measReportRxTx := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportSent : Apart generalReportsAfterSecurity measReportSent := ⟨fun x h k => x.notBoth asSecurityOn k.2.1 h.2⟩
theorem measListJudged_parts {l : List Act} (x : RrcDeed l) (relay : Bool) (h : measListJudged x relay = true) :
    measIsReport x = true ∧ measTypeIn (measR x) ["eventTriggered", "periodical"] = true ∧ measOnRelay (measO x) = relay ∧ (measR x).says "measured" "NR sidelink" = false ∧ measOfEvent (measR x) measOwnEvents = false := by
  simp only [measListJudged, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.2, h.1.1.1.2⟩
theorem measCgiReport_parts {l : List Act} (x : RrcDeed l) (kind : Act) (h : measCgiReport x kind = true) :
    measIsReport x = true ∧ measTypeIn (measR x) ["reportCGI"] = true := by
  simp only [measCgiReport, Bool.and_eq_true] at h; exact ⟨h.1.1.1.1, h.1.1.1.2⟩
/-- A report configuration has one reportType. -/
theorem measTypes_apart (r : RrcMessage) (a b : List String) (d : a.any b.contains = false) (h : measTypeIn r a = true) (k : measTypeIn r b = true) : False := by
  simp only [measTypeIn, List.any_eq_true, beq_iff_eq] at h k
  obtain ⟨t, ht, e⟩ := h; obtain ⟨u, hu, f⟩ := k
  have : t = u := by rw [e] at f; exact Option.some.inj f
  subst this
  have : a.any b.contains = true := List.any_eq_true.2 ⟨t, ht, by simpa using hu⟩
  rw [d] at this; exact Bool.noConfusion this
theorem generalReportsAfterSecurity_apart_measReportNear : Apart generalReportsAfterSecurity measReportNear := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x (measListJudged_parts x _ k).1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportRelays : Apart generalReportsAfterSecurity measReportRelays := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x (measListJudged_parts x _ k).1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportCgiNr : Apart generalReportsAfterSecurity measReportCgiNr := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x (measCgiReport_parts x _ k).1) h.2⟩
theorem generalReportsAfterSecurity_apart_measReportCgiLte : Apart generalReportsAfterSecurity measReportCgiLte := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x (measCgiReport_parts x _ k).1) h.2⟩
theorem measReportCgiLte_apart_measReportNear : Apart measReportCgiLte measReportNear := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) ((measListJudged_parts x _ k).2.1)⟩
theorem measReportCgiLte_apart_measReportPools : Apart measReportCgiLte measReportPools := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) (k.2.2)⟩
theorem measReportCgiLte_apart_measReportRelays : Apart measReportCgiLte measReportRelays := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) ((measListJudged_parts x _ k).2.1)⟩
theorem measReportCgiLte_apart_measReportRxTx : Apart measReportCgiLte measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) (k.2.1)⟩
theorem measReportCgiNr_apart_measReportNear : Apart measReportCgiNr measReportNear := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) ((measListJudged_parts x _ k).2.1)⟩
theorem measReportCgiNr_apart_measReportPools : Apart measReportCgiNr measReportPools := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) (k.2.2)⟩
theorem measReportCgiNr_apart_measReportRelays : Apart measReportCgiNr measReportRelays := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) ((measListJudged_parts x _ k).2.1)⟩
theorem measReportCgiNr_apart_measReportRxTx : Apart measReportCgiNr measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measCgiReport_parts x _ h).2) (k.2.1)⟩
theorem measReportRelays_apart_measReportRxTx : Apart measReportRelays measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measListJudged_parts x _ h).2.1) (k.2.1)⟩
theorem measReportNear_apart_measReportRxTx : Apart measReportNear measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) ((measListJudged_parts x _ h).2.1) (k.2.1)⟩
theorem measReportPools_apart_measReportRxTx : Apart measReportPools measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) (h.2.2) (k.2.1)⟩
theorem measReportCgiLte_apart_measReportCgiNr : Apart measReportCgiLte measReportCgiNr := ⟨fun x h k => by
  have h : measCgiReport x measCgiEutra = true := h; have k : measCgiReport x measCgiNr = true := k
  simp only [measCgiReport, Bool.and_eq_true, Bool.or_eq_true] at h k
  have e : (measCgiEutra == measCgiNr) = false := by decide
  rcases h.1.2 with c | c
  · rw [e] at c; exact Bool.noConfusion c
  · exact x.notBoth measCgiNr k.1.1.2 c⟩
theorem measReportNear_apart_measReportRelays : Apart measReportNear measReportRelays := ⟨fun x h k => by
  have a := (measListJudged_parts x _ h).2.2.1; rw [(measListJudged_parts x _ k).2.2.1] at a; exact Bool.noConfusion a⟩
theorem measReportNear_apart_measReportPools : Apart measReportNear measReportPools := ⟨fun x h k => by
  have a := (measListJudged_parts x _ h).2.2.2.1; rw [k.2.1] at a; exact Bool.noConfusion a⟩
theorem measReportPools_apart_measReportRelays : Apart measReportPools measReportRelays := ⟨fun x h k => by
  have a := (measListJudged_parts x _ k).2.2.2.1; rw [h.2.1] at a; exact Bool.noConfusion a⟩

/-- A report with an uplink PDCP delay, besides what it is for: these further facts, and what the message has for them. -/
def measWithDelay (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed [submission measurementReport] :=
  siOn (measReportStarts "MCG 3") (submitsRrc { name := measurementReport, fields := [("measId", "3"), ("ul-PDCP-DelayValueResultList", "5"), ("ul-PDCP-DelayValueResultList of 5", "120")] ++ fields, numbers := numbers })
    ([asSecurityOn, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measHasDelay "ul-PDCP-DelayValueResultList" "5" "120"] ++ known)
def measReportDelays_with_measReportCgiLte : Agree measReportDelays measReportCgiLte := ⟨measWithDelay [measCgiEutra, measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi []] [], by decide +kernel⟩
def measReportDelays_with_measReportNear : Agree measReportDelays measReportNear :=
  ⟨measWithDelay [measReport "MCG 1" [("reportType", "periodical"), ("rsType", "ssb"), ("reportQuantityCell", "RSRP")] [("maxReportCells", 1)], measObject "MCG 2" [("measObject", "measObjectNR")], measThing "17" [("kind", measNear), ("pci", "17"), ("new", present)] [("ssb RSRP", 60)]]
    [(measNearList, "17")] [("RSRP of resultsSSB-Cell of 17", 60)], by decide +kernel⟩
def measReportDelays_with_measReportPools : Agree measReportDelays measReportPools := ⟨measWithDelay [measReport "MCG 1" [("measured", "NR sidelink"), ("reportType", "periodical")]] [], by decide +kernel⟩
def measReportDelays_with_measReportRelays : Agree measReportDelays measReportRelays := ⟨measWithDelay [measReport "MCG 1" [("reportType", "periodical")], measObject "MCG 2" [("measObject", "measObjectRelay")]] [], by decide +kernel⟩
def measReportDelays_with_measReportRxTx : Agree measReportDelays measReportRxTx :=
  ⟨siWithValues (measWithDelay [measReport "MCG 1" [("reportType", "rxTxPeriodical")]] [("measResultRxTxTimeDiff", "812")]) [("latest Rx-Tx time difference", "812")], by decide +kernel⟩

def measReportDelays_with_measReportCgiNr : Agree measReportDelays measReportCgiNr := ⟨measWithDelay [measCgiNr, measReport "MCG 1" [("reportType", "reportCGI")], measHasCgi []] [], by decide +kernel⟩
def measNetworkMay_with_measNetworkQuantities : Agree measNetworkMay measNetworkQuantities :=
  ⟨measGives [inConnected, measReport "MCG 1" [("trigger quantity", "RSRP"), ("reportQuantityCell", "RSRP")]] true [("asks for", "reports"), ("the report configuration", "MCG 1")], by decide +kernel⟩
theorem generalReportsAfterSecurity_apart_measReportOwn : Apart generalReportsAfterSecurity measReportOwn := ⟨fun x h k => x.notBoth asSecurityOn (measIsReport_secured x k.1) h.2⟩
theorem measReportOwn_apart_measReportNear : Apart measReportOwn measReportNear := ⟨fun x h k => by
  have a := (measListJudged_parts x _ k).2.2.2.2; rw [h.2.1] at a; exact Bool.noConfusion a⟩
theorem measReportOwn_apart_measReportRelays : Apart measReportOwn measReportRelays := ⟨fun x h k => by
  have a := (measListJudged_parts x _ k).2.2.2.2; rw [h.2.1] at a; exact Bool.noConfusion a⟩
theorem measReportOwn_apart_measReportPools : Apart measReportOwn measReportPools := ⟨fun x h k => by
  have a := h.2.2.2.1; rw [k.2.1] at a; exact Bool.noConfusion a⟩
theorem measReportOwn_apart_measReportRxTx : Apart measReportOwn measReportRxTx := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) h.2.2.1 k.2.1⟩
theorem measReportOwn_apart_measReportCgiNr : Apart measReportOwn measReportCgiNr := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) h.2.2.1 (measCgiReport_parts x _ k).2⟩
theorem measReportOwn_apart_measReportCgiLte : Apart measReportOwn measReportCgiLte := ⟨fun x h k => measTypes_apart (measR x) _ _ (by decide) h.2.2.1 (measCgiReport_parts x _ k).2⟩
def measReportDelays_with_measReportOwn : Agree measReportDelays measReportOwn :=
  ⟨measWithDelay [measReport "MCG 1" [("reportType", "eventTriggered"), ("eventId", "eventH1")] [("maxReportCells", 1)], measObject "MCG 2" [("measObject", "measObjectNR")]] [], by decide +kernel⟩

/-! ## What the network may do is never what it must not do -/

theorem measWrongly_parts {l : List Act} (x : RrcDeed l) (h : measWrongly x = false) :
    measLinksWrong x = false ∧ measConditionsWrong x = false ∧ measServingWrong x = false ∧ measFrequenciesWrong x = false ∧ measWindowsWrong x = false ∧ measCsiRsWrong x = false ∧ measFiltersWrong x = false ∧ measGroupsWrong x = false ∧ measOnceWrong x = false ∧ measWaysWrong x = false := by
  simpa only [measWrongly, Bool.or_eq_false_iff, and_assoc] using h
theorem measNetworkMay_apart_measNetworkLinks : Apart measNetworkMay measNetworkLinks := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkConditions : Apart measNetworkMay measNetworkConditions := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkServing : Apart measNetworkMay measNetworkServing := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkFrequencies : Apart measNetworkMay measNetworkFrequencies := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkWindows : Apart measNetworkMay measNetworkWindows := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkCsiRs : Apart measNetworkMay measNetworkCsiRs := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkFilters : Apart measNetworkMay measNetworkFilters := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkMcgOnly : Apart measNetworkMay measNetworkMcgOnly := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkOnce : Apart measNetworkMay measNetworkOnce := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkMay_apart_measNetworkWays : Apart measNetworkMay measNetworkWays := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.2.2; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkLinks : Apart measNetworkQuantities measNetworkLinks := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkConditions : Apart measNetworkQuantities measNetworkConditions := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkServing : Apart measNetworkQuantities measNetworkServing := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkFrequencies : Apart measNetworkQuantities measNetworkFrequencies := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkWindows : Apart measNetworkQuantities measNetworkWindows := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkCsiRs : Apart measNetworkQuantities measNetworkCsiRs := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkFilters : Apart measNetworkQuantities measNetworkFilters := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkMcgOnly : Apart measNetworkQuantities measNetworkMcgOnly := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkOnce : Apart measNetworkQuantities measNetworkOnce := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.2.1; rw [k.2] at a; exact Bool.noConfusion a⟩
theorem measNetworkQuantities_apart_measNetworkWays : Apart measNetworkQuantities measNetworkWays := ⟨fun x h k => by have a := (measWrongly_parts x h.2.2.1).2.2.2.2.2.2.2.2.2; rw [k.2] at a; exact Bool.noConfusion a⟩

/-! ## Causes that are not the same -/

theorem measCountsOne_apart_measCountsReports : Apart measCountsOne measCountsReports := ⟨fun x h k => by
  have c := h.1; have k := k.2.1
  simp only [measReportsNow, RrcDeed.after, Bool.and_eq_true, beq_iff_eq] at c
  have v := c.1.1.1; have n := c.1.1.2
  simp only [measReportStarts, meetsInRrc] at v n
  simp [measJudges, measOtherCause, measEvaluating, RrcDeed.after, FiveG.NrIdle.kind, v, n, measEvaluates, measFirst, measReady, measCgiOver, measScellActive, meetsInRrc, toldByLower, reconfOn, Nas.Act.of, expires] at k⟩
theorem measSmtcReselection_apart_measSmtcSetUp : Apart measSmtcReselection measSmtcSetUp := ⟨fun x h k => by
  have a := k.1; have b := h.1
  simp only [measHeeds, reconfHeeds, resumeHeeds, RrcDeed.got, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at a b
  rcases b with b | b <;> simp [b.2, rrcReconfiguration, rrcResume] at a⟩

end FiveG.NrRrc
