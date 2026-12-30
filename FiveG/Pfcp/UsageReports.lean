import FiveG.Pfcp.RuleReading

/-! What a UP function measures and reports by the Usage Reporting Rules: limits and quotas, metering of time, the content and numbering of usage reports, what it goes on with after a report, reports that do not fit in a response, the end of a session, credit pools and redundant transmission (29.244 5.2.2.2.1, 5.2.2.3, 5.2.2.4, 5.2.2.5). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Limits -/

def limitsReached (s : PfcpStep) : List LimitReached := match s.happens with
  | .acts _ (.reachesLimit x) => [x]
  | _ => []

/-- When the measured usage reaches a threshold of volume, time, events or dropped downlink traffic, or a quota, and the reporting trigger for this limit is set, the UP function generates a usage report. When it reaches a quota, with a threshold provisioned too, and only the trigger for the threshold is set, it sends no new report. -/
abbrev limitIsReportedByItsTrigger : Rule LimitReached where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.trigger = true ∨ x.quota = true ∧ x.other = true
  demands x := x.reported = x.trigger
  respected := { measure := .volume, quota := true, other := true, reported := true }
  broken := { measure := .time, quota := true, other := true, trigger := false, reported := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitIsReportedByItsTrigger.watch : Watch limitIsReportedByItsTrigger where read := observe limitsReached

def quotasHandled (s : PfcpStep) : List QuotaHandled := match s.happens with
  | .acts _ (.handlesWithoutQuota x) => [x]
  | _ => []
/-- What may be done with the packets: those exempted go by the FAR of the PDR; when a quota is exhausted or zero, the FAR for the quota action is applied if there is one; otherwise forwarding stops, but for some limited traffic if the operator wants it. The text does not say whether the FAR for the quota action also serves after the Quota Holding Time and the Quota Validity Time. -/
def QuotaHandled.allowed (x : QuotaHandled) : List QuotaFate :=
  if x.exempted then [.normalFar] else if !x.quotaFar then [.stopped, .limited] else if x.event == .exhausted || x.event == .zeroGiven then [.quotaFar] else [.stopped, .limited, .quotaFar]

/-- When a quota of volume, time or events is reached, or is given as zero, when no packets came during the Quota Holding Time, and for packets after the Quota Validity Time, the UP function stops forwarding, or forwards only some limited user plane traffic by operator policy. If the URR has a FAR ID for Quota Action and the quota is exhausted or zero, it applies this FAR instead. Packets that match an exempted Application ID or SDF Filter are handled by the FAR of the PDR as normal. -/
abbrev withoutQuotaForwardingStops : Rule QuotaHandled where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.fate ∈ x.allowed
  respected := { event := .exhausted, quotaFar := true, fate := .quotaFar }
  broken := { event := .zeroGiven, exempted := true, fate := .stopped }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def withoutQuotaForwardingStops.watch : Watch withoutQuotaForwardingStops where read := observe quotasHandled

/-- When a non-zero quota comes for a URR that had none left, and the FAR for the quota action had the application traffic buffered, the UP function applies the FAR of the PDR to the buffered traffic. -/
abbrev newQuotaReleasesTheBuffer : Rule (Handling [.appliesTheNormalFar]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := .nonZeroQuota ∈ x.known ∧ .bufferedByQuotaFar ∈ x.known
  demands x := x.done = true
  respected := ⟨.appliesTheNormalFar, [.nonZeroQuota, .bufferedByQuotaFar], true⟩
  broken := ⟨.appliesTheNormalFar, [.nonZeroQuota, .bufferedByQuotaFar], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newQuotaReleasesTheBuffer.watch : Watch newQuotaReleasesTheBuffer where read := observe (handlings [.appliesTheNormalFar])

def newLimits (s : PfcpStep) : List NewLimit := match s.happens with
  | .acts _ (.takesLimit x) => [x]
  | _ => []

/-- When a new threshold or quota comes for a measurement that is going on, the UP function sets what it has counted since the last report against the new value, and discards what was left of the former one. -/
abbrev newLimitCountsWhatIsMeasured : Rule NewLimit where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.left = x.given - x.counted
  respected := ⟨100, 10, 30, 90⟩
  broken := ⟨100, 10, 30, 120⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newLimitCountsWhatIsMeasured.watch : Watch newLimitCountsWhatIsMeasured where read := observe newLimits

def thresholdsMoved (s : PfcpStep) : List ThresholdMoved := match s.happens with
  | .acts _ (.movesThreshold x) => [x]
  | _ => []

/-- At the monitoring time, the UP function resets each threshold to the Subsequent Threshold of the URR, or, without one, to the remaining value of the threshold used before, that is without the usage already accumulated. -/
abbrev thresholdIsResetAtTheMonitoringTime : Rule ThresholdMoved where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.after = x.subsequent.getD (x.before - x.used)
  respected := ⟨100, 30, none, 70⟩
  broken := ⟨100, 30, some 50, 70⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdIsResetAtTheMonitoringTime.watch : Watch thresholdIsResetAtTheMonitoringTime where read := observe thresholdsMoved

/-- The thresholds of a URR apply to the traffic usage after any QoS enforcement. -/
abbrev thresholdsApplyAfterEnforcement : Rule (Handling [.comparesAfterEnforcement]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.comparesAfterEnforcement, [], true⟩
  broken := ⟨.comparesAfterEnforcement, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thresholdsApplyAfterEnforcement.watch : Watch thresholdsApplyAfterEnforcement where read := observe (handlings [.comparesAfterEnforcement])

/-! ## Time -/

/-- The UP function starts time metering as soon as it receives the flag "Immediate Start Time Metering", otherwise when the first packet is received. -/
abbrev timeMeteringStarts : Rule (Handling [.startsTimeMetering]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true ↔ .immediateStart ∈ x.known ∨ .firstPacket ∈ x.known
  respected := ⟨.startsTimeMetering, [.firstPacket], true⟩
  broken := ⟨.startsTimeMetering, [.immediateStart], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeMeteringStarts.watch : Watch timeMeteringStarts where read := observe (handlings [.startsTimeMetering])

/-- The time between packets, and from the last one to `ends`, each at most `most`. -/
def timeUpTo (most ends : Nat) : List Nat → Nat
  | [] => 0
  | [a] => min (ends - a) most
  | a :: b :: l => min (b - a) most + timeUpTo most ends (b :: l)
/-- By Continuous Time Periods of `period`. `start`: when the present series of intervals began; `last`: the number of its last interval with a packet. A series ends with the first interval without packet, which counts. -/
def continuousPeriods (period start last : Nat) : List Nat → Nat
  | [] => (last + 2) * period
  | a :: l => let k := (a - start) / period
    if k ≤ last + 1 then continuousPeriods period start k l else (last + 2) * period + continuousPeriods period a 0 l
/-- By Discrete Time Periods: an interval begins with a packet, and the next one with the first packet after its end. -/
def discretePeriods (period start : Nat) : List Nat → Nat
  | [] => period
  | a :: l => if a < start + period then discretePeriods period start l else period + discretePeriods period a l
def TimeMetered.expected (x : TimeMetered) : Nat := match x.packets with
  | [] => 0
  | a :: l => match x.mechanism with
    | .continuous => x.ends - a
    | .idle => if x.period = 0 then x.ends - a else timeUpTo x.period x.ends (a :: l)
    | .ctp => continuousPeriods x.period a 0 l
    | .dtp => discretePeriods x.period a l
def timesMetered (s : PfcpStep) : List TimeMetered := match s.happens with
  | .acts _ (.metersTime x) => [x]
  | _ => []

/-- The UP function measures time without interruption when there is no Inactivity Detection Time or it is zero. With another value, it suspends the measurement when no packet came during this time, and resumes it with the next traffic. By Continuous Time Periods, it measures from the first traffic to the end of the first Base Time Interval without traffic, this one included, and resumes with the next traffic. By Discrete Time Periods, it measures from the traffic to the end of the Base Time Interval, and resumes with the next traffic. -/
abbrev timeIsMeteredByItsMechanism : Rule TimeMetered where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.mechanism ∈ [.ctp, .dtp] → 0 < x.period
  demands x := x.metered = x.expected
  respected := ⟨.idle, 10, [0, 4, 30], 100, 24⟩
  broken := ⟨.dtp, 10, [0, 4, 30], 100, 100⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeIsMeteredByItsMechanism.watch : Watch timeIsMeteredByItsMechanism where read := observe timesMetered

/-! ## When a usage report is generated -/

def usageOccasions (s : PfcpStep) : List UsageOccasion := match s.happens with
  | .acts _ (.findsUsage x) => [x]
  | _ => []
/-- The reasons for a report that remain while the measurement of a URR is deactivated. -/
def causesWhileInactive : List ReportCause := [.holdingTime, .validityTime, .period, .linkedReport, .query, .removal, .inactivityTimer, .sessionEnd]

/-- The UP function generates a usage report for a URR when a provisioned reporting trigger occurs, and otherwise not: a threshold or quota reached, the period, the Quota Holding Time, the Quota Validity Time or the User Plane Inactivity Timer over, the start or stop of traffic, MAC addresses to report, a report for a URR to which it is linked, an End Marker, and for Envelope Closure the end of the Inactivity Detection Time, the first empty interval by Continuous Time Periods, the end of each interval by Discrete Time Periods. It also does so after a Monitoring Time; on a query, or when the URR or its last PDR is removed, if there are non-null measurements; at the end of the session, for the resources consumed; and for a quota of zero, if there is usage to report. While the measurement is deactivated, and not because of that, it still reports for the times and the period, a linked report, a query, a removal and the end of the session. -/
abbrev usageIsReportedWhenThereIsACause : Rule UsageOccasion where
  sources := [⟨"29.244", "5.2.2.1"⟩, ⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "5.2.2.4"⟩, ⟨"29.244", "5.2.2.5"⟩, ⟨"29.244", "5.4.11"⟩, ⟨"29.244", "5.13.5"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"23.501", "5.8.5.5"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.inactive = false ∨ x.causes = [] ∨ x.causes.any causesWhileInactive.contains = true
  demands x := x.reported = !x.causes.isEmpty
  respected := { causes := [.holdingTime], inactive := true, reported := true, trigger := [8, 0, 0] }
  broken := { causes := [], inactive := true, reported := true, trigger := [0, 0, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsReportedWhenThereIsACause.watch : Watch usageIsReportedWhenThereIsACause where read := observe usageOccasions

/-- The bit of the Usage Report Trigger for each cause: VOLTH, TIMTH, EVETH, VOLQU, TIMQU, EVEQU, DROTH, PERIO, QUHTI, QUVTI, UPINT, START, STOPT, MACAR, LIUSA, EMRRE, ENVCL three times, MONIT, IMMER, TERMR twice; none is named for a quota of zero. -/
def ReportCause.place : ReportCause → Option (Nat × Nat)
  | .volumeThreshold => some (1, 2) | .timeThreshold => some (1, 3) | .eventThreshold => some (2, 8) | .volumeQuota => some (2, 1) | .timeQuota => some (2, 2) | .eventQuota => some (3, 1)
  | .droppedTraffic => some (1, 7) | .period => some (1, 1) | .holdingTime => some (1, 4) | .validityTime => some (3, 4) | .inactivityTimer => some (3, 6)
  | .trafficStart => some (1, 5) | .trafficStop => some (1, 6) | .macAddresses => some (2, 7) | .linkedReport => some (2, 3) | .endMarker => some (3, 5)
  | .idleTime | .emptyInterval | .intervalEnd => some (2, 6) | .monitoringTime => some (2, 5) | .query => some (1, 8) | .removal | .sessionEnd => some (2, 4) | .zeroQuota => none

/-- A usage report says in its Usage Report Trigger what caused it: for example Linked Usage Reporting for a linked report, EMRRE for an End Marker, Start of Traffic or Stop of Traffic for an application. -/
abbrev reportNamesItsTrigger : Rule UsageOccasion where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "5.2.2.4"⟩, ⟨"29.244", "5.2.2.5"⟩, ⟨"29.244", "5.4.11"⟩, ⟨"29.244", "8.2.41"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.reported = true
  demands x := ∀ c ∈ x.causes, ∀ p ∈ c.place, bitOf x.trigger p.1 p.2 = true
  respected := { causes := [.linkedReport], reported := true, trigger := [0, 4, 0] }
  broken := { causes := [.endMarker], reported := true, trigger := [2, 0, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportNamesItsTrigger.watch : Watch reportNamesItsTrigger where read := observe usageOccasions

/-- The UPF discards the End Marker packets for which it has informed the SMF. -/
abbrev endMarkerIsDiscarded : Rule (Handling [.discardsTheEndMarker]) where
  sources := [⟨"29.244", "5.2.2.5"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.discardsTheEndMarker, [], true⟩
  broken := ⟨.discardsTheEndMarker, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerIsDiscarded.watch : Watch endMarkerIsDiscarded where read := observe (handlings [.discardsTheEndMarker])

/-! ## What a usage report has -/

/-- A usage report in a message. `carrier`: the kind of the message. `report`: its elements. `urr`: the URR, as it was before the message; `none`: not known. `sequence`: the UR-SEQN that comes next, `none` when the session began before the course. `packets`: the UP function announced MNOP. `reference`: the Query URR Reference of the request that the message answers.
From: 29.244 5.2.2.3.1 -/
structure UsageReported where
  carrier : MessageKind := .sessionReportRequest
  report : Elements
  urr : Option Elements := none
  sequence : Option Nat := none
  packets : Bool := false
  reference : Option Octets := none
deriving DecidableEq
/-- The usage reports one after the other, with the UR-SEQN that each should have. -/
def numbered (known : Option (List (Nat × Nat))) : List Elements → List (Elements × Option Nat)
  | [] => []
  | r :: l =>
    let id := number ((r.first 81).getD [])
    (r, known.map fun k => ((k.find? (·.1 == id)).map (·.2 + 1)).getD 0) :: numbered (known.map (sequencesAfter · [r])) l
/-- The session of a message that has usage reports, and the request that it answers. A request sent again is left out. -/
def reportingSession (s : PfcpStep) : Option (Travelling × Option Travelling × SessionContent) := match s.happens with
  | .passes m q => if (usageReports m.message.all).isEmpty || (s.before.waiting.get? (requestKey m)).any (fun w => w.2.message = m.message) then none else
    ((q.bind s.before.contentFor).or (if q.isNone && m.message.is .sessionReportRequest then s.before.contentFor m else none)).map (m, q, ·)
  | _ => none
def usageReported (s : PfcpStep) : List UsageReported := match reportingSession s with
  | some (m, q, c) => (numbered c.sequences (usageReports m.message.all)).map fun (r, n) =>
    { carrier := (m.message.kind?).getD .sessionReportRequest, report := r, urr := (ruleWith c.rules 6 (number ((r.first 81).getD []))).map (·.elements), sequence := n
      packets := (s.before.upAnnounces m.source m.target .packetCounts).getD false, reference := q.bind fun q => q.message.all.first 125 }
  | none => []

/-- Each usage report has a UR-SEQN: 0 in the first one for a URR, and one more in every one after it. -/
abbrev reportsAreNumbered : Rule UsageReported where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.sequence.isSome = true
  demands x := (x.report.first 104).map number = x.sequence
  respected := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5)], sequence := some 1 }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0])], sequence := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsAreNumbered.watch : Watch reportsAreNumbered where read := observe usageReported

/-- Each usage report has the trigger that caused it in a Usage Report Trigger IE. -/
abbrev reportHasATrigger : Rule UsageReported where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := ∃ o ∈ x.report.contents 63, ∃ n ∈ o, n ≠ 0
  respected := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5)], sequence := some 1 }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [0, 0, 0])], sequence := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportHasATrigger.watch : Watch reportHasATrigger where read := observe usageReported

/-- The Volume Measurement of a usage report has the counters for total, uplink and downlink, and, if the CP function asked for it and the UP function supports the MNOP feature, the numbers of packets for total, uplink and downlink too. -/
abbrev volumeHasAllItsCounters : Rule UsageReported where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.report.has 66 = true
  demands x := [1, 2, 3].all (x.report.bit 66) = true ∧ (x.packets = true ∧ (x.urr.any (·.bit 100 5)) = true → [4, 5, 6].all (x.report.bit 66) = true)
  respected := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5)], sequence := some 1 }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [1] ++ octets 8 9)], sequence := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumeHasAllItsCounters.watch : Watch volumeHasAllItsCounters where read := observe usageReported

/-- The triggers DROTH, START, MACAR and IPMJL. -/
def triggersWithoutUsage : List (Nat × Nat) := [(1, 7), (1, 5), (2, 7), (3, 3)]
/-- The report has a trigger, and none but these. -/
def withoutUsage (report : Elements) : Bool := (report.first 63).any fun o =>
  triggersWithoutUsage.any (fun t => bitOf o t.1 t.2) && [1, 2, 3].all fun k => [1, 2, 3, 4, 5, 6, 7, 8].all fun b => !bitOf o k b || triggersWithoutUsage.contains (k, b)

/-- A usage report that is triggered only by the Dropped DL Traffic Threshold, the Start of Traffic, MAC Address Reporting or IP Multicast Join/Leave has no measurement: the Volume and Duration Measurement are zero or not there. -/
abbrev eventReportsHaveNoMeasurement : Rule UsageReported where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := withoutUsage x.report = true
  demands x := (∀ o ∈ x.report.contents 66, ∀ n ∈ o.drop 1, n = 0) ∧ ∀ o ∈ x.report.contents 67, ∀ n ∈ o, n = 0
  respected := { report := [(81, [128, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [16, 0, 0]), (66, [7] ++ octets 8 0 ++ octets 8 0 ++ octets 8 0)], sequence := some 1 }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [16, 0, 0]), (67, [0, 0, 0, 9])], sequence := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventReportsHaveNoMeasurement.watch : Watch eventReportsHaveNoMeasurement where read := observe usageReported

/-- When a request that queries URRs has a Query URR Reference, the usage reports sent in response to the query have the same one. -/
abbrev queryReferenceComesBack : Rule UsageReported where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.reference.isSome = true ∧ (x.report.first 63).any (bitOf · 1 8) = true
  demands x := x.report.first 125 = x.reference
  respected := { carrier := .sessionModificationResponse, report := [(81, [128, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [128, 0, 0]), (66, [7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5), (125, [0, 0, 0, 5])], sequence := some 1, reference := some [0, 0, 0, 5] }
  broken := { carrier := .sessionModificationResponse, report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [128, 0, 0])], sequence := some 1, reference := some [0, 0, 0, 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def queryReferenceComesBack.watch : Watch queryReferenceComesBack where read := observe usageReported

/-- The usage reports for one URR in one message. `infos`: the content of the Usage Information of each, `[]` for none. `both`: the URR asks to measure before QoS enforcement too, and one of the reports has a volume.
From: 29.244 5.2.2.3.1 -/
structure ReportsTogether where
  infos : List Octets
  both : Bool := false
deriving DecidableEq
def reportsTogether (s : PfcpStep) : List ReportsTogether := match reportingSession s with
  | some (m, _, c) =>
    let l := usageReports m.message.all
    (typesIn (l.map fun r => (number ((r.first 81).getD []), []))).filterMap fun id => (ruleWith c.rules 6 id).map fun u =>
      let mine := l.filter fun r => (r.first 81).any (number · == id)
      ⟨mine.map fun r => (r.first 90).getD [], u.elements.bit 100 1 && mine.any fun r => r.has 66 && !withoutUsage r⟩
  | none => []
/-- How many of these reports have this bit of the Usage Information: BEF (1), AFT (2), UAE (3), UBE (4). -/
def ReportsTogether.count (x : ReportsTogether) (b : Nat) : Nat := (x.infos.filter (bitOf · 1 b)).length

/-- The usage before and after a Monitoring Time is reported in separate usage reports for the same URR in one message, each with a Usage Information that says which one it is: at least one for before, and with it the one for after. After several Monitoring Times, there may be several for before, together with one for after. -/
abbrev usageIsDividedByTheMonitoringTime : Rule ReportsTogether where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.count 1 ≠ 0 ∨ x.count 2 ≠ 0
  demands x := x.count 1 ≠ 0 ∧ x.count 2 = if x.both = true then 2 else 1
  respected := ⟨[[1], [2]], false⟩
  broken := ⟨[[1]], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsDividedByTheMonitoringTime.watch : Watch usageIsDividedByTheMonitoringTime where read := observe reportsTogether

/-- The UP function sends the usage reports soon after the Monitoring Time occurs. How soon is not said, so the node says whether it was. -/
abbrev reportsComeSoonAfterTheMonitoringTime : Rule (Handling [.reportsSoonAfterTheMonitoringTime]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := .monitoringTimePassed ∈ x.known
  demands x := x.done = true
  respected := ⟨.reportsSoonAfterTheMonitoringTime, [.monitoringTimePassed], true⟩
  broken := ⟨.reportsSoonAfterTheMonitoringTime, [.monitoringTimePassed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsComeSoonAfterTheMonitoringTime.watch : Watch reportsComeSoonAfterTheMonitoringTime where read := observe (handlings [.reportsSoonAfterTheMonitoringTime])

/-- When several Monitoring Times have passed, the UP function may send several usage reports for the usage before, together with one for the usage after. -/
abbrev severalUsagesBeforeMayBeReported : Rule ReportsTogether where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.count 1 ≠ 0
  demands x := 2 ≤ x.count 1 ∧ x.count 2 = 1
  respected := ⟨[[1], [1], [2]], false⟩
  broken := ⟨[[1], [2]], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalUsagesBeforeMayBeReported.watch : Watch severalUsagesBeforeMayBeReported where read := observe reportsTogether

/-- The UP function reports the traffic volume after any QoS enforcement. If the CP function asked to measure it before QoS enforcement too, it sends two usage reports for the URR in the same message, each with a Usage Information that says whether the traffic is the one before or after enforcement; if it did not ask, there is none for before. -/
abbrev usageIsReportedOnBothSidesOfEnforcement : Rule ReportsTogether where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := if x.both = true then x.count 3 ≠ 0 ∧ x.count 4 = x.count 3 else x.count 4 = 0
  respected := ⟨[[4], [8]], true⟩
  broken := ⟨[[4]], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsReportedOnBothSidesOfEnforcement.watch : Watch usageIsReportedOnBothSidesOfEnforcement where read := observe reportsTogether

/-! ## After a usage report -/

def afterReports (s : PfcpStep) : List AfterReport := match s.happens with
  | .acts _ (.goesOnAfterReport x) => [x]
  | _ => []

/-- Upon a usage report, the UP function resets the counts of the URR. If a threshold caused it, the UP function applies again the threshold provisioned; otherwise it subtracts from the running one the usage reported. If the request that queried the URR brought a new threshold, it applies this one. -/
abbrev reportStartsTheCountAgain : Rule AfterReport where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.count = 0 ∧ x.threshold = (if x.received.isSome then x.received else if x.byThreshold then x.provisioned else x.provisioned.map fun _ => x.running - x.reported)
  respected := { reported := 30, provisioned := some 100, running := 100, quota := some 200, count := 0, threshold := some 70, quotaAfter := some 170 }
  broken := { byThreshold := true, reported := 70, provisioned := some 100, running := 70, count := 0, threshold := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportStartsTheCountAgain.watch : Watch reportStartsTheCountAgain where read := observe afterReports

/-- Upon a usage report for a URR with a quota, the UP function subtracts from the quota the usage reported, and goes on with the rest; it considers that no quota is left when the report was triggered by QUHTI or QUVTI. -/
abbrev reportIsTakenFromTheQuota : Rule AfterReport where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.quota.isSome = true
  demands x := x.quotaAfter = x.quota.map fun q => if x.noQuotaLeft then 0 else q - x.reported
  respected := { reported := 30, provisioned := some 100, running := 100, quota := some 200, count := 0, threshold := some 70, quotaAfter := some 170 }
  broken := { noQuotaLeft := true, reported := 30, quota := some 200, count := 0, quotaAfter := some 170 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportIsTakenFromTheQuota.watch : Watch reportIsTakenFromTheQuota where read := observe afterReports

/-- After a usage report, the UP function continues to apply the other parameters of the URR and to measure, and after a session report, whether it went to the CP function, a consumer or the trace collection entity, to apply all the SRRs, until the CP function says otherwise. -/
abbrev reportingGoesOn : Rule (Handling [.continues]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "5.2.8.3.1"⟩, ⟨"29.244", "5.24.4.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := .urrReported ∈ x.known ∨ .srrReported ∈ x.known
  demands x := x.done = true
  respected := ⟨.continues, [.urrReported], true⟩
  broken := ⟨.continues, [.srrReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingGoesOn.watch : Watch reportingGoesOn where read := observe (handlings [.continues])

/-- What a UP function does with a URR, and when. -/
def urrDuties : List (RuleDeed × List Circumstance) := [(.stopsMeasuring, [.urrRemoved, .lastPdrRemoved, .madeInactive]), (.keepsTheUrr, [.lastPdrRemoved]), (.resetsTheCounts, [.lastPdrRemoved, .urrReported]), (.storesTheCounts, [.madeInactive])]

/-- When a URR is removed, the UP function stops its measurements. When the last PDR of a URR is removed, it stops them too, keeps the URR and resets its measurements. When a measurement is deactivated with the flag INAM, it stops measuring and stores the current counts, which are resumed when the URR is activated again. -/
abbrev urrIsStoppedKeptOrStored : Rule (Handling [.stopsMeasuring, .keepsTheUrr, .resetsTheCounts, .storesTheCounts]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.calledFor urrDuties = true
  demands x := x.done = true
  respected := ⟨.keepsTheUrr, [.lastPdrRemoved], true⟩
  broken := ⟨.storesTheCounts, [.madeInactive], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrIsStoppedKeptOrStored.watch : Watch urrIsStoppedKeptOrStored where read := observe (handlings [.stopsMeasuring, .keepsTheUrr, .resetsTheCounts, .storesTheCounts])

/-- When a request queries a URR and updates it, the UP function generates the usage report by the definition of the URR before the update. -/
abbrev queryUsesTheOldDefinition : Rule (Handling [.usesTheOldDefinition]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.usesTheOldDefinition, [], true⟩
  broken := ⟨.usesTheOldDefinition, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def queryUsesTheOldDefinition.watch : Watch queryUsesTheOldDefinition where read := observe (handlings [.usesTheOldDefinition])

/-- After a usage report, the CP function may start the PFCP Session Modification procedure, for example to change the URR, a FAR or a QER. -/
abbrev usageMayLeadToAModification : Rule (Handling [.modifiesAfterTheReport]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := .urrReported ∈ x.known
  demands x := x.done = true
  respected := ⟨.modifiesAfterTheReport, [.urrReported], true⟩
  broken := ⟨.modifiesAfterTheReport, [.urrReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayLeadToAModification.watch : Watch usageMayLeadToAModification where read := observe (handlings [.modifiesAfterTheReport])

def reportsLimited (s : PfcpStep) : List ReportsLimited := match s.happens with
  | .acts _ (.limitsReports x) => [x]
  | _ => []
/-- The number of reports allowed: the one received, no limit for a null length, otherwise the one provisioned before. -/
def ReportsLimited.limit (x : ReportsLimited) : Option Nat := match x.received with | some 0 => none | some n => some n | none => x.earlier

/-- A URR generates no more usage reports than its Number of Reports, and becomes inactive once it has. When it is resumed, the limit is the new Number of Reports, or, without one, the one provisioned before; without any, and after a null length, there is no limit. With a Monitoring Time or the measurement before QoS enforcement, the reports that these require may lead to more. -/
abbrev numberOfReportsIsNotExceeded : Rule ReportsLimited where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := (x.split = true ∨ x.limit.all (x.sent ≤ ·) = true) ∧ x.active = x.limit.all (x.sent < ·)
  respected := { received := some 3, sent := 3, active := false }
  broken := { received := some 3, sent := 4, active := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberOfReportsIsNotExceeded.watch : Watch numberOfReportsIsNotExceeded where read := observe reportsLimited

/-! ## Reports that do not fit in a response -/

/-- A response of a UP function that said before how many usage reports do not fit in it. `deletion`: it accepts the deletion of the session, otherwise a modification. `left`: this number. `information`: the content of the Additional Usage Reports Information.
From: 29.244 5.2.2.3.1 -/
structure ReportsLeft where
  deletion : Bool := false
  left : Nat
  cause : Nat := 1
  information : Option Octets := none
deriving DecidableEq
def reportsLeft (s : PfcpStep) : List ReportsLeft := match s.happens with
  | .passes m (some _) => if !m.message.accepts then [] else
    let deletion := m.message.is .sessionDeletionResponse
    if !(deletion || m.message.is .sessionModificationResponse) then [] else
      (s.before.node m.source).reportsLeft.toList.map fun n => ⟨deletion, n, m.message.cause.getD 0, m.message.element 126⟩
  | _ => []
/-- The flag AURI, and the number of additional usage reports. -/
def moreReports (o : Octets) : Bool := bitOf o 1 8
def numberOfMore (o : Octets) : Nat := number (o.take 2) % 32768

/-- When not all usage reports, for a query, a removal or the end of the session, are in the PFCP Session Modification or Deletion Response, the UP function sends the others in additional PFCP Session Report Requests and announces them in the response: with the flag AURI, or with their total number. The cause of a Deletion Response is then "More Usage Report to send". -/
abbrev additionalReportsAreAnnounced : Rule ReportsLeft where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.5.1"⟩, ⟨"29.244", "7.5.7.1"⟩, ⟨"29.244", "8.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.left ≠ 0
  demands x := (∃ o ∈ x.information, moreReports o = true ∨ numberOfMore o = x.left) ∧ (x.deletion = true → x.cause = 2)
  respected := { deletion := true, left := 3, cause := 2, information := some [0, 3] }
  broken := { left := 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalReportsAreAnnounced.watch : Watch additionalReportsAreAnnounced where read := observe reportsLeft

def remainingReports (s : PfcpStep) : List RemainingReports := match s.happens with
  | .acts _ (.sentRemaining x) => [x]
  | _ => []

/-- When the response only said with AURI that more usage reports follow, one of the additional PFCP Session Report Requests has their total number. -/
abbrev totalOfReportsIsTold : Rule RemainingReports where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := moreReports x.announced = true
  demands x := ∃ o ∈ x.infos, o ≠ [] ∧ moreReports o = false ∧ numberOfMore o = x.total
  respected := { total := 3, announced := [128, 0], infos := [[128, 0], [0, 3]] }
  broken := { total := 3, announced := [128, 0], infos := [[128, 0], [128, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def totalOfReportsIsTold.watch : Watch totalOfReportsIsTold where read := observe remainingReports

/-- The UP function may set the flag AURI to 1 in every additional PFCP Session Report Request but the last one. -/
abbrev moreReportsMayBeMarked : Rule RemainingReports where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := 2 ≤ x.infos.length
  demands x := x.infos.dropLast.all moreReports = true ∧ x.infos.getLast?.all (!moreReports ·) = true
  respected := { total := 3, announced := [128, 0], infos := [[128, 0], [0, 3]] }
  broken := { total := 3, announced := [0, 3], infos := [[], []] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moreReportsMayBeMarked.watch : Watch moreReportsMayBeMarked where read := observe remainingReports

/-- The last additional PFCP Session Report Request does not say with AURI that more follow. After a deletion, it has the flag PSDBU set to 1, and those before it do not. -/
abbrev lastReportIsNotMarkedAsFollowed : Rule RemainingReports where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.infos.getLast?.all (!moreReports ·) = true ∧ (x.deletion = true → x.last.getLast? = some true ∧ x.last.dropLast.all (!·) = true)
  respected := { deletion := true, total := 3, announced := [128, 0], infos := [[128, 0], [0, 3]], last := [false, true] }
  broken := { deletion := true, total := 3, announced := [0, 3], infos := [[], []], last := [false, false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastReportIsNotMarkedAsFollowed.watch : Watch lastReportIsNotMarkedAsFollowed where read := observe remainingReports

/-! ## The end of a session -/

/-- After a PFCP Session Deletion Response with the cause "More Usage Report to send", the CP function does not delete the session until a PFCP Session Report Request with PSDBU has come, or as many usage reports as the response said, or a timer of the implementation has expired. -/
abbrev sessionWaitsForItsReports : Rule (Handling [.deletesTheSession]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := .moreToCome ∈ x.known
  demands x := x.done = true → .lastReportSeen ∈ x.known ∨ .allReportsSeen ∈ x.known ∨ .timerExpired ∈ x.known
  respected := ⟨.deletesTheSession, [.moreToCome, .lastReportSeen], true⟩
  broken := ⟨.deletesTheSession, [.moreToCome], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionWaitsForItsReports.watch : Watch sessionWaitsForItsReports where read := observe (handlings [.deletesTheSession])

/-- A response that accepts the deletion of a session. `unanswered`: PFCP Session Report Requests of the UP function for this session have had no response yet. `flag`: PURU is 1.
From: 29.244 5.2.2.3.1 -/
structure PendingAtDeletion where
  unanswered : Bool
  flag : Bool
deriving DecidableEq
def pendingAtDeletion (s : PfcpStep) : List PendingAtDeletion := match s.happens with
  | .passes m (some q) => if !(m.message.is .sessionDeletionResponse && m.message.accepts) then [] else
    (s.before.contentFor q).toList.map fun c =>
      ⟨s.before.waiting.toList.any fun w => w.2.2.source == m.source && w.2.2.target == m.target && w.2.2.message.is .sessionReportRequest && w.2.2.message.seid == some c.cpSeid, m.message.all.bit 318 1⟩
  | _ => []

/-- The PFCP Session Deletion Response has the flag PURU set to 1 if there are PFCP Session Report Requests that have not been acknowledged yet. -/
abbrev unansweredReportsAreTold : Rule PendingAtDeletion where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "7.5.7.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.unanswered = true
  demands x := x.flag = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unansweredReportsAreTold.watch : Watch unansweredReportsAreTold where read := observe pendingAtDeletion

/-- When the flag PURU says that reports are not acknowledged yet, the CP function waits for some time before it deletes the PFCP session. -/
abbrev cpShouldWaitForUnansweredReports : Rule (Handling [.waitsBeforeDeleting]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .should
  actors := ["CP function", "SMF"]
  applies x := .pendingTold ∈ x.known
  demands x := x.done = true
  respected := ⟨.waitsBeforeDeleting, [.pendingTold], true⟩
  broken := ⟨.waitsBeforeDeleting, [.pendingTold], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpShouldWaitForUnansweredReports.watch : Watch cpShouldWaitForUnansweredReports where read := observe (handlings [.waitsBeforeDeleting])

/-- A feature that a CP function announces, or not, when it sets up or updates an association. `supported`: it supports it; `none`: not known.
From: 29.244 5.2.9, 29.244 5.2.2.3.1 -/
structure CpFeatureFlag where
  feature : CpFeature
  supported : Option Bool := none
  announced : Bool
deriving DecidableEq
def cpFeatureFlags (s : PfcpStep) : List CpFeatureFlag := match s.happens with
  | .passes m _ => if s.before.side m.source m.target != some .cp || !(m.message.is .associationSetupRequest || m.message.is .associationSetupResponse && m.message.accepts) then [] else
    let o := (m.message.element 89).getD []
    [⟨.partialSuccess, (s.before.node m.source).supportSaid .partialSuccess, cpHas o .partialSuccess⟩, ⟨.additionalReports, none, cpHas o .additionalReports⟩]
  | _ => []

/-- A CP function may announce with the flag ARDR that it supports additional usage reports after a deletion. -/
abbrev additionalReportsMayBeSupported : Rule CpFeatureFlag where
  sources := [⟨"29.244", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.feature = .additionalReports
  demands x := x.announced = true
  respected := ⟨.additionalReports, none, true⟩
  broken := ⟨.additionalReports, none, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalReportsMayBeSupported.watch : Watch additionalReportsMayBeSupported where read := observe cpFeatureFlags

/-- A CP function that supports the establishment or modification of PFCP sessions with partial success announces the PSUCC feature when it sets up or updates the association. -/
abbrev partialSuccessIsAnnounced : Rule CpFeatureFlag where
  sources := [⟨"29.244", "5.2.9"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.feature = .partialSuccess ∧ x.supported = some true
  demands x := x.announced = true
  respected := ⟨.partialSuccess, some true, true⟩
  broken := ⟨.partialSuccess, some true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialSuccessIsAnnounced.watch : Watch partialSuccessIsAnnounced where read := observe cpFeatureFlags

/-! ## Credit pool and redundant transmission -/

def poolsCounted (s : PfcpStep) : List PoolCounted := match s.happens with
  | .acts _ (.countsPool x) => [x]
  | _ => []

/-- The usage of a URR with Aggregated URRs IEs is the sum, over the aggregated URRs, of their usage times their Multiplier. -/
abbrev poolUsageIsTheWeightedSum : Rule PoolCounted where
  sources := [⟨"29.244", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.usage = weightedSum x.counts
  respected := { counts := [[10, 2], [5, 1]], usage := 25 }
  broken := { counts := [[10, 2], [5, 1]], usage := 15 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolUsageIsTheWeightedSum.watch : Watch poolUsageIsTheWeightedSum where read := observe poolsCounted

/-- When the usage of a Credit Pool exceeds the threshold, the UP function generates a report. When it exceeds the quota, it stops forwarding for all the aggregated URRs, or forwards only some limited traffic, and generates a report if there is no threshold. -/
abbrev poolLimitsAreEnforced : Rule PoolCounted where
  sources := [⟨"29.244", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.threshold.any (· < x.usage) = true ∨ x.quota.any (· < x.usage) = true
  demands x := (x.threshold.any (· < x.usage) = true ∨ x.threshold = none → x.reported = true) ∧ (x.quota.any (· < x.usage) = true → x.stopped = true)
  respected := { counts := [[10, 2], [5, 1]], usage := 25, quota := some 20, reported := true, stopped := true }
  broken := { counts := [[10, 2], [5, 1]], usage := 25, quota := some 20, reported := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolLimitsAreEnforced.watch : Watch poolLimitsAreEnforced where read := observe poolsCounted

/-- With redundant transmission on N3 or N9, or at the transport layer, the UPF counts the traffic only once in its usage reports, without the redundant packets. -/
abbrev redundantPacketsAreCountedOnce : Rule (Handling [.countsRedundantPackets]) where
  sources := [⟨"29.244", "5.2.2.3.3"⟩, ⟨"29.244", "5.24.2.1"⟩, ⟨"29.244", "5.24.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = false
  respected := ⟨.countsRedundantPackets, [], false⟩
  broken := ⟨.countsRedundantPackets, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundantPacketsAreCountedOnce.watch : Watch redundantPacketsAreCountedOnce where read := observe (handlings [.countsRedundantPackets])

/-- With redundant transmission, the quota that the SMF provides is the one for the non-redundant transmission. -/
abbrev quotaIsWithoutRedundantTraffic : Rule (Handling [.countsRedundantInTheQuota]) where
  sources := [⟨"29.244", "5.2.2.3.3"⟩, ⟨"29.244", "5.24.2.1"⟩, ⟨"29.244", "5.24.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.done = false
  respected := ⟨.countsRedundantInTheQuota, [], false⟩
  broken := ⟨.countsRedundantInTheQuota, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaIsWithoutRedundantTraffic.watch : Watch quotaIsWithoutRedundantTraffic where read := observe (handlings [.countsRedundantInTheQuota])

end FiveG.Pfcp
