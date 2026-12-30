import FiveG.Pfcp.FeatureReading

/-! QoS monitoring per QoS flow: 29.244 5.39. The time of the reports is in `N6Delay.lean`, the features in `FeatureUse.lean`; the packet delay is that of 5.24. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.39.2 The control information -/

/-- A QoS Monitoring per QoS flow Control Information that a request gives, with the SRR in which it stands.
From: 29.244 5.39.2 -/
structure MonitoringAsked where
  up : Option Octets := some []
  srr : Elements := []
  control : Elements
deriving DecidableEq
def monitoringsAsked (s : PfcpStep) : List MonitoringAsked := (rulesGiven 212 s).flatMap fun g => ((g.sent.contents 242).map elementsOf).filterMap fun c => if c.isEmpty then none else some ⟨g.up, g.rule, c⟩
def MonitoringAsked.wants (x : MonitoringAsked) (octet b : Nat) : Bool := (x.control.first 243).any (bitOf · octet b)
def MonitoringAsked.eventTriggered (x : MonitoringAsked) : Bool := x.control.bit 244 1
def MonitoringAsked.periodic (x : MonitoringAsked) : Bool := x.control.bit 244 2
def MonitoringAsked.congestion (x : MonitoringAsked) : Bool := x.wants 1 5 || x.wants 1 6
def MonitoringAsked.bitrate (x : MonitoringAsked) : Bool := x.wants 2 1 || x.wants 2 2
/-- A threshold for each parameter that needs one: the Packet Delay Thresholds (245) for the downlink, uplink and round trip delay, the Reporting Thresholds (348) for the congestion and the data rate. -/
def MonitoringAsked.thresholdsThere (x : MonitoringAsked) : Bool :=
  [1, 2, 3].all (fun b => !x.wants 1 b || x.control.bit 245 b) && [(5, 1), (6, 2), (7, 3), (8, 4)].all fun p => !x.wants 1 p.1 || x.control.bit 348 p.2

/-- A QoS Monitoring per QoS flow Control Information has one or more QFIs, one or more parameters to measure, and says whether the reports are event triggered or periodic. -/
abbrev monitoringSaysWhatAndHow : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.control.has 124 = true ∧ ((x.control.first 243).any fun o => o.any (· != 0)) = true ∧ (x.eventTriggered = true ∨ x.periodic = true)
  respected := { control := [(124, [5]), (243, [16]), (244, [1]), (348, [1, 50]), (246, [0, 0, 0, 5])] }
  broken := { control := [(124, [5]), (243, [16])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringSaysWhatAndHow.watch : Watch monitoringSaysWhatAndHow where read := observe monitoringsAsked

/-- For event triggered reports, the control information has a Minimum Wait Time, and a threshold for each parameter, except for the available bitrate. -/
abbrev eventReportsHaveThresholds : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.eventTriggered = true
  demands x := x.control.has 246 = true ∧ x.thresholdsThere = true
  respected := { control := [(124, [5]), (243, [16]), (244, [1]), (348, [1, 50]), (246, [0, 0, 0, 5])] }
  broken := { control := [(124, [5]), (243, [16]), (244, [1]), (246, [0, 0, 0, 5])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventReportsHaveThresholds.watch : Watch eventReportsHaveThresholds where read := observe monitoringsAsked

/-- For periodic reports, which neither the congestion nor the available bitrate can have, the control information has a Measurement Period. -/
abbrev periodicReportsHaveAPeriod : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.periodic = true ∧ x.congestion = false ∧ x.bitrate = false
  demands x := x.control.has 64 = true
  respected := { control := [(124, [5]), (243, [1]), (244, [2]), (64, [0, 0, 0, 9])] }
  broken := { control := [(124, [5]), (243, [1]), (244, [2])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicReportsHaveAPeriod.watch : Watch periodicReportsHaveAPeriod where read := observe monitoringsAsked

/-- When the Reporting Suggestion Info says that the event report is delay tolerant, it has the reporting time information. -/
abbrev delayTolerantReportsHaveATime : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := ((x.control.first 335).any fun o => lowBits o == 0) = true
  demands x := ((x.control.first 335).any fun o => 5 ≤ o.length) = true
  respected := { control := [(124, [5]), (243, [1]), (244, [2]), (64, [0, 0, 0, 9]), (335, [0, 0, 0, 0, 7])] }
  broken := { control := [(124, [5]), (243, [1]), (244, [2]), (64, [0, 0, 0, 9]), (335, [0])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayTolerantReportsHaveATime.watch : Watch delayTolerantReportsHaveATime where read := observe monitoringsAsked

/-- The monitoring of the congestion and of the available bitrate has event triggered reports, and no Measurement Period. -/
abbrev congestionIsReportedOnEvents : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.congestion = true ∨ x.bitrate = true
  demands x := x.eventTriggered = true ∧ x.periodic = false ∧ x.control.has 64 = false
  respected := { control := [(124, [5]), (243, [16]), (244, [1]), (348, [1, 50]), (246, [0, 0, 0, 5])] }
  broken := { control := [(124, [5]), (243, [16]), (244, [2]), (64, [0, 0, 0, 9])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionIsReportedOnEvents.watch : Watch congestionIsReportedOnEvents where read := observe monitoringsAsked

/-- For the available bitrate, the SRR has the Direct Reporting Information with the notification URI of the target NF, and the control information has no threshold. -/
abbrev bitrateIsReportedDirectly : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.3.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.bitrate = true
  demands x := (x.srr.inside 295).has 296 = true ∧ x.control.has 348 = false ∧ x.control.has 245 = false
  respected := { srr := [(295, ie 296 [97])], control := [(124, [6]), (243, [0, 1]), (244, [1]), (246, [0, 0, 0, 5])] }
  broken := { control := [(124, [6]), (243, [0, 1]), (244, [1]), (246, [0, 0, 0, 5])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitrateIsReportedDirectly.watch : Watch bitrateIsReportedDirectly where read := observe monitoringsAsked

/-- The data rate of a QoS flow may be reported on events or periodically. -/
abbrev dataRateMayBeReportedBothWays : Rule MonitoringAsked where
  sources := [⟨"29.244", "5.39.3.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.wants 1 7 = true ∨ x.wants 1 8 = true
  demands x := x.eventTriggered = true ∨ x.periodic = true
  respected := { control := [(124, [5]), (243, [64]), (244, [2]), (64, [0, 0, 0, 9])] }
  broken := { control := [(124, [5]), (243, [64])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataRateMayBeReportedBothWays.watch : Watch dataRateMayBeReportedBothWays where read := observe monitoringsAsked

/-- To have QoS flows monitored, the SMF provisions an SRR with QoS Monitoring per QoS flow Control Information for these QoS flows, which asks for each parameter wanted. -/
abbrev monitoringIsAskedInAnSrr : Rule (GoalSeen [.flowsMonitored]) where
  sources := [⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"29.244", "5.39.3.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ x.value ≠ [] ∧ ∀ i ∈ x.ids, ∀ p ∈ (List.range x.value.length).flatMap (fun n => [1, 2, 3, 4, 5, 6, 7, 8].map fun b => (n + 1, b)), bitOf x.value p.1 p.2 = true → (x.controls 242).any (fun c => (c.contents 124).any (number · == i) && (c.first 243).any (bitOf · p.1 p.2)) = true
  respected := wished .flowsMonitored [5] [17] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]], group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]]]]
  broken := wished .flowsMonitored [5] [18] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]], group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringIsAskedInAnSrr.watch : Watch monitoringIsAskedInAnSrr where read := observe (goalsSeen [.flowsMonitored])

/-- When the reports go to another NF than the SMF, the Direct Reporting Information of the SRR has the notification URI of this NF and, if it is available, the Notification Correlation ID; it has DUPL when, and only when, the SMF is to have the reports too. -/
abbrev directReportsNameTheirConsumer : Rule (GoalSeen [.directlyReported, .correlatedReports]) where
  sources := [⟨"29.244", "5.33.5"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.5"⟩, ⟨"29.244", "7.5.2.9"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, (ruleWith x.after 212 i).any (fun r => let d := r.elements.inside 295; if x.goal = .correlatedReports then d.first 297 == some x.value else d.first 296 == some (x.value.drop 1) && d.bit 298 1 == x.wishes 1) = true
  respected := wished .directlyReported [1] [1, 97] [srr 1 [group 295 [ie 296 [97], ie 298 [1]], group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]]
  broken := wished .directlyReported [1] [0, 97] [srr 1 [group 295 [ie 296 [97], ie 298 [1]], group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportsNameTheirConsumer.watch : Watch directReportsNameTheirConsumer where read := observe (goalsSeen [.directlyReported, .correlatedReports])

/-- When the consumer gave a Remaining Data Reporting Indication, the SMF passes it on in the control information. -/
abbrev remainingDataIsSettled : Rule (GoalSeen [.remainingData]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, (ruleWith x.after 212 i).any (fun r => (r.elements.contents 242).any fun o => (elementsOf o).first 394 == some x.value) = true
  respected := wished .remainingData [1] [1] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5], ie 394 [1]]]]
  broken := wished .remainingData [1] [0] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5], ie 394 [1]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingDataIsSettled.watch : Watch remainingDataIsSettled where read := observe (goalsSeen [.remainingData])

/-- The SMF may ask for several QoS parameters of a QoS flow in one control information, or in separate ones when their instructions differ. -/
abbrev parametersMayBeCombined : Rule (GoalSeen [.parametersTogether, .parametersApart]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .parametersTogether then x.eachFlow 242 (fun c => (c.first 243).any fun o => 2 ≤ (o.map fun b => ([1, 2, 3, 4, 5, 6, 7, 8].filter (bitOf [b] 1)).length).sum) = true else ∃ i ∈ x.ids, 2 ≤ ((x.controls 242).filter fun c => (c.contents 124).any (number · == i)).length
  respected := wished .parametersTogether [5] [] [srr 1 [group 242 [ie 124 [5], ie 243 [48], ie 244 [1], ie 348 [3, 50, 50], ie 246 [0, 0, 0, 5]]]]
  broken := wished .parametersApart [5] [] [srr 1 [group 242 [ie 124 [5], ie 243 [48], ie 244 [1], ie 348 [3, 50, 50], ie 246 [0, 0, 0, 5]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersMayBeCombined.watch : Watch parametersMayBeCombined where read := observe (goalsSeen [.parametersTogether, .parametersApart])

/-- To change the QoS parameters that an SRR has measured, the SMF sends an Update SRR with the complete list of control information. -/
abbrev changedMonitoringIsComplete : Rule (GoalSeen [.monitoringChanged]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, (rulesBy (·.update) x.request).any (fun u => u.kind == 212 && u.id == i && u.elements.contents 242 == (elementsOf x.value).contents 242) = true
  respected := wished .monitoringChanged [1] (group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]) [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]] (some [group 213 [srrId 1, group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]])
  broken := wished .monitoringChanged [1] (group 242 [ie 124 [5], ie 243 [17], ie 245 [1, 0, 0, 0, 9], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]) [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]] (some [group 213 [srrId 1, group 242 [ie 124 [5], ie 243 [1]]]])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedMonitoringIsComplete.watch : Watch changedMonitoringIsComplete where read := observe (goalsSeen [.monitoringChanged])

/-- The SMF may change the QoS parameters that are measured, with an Update SRR, and may stop the QoS monitoring, with a Remove SRR or with an Update SRR that takes the control information away. -/
abbrev monitoringMayBeChangedOrStopped : Rule (GoalSeen [.monitoringChanged, .monitoringEnds]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, if x.goal = .monitoringChanged then (rulesBy (·.update) x.request).any (fun u => u.kind == 212 && u.id == i && u.elements.has 242) = true else (ruleWith x.after 212 i).all (fun r => !r.elements.has 242) = true
  respected := wished .monitoringEnds [1] [] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]] (some [group 211 [srrId 1]])
  broken := wished .monitoringEnds [1] [] [srr 1 [group 242 [ie 124 [5], ie 243 [16], ie 244 [1], ie 348 [1, 50], ie 246 [0, 0, 0, 5]]]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringMayBeChangedOrStopped.watch : Watch monitoringMayBeChangedOrStopped where read := observe (goalsSeen [.monitoringChanged, .monitoringEnds])

/-- When several network functions ask for QoS monitoring of the same PDU session, the SMF creates a separate SRR for each request. -/
abbrev eachRequesterHasItsSrr : Rule (Handling [.separatesTheRequests]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := .severalRequesters ∈ x.known
  demands x := x.done = true
  respected := ⟨.separatesTheRequests, [.severalRequesters], true⟩
  broken := ⟨.separatesTheRequests, [.severalRequesters], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachRequesterHasItsSrr.watch : Watch eachRequesterHasItsSrr where read := observe (handlings [.separatesTheRequests])

/-! ## 5.39.3, 5.39.4 Measuring and reporting -/

/-- What the rule below is about, and when. -/
def upfMonitorsQosFlows.table : List (RuleDeed × List Circumstance) := [(.monitorsTheFlow, [.newMonitoring]), (.monitorsTheFlow, [.monitoringOn]), (.reportsTheAverageRate, [.ratesAsked]), (.takesTheFlowWindow, [.ratesAsked, .guaranteedFlow]), (.takesTheSessionWindow, [.ratesAsked, .otherFlow]), (.takesTwoSeconds, [.ratesAsked, .otherFlow, .noWindowSet]), (.sendsTheBitrate, [.bitrateReceived]), (.reportsToTheConsumer, [.directConsumer]), (.reportsToTheSmf, [.directAndSmf]), (.reportsToTheSmf, [.noDirectConsumer]), (.canReportCongestion, [.bothDirectAndCongestion]), (.canReportTheRate, [.bothDirectAndRate]), (.reportsTheRest, [.restIsWanted])]
/-- The UPF monitors the QoS flows by the instructions received last, until others come. It averages the data rate over the window of the QoS flow or, without a guaranteed bitrate, of the session, 2000 ms by default. It reports the available bitrate when the NG-RAN gives it. The reports go to the consumer of the Direct Reporting Information, also to the SMF with DUPL, and to the SMF alone without this information; what is left at the release is reported if this was asked for. -/
abbrev upfMonitorsQosFlows : Rule (Handling [.monitorsTheFlow, .reportsTheAverageRate, .takesTheFlowWindow, .takesTheSessionWindow, .takesTwoSeconds, .sendsTheBitrate, .reportsToTheConsumer, .reportsToTheSmf, .canReportCongestion, .canReportTheRate, .reportsTheRest]) where
  sources := [⟨"29.244", "5.33.5"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"29.244", "5.39.3.5"⟩, ⟨"29.244", "5.39.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due upfMonitorsQosFlows.table = true
  demands x := x.done = true
  respected := ⟨.monitorsTheFlow, [.newMonitoring], true⟩
  broken := ⟨.reportsTheRest, [.restIsWanted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMonitorsQosFlows.watch : Watch upfMonitorsQosFlows where read := observe (handlings [.monitorsTheFlow, .reportsTheAverageRate, .takesTheFlowWindow, .takesTheSessionWindow, .takesTwoSeconds, .sendsTheBitrate, .reportsToTheConsumer, .reportsToTheSmf, .canReportCongestion, .canReportTheRate, .reportsTheRest])

/-- When the SMF removes the SRR, or its QoS monitoring control information, the UPF stops the QoS monitoring. -/
abbrev stoppedMonitoringEnds : Rule (Handling [.monitorsTheFlow]) where
  sources := [⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .monitoringOff ∈ x.known
  demands x := x.done = false
  respected := ⟨.monitorsTheFlow, [.monitoringOff], false⟩
  broken := ⟨.monitorsTheFlow, [.monitoringOff], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stoppedMonitoringEnds.watch : Watch stoppedMonitoringEnds where read := observe (handlings [.monitorsTheFlow])

/-- With a Direct Reporting Information without DUPL, the UPF does not send the reports to the SMF. -/
abbrev smfGetsNoDirectReports : Rule (Handling [.reportsToTheSmf]) where
  sources := [⟨"29.244", "5.39.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .directOnly ∈ x.known
  demands x := x.done = false
  respected := ⟨.reportsToTheSmf, [.directOnly], false⟩
  broken := ⟨.reportsToTheSmf, [.directOnly], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfGetsNoDirectReports.watch : Watch smfGetsNoDirectReports where read := observe (handlings [.reportsToTheSmf])

/-- The UPF may put several QoS monitoring reports, also of several QoS flows, in one PFCP Session Report Request or in one notification to the same consumer, as the Reporting Suggestion Info allows. -/
abbrev monitoringReportsMayBeGrouped : Rule (Handling [.concatenatesReports]) where
  sources := [⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.4"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := .delayTolerant ∈ x.known
  demands x := x.done = true
  respected := ⟨.concatenatesReports, [.delayTolerant], true⟩
  broken := ⟨.concatenatesReports, [.delayTolerant], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringReportsMayBeGrouped.watch : Watch monitoringReportsMayBeGrouped where read := observe (handlings [.concatenatesReports])

end FiveG.Pfcp
