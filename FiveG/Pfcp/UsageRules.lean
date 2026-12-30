import FiveG.Pfcp.RuleReading

/-! What a CP function writes in Usage Reporting Rules: their triggers, methods, limits and other parameters, the Credit Pool, linked usage reports, and the rules that make a UPF tell when an End Marker comes (29.244 5.2.2.1, 5.2.2.2, 5.2.2.4, 5.2.2.5). What the UP function does with them is in `UsageReports.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Measuring and reporting -/

/-- To have the usage of network resources measured and reported, the CP function provisions URRs for the PFCP session, with the methods wanted, volume, time or events, and with reporting triggers. -/
abbrev usageIsMeasuredByUrrs : Rule (GoalSeen [.usageMeasured]) where
  sources := [⟨"29.244", "5.2.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachUrr (fun u => [1, 2, 3].all (fun b => !bitOf x.value 1 b || measures u b) && ((u.first 37).any fun o => o.any (· != 0))) = true
  respected := { goal := .usageMeasured, ids := [1], value := [2], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])]⟩] }
  broken := { goal := .usageMeasured, ids := [1], value := [2], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsMeasuredByUrrs.watch : Watch usageIsMeasuredByUrrs where read := observe (goalsSeen [.usageMeasured])

/-- A URR that the CP function provisions gives its reporting triggers in the Reporting Triggers IE. -/
abbrev urrGivesItsTriggers : Rule (RuleAsked 6) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.given.created = true
  demands x := x.given.sent.has 37 = true
  respected := ⟨{ sent := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  broken := ⟨{ sent := [(62, [2])], rule := [(62, [2])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrGivesItsTriggers.watch : Watch urrGivesItsTriggers where read := observe (rulesAsked 6)

/-- What a URR may have. `beforeEnforcement`, `packetCount`, `immediateStart`, `inactive`, `reducedDetection`, `sendsPause`, `obeysPause`, `checksInactive`: the flags MBQE, MNOP, ISTM, INAM, RADI, SSPOC, ASPOC and CIAM of the Measurement Information. `envelope`: the trigger ENVCL. `quotaFar`: the FAR ID for Quota Action; `exemptedApplication`, `exemptedFilter`: what is exempted from it.
From: 29.244 5.2.2.2.1, 29.244 5.13.5 -/
inductive UrrOption where
  | volumeThreshold
  | volumeQuota
  | droppedThreshold
  | beforeEnforcement
  | packetCount
  | timeThreshold
  | timeQuota
  | immediateStart
  | idleDetection
  | quotaMechanism
  | envelope
  | reducedDetection
  | eventThreshold
  | eventQuota
  | holdingTime
  | validityTime
  | monitoringTime
  | additionalMonitoring
  | subsequentVolumeThreshold
  | subsequentVolumeQuota
  | subsequentTimeThreshold
  | subsequentTimeQuota
  | subsequentEventThreshold
  | subsequentEventQuota
  | period
  | inactivityTimer
  | quotaFar
  | exemptedApplication
  | exemptedFilter
  | inactive
  | sendsPause
  | obeysPause
  | checksInactive
  | numberOfReports
deriving DecidableEq
/-- The options of 5.2.2.2.1. -/
def UrrOption.all : List UrrOption := [.volumeThreshold, .volumeQuota, .droppedThreshold, .beforeEnforcement, .packetCount, .timeThreshold, .timeQuota, .immediateStart, .idleDetection, .quotaMechanism, .envelope, .reducedDetection, .eventThreshold, .eventQuota, .holdingTime, .validityTime, .monitoringTime, .additionalMonitoring,
  .subsequentVolumeThreshold, .subsequentVolumeQuota, .subsequentTimeThreshold, .subsequentTimeQuota, .subsequentEventThreshold, .subsequentEventQuota, .period, .inactivityTimer, .quotaFar, .exemptedApplication, .exemptedFilter, .inactive, .sendsPause, .obeysPause, .checksInactive, .numberOfReports]
def UrrOption.taken (o : UrrOption) (g : RuleGiven) : Bool := match o with
  | .volumeThreshold => g.sent.has 31 | .volumeQuota => g.sent.has 73 | .droppedThreshold => g.sent.has 72 | .beforeEnforcement => g.sent.bit 100 1 | .packetCount => g.sent.bit 100 5
  | .timeThreshold => g.sent.has 32 | .timeQuota => g.sent.has 74 | .immediateStart => g.sent.bit 100 4 | .idleDetection => g.sent.has 36 | .quotaMechanism => g.sent.has 115
  | .envelope => armed g.sent 2 3 | .reducedDetection => g.sent.bit 100 3 | .eventThreshold => g.sent.has 149 | .eventQuota => g.sent.has 148 | .holdingTime => g.sent.has 71 | .validityTime => g.sent.has 181
  | .monitoringTime => g.sent.has 33 | .additionalMonitoring => g.sent.has 147 | .subsequentVolumeThreshold => g.sent.has 34 | .subsequentVolumeQuota => g.sent.has 121 | .subsequentTimeThreshold => g.sent.has 35
  | .subsequentTimeQuota => g.sent.has 122 | .subsequentEventThreshold => g.sent.has 151 | .subsequentEventQuota => g.sent.has 150 | .period => g.sent.has 64 | .inactivityTimer => g.sent.has 117
  | .quotaFar => g.sent.has 108 | .exemptedApplication => g.sent.has 24 | .exemptedFilter => g.sent.has 23 | .inactive => g.sent.bit 100 2 | .sendsPause => g.sent.bit 100 6 | .obeysPause => g.sent.bit 100 7
  | .checksInactive => g.sent.bit 100 8 | .numberOfReports => g.sent.has 182
/-- When the option is open: a limit for the method that it measures by; what needs a feature of the UP function, when it supports it; a subsequent limit with a Monitoring Time; the FAR and the exemptions for a URR with a quota; what is for EPC, there. -/
def UrrOption.isOpen (o : UrrOption) (g : RuleGiven) : Bool :=
  let volume := measures g.rule 2; let time := measures g.rule 1; let event := measures g.rule 3
  let monitored := g.rule.has 33; let quota := g.rule.has 73 || g.rule.has 74 || g.rule.has 148
  match o with
  | .volumeThreshold | .volumeQuota | .droppedThreshold | .beforeEnforcement => volume
  | .packetCount => volume && g.supports .packetCounts
  | .timeThreshold | .timeQuota | .immediateStart | .idleDetection => time
  | .quotaMechanism | .envelope => time && !g.fiveG
  | .eventThreshold | .eventQuota => event
  | .validityTime => g.supports .quotaValidity
  | .additionalMonitoring => monitored
  | .subsequentVolumeThreshold | .subsequentVolumeQuota => monitored && volume
  | .subsequentTimeThreshold | .subsequentTimeQuota => monitored && time
  | .subsequentEventThreshold | .subsequentEventQuota => monitored && event
  | .quotaFar => quota && g.supports .quotaAction
  | .exemptedApplication | .exemptedFilter => quota && g.supports .quotaExemption
  | .sendsPause | .obeysPause => g.supports .pauseOfCharging
  | .checksInactive => g.supports .pauseOfCharging && g.rule.bit 100 7
  | .numberOfReports => g.supports .reportNumber
  | .reducedDetection | .holdingTime | .monitoringTime | .period | .inactivityTimer | .inactive => true
def urrOptions : PfcpStep → List (OptionTaken UrrOption) := optionsTaken 6 UrrOption.all UrrOption.taken

/-- A URR may have: by volume, a threshold, a quota, a Dropped DL Traffic Threshold, the measurement before QoS enforcement, and, with the MNOP feature, the number of packets; by time, a threshold, a quota, the immediate start, an Inactivity Detection Time, and for EPC a Time Quota Mechanism and the trigger Envelope Closure; by events, a threshold and a quota; for all, a Quota Holding Time, a Measurement Period, a User Plane Inactivity Timer, the flags for reduced application detection and for an inactive measurement, and, with VTIME, a Quota Validity Time; a Monitoring Time, with it Additional Monitoring Times and subsequent thresholds and quotas for its methods; with a quota, the FAR ID for Quota Action if QUOAC is supported and exempted Application IDs and SDF Filters if QUASF is; with NSPOC, the flags SSPOC, ASPOC, and CIAM where ASPOC is set; with NORP, a Number of Reports. -/
abbrev urrMayHave : Rule (OptionTaken UrrOption) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.30"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.volumeThreshold, true, { sent := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  broken := ⟨.holdingTime, false, { sent := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrMayHave.watch : Watch urrMayHave where read := observe urrOptions

/-- A URR has a threshold or a quota of volume, time or events only if it measures by this method, and other parameters of one method only with it; what needs a feature only if the UP function supports it: the number of packets (MNOP); the Quota Validity Time (VTIME); the FAR ID for Quota Action (QUOAC) and the exemptions from it (QUASF), these two also only with a quota; the flags for the pause of charging (NSPOC), CIAM only with ASPOC; the Number of Reports (NORP). It has subsequent limits and Additional Monitoring Times only with a Monitoring Time, a Time Quota Mechanism and the trigger Envelope Closure only for EPC. -/
abbrev urrOptionsNeedTheirCondition : Rule (OptionTaken UrrOption) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.4.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true ∧ x.option ≠ .droppedThreshold
  demands x := x.option.isOpen x.given = true
  respected := ⟨.volumeThreshold, true, { sent := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  broken := ⟨.numberOfReports, true, { sent := [(62, [2]), (37, [2, 0, 0]), (182, [0, 3])], rule := [(62, [2]), (37, [2, 0, 0]), (182, [0, 3])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urrOptionsNeedTheirCondition.watch : Watch urrOptionsNeedTheirCondition where read := observe urrOptions

/-- For volume, time and events: the threshold, the quota, and the places of their triggers. -/
def limitTriggers : List (Nat × Nat × Nat) := [(31, 1, 2), (32, 1, 3), (149, 2, 5), (73, 2, 1), (74, 2, 2), (148, 2, 6)]

/-- With a threshold, a quota or both for volume, time or events, the CP function may set the reporting trigger for the threshold (VOLTH, TIMTH, EVETH), the one for the quota (VOLQU, TIMQU, EVEQU), or both. -/
abbrev limitsMayHaveTheirTriggers : Rule (RuleAsked 6) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := limitTriggers.any (fun t => x.given.rule.has t.1) = true
  demands x := limitTriggers.any (fun t => x.given.rule.has t.1 && armed x.given.rule t.2.1 t.2.2) = true
  respected := ⟨{ sent := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [2, 0, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  broken := ⟨{ sent := [(62, [2]), (37, [1, 0, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0])], rule := [(62, [2]), (37, [1, 0, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitsMayHaveTheirTriggers.watch : Watch limitsMayHaveTheirTriggers where read := observe (rulesAsked 6)

/-- When Envelope Reporting is required for EPC, the URR measures time and has the reporting trigger Envelope Closure, in addition to others. -/
abbrev envelopeHasItsTrigger : Rule (GoalSeen [.envelopeReporting]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.eachUrr (fun u => armed u 2 3 && measures u 1) = true
  respected := { goal := .envelopeReporting, ids := [1], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [3]), (37, [1, 4, 0]), (36, [0, 0, 0, 9])]⟩] }
  broken := { goal := .envelopeReporting, ids := [1], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [3]), (37, [1, 0, 0]), (36, [0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def envelopeHasItsTrigger.watch : Watch envelopeHasItsTrigger where read := observe (goalsSeen [.envelopeReporting])

/-- For Envelope Reporting, the CP function may choose, with the Measurement Method, reports of the time alone, of time and volume, of time and events, or of all three. -/
abbrev envelopeMayHoldMoreThanTime : Rule (GoalSeen [.envelopeReporting]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["CP function"]
  applies _ := True
  demands x := x.eachUrr (fun u => (u.first 62).any fun o => [1, 3, 5, 7].contains (number o)) = true
  respected := { goal := .envelopeReporting, ids := [1], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [3]), (37, [1, 4, 0]), (36, [0, 0, 0, 9])]⟩] }
  broken := { goal := .envelopeReporting, ids := [1], on := [.sxb], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2]), (37, [1, 4, 0]), (36, [0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def envelopeMayHoldMoreThanTime.watch : Watch envelopeMayHoldMoreThanTime where read := observe (goalsSeen [.envelopeReporting])

/-! ## Flags and elements of a request -/

/-- A Create or Update of a rule of this kind in the request gives something that satisfies `f`. -/
def givesRule (x : SessionAsked) (kind : Nat) (f : Elements → Bool) : Bool := (rulesBy (·.create) x.request ++ rulesBy (·.update) x.request).any fun r => r.kind == kind && f r.elements
/-- The same for the Forwarding Parameters of a FAR, new or updated. -/
def givesForwarding (x : SessionAsked) (f : Elements → Bool) : Bool := givesRule x 3 fun l => f (l.inside 4 ++ l.inside 11)
/-- The same for the PDI of a PDR, or for a Traffic Endpoint. -/
def givesDetection (x : SessionAsked) (f : Elements → Bool) : Bool := givesRule x 1 (fun l => f (l.inside 2)) || givesRule x 127 f
/-- The same for the Requested QoS Monitoring of an SRR. -/
def givesMonitoring (x : SessionAsked) (f : Octets → Bool) : Bool := givesRule x 212 fun l => (l.contents 242).any fun o => ((elementsOf o).contents 243).any f

/-- What a request may have besides its rules. `stopsForPause`, `resumesAfterPause`: the flags SUMPC and RUMUC. `queriesOne`: a Query URR; `queriesAll`: the flag QAURR. `changesSrr`: an Update SRR. `ethernetContext`: an Ethernet Context Information. `n6Tunnel`: an N6 Routing Information, in a FAR or in what a PDR detects. `mappedAddress`: a Mapped N6 IP Address, or the flag UMN6RS. `dscpToPpi`: a DSCP to PPI Control Information. `l4sMark`: the indicator of the ECN marking for L4S in a QER. `pduSetMark`: the PDU Set marking indicator in a QER. `burstEndMark`: the flag EDBMI in a QER. `n6Jitter`: a request to measure the N6 jitter or a periodicity. `burstSizeMark`: the flag DBSMI in a QER. `nextBurstMark`: the flag TNBMI in a QER. `expeditedTransfer`: an Expedited Transfer Indication. `mediaFlows`: an SDF Filter that identifies a multiplexed media flow. `moqControl`: a MoQ Control Information. `proxyConnection`: an On-path N6 Connection Information. `mediaInUdpOption`: a Protocol Description that says that the information comes in UDP options. `packetDelay`: a request to monitor the packet delay of a QoS flow. `congestion`: a request to monitor the congestion of a QoS flow. `dataRate`: a request to monitor the data rate of a QoS flow. `availableBitrate`: a request to monitor the available bitrate of a QoS flow. `directReports`: a Direct Reporting Information in an SRR. `multicastData`: an MBS Session N4 Control Information. `mbsUsage`: a URR in a session with an MB-UPF. `ppiMapping`: a DSCP to PPI Mapping Information in the DSCP to PPI Control Information. `ppiFlows`: a QFI in the DSCP to PPI Control Information.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1, 29.244 5.2.8.2.1, 29.244 5.13.6, 29.244 5.33.7, 29.244 5.36.2, 29.244 5.38.0, 29.244 5.38.1, 29.244 5.38.3, 29.244 5.38.4.1, 29.244 5.38.4.4, 29.244 5.38.5.1, 29.244 5.38.5.2, 29.244 5.38.5.3, 29.244 5.38.5.4, 29.244 5.38.6, 29.244 5.38.7.2, 29.244 5.38.7.3, 29.244 5.38.7.4, 29.244 5.39.2, 29.244 5.39.3.2, 29.244 5.38.2, 29.244 5.39.3.3, 29.244 5.39.3.4, 29.244 5.39.3.5, 29.244 5.33.5, 29.244 5.34.3.1, 29.244 5.34.2.5 -/
inductive RequestOption where
  | stopsForPause
  | resumesAfterPause
  | queriesOne
  | queriesAll
  | changesSrr
  | ethernetContext
  | n6Tunnel
  | mappedAddress
  | dscpToPpi
  | l4sMark
  | pduSetMark
  | burstEndMark
  | n6Jitter
  | burstSizeMark
  | nextBurstMark
  | expeditedTransfer
  | mediaFlows
  | moqControl
  | proxyConnection
  | mediaInUdpOption
  | packetDelay
  | congestion
  | dataRate
  | availableBitrate
  | directReports
  | multicastData
  | mbsUsage
  | ppiMapping
  | ppiFlows
deriving DecidableEq
/-- One of these options, among `options`, in a request. `session`: as in `SessionAsked`.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1, 29.244 5.2.8.2.1, 29.244 5.13.6 -/
structure RequestOptionTaken (options : List RequestOption) where
  option : RequestOption
  taken : Bool
  session : SessionAsked
deriving DecidableEq
def RequestOption.taken (o : RequestOption) (x : SessionAsked) : Bool := match o with
  | .stopsForPause => x.request.bit 49 4 || x.establishes && x.request.bit 186 2
  | .resumesAfterPause => x.request.bit 49 5
  | .queriesOne => x.request.has 77 | .queriesAll => x.request.bit 49 3
  | .changesSrr => x.request.has 213 | .ethernetContext => x.request.has 254
  | .n6Tunnel => givesForwarding x (·.has 351) || givesDetection x (·.has 351)
  | .mappedAddress => givesDetection x (·.has 350) || givesForwarding x (·.bit 293 7)
  | .dscpToPpi => x.request.has 316
  | .l4sMark => givesRule x 7 (·.bit 319 3)
  | .pduSetMark => givesRule x 7 (·.bit 319 4)
  | .burstEndMark => givesRule x 7 (·.bit 319 2)
  | .n6Jitter => givesRule x 212 fun e => (e.contents 323).any fun o => [1, 2, 3].any ((elementsOf o).bit 328)
  | .burstSizeMark => givesRule x 7 (·.bit 319 5)
  | .nextBurstMark => givesRule x 7 (·.bit 319 6)
  | .expeditedTransfer => givesDetection x (·.has 395)
  | .mediaFlows => givesDetection x (·.contents 23 |>.any (bitOf · 1 6))
  | .moqControl => x.request.has 385
  | .proxyConnection => givesForwarding x (·.has 374)
  | .mediaInUdpOption => givesDetection x (·.contents 334 |>.any fun o => ((elementsOf o).first 388).any (lowBits · == 1))
  | .packetDelay => givesMonitoring x fun o => [1, 2, 3].any (bitOf o 1)
  | .congestion => givesMonitoring x fun o => [5, 6].any (bitOf o 1)
  | .dataRate => givesMonitoring x fun o => [7, 8].any (bitOf o 1)
  | .availableBitrate => givesMonitoring x fun o => [1, 2].any (bitOf o 2)
  | .directReports => givesRule x 212 (·.has 295)
  | .multicastData => x.request.has 310
  | .mbsUsage => x.on.contains .n4mb && givesRule x 6 fun _ => true
  | .ppiMapping => (x.request.inside 316).has 317
  | .ppiFlows => (x.request.inside 316).has 124
def requestOptions (options : List RequestOption) (s : PfcpStep) : List (RequestOptionTaken options) := (sessionsAsked s).flatMap fun x => options.map fun o => ⟨o, o.taken x, x⟩

/-- When the NSPOC feature is supported, the CP function may set the flag SUMPC in a PFCP Session Establishment or Modification Request to stop the measurement for all the URRs with ASPOC, and RUMUC in a Modification Request to resume it. -/
abbrev chargingMayBePaused : Rule (RequestOptionTaken [.stopsForPause, .resumesAfterPause]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.30"⟩, ⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.4.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.session.up.any (upHas · .pauseOfCharging) = true ∧ (x.option = .resumesAfterPause → x.session.establishes = false)
  demands x := x.taken = true
  respected := ⟨.stopsForPause, true, { up := some [0, 0, 0, 0, 0, 4], request := [(49, [8])], after := [] }⟩
  broken := ⟨.stopsForPause, false, { up := some [0, 0, 0, 0, 0, 4], after := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingMayBePaused.watch : Watch chargingMayBePaused where read := observe (requestOptions [.stopsForPause, .resumesAfterPause])

/-- The CP function uses SUMPC and RUMUC only when the NSPOC feature is supported. -/
abbrev pauseFlagsNeedTheFeature : Rule (RequestOptionTaken [.stopsForPause, .resumesAfterPause]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "5.30"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.session.up.all (upHas · .pauseOfCharging) = true
  respected := ⟨.stopsForPause, true, { up := some [0, 0, 0, 0, 0, 4], request := [(49, [8])], after := [] }⟩
  broken := ⟨.stopsForPause, true, { request := [(49, [8])], after := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pauseFlagsNeedTheFeature.watch : Watch pauseFlagsNeedTheFeature where read := observe (requestOptions [.stopsForPause, .resumesAfterPause])

/-- In a PFCP Session Modification Request, the CP function may ask the UP function to report the ongoing measurements of one or more URRs of the session. -/
abbrev usageMayBeQueried : Rule (RequestOptionTaken [.queriesOne, .queriesAll]) where
  sources := [⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "5.34.2.5"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.session.establishes = false ∧ x.session.before.any (·.kind == 6) = true
  demands x := x.taken = true
  respected := ⟨.queriesOne, true, { request := [(77, ie 81 [0, 0, 0, 1])], before := [⟨6, 1, [(62, [2])]⟩], after := [⟨6, 1, [(62, [2])]⟩] }⟩
  broken := ⟨.queriesOne, false, { before := [⟨6, 1, [(62, [2])]⟩], after := [⟨6, 1, [(62, [2])]⟩] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeQueried.watch : Watch usageMayBeQueried where read := observe (requestOptions [.queriesOne, .queriesAll])

/-! ## A limited number of reports -/

/-- So that a URR that had a Number of Reports measures without limit, the CP function gives in the Update URR this IE with a null length. -/
abbrev unlimitedReportsNeedANullLength : Rule (GoalSeen [.unlimitedReports]) where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, ((rulesBy (·.update) x.request).any fun u => u.kind == 6 && u.id == i && u.elements.contains (182, [])) = true
  respected := { goal := .unlimitedReports, ids := [1], request := [(13, ie 81 [0, 0, 0, 1] ++ ie 182 [])], after := [⟨6, 1, [(62, [2])]⟩] }
  broken := { goal := .unlimitedReports, ids := [1], request := [(13, ie 81 [0, 0, 0, 1] ++ ie 182 [255, 255])], after := [⟨6, 1, [(62, [2]), (182, [255, 255])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unlimitedReportsNeedANullLength.watch : Watch unlimitedReportsNeedANullLength where read := observe (goalsSeen [.unlimitedReports])

def urrsResumed (s : PfcpStep) : List UrrResumed := match s.happens with
  | .acts _ (.resumesUrr x) => [x]
  | _ => []

/-- The CP function may resume the measurement of an inactive URR. When INAM was changed from 0 to 1, by setting it to 0; when the requested Number of Reports was reached, by a Number of Reports with a new value other than zero, or with a null length; when it was stopped with SUMPC and has ASPOC, by setting CIAM to 1 and INAM to 0; when its last PDR was removed, by associating PDRs with it. -/
abbrev inactiveUrrMayBeResumed : Rule UrrResumed where
  sources := [⟨"29.244", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.way = (match x.cause with | .flagged => .flag | .reportsDone => .newNumber | .chargingPaused => .flagWithCiam | .noPdr => .newPdr)
  respected := ⟨.reportsDone, .newNumber⟩
  broken := ⟨.reportsDone, .flag⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveUrrMayBeResumed.watch : Watch inactiveUrrMayBeResumed where read := observe urrsResumed

/-! ## Credit pool and linked reports -/

/-- The URR of the pool, and the URRs that share it. -/
def GoalSeen.pool {goals : List RuleGoal} (x : GoalSeen goals) : Elements := ((ruleWith x.after 6 (number x.value)).map (·.elements)).getD []

/-- For a Credit Pool in EPC, the CP function creates a URR with one Aggregated URRs IE for each URR that shares the pool, with its URR ID and its Multiplier, and with a threshold or quota of time or volume; and all the URRs that share the pool have a Linked URR ID set to the one of the pool. -/
abbrev creditPoolHasItsUrr : Rule (GoalSeen [.creditPool]) where
  sources := [⟨"29.244", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := ((x.pool.contents 118).length = x.ids.length ∧ ∀ i ∈ x.ids, ((x.pool.contents 118).any fun o => ((elementsOf o).first 120).any (number · == i) && (elementsOf o).has 119) = true) ∧ [31, 32, 73, 74].any x.pool.has = true ∧ ∀ i ∈ x.ids, ((ruleWith x.after 6 i).any fun u => (u.elements.contents 82).any (number · == number x.value)) = true
  respected := { goal := .creditPool, ids := [1], value := [0, 0, 0, 9], on := [.sxb], after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [0, 1, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0]), (118, ie 120 [0, 0, 0, 1] ++ ie 119 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0])]⟩] }
  broken := { goal := .creditPool, ids := [1], value := [0, 0, 0, 9], on := [.sxb], after := [⟨6, 1, [(62, [2]), (37, [2, 0, 0])]⟩, ⟨6, 9, [(62, [2]), (37, [0, 1, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0]), (118, ie 120 [0, 0, 0, 1] ++ ie 119 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creditPoolHasItsUrr.watch : Watch creditPoolHasItsUrr where read := observe (goalsSeen [.creditPool])

/-- For the URR of a Credit Pool, the CP function may set the reporting triggers for a threshold or quota of volume or time, and the method to volume, time or both, as the URRs that share the pool have it. -/
abbrev creditPoolMayReportAtItsLimits : Rule (GoalSeen [.creditPool]) where
  sources := [⟨"29.244", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["CP function"]
  applies _ := True
  demands x := ([(1, 2), (1, 3), (2, 1), (2, 2)].any fun t => armed x.pool t.1 t.2) = true ∧ ∀ i ∈ x.ids, ∀ u ∈ ruleWith x.after 6 i, u.elements.first 62 = x.pool.first 62
  respected := { goal := .creditPool, ids := [1], value := [0, 0, 0, 9], on := [.sxb], after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [0, 1, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0]), (118, ie 120 [0, 0, 0, 1] ++ ie 119 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0])]⟩] }
  broken := { goal := .creditPool, ids := [1], value := [0, 0, 0, 9], on := [.sxb], after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [1, 0, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0]), (118, ie 120 [0, 0, 0, 1] ++ ie 119 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creditPoolMayReportAtItsLimits.watch : Watch creditPoolMayReportAtItsLimits where read := observe (goalsSeen [.creditPool])

def poolQuotas (s : PfcpStep) : List PoolQuota := match s.happens with
  | .acts _ (.givesPoolQuota x) => [x]
  | _ => []

/-- The threshold or quota of a Credit Pool is the one that IETF RFC 4006 gives: the sum, over the Rating Groups, of the quota times the Multiplier. -/
abbrev poolLimitIsTheWeightedSum : Rule PoolQuota where
  sources := [⟨"29.244", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.given = weightedSum x.shares
  respected := ⟨[[100, 2], [50, 1]], 250⟩
  broken := ⟨[[100, 2], [50, 1]], 150⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolLimitIsTheWeightedSum.watch : Watch poolLimitIsTheWeightedSum where read := observe poolQuotas

/-- To have a usage report for one URR whenever one is generated for another, the CP function gives the first the reporting trigger Linked Usage Reporting and a Linked URR ID set to the URR ID of the other. -/
abbrev linkedReportHasTriggerAndUrr : Rule (GoalSeen [.linkedReport]) where
  sources := [⟨"29.244", "5.2.2.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, ((ruleWith x.after 6 i).any fun u => armed u.elements 1 8 && (u.elements.contents 82).any (number · == number x.value)) = true
  respected := { goal := .linkedReport, ids := [1], value := [0, 0, 0, 9], after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [2, 0, 0])]⟩] }
  broken := { goal := .linkedReport, ids := [1], value := [0, 0, 0, 9], after := [⟨6, 1, [(62, [2]), (37, [2, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [2, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def linkedReportHasTriggerAndUrr.watch : Watch linkedReportHasTriggerAndUrr where read := observe (goalsSeen [.linkedReport])

/-- The URR IDs to which each URR of these rules is linked. -/
def linksOf (rules : List SessionRule) : List (List Nat) := (rules.filter (·.kind == 6)).map fun u => (u.elements.contents 82).map number

/-- Several URRs may be linked to the same URR, and one URR may be linked to several. -/
abbrev severalUrrsMayBeLinked : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.2.4"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := (linksOf x.after).any (!·.isEmpty) = true
  demands x := (linksOf x.after).any (2 ≤ ·.length) = true ∨ twice (linksOf x.after).flatten = true
  respected := { after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 2, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [2, 0, 0])]⟩] }
  broken := { after := [⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [2, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalUrrsMayBeLinked.watch : Watch severalUrrsMayBeLinked where read := observe sessionsAsked

/-! ## End Markers -/

/-- The PDR for the data from the anchor or across N6 has a FAR that buffers, the one for the data buffered in the old I-UPF a FAR that forwards. -/
def buffersThenForwards {goals : List RuleGoal} (x : GoalSeen goals) : Bool := (x.pdr 0).any (fun p => (farsOf x.after p).any (acts · 1 3)) && (x.pdr 1).any fun p => (farsOf x.after p).any (acts · 1 2)

/-- During a UE Triggered Service Request, the SMF may give the new I-UPF, or the anchor UPF when the old I-UPF is not replaced, two PDRs: one for the downlink data from the anchor, or across N6, whose FAR buffers, and one for the data buffered in the old I-UPF, whose FAR forwards. -/
abbrev endMarkerMayNeedTwoPdrs : Rule (GoalSeen [.endMarkerAtNewUpf, .endMarkerAtAnchor]) where
  sources := [⟨"29.244", "5.2.2.5"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := buffersThenForwards x = true
  respected := { goal := .endMarkerAtNewUpf, ids := [1, 2], establishes := true, request := [(6, ie 81 [0, 0, 0, 1] ++ ie 37 [0, 0, 1])], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(108, [0, 0, 0, 2]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩, ⟨3, 2, [(44, [2, 0])]⟩, ⟨6, 1, [(37, [0, 0, 1])]⟩] }
  broken := { goal := .endMarkerAtNewUpf, ids := [1, 2], establishes := true, request := [(6, ie 81 [0, 0, 0, 1] ++ ie 37 [0, 0, 1])], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩, ⟨6, 1, [(37, [0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerMayNeedTwoPdrs.watch : Watch endMarkerMayNeedTwoPdrs where read := observe (goalsSeen [.endMarkerAtNewUpf, .endMarkerAtAnchor])

/-- To learn when the End Marker comes from the old I-UPF, the SMF relates to the PDR for the data buffered there a URR with the flag REEMR in its Reporting Triggers, in a Create URR: of the PFCP Session Establishment Request for a new I-UPF, of a Modification Request for the anchor UPF. -/
abbrev endMarkerIsAskedInACreateUrr : Rule (GoalSeen [.endMarkerAtNewUpf, .endMarkerAtAnchor]) where
  sources := [⟨"29.244", "5.2.2.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = decide (x.goal = .endMarkerAtNewUpf) ∧ ((x.pdr 1).any fun p => (p.elements.contents 81).any fun i => (rulesBy (·.create) x.request).any fun u => u.kind == 6 && u.id == number i && armed u.elements 3 1) = true
  respected := { goal := .endMarkerAtNewUpf, ids := [1, 2], establishes := true, request := [(6, ie 81 [0, 0, 0, 1] ++ ie 37 [0, 0, 1])], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(108, [0, 0, 0, 2]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩, ⟨3, 2, [(44, [2, 0])]⟩, ⟨6, 1, [(37, [0, 0, 1])]⟩] }
  broken := { goal := .endMarkerAtAnchor, ids := [1, 2], request := [(6, ie 81 [0, 0, 0, 1] ++ ie 37 [2, 0, 0])], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(108, [0, 0, 0, 2]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩, ⟨3, 2, [(44, [2, 0])]⟩, ⟨6, 1, [(37, [2, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endMarkerIsAskedInACreateUrr.watch : Watch endMarkerIsAskedInACreateUrr where read := observe (goalsSeen [.endMarkerAtNewUpf, .endMarkerAtAnchor])

/-- Once the UPF has told that the End Marker came, the SMF lets it send the buffered downlink data with a PFCP Session Modification Request that changes the Apply Action of the FAR of this PDR from BUFF to FORW. -/
abbrev bufferedDataIsSentAfterTheMarker : Rule (GoalSeen [.bufferedDataSent]) where
  sources := [⟨"29.244", "5.2.2.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.eachFar (fun f => acts f 1 2 && !acts f 1 3 && (ruleWith x.before 3 f.id).any (acts · 1 3)) = true
  respected := { goal := .bufferedDataSent, ids := [1], request := [(10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], before := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  broken := { goal := .bufferedDataSent, ids := [1], before := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedDataIsSentAfterTheMarker.watch : Watch bufferedDataIsSentAfterTheMarker where read := observe (goalsSeen [.bufferedDataSent])

end FiveG.Pfcp
