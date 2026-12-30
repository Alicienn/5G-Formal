import FiveG.Pfcp.NodeExchanges

/-! Load control and overload control: the information that a UP function sends and what the CP function makes of it (29.244 6.2.3, 6.2.4.1 to 6.2.4.3), with the UE IP Address Usage Information (7.4.4.3.1) where the text asks for the same. Message throttling is in `Throttling.lean`; the elements of the LCI and of the OCI are rows of `NodeTables.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

def PfcpNode.supportSaid (n : PfcpNode) (c : Capability) : Option Bool := n.supported.get? (keyOfOctets (pack c))
def lastSentBy (s : PfcpStep) (n : String) : Option Travelling := (s.before.node n).lastSent
def lastReceivedBy (s : PfcpStep) (n : String) : Option Travelling := (s.before.node n).lastReceived

/-! ## What a node supports -/

/-- Something that a node supports or not. `loadControl`, `overloadControl`: it supports the feature.
From: 29.244 6.2.3.1, 29.244 6.2.4.1, 29.244 6.2.6.1 -/
structure CapabilitySupport where
  side : Side
  loadControl : Bool := false
  overloadControl : Bool := false
  capability : Capability
  supported : Bool
deriving DecidableEq
def capabilitySupports (s : PfcpStep) : List CapabilitySupport := match s.happens with
  | .acts n (.supports c b) => (s.before.node n).config.toList.map fun k => ⟨k.side, k.loadControl, k.overloadControl, c, b⟩
  | _ => []

/-- What a node may support, without being obliged to: load control, overload control, the PFD Management procedure, the Enhanced PFCP Association Release, the Activation and Deactivation of Pre-defined PDRs, the UE IP Address Usage Reporting, the PFD Enhancement, Reflective QoS, the Deferred PDR activation and deactivation, Ethernet PDU sessions, ATSSS, the restoration of the sessions of an FQ-CSID, a Group Id or an address, 5G VN Group Communication, Ultra Reliable Low Latency Communication, IPTV, the integration with a Time Sensitive Network or a Deterministic Network, time synchronization and time sensitive communication for an AF, the notification of the Pause of Charging in the user plane, L2TP, MBS charging, multicast MBS data over N4, the paging policy control, the marking for L4S, PDU Set based Handling, the N6 jitter and the End of Data Burst marking, the Handling of Payload Headers, and bundling; and a UP function each of the steering functionalities of ATSSS, the TSN talker and listener functionality, and the allocation of UE IP addresses, Framed Routing, dynamically changing traffic characteristics, multiplexed media flows, the MoQ relay, connect-UDP, UDP options, and subscriptions to its events over its service based interface. -/
abbrev featuresAreOptional : Rule CapabilitySupport where
  sources := [⟨"29.244", "6.2.3.1"⟩, ⟨"29.244", "6.2.4.1"⟩, ⟨"29.244", "6.2.5.1"⟩, ⟨"29.244", "5.16"⟩, ⟨"29.244", "5.18.1"⟩, ⟨"29.244", "5.19"⟩, ⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.21.3.2"⟩, ⟨"29.244", "5.2.1A.4"⟩, ⟨"29.244", "5.2.5.3"⟩, ⟨"29.244", "5.4.14"⟩, ⟨"29.244", "5.13.1"⟩, ⟨"29.244", "5.20.1"⟩, ⟨"29.244", "5.22.4"⟩, ⟨"29.244", "5.23.1"⟩, ⟨"29.244", "5.24.1"⟩, ⟨"29.244", "5.25"⟩, ⟨"29.244", "5.26.1"⟩, ⟨"29.244", "5.26A.1"⟩, ⟨"29.244", "5.30"⟩, ⟨"29.244", "5.31.1"⟩, ⟨"29.244", "5.34.2.5"⟩, ⟨"29.244", "5.34.3.1"⟩, ⟨"29.244", "5.36.2"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.1"⟩, ⟨"29.244", "5.41.1"⟩, ⟨"29.244", "6.5"⟩, ⟨"29.244", "5.38.5.1"⟩, ⟨"29.244", "5.38.6"⟩, ⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩, ⟨"29.244", "5.40"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.capability ∈ [.loadControl, .overloadControl, .pfdManagement, .enhancedRelease, .predefinedPdrs, .addressUsageReporting, .multipleValuePfds, .reflectiveQos, .deferredPdrs, .ethernetSessions, .atsss, .sessionRestoration, .groupCommunication, .lowLatency, .iptv, .timeSensitiveNetwork, .timeSensitiveCommunication, .deterministicNetwork, .pauseOfCharging, .l2tp, .mbsCharging, .multicastDelivery, .pagingPolicyControl, .l4sMarking, .pduSetMarking, .jitterMeasurement, .headerActions, .bundling] ∨ x.side = .up ∧ x.capability ∈ [.addressesByUp, .framedRouting, .mptcpSteering, .lowLayerSteering, .mpquicUdpSteering, .mpquicIpSteering, .mpquicEthernetSteering, .tsnTalker, .dynamicTraffic, .multiplexedMedia, .moqRelay, .connectUdp, .udpOption, .eventSubscription]
  demands x := x.supported = true
  respected := { side := .up, capability := .loadControl, supported := true }
  broken := { side := .up, capability := .loadControl, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresAreOptional.watch : Watch featuresAreOptional where read := observe capabilitySupports

/-- Who supports load control supports its sequence number and the Load Metric; who supports overload control supports its sequence number, the Overload Reduction Metric and the Period of Validity. -/
abbrev controlParametersSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩, ⟨"29.244", "6.2.4.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x :=
    x.loadControl = true ∧ x.capability ∈ [.loadSequenceNumber, .loadMetric] ∨ x.overloadControl = true ∧ x.capability ∈ [.overloadSequenceNumber, .reductionMetric, .periodOfValidity]
  demands x := x.supported = true
  respected := { side := .up, overloadControl := true, capability := .periodOfValidity, supported := true }
  broken := { side := .up, overloadControl := true, capability := .periodOfValidity, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlParametersSupported.watch : Watch controlParametersSupported where read := observe capabilitySupports

/-- A CP function that supports overload control supports the algorithm Loss for message throttling. -/
abbrev lossSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "6.2.4.4.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.side = .cp ∧ x.overloadControl = true ∧ x.capability = .lossAlgorithm
  demands x := x.supported = true
  respected := { side := .cp, overloadControl := true, capability := .lossAlgorithm, supported := true }
  broken := { side := .cp, overloadControl := true, capability := .lossAlgorithm, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossSupported.watch : Watch lossSupported where read := observe capabilitySupports

/-- What each function has to support: both the PFCP Association Setup initiated by the CP function; the UP function the allocation of F-TEIDs and the construction of End Marker packets; the CP function the allocation of UE IP addresses and prefixes. -/
def mandatoryCapabilities : List (Side × Capability) := [(.cp, .setupByCp), (.up, .setupByCp), (.up, .fteidByUp), (.up, .endMarkersByUp), (.cp, .addressesByCp)]
/-- A function supports what the text makes mandatory for it. -/
abbrev mandatoryCapabilitiesSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "6.2.6.1"⟩, ⟨"29.244", "5.3.2"⟩, ⟨"29.244", "5.5.1"⟩, ⟨"29.244", "5.8.1"⟩, ⟨"29.244", "5.21.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := (x.side, x.capability) ∈ mandatoryCapabilities
  demands x := x.supported = true
  respected := { side := .up, capability := .setupByCp, supported := true }
  broken := { side := .up, capability := .setupByCp, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryCapabilitiesSupported.watch : Watch mandatoryCapabilitiesSupported where read := observe capabilitySupports

/-- Both may also support the one initiated by the UP function. -/
abbrev setupByUpMayBeSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "6.2.6.1"⟩, ⟨"29.244", "5.8.1"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.capability = .setupByUp
  demands x := x.supported = true
  respected := { side := .up, capability := .setupByUp, supported := true }
  broken := { side := .up, capability := .setupByUp, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setupByUpMayBeSupported.watch : Watch setupByUpMayBeSupported where read := observe capabilitySupports

/-- Which of the two features are supported and activated in a node.
From: 29.244 6.2.3.1, 29.244 6.2.4.1 -/
structure ActiveControls where
  load : Bool
  overload : Bool
deriving DecidableEq
def activeControls (s : PfcpStep) : List ActiveControls := match s.happens with
  | .acts _ (.configured c) => [⟨c.loadControl, c.overloadControl⟩]
  | _ => []

/-- Load control and overload control may be supported and activated one without the other. -/
abbrev controlsAreIndependent : Rule ActiveControls where
  sources := [⟨"29.244", "6.2.3.1"⟩, ⟨"29.244", "6.2.4.1"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.load = true ∨ x.overload = true
  demands x := x.load ≠ x.overload
  respected := ⟨true, false⟩
  broken := ⟨true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlsAreIndependent.watch : Watch controlsAreIndependent where read := observe activeControls

/-! ## Sending the information -/

/-- A message that a UP function sends, one of those that can carry this information, or that carries it. `active`: the feature is supported and activated. `overload`: its state, if it is known. `instances`: how many IEs with this information are in the message.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
structure ControlCarried where
  control : Control
  active : Option Bool := none
  overload : Option Overload := none
  instances : Nat
deriving DecidableEq
/-- The messages extended with an LCI and an OCI IE (7.5.3.1, 7.5.5.1, 7.5.7.1, 7.5.8.1). -/
def extendedWithControl : List MessageKind := [.sessionEstablishmentResponse, .sessionModificationResponse, .sessionDeletionResponse, .sessionReportRequest]
def controlsCarried (s : PfcpStep) : List ControlCarried := match s.happens with
  | .passes m _ => if s.before.side m.source m.target != some .up then [] else
    let n := s.before.node m.source; let l := m.message.all
    [Control.load, .overload].filterMap fun c =>
      let i := (l.contents c.element).length
      if i = 0 && !(m.message.kind?.any extendedWithControl.contains) then none
      else some { control := c, active := n.config.map fun k => if c = .load then k.loadControl else k.overloadControl, overload := n.overload, instances := i }
  | _ => []

/-- The UP function may signal its load, and its overload when the incoming traffic grows, or is about to grow, beyond its capacity: it puts one instance of the information in a message that it sends. -/
abbrev mayTellItsLoad : Rule ControlCarried where
  sources := [⟨"29.244", "6.2.3.2"⟩, ⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.2"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.active = some true ∧ (x.control = .load ∨ x.control = .overload ∧ x.overload ∈ [some .approaching, some .present])
  demands x := x.instances = 1
  respected := { control := .load, active := some true, instances := 1 }
  broken := { control := .load, active := some true, instances := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellItsLoad.watch : Watch mayTellItsLoad where read := observe controlsCarried

/-- A message contains no more than one instance of the LCI IE, and of the OCI IE. -/
abbrev oneInstanceOfEach : Rule ControlCarried where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.control ∈ [.load, .overload] ∧ x.instances ≠ 0
  demands x := x.instances = 1
  respected := { control := .load, active := some true, instances := 1 }
  broken := { control := .load, instances := 2 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneInstanceOfEach.watch : Watch oneInstanceOfEach where read := observe controlsCarried

/-- Whether a message exists only to carry control information.
From: 29.244 6.2.3.2, 29.244 6.2.4.2 -/
structure ControlSignalling where
  control : Control
  onlyForIt : Bool
deriving DecidableEq
def controlSignallings (s : PfcpStep) : List ControlSignalling := match s.happens with
  | .acts _ (.sentOnlyToCarry c b) => [⟨c, b⟩]
  | _ => []

/-- Load and overload control information travels in messages that are sent anyway: it triggers no extra signalling. -/
abbrev controlAddsNoSignalling : Rule ControlSignalling where
  sources := [⟨"29.244", "6.2.3.2"⟩, ⟨"29.244", "6.2.4.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.control ∈ [.load, .overload]
  demands x := x.onlyForIt = false
  respected := ⟨.overload, false⟩
  broken := ⟨.overload, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlAddsNoSignalling.watch : Watch controlAddsNoSignalling where read := observe controlSignallings

/-- What calculating and transferring the information costs.
From: 29.244 6.2.3.2, 29.244 6.2.4.2 -/
structure ControlCost where
  control : Control
  significantLoad : Bool
  severeImpact : Bool
deriving DecidableEq
def controlCosts (s : PfcpStep) : List ControlCost := match s.happens with
  | .acts _ (.calculationCosts c a b) => [⟨c, a, b⟩]
  | _ => []

/-- Calculating and transferring the information adds no significant load to the node nor to its peers. -/
abbrev controlAddsNoLoad : Rule ControlCost where
  sources := [⟨"29.244", "6.2.3.2"⟩, ⟨"29.244", "6.2.4.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.control ∈ [.load, .overload]
  demands x := x.significantLoad = false
  respected := ⟨.overload, false, false⟩
  broken := ⟨.overload, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a packet does not show what its content cost"
def controlAddsNoLoad.watch : Watch controlAddsNoLoad where read := observe controlCosts

/-- Calculating the Overload Control Information should not severely impact the resources of the UP function. -/
abbrev overloadCalculationIsLight : Rule ControlCost where
  sources := [⟨"29.244", "6.2.4.2"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.control = .overload
  demands x := x.severeImpact = false
  respected := ⟨.overload, false, false⟩
  broken := ⟨.overload, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a packet does not show what its content cost"
def overloadCalculationIsLight.watch : Watch overloadCalculationIsLight where read := observe controlCosts

/-- Control information that a UP function sends, after some that it generated before, for this peer or another. `numbersReset`: its sequence numbers start again in between: a restart, or a roll-over. A message sent again is not a new one.
From: 29.244 6.2.3.3.2.1, 29.244 6.2.4.3.2.1 -/
structure InformationRenewed where
  control : Control
  before : Information
  now : Information
  numbersReset : Bool := false
deriving DecidableEq
def informationSent (s : PfcpStep) : List (Travelling × Control × Octets) := match s.happens with
  | .passes m _ => if (s.before.waiting.get? (requestKey m)).any fun q => q.2.message = m.message then [] else (controlsIn m.message.all).map fun (c, o) => (m, c, o)
  | _ => []
def informationRenewals (s : PfcpStep) : List InformationRenewed := (informationSent s).flatMap fun (m, c, o) =>
  let now := readInformation c o
  (((s.before.node m.source).generated.get? (informationKey c o)).filter (· != now)).toList.map fun old => ⟨c, old, now, resetSince (s.before.toldBy m.source m.target) old.number now.number⟩

/-- The sequence number is incremented when some of the information is modified, and not otherwise. That of the UE IP Address Usage Information is also incremented when only its validity timer is renewed: so each time that the information is given anew. -/
abbrev numberFollowsTheContent : Rule InformationRenewed where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩, ⟨"29.244", "5.21.3.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.numbersReset = false
  demands x := if x.control ≠ .addressUsage ∧ x.now.rest = x.before.rest then x.now.number = x.before.number else x.before.number < x.now.number
  respected := ⟨.load, { number := 7, metric := 20, rest := [(53, [20])] }, { number := 8, metric := 40, rest := [(53, [40])] }, false⟩
  broken := ⟨.load, { number := 7, metric := 20, rest := [(53, [20])] }, { number := 7, metric := 40, rest := [(53, [40])] }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Two that are the same in all are one and the same information, sent twice. -/
def numberFollowsTheContent.watch : Watch numberFollowsTheContent where read := observe informationRenewals

/-- The sequence number of some control information, and when the information was generated, as an unsigned integer.
From: 29.244 6.2.3.3.2.1, 29.244 6.2.4.3.2.1 -/
structure NumberFromTime where
  control : Control
  number : Nat
  generatedAt : Nat
deriving DecidableEq
def numbersFromTime (s : PfcpStep) : List NumberFromTime := match s.happens with
  | .acts n (.generatedAt c t) => (lastSentBy s n).toList.flatMap fun m => (m.message.all.contents c.element).map fun o => ⟨c, (readInformation c o).number, t⟩
  | _ => []

/-- The UP function may use the time when it generated the information as its sequence number. -/
abbrev timeMayBeTheNumber : Rule NumberFromTime where
  sources := [⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.control ∈ [.load, .overload]
  demands x := x.number = x.generatedAt
  respected := ⟨.load, 700, 700⟩
  broken := ⟨.load, 8, 700⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeMayBeTheNumber.watch : Watch timeMayBeTheNumber where read := observe numbersFromTime

/-- The metric that a UP function sends. `computed`: the value that it finds at that time, if it is known. `overload`: its state.
From: 29.244 6.2.3.3.2.2, 29.244 6.2.4.3.2.3, 29.244 7.4.4.3.1 -/
structure MetricSent where
  control : Control
  metric : Nat
  computed : Option Nat := none
  overload : Option Overload := none
deriving DecidableEq
def metricsSent (s : PfcpStep) : List MetricSent := (informationSent s).map fun (m, c, o) =>
  let n := s.before.node m.source; ⟨c, (readInformation c o).metric, n.value c, n.overload⟩

/-- A metric is between 0 and 100, both included. -/
abbrev metricIsAPercentage : Rule MetricSent where
  sources := [⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.metric ≤ 100
  respected := { control := .overload, metric := 30, computed := some 30, overload := some .present }
  broken := { control := .load, metric := 101 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metricIsAPercentage.watch : Watch metricIsAPercentage where read := observe metricsSent

/-- The Load Metric indicates the current load level, the Overload Reduction Metric the reduction of traffic that the sender requests, and the UE IP Address Usage Metric the current ratio of occupied addresses. -/
abbrev metricIsTheCurrentValue : Rule MetricSent where
  sources := [⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩, ⟨"29.244", "7.4.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.computed.isSome = true
  demands x := x.computed = some x.metric
  respected := { control := .overload, metric := 30, computed := some 30, overload := some .present }
  broken := { control := .load, metric := 20, computed := some 80 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metricIsTheCurrentValue.watch : Watch metricIsTheCurrentValue where read := observe metricsSent

/-- An Overload Reduction Metric of 0 says that the UP function is not in overload; another value signals that an overload occurs, or is about to. -/
abbrev reductionTellsOverload : Rule MetricSent where
  sources := [⟨"29.244", "6.2.4.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.control = .overload ∧ x.overload.isSome = true
  demands x := (x.metric = 0 → x.overload ≠ some .present) ∧ (x.metric ≠ 0 → x.overload ≠ some .none)
  respected := { control := .overload, metric := 30, computed := some 30, overload := some .present }
  broken := { control := .overload, metric := 0, overload := some .present }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reductionTellsOverload.watch : Watch reductionTellsOverload where read := observe metricsSent

/-- What the Overload Control Information that a UP function sends is about. `forNode`: it is to be associated with the Node ID; otherwise with the PFCP entity of the session. `flagged`: the AOCI flag is 1.
From: 29.244 6.2.4.3.1 -/
structure OverloadScope where
  forNode : Bool
  flagged : Bool
deriving DecidableEq
def overloadScopes (s : PfcpStep) : List OverloadScope := (informationSent s).flatMap fun (m, c, o) =>
  if c = .overload then ((s.before.node m.source).knows .overloadForNode).toList.map fun b => ⟨b, (readInformation c o).forNode⟩ else []

/-- The UP function may send Overload Control Information that is associated with its Node ID. -/
abbrev overloadMayBeOfTheNode : Rule OverloadScope where
  sources := [⟨"29.244", "6.2.4.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies _ := True
  demands x := x.forNode = true
  respected := ⟨true, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadMayBeOfTheNode.watch : Watch overloadMayBeOfTheNode where read := observe overloadScopes

/-- It then indicates so explicitly, and does not when the information is only for the PFCP entity of the session. -/
abbrev scopeIsIndicated : Rule OverloadScope where
  sources := [⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.flagged = x.forNode
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeIsIndicated.watch : Watch scopeIsIndicated where read := observe overloadScopes

/-- A parameter of a later version, for the information that a UP function sends.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
structure NewParameter where
  control : Control
  critical : Bool
  knownSupported : Bool
  included : Bool
deriving DecidableEq
def newParameters (s : PfcpStep) : List NewParameter := match s.happens with
  | .acts _ (.includesParameter c a b d) => [⟨c, a, b, d⟩]
  | _ => []

/-- The sender may include a parameter that is not critical, even if it does not know that the receiver supports it. -/
abbrev uncriticalParameterMayBeSent : Rule NewParameter where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .may
  actors := ["sender", "UP function"]
  applies x := x.control ∈ [.load, .overload] ∧ x.critical = false
  demands x := x.included = true
  respected := ⟨.load, false, false, true⟩
  broken := ⟨.load, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uncriticalParameterMayBeSent.watch : Watch uncriticalParameterMayBeSent where read := observe newParameters

/-- The sender includes a critical parameter only towards a receiver that is known to support it. -/
abbrev criticalParameterNeedsSupport : Rule NewParameter where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["sender", "UP function"]
  applies x := x.control ∈ [.load, .overload] ∧ x.critical = true ∧ x.included = true
  demands x := x.knownSupported = true
  respected := ⟨.load, true, true, true⟩
  broken := ⟨.load, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criticalParameterNeedsSupport.watch : Watch criticalParameterNeedsSupport where read := observe newParameters

/-! ## How often -/

/-- A change of the value, and whether it is advertised or found worth it. `small`: a small variation, that brings no useful improvement to the receiver; otherwise a larger one. `typicalConditions`: the sender is in its typical operating condition.
From: 29.244 6.2.3.3.2.2, 29.244 6.2.4.3.2.3 -/
structure MetricVariation where
  control : Control
  small : Bool
  typicalConditions : Bool := true
  advertised : Bool
deriving DecidableEq
def metricVariations (s : PfcpStep) : List MetricVariation := match s.happens with
  | .acts _ (.advertisesVariation c useful b) => if useful then [] else [⟨c, true, true, b⟩]
  | .acts _ (.enoughVariation c t b) => [⟨c, false, t, b⟩]
  | _ => []

/-- The sender should not advertise every small variation that brings no useful improvement to the receiver. -/
abbrev smallVariationsAreKept : Rule MetricVariation where
  sources := [⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩]
  strength := .should
  actors := ["sender", "UP function"]
  applies x := x.control ∈ [.load, .overload] ∧ x.small = true
  demands x := x.advertised = false
  respected := ⟨.load, true, true, false⟩
  broken := ⟨.load, true, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallVariationsAreKept.watch : Watch smallVariationsAreKept where read := observe metricVariations

/-- In its typical operating condition, a larger variation should be considered reason enough to advertise it. -/
abbrev largerVariationsAreEnough : Rule MetricVariation where
  sources := [⟨"29.244", "6.2.3.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩]
  strength := .should
  actors := ["sender", "UP function"]
  applies x := x.control ∈ [.load, .overload] ∧ x.small = false ∧ x.typicalConditions = true
  demands x := x.advertised = true
  respected := ⟨.load, false, true, true⟩
  broken := ⟨.load, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def largerVariationsAreEnough.watch : Watch largerVariationsAreEnough where read := observe metricVariations

/-- Whether new or updated information reaches the CP functions it is meant for with an acceptable delay: its purpose is still achieved.
From: 29.244 6.2.3.3.3, 29.244 6.2.4.3.3 -/
structure Propagation where
  control : Control
  withinAcceptableDelay : Bool
deriving DecidableEq
def propagations (s : PfcpStep) : List Propagation := match s.happens with
  | .acts _ (.propagates c b) => [⟨c, b⟩]
  | _ => []

/-- The sender ensures that new or updated information is propagated to its receivers within an acceptable delay. -/
abbrev newInformationArrivesInTime : Rule Propagation where
  sources := [⟨"29.244", "6.2.3.3.3"⟩, ⟨"29.244", "6.2.4.3.3"⟩]
  strength := .must
  actors := ["sender", "UP function"]
  applies x := x.control ∈ [.load, .overload]
  demands x := x.withinAcceptableDelay = true
  respected := ⟨.load, true⟩
  broken := ⟨.load, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what delay is acceptable is known only to the operator"
def newInformationArrivesInTime.watch : Watch newInformationArrivesInTime where read := observe propagations

/-- The way in which a sender chooses the messages that carry the information, and whether it uses it.
From: 29.244 6.2.3.3.3, 29.244 6.2.4.3.3 -/
structure InclusionChoice where
  control : Control
  way : InclusionWay
  used : Bool
deriving DecidableEq
def Control.ways : Control → List InclusionWay
  | .load => [.onlyWhenNew, .everyMessage, .periodically, .subsetOfMessages, .combination]
  | .overload => [.onlyWhenNew, .periodically, .subsetOfMessages, .combination]
  | .addressUsage => []
def inclusionChoices (s : PfcpStep) : List InclusionChoice := match s.happens with
  | .acts _ (.includesWhen c w) => [⟨c, w, true⟩]
  | _ => []

/-- The sender may include the information only when its value is new for the peer, periodically, in a subset of the messages, or in a combination of these; load control information also in every message extended with it. -/
abbrev waysOfInclusion : Rule InclusionChoice where
  sources := [⟨"29.244", "6.2.3.3.3"⟩, ⟨"29.244", "6.2.4.3.3"⟩]
  strength := .may
  actors := ["sender", "UP function"]
  applies x := x.way ∈ x.control.ways
  demands x := x.used = true
  respected := ⟨.load, .everyMessage, true⟩
  broken := ⟨.load, .everyMessage, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waysOfInclusion.watch : Watch waysOfInclusion where read := observe inclusionChoices

/-! ## Receiving the information -/

/-- Control information that a CP function received, and what it did with it. `stored`: what it had for the same peer. `storedValid`: this was still valid. `numbersReset`: the numbers of the sender start again in between. `holds`: what it has now. `takenAsChanged`: it takes the information as different from what it had. `discarded`: it discards it and goes on with the reduction in force.
From: 29.244 6.2.3.3.1, 29.244 6.2.3.3.2.1, 29.244 6.2.4.3.2.1 -/
structure InformationReceived where
  control : Control
  stored : Option Information
  storedValid : Bool := true
  numbersReset : Bool := false
  received : Information
  holds : Option Information := none
  takenAsChanged : Option Bool := none
  discarded : Option Bool := none
deriving DecidableEq
def receivedOf (s : PfcpStep) (n : String) (c : Control) : List InformationReceived := (lastReceivedBy s n).toList.flatMap fun m =>
  (m.message.all.contents c.element).take 1 |>.map fun o =>
    let (old, reset) := ((s.before.toldBy m.source n).previous.get? (informationKey c o)).getD (none, false)
    { control := c, stored := old.map (·.information), storedValid := old.all (·.validAt m.time), numbersReset := reset, received := readInformation c o }
def informationReceived (s : PfcpStep) : List InformationReceived := match s.happens with
  | .acts n (.holdsInformation c o) => (receivedOf s n c).map fun x => { x with holds := some (readInformation c o) }
  | .acts n (.takesAsChanged c b) => (receivedOf s n c).map fun x => { x with takenAsChanged := some b }
  | .acts n (.discards c b) => (receivedOf s n c).map fun x => { x with discarded := some b }
  | _ => []

/-- The receiver replaces the information that it stored, still valid, by the information received only if the sequence number received is higher. Without such information, it stores what it receives. -/
abbrev newestInformationIsKept : Rule InformationReceived where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "5.21.3.2"⟩]
  strength := .must
  actors := ["CP function", "receiver"]
  applies x := x.holds.isSome = true ∧ x.numbersReset = false
  demands x :=
    x.holds = some (match x.stored with | some old => if x.storedValid = true ∧ x.received.number ≤ old.number then old else x.received | none => x.received)
  respected := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 7, metric := 20 }, holds := some { number := 7, metric := 20 }, takenAsChanged := some false, discarded := some true }
  broken := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 6, metric := 40 }, holds := some { number := 6, metric := 40 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newestInformationIsKept.watch : Watch newestInformationIsKept where read := observe informationReceived

/-- When the sequence numbers were reset, by a roll-over or a restart, the receiver processes a number lower than the previous one. -/
abbrev lowerNumberAfterResetIsProcessed : Rule InformationReceived where
  sources := [⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩]
  strength := .must
  actors := ["CP function", "receiver"]
  applies x := x.control ∈ [.load, .overload] ∧ x.holds.isSome = true ∧ x.numbersReset = true ∧ ∃ old ∈ x.stored, x.received.number < old.number
  demands x := x.holds = some x.received
  respected := { control := .load, stored := some { number := 7, metric := 20 }, numbersReset := true, received := { number := 1, metric := 40 }, holds := some { number := 1, metric := 40 }, takenAsChanged := some true }
  broken := { control := .load, stored := some { number := 7, metric := 20 }, numbersReset := true, received := { number := 1, metric := 40 }, holds := some { number := 7, metric := 20 } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerNumberAfterResetIsProcessed.watch : Watch lowerNumberAfterResetIsProcessed where read := observe informationReceived

/-- The receiver uses the sequence number to determine whether the information has changed. -/
abbrev numberTellsTheChange : Rule InformationReceived where
  sources := [⟨"29.244", "6.2.3.3.2.1"⟩, ⟨"29.244", "6.2.4.3.2.1"⟩, ⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "5.21.3.2"⟩]
  strength := .must
  actors := ["CP function", "receiver"]
  applies x := x.takenAsChanged.isSome = true ∧ x.stored.isSome = true
  demands x := ∃ old ∈ x.stored, x.takenAsChanged = some (x.received.number != old.number)
  respected := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 7, metric := 20 }, holds := some { number := 7, metric := 20 }, takenAsChanged := some false, discarded := some true }
  broken := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 7, metric := 20 }, takenAsChanged := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberTellsTheChange.watch : Watch numberTellsTheChange where read := observe informationReceived

/-- Overload Control Information with the number of the previous one may be discarded, while the receiver goes on with the abatement procedures as before. -/
abbrev sameNumberMayBeDiscarded : Rule InformationReceived where
  sources := [⟨"29.244", "6.2.4.3.2.1"⟩]
  strength := .may
  actors := ["CP function", "receiver"]
  applies x := x.control = .overload ∧ x.discarded.isSome = true ∧ ∃ old ∈ x.stored, x.received.number = old.number
  demands x := x.discarded = some true
  respected := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 7, metric := 20 }, holds := some { number := 7, metric := 20 }, takenAsChanged := some false, discarded := some true }
  broken := { control := .overload, stored := some { number := 7, metric := 20 }, received := { number := 7, metric := 20 }, discarded := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameNumberMayBeDiscarded.watch : Watch sameNumberMayBeDiscarded where read := observe informationReceived

/-- What a CP function links the information to. `flagged`: the information says that it is for the Node ID.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
structure InformationLinked where
  control : Control
  flagged : Bool
  linkedTo : Scope
deriving DecidableEq
def informationLinks (s : PfcpStep) : List InformationLinked := match s.happens with
  | .acts n (.linksTo c x) => (receivedOf s n c).map fun r => ⟨c, r.received.forNode, x⟩
  | _ => []

/-- Load Control Information is linked to the Node ID of the UP function; Overload Control Information to the PFCP entity with the IP address of the UP F-SEID of the session, unless it says that it belongs to the Node ID. -/
abbrev informationHasItsScope : Rule InformationLinked where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.control ∈ [.load, .overload]
  demands x := x.linkedTo = if x.control = .load ∨ x.flagged = true then .nodeId else .sessionAddress
  respected := ⟨.overload, false, .sessionAddress⟩
  broken := ⟨.overload, false, .nodeId⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informationHasItsScope.watch : Watch informationHasItsScope where read := observe informationLinks

/-- The parameters of the information received, and those that the CP function takes into account together when it uses it: by their IE types.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
structure ParametersUsed where
  control : Control
  received : List Nat
  used : List Nat
deriving DecidableEq
def parametersUsed (s : PfcpStep) : List ParametersUsed := match s.happens with
  | .acts n (.usesParameters c l) => (receivedOf s n c).map fun r => ⟨c, r.received.rest.map (·.1), l⟩
  | _ => []

/-- The receiver considers all the parameters of one instance in conjunction, to select a UP function or to mitigate an overload. -/
abbrev parametersAreUsedTogether : Rule ParametersUsed where
  sources := [⟨"29.244", "6.2.3.3.1"⟩, ⟨"29.244", "6.2.4.3.1"⟩]
  strength := .must
  actors := ["CP function", "receiver"]
  applies x := x.control ∈ [.load, .overload]
  demands x := ∀ p ∈ x.received, p ∈ x.used
  respected := ⟨.overload, [53, 55], [53, 55]⟩
  broken := ⟨.overload, [53, 55], [53]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersAreUsedTogether.watch : Watch parametersAreUsedTogether where read := observe parametersUsed

/-- Control information received in a message, and whether the CP function was able to act on it.
From: 29.244 6.2.3.3.3, 29.244 6.2.4.3.3 -/
structure InformationActedOn where
  control : Control
  carriedBy : MessageKind
  ableToAct : Bool
deriving DecidableEq
def informationActedOn (s : PfcpStep) : List InformationActedOn := match s.happens with
  | .acts n (.actsOn c b) => (lastReceivedBy s n).toList.flatMap fun m => if (m.message.all.contents c.element).isEmpty then [] else m.message.kind?.toList.map fun k => ⟨c, k, b⟩
  | _ => []

/-- The receiver is prepared to receive the information in any message extended with it, and able to act on it. -/
abbrev anyMessageMayBringIt : Rule InformationActedOn where
  sources := [⟨"29.244", "6.2.3.3.3"⟩, ⟨"29.244", "6.2.4.3.3"⟩]
  strength := .must
  actors := ["CP function", "receiver"]
  applies x := x.control ∈ [.load, .overload] ∧ x.carriedBy ∈ extendedWithControl
  demands x := x.ableToAct = true
  respected := ⟨.load, .sessionReportRequest, true⟩
  broken := ⟨.load, .sessionReportRequest, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyMessageMayBringIt.watch : Watch anyMessageMayBringIt where read := observe informationActedOn

/-- Whether a CP function starts to mitigate an overload because of this information.
From: 29.244 6.2.3.1 -/
structure MitigationCause where
  control : Control
  mitigates : Bool
deriving DecidableEq
def mitigationCauses (s : PfcpStep) : List MitigationCause := match s.happens with
  | .acts _ (.mitigatesFor c b) => [⟨c, b⟩]
  | _ => []

/-- Load control triggers no overload mitigation, even if the UP function reports a high load. -/
abbrev loadTriggersNoMitigation : Rule MitigationCause where
  sources := [⟨"29.244", "6.2.3.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.control = .load
  demands x := x.mitigates = false
  respected := ⟨.load, false⟩
  broken := ⟨.load, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadTriggersNoMitigation.watch : Watch loadTriggersNoMitigation where read := observe mitigationCauses

/-- Information that a CP function received, and whether it relies on it at some time. `since`: when it received the last one with a new set of information. `validity`: how long that one is valid; `none`: without limit. Times are in microseconds.
From: 29.244 6.2.4.3.2.2, 29.244 7.4.4.3.1 -/
structure InformationInForce where
  control : Control
  metric : Nat
  since : Nat
  validity : Option Nat
  now : Nat
  relied : Bool
deriving DecidableEq
def informationInForce (s : PfcpStep) : List InformationInForce := match s.happens with
  | .acts n (.relies c p b) =>
    match (s.before.toldBy p n).held.toList.filter fun (k, _) => match c with | .load => k == 0 | .overload => k == 1 | .addressUsage => 2 ≤ k with
    | [(_, h)] => [⟨c, h.information.metric, h.since, h.information.validity, s.time, b⟩]
    | _ => []
  | _ => []

/-- The overload condition holds from the reception of the information until its Period of Validity expires; the period starts again with each new set of information, which then prevails. A metric of 0 says that the overload has ceased; that a message brings no information says nothing. -/
abbrev overloadLastsItsPeriod : Rule InformationInForce where
  sources := [⟨"29.244", "6.2.4.3.2.2"⟩, ⟨"29.244", "6.2.4.3.2.3"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.control = .overload
  demands x := x.relied = (x.metric != 0 && x.validity.all fun v => decide (x.now < x.since + v))
  respected := ⟨.overload, 30, 1000000, some 2000000, 2999999, true⟩
  broken := ⟨.overload, 30, 1000000, some 2000000, 3000000, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadLastsItsPeriod.watch : Watch overloadLastsItsPeriod where read := observe informationInForce

/-- The UE IP Address Usage Information is considered valid during the time of its Validity Timer, also when a later message brings none; then it is deleted. -/
abbrev usageLastsItsTime : Rule InformationInForce where
  sources := [⟨"29.244", "7.4.4.3.1"⟩, ⟨"29.244", "5.21.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.control = .addressUsage
  demands x := x.relied = x.validity.all fun v => decide (x.now < x.since + v)
  respected := ⟨.addressUsage, 30, 1000000, some 2000000, 2999999, true⟩
  broken := ⟨.addressUsage, 30, 1000000, some 2000000, 3000000, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageLastsItsTime.watch : Watch usageLastsItsTime where read := observe informationInForce

end FiveG.Pfcp
