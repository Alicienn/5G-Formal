import FiveG.Mac.Events

/-! The MAC architecture, services, functions and channel structure (38.321 clause 4). The clause asks nothing of the entity: it describes a model. Here are its words, for the rules of clause 5 and of the later slices. -/
namespace FiveG.Mac
open FiveG.NrRlc (LogicalChannel)

/-- A transport channel, between MAC and the physical layer.
From: 38.321 4.2.2, 38.321 4.5.2 -/
inductive TransportChannel where
  | bch
  | dlSch
  | pch
  | ulSch
  | rach
  | slBch
  | slSch
deriving DecidableEq

/-- A link direction. `sidelinkTx`, `sidelinkRx`: the two sides of the sidelink, which Table 4.4-1 separates.
Differs: FiveG.X2ap.Direction is the direction of a bearer in X2AP, uplink or downlink only.
From: 38.321 4.4, 38.321 4.5.2 -/
inductive LinkDirection where
  | downlink
  | uplink
  | sidelinkTx
  | sidelinkRx
deriving DecidableEq

/-- The directions in which a transport channel runs (Table 4.5.2-1): a sidelink channel runs both ways of the sidelink. -/
def TransportChannel.directions : TransportChannel → List LinkDirection
  | .bch | .dlSch | .pch => [.downlink]
  | .ulSch | .rach => [.uplink]
  | .slBch | .slSch => [.sidelinkTx, .sidelinkRx]

/-- A function of the MAC sublayer.
From: 38.321 4.4 -/
inductive MacFunction where
  | mapping
  | multiplexing
  | demultiplexing
  | schedulingInformationReporting
  | harqErrorCorrection
  | logicalChannelPrioritization
  | overlappingResourcePriority
  | radioResourceSelection
deriving DecidableEq

/-- The directions in which a function is relevant (Table 4.4-1). The table gives no row to the priority handling between overlapping resources of one UE. -/
def MacFunction.directions : MacFunction → Option (List LinkDirection)
  | .mapping => some [.downlink, .uplink, .sidelinkTx, .sidelinkRx]
  | .multiplexing => some [.uplink, .sidelinkTx]
  | .demultiplexing => some [.downlink, .sidelinkRx]
  | .schedulingInformationReporting => some [.uplink, .sidelinkTx]
  | .harqErrorCorrection => some [.downlink, .uplink, .sidelinkTx, .sidelinkRx]
  | .logicalChannelPrioritization => some [.uplink, .sidelinkTx]
  | .radioResourceSelection => some [.sidelinkTx]
  | .overlappingResourcePriority => none

/-- A service of the MAC sublayer to upper layers, or of the physical layer to the MAC sublayer.
From: 38.321 4.3.1, 38.321 4.3.2 -/
inductive MacService where
  | dataTransfer
  | radioResourceAllocation
  | physicalDataTransfer
  | harqFeedbackSignalling
  | schedulingRequestSignalling
  | measurements
deriving DecidableEq

/-- What a logical channel carries (Table 4.5.3-1): control or traffic. `none` for a channel that 38.321 does not name.
From: 38.321 4.5.3 -/
def isControl : LogicalChannel → Option Bool
  | .bcch | .pcch | .ccch | .dcch | .mcch | .sbcch | .scch => some true
  | .dtch | .mtch | .stch => some false
  | .other => none

/-- The transport channels on which a logical channel can be mapped (Tables 4.5.4.2-1, 4.5.4.3-1 and 4.5.4.4-1). No logical channel is mapped on RACH.
From: 38.321 4.5.4.1, 38.321 4.5.4.2, 38.321 4.5.4.3, 38.321 4.5.4.4 -/
def mappable : LogicalChannel → List TransportChannel
  | .ccch | .dcch | .dtch => [.ulSch, .dlSch]
  | .bcch => [.bch, .dlSch]
  | .pcch => [.pch]
  | .mcch | .mtch => [.dlSch]
  | .sbcch => [.slBch]
  | .scch | .stch => [.slSch]
  | .other => []

/-- The MAC entities of a UE: one, or one for the MCG and one for the SCG, or, during DAPS handover, a source and a target one. Each one has its own timers, parameters, Serving Cells, C-RNTI and HARQ entities unless the text says otherwise.
From: 38.321 4.2.1, 38.321 4.2.2 -/
inductive MacEntityRole where
  | only
  | mcg
  | scg
  | dapsSource
  | dapsTarget
deriving DecidableEq

/-- How many of DL-SCH, UL-SCH and RACH a cell has, as the least and the most: on the SpCell one of each, on an SCell one DL-SCH and zero or one UL-SCH and RACH, on an LTM candidate cell zero or one RACH.
From: 38.321 4.2.2 -/
def channelsOf (kind : String) (t : TransportChannel) : Option (Nat × Nat) :=
  if kind == spCell then (if t == .dlSch || t == .ulSch || t == .rach then some (1, 1) else none)
  else if kind == sCell then (if t == .dlSch then some (1, 1) else if t == .ulSch || t == .rach then some (0, 1) else none)
  else if kind == ltmCandidate then (if t == .rach then some (0, 1) else none)
  else none

end FiveG.Mac
