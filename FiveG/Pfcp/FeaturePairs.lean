import FiveG.Pfcp.FeatureSubjects

/-! Pairs of rules about the same type, for the clauses 5.32 to 5.43 of 29.244, that no example settles: a situation for both, or a proof that there is none. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## QoS monitoring -/

/-- The congestion and the data rate of a QoS flow, with delay tolerant reports on events. -/
def congestionAndRate : MonitoringAsked := { control := [(124, [5]), (243, [80]), (244, [1]), (348, [5, 50, 50]), (246, [0, 0, 0, 5]), (335, [0, 0, 0, 0, 7])] }
/-- The available bitrate and the data rate, reported directly, with delay tolerant reports on events. -/
def bitrateAndRate : MonitoringAsked := { srr := [(295, ie 296 [97])], control := [(124, [5]), (243, [64, 1]), (244, [1]), (246, [0, 0, 0, 5]), (335, [0, 0, 0, 0, 7])] }
/-- The delay of the downlink, with periodic reports and reports on events. -/
def delayBothWays : MonitoringAsked := { control := [(124, [5]), (243, [1]), (244, [3]), (245, [1, 0, 0, 0, 9]), (246, [0, 0, 0, 5]), (64, [0, 0, 0, 9])] }
def congestion_rate : Agree congestionIsReportedOnEvents dataRateMayBeReportedBothWays := ⟨congestionAndRate, by decide +kernel⟩
def congestion_tolerant : Agree congestionIsReportedOnEvents delayTolerantReportsHaveATime := ⟨congestionAndRate, by decide +kernel⟩
def rate_tolerant : Agree dataRateMayBeReportedBothWays delayTolerantReportsHaveATime := ⟨congestionAndRate, by decide +kernel⟩
def rate_thresholds : Agree dataRateMayBeReportedBothWays eventReportsHaveThresholds := ⟨congestionAndRate, by decide +kernel⟩
def tolerant_thresholds : Agree delayTolerantReportsHaveATime eventReportsHaveThresholds := ⟨congestionAndRate, by decide +kernel⟩
def bitrate_rate : Agree bitrateIsReportedDirectly dataRateMayBeReportedBothWays := ⟨bitrateAndRate, by decide +kernel⟩
def bitrate_tolerant : Agree bitrateIsReportedDirectly delayTolerantReportsHaveATime := ⟨bitrateAndRate, by decide +kernel⟩
def thresholds_period : Agree eventReportsHaveThresholds periodicReportsHaveAPeriod := ⟨delayBothWays, by decide +kernel⟩
theorem bitrate_period : Apart bitrateIsReportedDirectly periodicReportsHaveAPeriod := ⟨fun x h k => by dsimp only at h k; grind⟩
theorem congestion_period : Apart congestionIsReportedOnEvents periodicReportsHaveAPeriod := ⟨fun x h k => by dsimp only at h k; grind⟩

/-! ## What a response returns, and features -/

/-- A request that asks for an ingress tunnel, a low layer multicast address, an N19mb tunnel and the address of the MoQ relay, and a response that has them all. -/
def allReturned : SessionAccepted :=
  { request := [(1, group 2 [ie 308 [4]]), (1, group 2 [ie 305 [1, 1], ie 21 [5]]), (300, ie 307 [1]), (385, [3])], answer := [(19, [1]), (8, ie 308 [1, 0, 9, 10, 0, 0, 3]), (303, ie 306 [1]), (311, fteidIs 4), (386, ie 387 [2, 10, 9, 0, 8])] }
def ingress_relay : Agree mbUpfReturnsItsAddresses moqRelayAddressIsReturned := ⟨allReturned, by decide +kernel⟩
def ingress_tunnel : Agree mbUpfReturnsItsAddresses mbsTunnelIsReturned := ⟨allReturned, by decide +kernel⟩
def tunnel_relay : Agree mbsTunnelIsReturned moqRelayAddressIsReturned := ⟨allReturned, by decide +kernel⟩
def bitrate_together : Agree bitrateComesWithDirectReports featuresGoTogether := ⟨⟨[.n4], allUpFeatures⟩, by decide +kernel⟩

end FiveG.Pfcp
