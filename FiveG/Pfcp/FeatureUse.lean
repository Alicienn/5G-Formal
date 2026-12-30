import FiveG.Pfcp.FeatureReading

/-! What the CP function may ask for only with the feature of the UP function that it needs, over the clauses 5.33 to 5.39 of 29.244. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- The CP function asks for each of these things only if the UP function announced the feature that it needs: N6 tunnels UN6TU, mapped addresses UMN6IP, the DSCP to PPI Control Information EPPPI, the marking for L4S EML4S, of PDU Sets PDUSM and of the end of a burst N6JEDB, the N6 jitter and the periodicities N6JEDB, the size of a burst, the time to the next one and the expedited transfer DYNTR, multiplexed media flows MUXMF, the MoQ relay MOQ, a connection to a proxy CONUDP or UDPOPT, media information in UDP options UDPOPT, the monitoring of the packet delay QFQM, of the congestion QMCON, of the data rate QMDRM and of the available bitrate QMABR, direct reports DRQOS, multicast MBS data MBSN4, and usage reports for MBS over N4mb MBSCH. -/
abbrev elementsNeedTheirFeature : Rule (RequestOptionTaken [.n6Tunnel, .mappedAddress, .dscpToPpi, .l4sMark, .pduSetMark, .burstEndMark, .n6Jitter, .burstSizeMark, .nextBurstMark, .expeditedTransfer, .mediaFlows, .moqControl, .proxyConnection, .mediaInUdpOption, .packetDelay, .congestion, .dataRate, .availableBitrate, .directReports, .multicastData, .mbsUsage]) where
  sources := [⟨"29.244", "5.33.7"⟩, ⟨"29.244", "5.36.2"⟩, ⟨"29.244", "5.38.0"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.1"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.5.1"⟩, ⟨"29.244", "5.38.5.2"⟩, ⟨"29.244", "5.38.5.3"⟩, ⟨"29.244", "5.38.5.4"⟩, ⟨"29.244", "5.38.6"⟩, ⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.2"⟩, ⟨"29.244", "5.38.2"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"29.244", "5.39.3.5"⟩, ⟨"29.244", "5.33.5"⟩, ⟨"29.244", "5.34.3.1"⟩, ⟨"29.244", "5.34.2.5"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.session.up.all (fun o => x.option.needs.any (upHas o)) = true
  respected := offered .n6Tunnel [pdr 1 9 [fromSide 1, ie 351 [9, 10, 9, 1, 2, 10, 9, 1, 1]] [farId 1], far 1 2]
  broken := offered .n6Tunnel [pdr 1 9 [fromSide 1, ie 351 [9, 10, 9, 1, 2, 10, 9, 1, 1]] [farId 1], far 1 2] (up := [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsNeedTheirFeature.watch : Watch elementsNeedTheirFeature where read := observe (requestOptions [.n6Tunnel, .mappedAddress, .dscpToPpi, .l4sMark, .pduSetMark, .burstEndMark, .n6Jitter, .burstSizeMark, .nextBurstMark, .expeditedTransfer, .mediaFlows, .moqControl, .proxyConnection, .mediaInUdpOption, .packetDelay, .congestion, .dataRate, .availableBitrate, .directReports, .multicastData, .mbsUsage])

/-- When the UP function announced the feature, the CP function may ask for these things when it establishes or modifies a session. -/
abbrev featuresMayBeUsed : Rule (RequestOptionTaken [.n6Tunnel, .mappedAddress, .dscpToPpi, .l4sMark, .pduSetMark, .burstEndMark, .n6Jitter, .burstSizeMark, .nextBurstMark, .expeditedTransfer, .mediaFlows, .moqControl, .proxyConnection, .mediaInUdpOption, .packetDelay, .congestion, .dataRate, .availableBitrate, .mbsUsage]) where
  sources := [⟨"29.244", "5.33.7"⟩, ⟨"29.244", "5.36.2"⟩, ⟨"29.244", "5.38.0"⟩, ⟨"29.244", "5.38.1"⟩, ⟨"29.244", "5.38.3"⟩, ⟨"29.244", "5.38.4.1"⟩, ⟨"29.244", "5.38.4.4"⟩, ⟨"29.244", "5.38.5.1"⟩, ⟨"29.244", "5.38.5.2"⟩, ⟨"29.244", "5.38.5.3"⟩, ⟨"29.244", "5.38.5.4"⟩, ⟨"29.244", "5.38.6"⟩, ⟨"29.244", "5.38.7.2"⟩, ⟨"29.244", "5.38.7.3"⟩, ⟨"29.244", "5.38.7.4"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.2"⟩, ⟨"29.244", "5.38.2"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"29.244", "5.39.3.5"⟩, ⟨"29.244", "5.34.2.5"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.session.up.any (fun o => x.option.needs.any (upHas o)) = true ∧ (x.option = .mbsUsage → .n4mb ∈ x.session.on)
  demands x := x.taken = true
  respected := offered .n6Tunnel [pdr 1 9 [fromSide 1, ie 351 [9, 10, 9, 1, 2, 10, 9, 1, 1]] [farId 1], far 1 2]
  broken := offered .n6Tunnel [pdr 1 9 [fromSide 1] [farId 1], far 1 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresMayBeUsed.watch : Watch featuresMayBeUsed where read := observe (requestOptions [.n6Tunnel, .mappedAddress, .dscpToPpi, .l4sMark, .pduSetMark, .burstEndMark, .n6Jitter, .burstSizeMark, .nextBurstMark, .expeditedTransfer, .mediaFlows, .moqControl, .proxyConnection, .mediaInUdpOption, .packetDelay, .congestion, .dataRate, .availableBitrate, .mbsUsage])

/-- A UPF that announces the monitoring of the available bitrate, QMABR, also announces the direct reporting of QoS monitoring events, DRQOS. -/
abbrev bitrateComesWithDirectReports : Rule FeaturesTold where
  sources := [⟨"29.244", "5.39.3.5"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := upHas x.features .bitrateMonitoring = true
  demands x := upHas x.features .directReporting = true
  respected := ⟨[.n4], [0x10, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0x20]⟩
  broken := ⟨[.n4], [0x10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0x20]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitrateComesWithDirectReports.watch : Watch bitrateComesWithDirectReports where read := observe featuresTold

end FiveG.Pfcp
