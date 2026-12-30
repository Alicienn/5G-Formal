import FiveG.Gtpu.Events
import FiveG.Pfcp.Seid

/-! What can happen to the nodes that speak PFCP (29.244), CP functions and UP functions, and how to write it down.
The rules of the node related procedures (6.2, 7.4) and of the PFCP sessions (5.3 to 5.31, 5.32 to 5.43, 6.3), of the delivery of messages (6.4, 6.5) and of errors (7.6) read their situations from this vocabulary. The rules of the header (`Header.lean`, `Seid.lean`) read only the messages.

## Writing a course of events

A course of events is a `List Event`. A message on its way is one event, written with its real octets, and it concerns both nodes: the source sends it and the target receives it. All the rest is what one node does or knows inside, an act:

    say 1 0 "smf" (PfcpAct.configured { side := .cp, nodeId := [0, 10, 0, 0, 1] }),
    say 2 0 "upf" (PfcpAct.configured { side := .up, nodeId := [0, 10, 0, 0, 2] }),
    passes 3 10 "smf" "upf" (nodeMessage .associationSetupRequest 1 [ie 60 [0, 10, 0, 0, 1], ie 96 [0, 0, 0, 0]]),
    say 4 20 "upf" (PfcpAct.storesIdentifier "smf" [0, 10, 0, 0, 1]),
    passes 5 30 "upf" "smf" (nodeMessage .associationSetupResponse 1 [ie 60 [0, 10, 0, 0, 2], ie 19 [1], ie 96 [0, 0, 0, 0]]),
    say 6 900 "upf" PfcpAct.settled

`say number time node act` and `story first node [act, act, ...]` are those of GTP-U (`FiveG/Gtpu/Events.lean`). Numbers increase. **The time is in microseconds**; the periods that a message announces are counted with it.
A name stands for one PFCP entity. `ie type content` is an information element, `group type [ie .., ie ..]` a grouped one, `nodeMessage` and `sessionMessage` make well-formed messages; use `compose`, or write the octets, for the others.
Without `configured`, a node named `upf`, `mb-upf`, `sgw-u`, `pgw-u` or `tdf-u` is a UP function, its peers are CP functions, and the name gives the reference point: a capture is judged this way. A node configured is what its configuration says.

## Order

* Start with `configured` for each node that you judge, then what exists already: `associated`, `sessionSet`, `holdsPfds`.
* **What decides a message is written before it**: `fact`, `circumstance`, `computes`, `overloadIs`, `wantsPfds`, `looksUp`, `finds`, `handled`, `couldAcceptPart`, `couldNotApply`, `wantsRules`, `hasAssigned`, `suspends`, `losesBearer`, `wantsMeasurements`, `sliceTimerIs`, `mustReport`, `pathChanges`, `endsSession`, `leavesReports`.
* **What a node says of a message that it sent is written after it**, before its next message: `sentFor`, `sentOnlyToCarry`, `elementTrue`, `generatedAt`, `includesParameter`, `provisionsFor`, `wantsPrefix`, `sendsTo`, `changesClassifier`, `wants`, `sessionStandsFor`, `writesFilter`, `resumesUrr`, `pursues`, `meant`.
* **What a node does with a message that it received is written after it**, before the next message that it receives: `handled`, `holdsInformation`, `takesAsChanged`, `discards`, `linksTo`, `usesParameters`, `actsOn`, `believesDone`, `treatsAsPartial`, `holdsElement`, `storesIdentifier`, `sessionsHeld`, `associationHeld`, `measures`, `appliesPriority`, `holdsRules`, `did`, `measuresUe`, `learnsInspection`. `holdsRules` comes after the response, since this says what was accepted. `holdsPfds` is also the result of a PFD Management Request when it comes after `handled`.
* **What a node does with packets, usage and rules is written when it happens**, at any place: `handles`, `updatesInstances`, `writesField`, `takesPresence`, and the acts named by a verb with a structure of their own, from `looksUpPdr` to `checksTag`, then `serves`, those from `storesProxyEntry` to `addsAPathDelay`, `treatsElement`, `takesValue`, `usesStack`, `sendsBetween` and `selectsItsAddress`. Each says by itself all that it is judged on.
* **Say `settled` when the node has had all the time that it needs**: a request that it did not answer, a report or a release that it owes and did not send, will not come any more. Without it, an answer is missed only when this node sends something else more than ten seconds after the request, or when a minute has passed.

## What the nodes remember, and what changes it

* `configured`: the first one makes the node known. A later one replaces the whole configuration and nothing else.
* `restarted`: replaces the start time of the configuration. The node forgets its sessions, its PFDs and what it computed, and may start its control sequence numbers again; its associations are gone. The facts and the configuration stay. What its peers remember stays too.
* `associated`: the association exists from now on, with these features announced on both sides. It replaces what an earlier one with the same peer said. No session is deleted.
* `fact f b`: replaces what was said of the same `f`, until the next one.
* `circumstance what b`: replaces what was said of the same words `what`, until the next one. A condition of the session tables that is not one of the `Fact`s is judged with it: say it true before the message whose content depends on it, and false when it no longer holds.
* `sessionSet s`: one more session, or, if the node has one with this `id`, `s` replaces all that was said of it, also what `s` leaves by default. `sessionGone id`: it is no longer there.
* `computes c n`: replaces the last value for the same `c`. `overloadIs`: replaces the last state. `holdsPfds l`, `wantsPfds l`: replace the whole list.
* `handled`, `couldAcceptPart`, `couldNotApply`: hold for the last request received, and are forgotten when the next message comes.
* `wantsRules`, `suspends`, `losesBearer`, `sliceTimerIs`: hold until the next PFCP Session Modification Request of the node, `losesBearer` also until its next Session Deletion Request, `wantsMeasurements` until its next Session Establishment or Modification Request; `hasAssigned` until its next message. Each replaces the last one that waits.
* `finds`, `usageThreshold`, `knowsPredefined`: replace what was said before, for the same peer in the case of `finds`.
* `leavesReports`: holds until the next message that the node sends or receives.
* `mustReport`: the UP function owes this report until it sends a PFCP Session Report Request for this session with the bit of this reason in the Report Type. `pathChanges`: it owes a PFCP Node Report about this peer until it sends one that has a report of this kind with its address. A report that is owed when the node says `settled` will not come any more.
* `endsSession id`: the PFCP Session Report Requests that the UP function sends for this session from now on are those of its deletion, the last one being the one before `sessionGone id` or `settled`.
* `idleFor`: when the timer provisioned for the session, or for the URR, is not zero and shorter, the UP function owes from then on a report of this inactivity, as if `mustReport` said so; for a session, only if it has sent none since the timer was provisioned. Say it again after a new timer came, if the packets are still missing.
* `looksUp`: holds until the node sends an Association Setup Request to this peer.
* `releaseExpires`: the peer is late to release the association. Nothing is deleted by that: write `releasesLocally`.
* `supports c b`: replaces what was said of the same `c`. `stopsDetecting`: holds until the next one.
* `releasesLocally peer true`: the association is gone.
* **A request** waits for its response until one comes back with its sequence number, or until its receiver says `settled`. Sent again, it is still the same request.
* **An accepted Association Setup Response** makes a new association in the place of the one that existed: what the two nodes announced in the setup counts from now on, and a release under way is forgotten. It deletes no session in this memory: say `sessionsHeld` for the result, and then `sessionGone` for those that are not retained.
* **An accepted Association Release Response** ends the association. For the sessions, the same.
* **An Association Update Request** with the flag PARPS, with a PFCP Association Release Request or with a Graceful Release Period starts a release under way. PARPS also makes every session one for which no report was sent since.
* **The Node ID** of a setup message replaces what the same node said before; one in another message does not.
* **The Features IEs** of the messages of an association replace what the same node announced to the same peer before.
* **Control information** (LCI, OCI, UE IP Address Usage Information) replaces, for its receiver, what it had from the same peer when its number is higher, or the sender has reset its numbers, or what it had is no longer valid. Its period then starts again. Otherwise nothing changes.
* **A Session Set Modification Request** gives an alternative address to the sessions that it names; a later one for the same sessions replaces it.
* **A Session Report Request** marks the session of its CP SEID as reported; a **Session Deletion Request**, the one of its UP SEID as asked for deletion, until its CP SEID comes in another Establishment Request. No other session message changes the list of the sessions of a node: `sessionSet` and `sessionGone` tell it.
* **The rules of a session** are remembered apart, for the UP function and the UP SEID, from the messages alone. An Establishment Response with the cause "success" starts them with what its request creates. A Modification Response with this cause changes them as its request says: Create adds, Remove takes away the rule and what refers to it, Update replaces the IEs that it has, and takes away those that it has with a null length; the rest stays. After a partial acceptance they are unknown. An accepted Deletion Response ends them, and so does an accepted answer to a Session Report Request with PSDBU. A rejection changes nothing. The last UR-SEQN of each URR is remembered with them, from the usage reports that pass; a URR removed is forgotten. `sessionSet` with `rules` in a UP function replaces them; without `rules`, it leaves them.
* `treatsElement`, `meant` and `takesValue` change nothing: `meant` is judged with the last message that the node sent, the two others by what they say.
  The deeds and circumstances that the elements of 8.2.76 to 8.2.282 added to `ElementDeed` and `ElementCircumstance`, at the end of their lists so that older courses read the same, change nothing either.
* `serves`, `pursues` and the acts from `storesProxyEntry` to `addsAPathDelay` change nothing: a state that they speak of, such as an access that is lost or a tunnel that is removed, is said again in the circumstances of each act.
* `updatesInstances` says by itself what the UPF held before and holds after, and is not remembered; `writesField` and `takesPresence` are not either.
* `usesStack`, `sendsBetween` and `selectsItsAddress` change nothing, not even the address known for a session: a capture of `captures/` keeps neither addresses nor ports, so each of these acts says by itself all that it is judged on.
* No other act changes anything: it is judged with what the nodes remember, and forgotten.

## What is not written

* **The messages are complete**: if one is not written, it did not pass.
* **All the rest is optional.** What is not written is unknown, and no rule is judged on it. What is written is taken as it is, right or wrong. To say that something was *not* done, use the act with `false`, or write the list without it.
* An association that the course does not show and no `associated` tells is unknown for a node without `configured`; for a configured one, it does not exist.

## Adding to it

A later slice adds constructors to `PfcpAct`, with their words in the instance of `Said`, and fields with a default value at the end of the structures: what was written before is then read in the same way. The words all begin with `PFCP`, so that acts of GTP-U or NGAP can be mixed in the same course. For PFCP sessions, the message with its octets says the rules (PDR, FAR, URR, QER) that a CP function gives; `SessionFacts` is the place for what a node holds of a session.
Say in this header what each new act does to a state that exists. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)
export FiveG.Gtpu (Packs pack unpack packsIn join partsOf part Said say story)

instance : Packs String := ⟨fun s => s.toList.flatMap fun c => octets 3 c.toNat, fun o => String.ofList ((List.range (o.length / 3)).map fun i => Char.ofNat (number ((o.drop (3 * i)).take 3)))⟩
instance : Packs Interface := packsIn [.sxa, .sxb, .sxc, .n4, .n4mb] .n4


/-- The two functions that speak PFCP.
From: 29.244 6.2.1
Also: CP function, UP function -/
inductive Side where
  | cp
  | up
deriving DecidableEq
instance : Packs Side := packsIn [.cp, .up] .cp

/-- The control information that one IE carries: LCI, OCI, or the usage of UE IP addresses.
From: 29.244 6.2.3.1, 29.244 6.2.4.1, 29.244 7.4.4.3.1
Also: LCI, OCI, UE IP Address Usage Information -/
inductive Control where
  | load
  | overload
  | addressUsage
deriving DecidableEq
instance : Packs Control := packsIn [.load, .overload, .addressUsage] .load

/-- How the signalling traffic offered to a UP function compares with its capacity. `approaching`: it is about to grow beyond it.
From: 29.244 6.2.4.1, 29.244 6.2.4.2 -/
inductive Overload where
  | none
  | approaching
  | present
deriving DecidableEq
instance : Packs Overload := packsIn [.none, .approaching, .present] .none

/-- What control information is about: the whole node, known by its Node ID, or only the PFCP entity with the IP address in the UP F-SEID of the session over which the information came.
From: 29.244 6.2.3.3.1, 29.244 6.2.4.3.1 -/
inductive Scope where
  | nodeId
  | sessionAddress
deriving DecidableEq
instance : Packs Scope := packsIn [.nodeId, .sessionAddress] .nodeId

/-- What a node may have to support. `sequenceNumber`, `loadMetric`, `reductionMetric`, `periodOfValidity`: the parameters. `lossAlgorithm`: message throttling with the algorithm Loss. `pfdManagement`: the PFCP PFD Management procedure. `setupByCp`, `setupByUp`: the PFCP Association Setup initiated by that function. The three controls stand for the features.
`endMarkersByUp`: constructing End Marker packets in the UP function. `fteidByUp`: allocating F-TEIDs in the UP function. `addressesByCp`, `addressesByUp`: allocating UE IP addresses and prefixes in that function. `enhancedRelease`: the Enhanced PFCP Association Release. `predefinedPdrs`: the Activation and Deactivation of Pre-defined PDRs. `addressUsageReporting`: UE IP Address Usage Reporting. `trace`: Signalling based Trace. `ueMeasurements`: UE level measurements. `framedRouting`: Framed Routing.
`pdiOptimization`: the PDI Optimization. `multipleValuePfds`: the PFD Enhancement. `deferredPdrs`: the Deferred PDR activation and deactivation. `ethernetSessions`: Ethernet PDU sessions. `reflectiveQos`: Reflective QoS. `trafficSteering`: Traffic Steering; `steeringMetadata`: and using Metadata with it. `redirectionByUp`: the enforcement of traffic redirection in the UP function. `extendedNotification`: the Extended DL Buffering Notification Control. `anchorRelocation`: the Ethernet PDU session relocation procedure. `partialSuccess`: PFCP session establishment or modification with Partial Success. `relocationBuffering`: buffering uplink packets while an edge application server is relocated. `addressReplacement`: replacing the IP addresses and ports of the inner packet. `dnsSteering`: steering DNS traffic by the domain that a query asks for. `directReporting`: reporting QoS monitoring events directly to a consumer. `n6DelayMeasurement`: measuring and reporting the N6 delay. `mbsCharging`: MBS charging. `perSliceResources`: allocating resources by Network Instance and S-NSSAI, when the operator has also configured the UP function to do so. `l4sMarking`: ECN marking for L4S. `pduSetMarking`: PDU Set based Handling. `dynamicTraffic`: dynamically changing traffic characteristics. `multiplexedMedia`: telling multiplexed media flows apart. `moqRelay`: the MoQ relay. `connectUdp`: media related information over N6 with connect-UDP. `udpOption`: media related information over N6 in UDP options. `congestionMonitoring`: monitoring the congestion of a QoS flow. `rateMonitoring`: monitoring the data rate of a QoS flow. `bitrateMonitoring`: monitoring the available bitrate of a QoS flow. `eventSubscription`: subscription to its events over its service based interface. `pagingPolicyControl`: the Enhanced Provisioning of the Paging Policy Indicator. `multicastDelivery`: multicast MBS data over N4. `jitterMeasurement`: the N6 jitter and the End of Data Burst marking. `headerActions`: the Handling of Payload Headers. `bundling`: bundling messages in one packet. `partialPfds`: the PFD Management procedure with partial success.
`atsss`: Access Traffic Steering, Switching and Splitting; `mptcpSteering`: the MPTCP steering functionality; `lowLayerSteering`: the ATSSS-LL steering functionality; `mpquicUdpSteering`: the MPQUIC-UDP steering functionality; `mpquicIpSteering`: the MPQUIC-IP one; `mpquicEthernetSteering`: the MPQUIC-E one; `sessionRestoration`: the restoration of the PFCP sessions of an FQ-CSID, a Group Id or an address of the CP function; `groupCommunication`: 5G VN Group Communication; `lowLatency`: Ultra Reliable Low Latency Communication; `redundantTransport`: redundant transmission at the transport layer; `flowMonitoring`: QoS monitoring of the packet delay per QoS flow per UE; `pathMonitoring`: QoS monitoring per GTP-U path; `iptv`: IPTV; `timeSensitiveNetwork`: integration with a Time Sensitive Network; `timeSensitiveCommunication`: time synchronization and time sensitive communication asked by an AF; `deterministicNetwork`: integration in a Deterministic Network; `directTscReporting`: direct reporting of TSC management information events; `tsnTalker`: the TSN talker and listener functionality; `deliveryStatus`: the downlink data delivery status with buffering in the UPF; `pauseOfCharging`: the notification of the start of the Pause of Charging in the user plane; `l2tp`: L2TP.
`ipv4`, `ipv6`: this version of IP for PFCP; `userPlaneIpv4`, `userPlaneIpv6`: for the GTP-U packets between the two functions.
From: 29.244 4.1, 29.244 4.3.1, 29.244 5.2.1A.2, 29.244 5.2.1A.4, 29.244 5.2.4.1, 29.244 5.2.5.3, 29.244 5.2.9, 29.244 5.3.2, 29.244 5.4.7, 29.244 5.4.8, 29.244 5.4.14, 29.244 5.5.1, 29.244 5.13.1, 29.244 5.13.6, 29.244 5.15, 29.244 5.15A.1, 29.244 5.16, 29.244 5.18.1, 29.244 5.19, 29.244 5.21.1, 29.244 5.21.3.2, 29.244 6.2.3.1, 29.244 6.2.4.1, 29.244 6.2.5.1, 29.244 6.2.6.1, 29.244 5.20.1, 29.244 5.22.4, 29.244 5.23.1, 29.244 5.24.1, 29.244 5.24.3, 29.244 5.24.4.1, 29.244 5.24.5.1, 29.244 5.25, 29.244 5.26.1, 29.244 5.26.3.2, 29.244 5.26A.1, 29.244 5.28.1, 29.244 5.30, 29.244 5.31.1, 29.244 5.32.3, 29.244 5.33.3, 29.244 5.33.4, 29.244 5.33.5, 29.244 5.33.8.1, 29.244 5.34.2.5, 29.244 5.35.1, 29.244 5.38.1, 29.244 5.38.3, 29.244 5.38.5.1, 29.244 5.38.6, 29.244 5.38.7.2, 29.244 5.38.7.3, 29.244 5.38.7.4, 29.244 5.39.3.3, 29.244 5.39.3.4, 29.244 5.39.3.5, 29.244 5.40, 29.244 5.36.2, 29.244 5.34.3.1, 29.244 5.38.4.1, 29.244 5.41.1, 29.244 6.5, 29.244 5.42 -/
inductive Capability where
  | loadControl
  | overloadControl
  | loadSequenceNumber
  | loadMetric
  | overloadSequenceNumber
  | reductionMetric
  | periodOfValidity
  | lossAlgorithm
  | pfdManagement
  | setupByCp
  | setupByUp
  | endMarkersByUp
  | fteidByUp
  | addressesByCp
  | addressesByUp
  | enhancedRelease
  | predefinedPdrs
  | addressUsageReporting
  | trace
  | ueMeasurements
  | framedRouting
  | pdiOptimization
  | multipleValuePfds
  | deferredPdrs
  | ethernetSessions
  | reflectiveQos
  | trafficSteering
  | steeringMetadata
  | redirectionByUp
  | extendedNotification
  | anchorRelocation
  | partialSuccess
  | atsss
  | mptcpSteering
  | lowLayerSteering
  | mpquicUdpSteering
  | mpquicIpSteering
  | mpquicEthernetSteering
  | sessionRestoration
  | groupCommunication
  | lowLatency
  | redundantTransport
  | flowMonitoring
  | pathMonitoring
  | iptv
  | timeSensitiveNetwork
  | timeSensitiveCommunication
  | deterministicNetwork
  | directTscReporting
  | tsnTalker
  | deliveryStatus
  | pauseOfCharging
  | l2tp
  | relocationBuffering
  | addressReplacement
  | dnsSteering
  | directReporting
  | n6DelayMeasurement
  | mbsCharging
  | perSliceResources
  | l4sMarking
  | pduSetMarking
  | dynamicTraffic
  | multiplexedMedia
  | moqRelay
  | connectUdp
  | udpOption
  | congestionMonitoring
  | rateMonitoring
  | bitrateMonitoring
  | eventSubscription
  | pagingPolicyControl
  | multicastDelivery
  | jitterMeasurement
  | headerActions
  | bundling
  | partialPfds
  | ipv4
  | ipv6
  | userPlaneIpv4
  | userPlaneIpv6
deriving DecidableEq
instance : Packs Capability := packsIn [.loadControl, .overloadControl, .loadSequenceNumber, .loadMetric, .overloadSequenceNumber, .reductionMetric, .periodOfValidity, .lossAlgorithm, .pfdManagement, .setupByCp, .setupByUp, .endMarkersByUp, .fteidByUp, .addressesByCp, .addressesByUp, .enhancedRelease, .predefinedPdrs, .addressUsageReporting, .trace, .ueMeasurements, .framedRouting, .pdiOptimization, .multipleValuePfds, .deferredPdrs, .ethernetSessions, .reflectiveQos, .trafficSteering, .steeringMetadata, .redirectionByUp, .extendedNotification, .anchorRelocation, .partialSuccess, .atsss, .mptcpSteering, .lowLayerSteering, .mpquicUdpSteering, .mpquicIpSteering, .mpquicEthernetSteering, .sessionRestoration, .groupCommunication, .lowLatency, .redundantTransport, .flowMonitoring, .pathMonitoring, .iptv, .timeSensitiveNetwork, .timeSensitiveCommunication, .deterministicNetwork, .directTscReporting, .tsnTalker, .deliveryStatus, .pauseOfCharging, .l2tp, .relocationBuffering, .addressReplacement, .dnsSteering, .directReporting, .n6DelayMeasurement, .mbsCharging, .perSliceResources, .l4sMarking, .pduSetMarking, .dynamicTraffic, .multiplexedMedia, .moqRelay, .connectUdp, .udpOption, .congestionMonitoring, .rateMonitoring, .bitrateMonitoring, .eventSubscription, .pagingPolicyControl, .multicastDelivery, .jitterMeasurement, .headerActions, .bundling, .partialPfds, .ipv4, .ipv6, .userPlaneIpv4, .userPlaneIpv6] .loadControl

/-- Why a node starts a procedure. `establishSession`, `modifySession`, `deleteSession`: for a PFCP session. `reportSession`: to report what is related to one PFCP session. `requestEndMarkers`: to make the UP function construct and send End Marker packets.
From: 29.244 5.3.2, 29.244 6.3.2.1, 29.244 6.3.3.1, 29.244 6.3.4.1, 29.244 6.3.5.1, 29.244 6.2.6.1, 29.244 6.2.7.1, 29.244 6.2.8.1, 29.244 6.2.9.1, 29.244 7.4.6.1, 29.244 7.4.7.1 -/
inductive Purpose where
  | setUpAssociation
  | modifyAssociation
  | endAssociation
  | reportNodeInformation
  | deleteSessionsOfPartialFailure
  | moveSessionReports
  | provisionPfds
  | establishSession
  | modifySession
  | deleteSession
  | reportSession
  | requestEndMarkers
deriving DecidableEq
instance : Packs Purpose := packsIn [.setUpAssociation, .modifyAssociation, .endAssociation, .reportNodeInformation, .deleteSessionsOfPartialFailure, .moveSessionReports, .provisionPfds, .establishSession, .modifySession, .deleteSession, .reportSession, .requestEndMarkers] .setUpAssociation

/-- What a message is related to: priority traffic (eMPS), an emergency, or another type of session.
From: 29.244 6.2.4.5.1 -/
inductive Traffic where
  | priority
  | emergency
  | other
deriving DecidableEq
instance : Packs Traffic := packsIn [.priority, .emergency, .other] .priority

/-- What becomes of a throttled request: sent to an alternate destination, failed and treated as if the destination had rejected it, or something else.
From: 29.244 6.2.4.4.2.1 -/
inductive ThrottledFate where
  | redirected
  | failedAsRejected
  | neither
deriving DecidableEq
instance : Packs ThrottledFate := packsIn [.redirected, .failedAsRejected, .neither] .redirected

/-- From what a relative priority is derived: the priority of the procedure, or a session parameter.
From: 29.244 6.2.4.5.1 -/
inductive PrioritySource where
  | procedure
  | apn
  | qci
  | arp
  | lowAccessPriority
  | somethingElse
deriving DecidableEq
instance : Packs PrioritySource := packsIn [.procedure, .apn, .qci, .arp, .lowAccessPriority, .somethingElse] .procedure

/-- How an overloaded node ranks what comes in: initial messages by the schemes of message throttling, or messages by the priority in the PFCP header.
From: 29.244 6.2.4.5.1, 29.244 6.2.4.5.2 -/
inductive IncomingBasis where
  | schemesForInitialMessages
  | headerPriority
deriving DecidableEq
instance : Packs IncomingBasis := packsIn [.schemesForInitialMessages, .headerPriority] .schemesForInitialMessages

/-- When a sender puts control information in its messages: only while the new value has not been given to that peer, in every message, periodically, in a subset of the messages, or in a combination of these.
From: 29.244 6.2.3.3.3, 29.244 6.2.4.3.3 -/
inductive InclusionWay where
  | onlyWhenNew
  | everyMessage
  | periodically
  | subsetOfMessages
  | combination
deriving DecidableEq
instance : Packs InclusionWay := packsIn [.onlyWhenNew, .everyMessage, .periodically, .subsetOfMessages, .combination] .onlyWhenNew

/-- How a CP function learns which reference points a UP function supports.
From: 29.244 6.2.6.2.1, 29.244 6.2.6.3.2 -/
inductive LearningWay where
  | localConfiguration
  | dns
  | otherwise
deriving DecidableEq
instance : Packs LearningWay := packsIn [.localConfiguration, .dns, .otherwise] .localConfiguration

/-- What is true in a node when it puts a message together, for the conditions of the tables of 7.4:
* `poolsConfigured`: UE IP Address Pools are configured in the UP function.
* `instanceIdAvailable`: the UPF Instance ID is available.
* `ipups`: the UPF is configured to be used for IPUPS.
* `operatorCapabilities`: the UP function supports at least one Operator Configurable UPF Capability.
* `operatorCapabilitiesChanged`: the support of these capabilities has changed.
* `n6ProtocolsChanged`: the UPF has to signal a change in the N6 delay measurement protocols that it supports.
* `smfSetNameChanged`: the FQDN of the SMF set has changed.
* `clockDriftToModify`: the Clock Drift Control Information needs to be modified.
* `pathQosToModify`: the GTP-U Path QoS Control Information needs to be modified.
* `n6ControlToModify`: N6 Delay Measurement Control Information needs to be added, modified or stopped.
* `releaseWanted`: the UP function requests the CP function to release the association.
* `gracefulReleaseWanted`: the UP function requests a graceful release.
* `usageReportingSupported`: the UP function supports the UE IP Address Usage Reporting feature.
* `sessionsRetained`: the UP function had an association for the same Node ID, the request had a PFCP Session Retention Information, and the sessions that it asks to retain have been retained.
* `preparesRelease`: the node announces with this message that the association is to be released and that all non-zero usage reports shall be reported.
* `overloadForNode`: the Overload Control Information that the UP function sends is to be associated with its Node ID.
* `otherSmfOfSetAssociated`: there is at least one other PFCP association between the UPF and an SMF of the same SMF set.
* `natDeployed`: a Network Address Translation device is deployed in the network.
* `csidOfSgwC`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the SGW-C FQ-CSID in the message.
* `csidOfSmf`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the PGW-C/SMF FQ-CSID in the message.
* `csidOfUpf`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the PGW-U/SGW-U/UPF FQ-CSID in the message.
* `csidOfTwan`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the TWAN FQ-CSID in the message.
* `csidOfEpdg`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the ePDG FQ-CSID in the message.
* `csidOfMme`: clause 23 of TS 23.007, or 4.6 of TS 23.527, asks for the MME FQ-CSID in the message.
* `pfdToProvision`: there is a PFD to provision for the Application ID.
* `dscpAvailable`: the DSCP is available.
* `interfaceTypeAvailable`: the interface type of the GTP-U path is available.
* `minimumDelayAvailable`: the minimum packet delay is available.
* `maximumDelayAvailable`: the maximum packet delay is available.
* `networkInstanceAvailable`: the Network Instance is available.
* `dnnAvailable`: the DNN is available.
* `snssaiAvailable`: the S-NSSAI is available.
* `n6DelaysReported`: N6 delay measurements are being reported.
* `n6DelaysImpossible`: N6 delay measurements cannot be performed towards the endpoint.
* `severalNwTts`: the UPF supports more than one NW-TT.
* `fteidsSwitched`: the UP function has switched to the new F-TEIDs that the last request brought in the Outer Header Creation of a FAR. Write it before the response.
* `releaseDetermined`: the node has determined that the PFCP association is to be released.
* `exposesSeveralAddresses`: the function exposes more than one IP address for the PFCP Association signalling.
* `associationOfTheSmfSet`: the PFCP association is a single one between an SMF set and the UPF.
* `perSliceEnabled`: the feature Per Slice UP Resource management is enabled in the UP function.
* `allocatesAddresses`: the UP function allocates the UE IP addresses.
* `shutsDown`: the UP function will shut down within a graceful period.
* `outOfService`: the UP function fails and becomes out of service, and it is possible to indicate it.
From: 29.244 7.4.1, 29.244 5.3.2, 29.244 5.8.1, 29.244 5.8.2, 29.244 5.18.1, 29.244 5.21.3.1 -/
inductive Fact where
  | poolsConfigured
  | instanceIdAvailable
  | ipups
  | operatorCapabilities
  | operatorCapabilitiesChanged
  | n6ProtocolsChanged
  | smfSetNameChanged
  | clockDriftToModify
  | pathQosToModify
  | n6ControlToModify
  | releaseWanted
  | gracefulReleaseWanted
  | usageReportingSupported
  | sessionsRetained
  | preparesRelease
  | overloadForNode
  | otherSmfOfSetAssociated
  | natDeployed
  | csidOfSgwC
  | csidOfSmf
  | csidOfUpf
  | csidOfTwan
  | csidOfEpdg
  | csidOfMme
  | pfdToProvision
  | dscpAvailable
  | interfaceTypeAvailable
  | minimumDelayAvailable
  | maximumDelayAvailable
  | networkInstanceAvailable
  | dnnAvailable
  | snssaiAvailable
  | n6DelaysReported
  | n6DelaysImpossible
  | severalNwTts
  | fteidsSwitched
  | releaseDetermined
  | exposesSeveralAddresses
  | associationOfTheSmfSet
  | perSliceEnabled
  | allocatesAddresses
  | shutsDown
  | outOfService
deriving DecidableEq
instance : Packs Fact := packsIn [.poolsConfigured, .instanceIdAvailable, .ipups, .operatorCapabilities, .operatorCapabilitiesChanged, .n6ProtocolsChanged, .smfSetNameChanged, .clockDriftToModify, .pathQosToModify, .n6ControlToModify, .releaseWanted, .gracefulReleaseWanted, .usageReportingSupported, .sessionsRetained, .preparesRelease, .overloadForNode, .otherSmfOfSetAssociated, .natDeployed, .csidOfSgwC, .csidOfSmf, .csidOfUpf, .csidOfTwan, .csidOfEpdg, .csidOfMme, .pfdToProvision, .dscpAvailable, .interfaceTypeAvailable, .minimumDelayAvailable, .maximumDelayAvailable, .networkInstanceAvailable, .dnnAvailable, .snssaiAvailable, .n6DelaysReported, .n6DelaysImpossible, .severalNwTts, .fteidsSwitched, .releaseDetermined, .exposesSeveralAddresses, .associationOfTheSmfSet, .perSliceEnabled, .allocatesAddresses, .shutsDown, .outOfService] .poolsConfigured

/-- What a node is, one PFCP entity. `nodeId`: the content of its Node ID IE. `interfaces`: the reference points on which it speaks with its peers; two for combined Sxa/Sxb. `startTime`: when it started, in seconds, as its Recovery Time Stamp says it. `features`: the content of its UP Function Features or CP Function Features IE, `[]` when it supports none.
`highestVersion`: the highest PFCP version that it supports; it supports no lower one but 1. `setsUpWith`: the CP functions with which a UP function is configured to set up an association. `headerPriority`: whether the policy of the operator is to use the message priority in the PFCP header; `none`: not known.
`loadControl`, `overloadControl`: the feature is supported and activated.
From: 29.244 6.2.6.2.1, 29.244 6.2.6.3.1, 29.244 6.2.4.5.2 -/
structure PfcpConfig where
  side : Side
  nodeId : Octets
  interfaces : List Interface := [.n4]
  startTime : Nat := 0
  features : Octets := []
  highestVersion : Nat := 1
  setsUpWith : List String := []
  headerPriority : Option Bool := none
  loadControl : Bool := false
  overloadControl : Bool := false
deriving DecidableEq
instance : Packs PfcpConfig where
  pack c := join [pack c.side, pack c.nodeId, pack c.interfaces, pack c.startTime, pack c.features, pack c.highestVersion, pack c.setsUpWith, pack c.headerPriority, pack c.loadControl, pack c.overloadControl]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9⟩

/-- A PFCP session, as one node knows it. `id`: a number of your choice, different for each session of the node. `cpSeid`, `upSeid`: the SEIDs that the CP function and the UP function gave. `cpAddress`: the IP address in the CP F-SEID. `csids`, `groups`: the contents of the PGW-C/SMF FQ-CSIDs and of the Group Id of the session.
`usageLeft`: the UP function has a non-zero usage report for it that was not sent. `finalReportWanted`: the CP function needs its final usage reports.
`rules`: what the CP function has provisioned for it, each rule written as the IE that would create it (`group 1 [..]` for a PDR), with the IEs that belong to the session itself, such as a User Plane Inactivity Timer. The messages change this by themselves.
From: 29.244 6.2.7.2.2, 29.244 6.2.8.1, 29.244 6.3.2.3, 29.244 7.4.7.1
Differs: FiveG.Pfcp.SessionSeen, a session as packets alone show it -/
structure SessionFacts where
  id : Nat
  peer : String
  cpSeid : Nat := 0
  upSeid : Nat := 0
  cpAddress : Octets := []
  csids : List Octets := []
  groups : List Octets := []
  usageLeft : Bool := false
  finalReportWanted : Bool := false
  rules : List Octets := []
deriving DecidableEq
instance : Packs SessionFacts where
  pack s := join [pack s.id, pack s.peer, pack s.cpSeid, pack s.upSeid, pack s.cpAddress, pack s.csids, pack s.groups, pack s.usageLeft, pack s.finalReportWanted, pack s.rules]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9⟩

/-- The PFDs of one Application ID: its content, and the content of each PFD context.
From: 29.244 6.2.5.1, 29.244 7.4.3.1
Also: Application ID's PFDs -/
structure PfdSet where
  application : Octets
  pfds : List Octets
deriving DecidableEq
instance : Packs PfdSet := ⟨fun p => join [pack p.application, pack p.pfds], fun o => let l := partsOf o; ⟨part l 0, part l 1⟩⟩

/-- A message that throttling holds back. `request`: it is a request. `related`: its traffic. `alternative`: an alternate destination is possible. `fate`: what becomes of it.
`reachableWithout`: the reduction asked for could be reached without throttling priority traffic or emergencies. `lowerPriorityKept`: a message of lower priority was not considered for throttling before this one. `sparedByPolicy`: the requirements and the policy that apply make priority traffic the last to be throttled.
From: 29.244 6.2.4.4.1, 29.244 6.2.4.4.2.1, 29.244 6.2.4.5.1 -/
structure ThrottledMessage where
  request : Bool := true
  related : Traffic := .other
  alternative : Bool := false
  fate : ThrottledFate := .failedAsRejected
  reachableWithout : Bool := true
  lowerPriorityKept : Bool := false
  sparedByPolicy : Bool := true
deriving DecidableEq
instance : Packs ThrottledMessage where
  pack x := join [pack x.request, pack x.related, pack x.alternative, pack x.fate, pack x.reachableWithout, pack x.lowerPriorityKept, pack x.sparedByPolicy]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩


/-! ### For the PFCP sessions -/

/-- Something that a node did or did not do, after the last message that it received:
* `goesOn`: it continues with the procedure that made it send its request.
* `usesStartTime`: it makes use of the Recovery Time Stamp of the message.
* `keepsSession`: it considers that the PFCP session that the message is about still exists in the UP function.
* `keepsForwarding`: after a User Plane Inactivity Report, it processes further user plane packets by the rules provisioned.
* `ignoresVendorElement`: it handles a vendor-specific IE that it does not recognize as an unknown optional IE.
* `refusesAddress`: it refuses an F-SEID because its IP address is not the one of the Node ID.
* `usesSnssai`: it takes the S-NSSAI of the PFCP session into account when it allocates a UE IP address.
* `tellsFailure`: it has indicated to its peer that it fails and becomes out of service.
* `followsRestoration`: it proceeds as the clause on restoration says for the report received: for an Error Indication Report 21.7 and 21.8 of TS 23.007 in EPC and 5.3 of TS 23.527 in 5GC, for a report on a user plane path 20.3 of TS 23.007 and 5.4 of TS 23.527.
* `reportsToCollector`: it reports the QoS monitoring results as UE level measurements to the trace collection entity.
* `checksPeer`: it checks with the Heartbeat procedure, now and then, that the peers with which it has an association respond. A Heartbeat Request to one of them says the same.
From: 29.244 5.8.1, 29.244 5.8.2, 29.244 5.9, 29.244 5.10, 29.244 5.10A, 29.244 5.11.2, 29.244 5.15A.1, 29.244 5.21.3.1, 29.244 6.3.2.2, 29.244 6.3.5.3, 29.244 7.4.4.1.1 -/
inductive Deed where
  | goesOn
  | usesStartTime
  | keepsSession
  | keepsForwarding
  | ignoresVendorElement
  | refusesAddress
  | usesSnssai
  | tellsFailure
  | followsRestoration
  | reportsToCollector
  | checksPeer
deriving DecidableEq
instance : Packs Deed := packsIn [.goesOn, .usesStartTime, .keepsSession, .keepsForwarding, .ignoresVendorElement, .refusesAddress, .usesSnssai, .tellsFailure, .followsRestoration, .reportsToCollector, .checksPeer] .goesOn

/-- What a CP function wants with some rules. The packets go to the CP function: `uePackets` from the UE, `pdnPackets` from the external network, `toBuffer` to be buffered there, `ciotData` for Control Plane CIoT 5GS Optimisation. They come from it: `uePacketsBack`, `pdnPacketsBack`, `bufferedBack`, `ciotDataBack`, and `endMarkers`, those that the CP function constructs.
`interception`: they are duplicated for lawful interception. `toEps`, `fromEps`: indirect data forwarding during a handover from 5GS to EPS, and from EPS to 5GS.
From: 29.244 5.3.1, 29.244 5.7.2, 29.244 5.17.3 -/
inductive RuleUse where
  | uePackets
  | pdnPackets
  | toBuffer
  | ciotData
  | uePacketsBack
  | pdnPacketsBack
  | bufferedBack
  | ciotDataBack
  | endMarkers
  | interception
  | toEps
  | fromEps
deriving DecidableEq
instance : Packs RuleUse := packsIn [.uePackets, .pdnPackets, .toBuffer, .ciotData, .uePacketsBack, .pdnPacketsBack, .bufferedBack, .ciotDataBack, .endMarkers, .interception, .toEps, .fromEps] .uePackets

/-- For what one tunnel between the CP function and the UP function is set up.
From: 29.244 5.3.1 -/
inductive TunnelGrain where
  | bearer
  | pduSession
  | upFunction
  | dataNetwork
deriving DecidableEq
instance : Packs TunnelGrain := packsIn [.bearer, .pduSession, .upFunction, .dataNetwork] .bearer

/-- Between which nodes a user plane packet is forwarded: from the UP function to the CP function, back, from the UP function to the RAN, or to the SX3LIF or LMISF for lawful interception.
From: 29.244 5.3.3.2, 29.244 5.3.3.3, 29.244 5.7.2 -/
inductive PacketLeg where
  | upToCp
  | cpToUp
  | upToRan
  | upToInterception
deriving DecidableEq
instance : Packs PacketLeg := packsIn [.upToCp, .cpToUp, .upToRan, .upToInterception] .upToCp

/-- What a node recognizes by an F-TEID: `forwardedData`: the PDN connection and the bearer of data forwarded to the CP function; `interceptedTraffic`: the traffic intercepted; `errorIndication`: the bearer for which an Error Indication Report came.
From: 29.244 5.3.1, 29.244 5.7.2, 29.244 5.10 -/
inductive Identified where
  | forwardedData
  | interceptedTraffic
  | errorIndication
deriving DecidableEq
instance : Packs Identified := packsIn [.forwardedData, .interceptedTraffic, .errorIndication] .forwardedData

/-- What the UP function may allocate for a session: an F-TEID, one for redundant transmission, or a UE IP address or prefix.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
inductive Allocated where
  | fteid
  | redundantFteid
  | ueAddress
deriving DecidableEq
instance : Packs Allocated := packsIn [.fteid, .redundantFteid, .ueAddress] .fteid

/-- What a CP function asks to remove or delete.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
inductive RemovedThing where
  | pdr
  | trafficEndpoint
  | session
deriving DecidableEq
instance : Packs RemovedThing := packsIn [.pdr, .trafficEndpoint, .session] .pdr

/-- What the UP function has to report for a PFCP session.
From: 29.244 6.3.5.2, 29.244 5.10, 29.244 5.11.2, 29.244 5.11.3 -/
inductive ReportReason where
  | downlinkData
  | usage
  | errorIndication
  | inactivity
  | pdrInactivity
deriving DecidableEq
instance : Packs ReportReason := packsIn [.downlinkData, .usage, .errorIndication, .inactivity, .pdrInactivity] .downlinkData

/-- What the CP function has to delete after an Error Indication Report: nothing, a bearer, or the PDN connection.
From: 29.244 5.10 -/
inductive BearerLoss where
  | nothing
  | bearer
  | pdnConnection
deriving DecidableEq
instance : Packs BearerLoss := packsIn [.nothing, .bearer, .pdnConnection] .nothing

/-- How a CP function finds the packet inspection capabilities of a UPF that did not tell them: by local configuration, by assuming all those required for all the network instances of the UPF, or in another way.
From: 29.244 7.4.4.1.1 -/
inductive InspectionLearning where
  | localConfiguration
  | allRequired
  | otherwise
deriving DecidableEq
instance : Packs InspectionLearning := packsIn [.localConfiguration, .allRequired, .otherwise] .localConfiguration

/-- How a UPF divides the uplink traffic of a PDU session between several anchors: as an Uplink Classifier, or as a Branching Point.
From: 29.244 5.17.2 -/
inductive Splitter where
  | uplinkClassifier
  | branchingPoint
deriving DecidableEq
instance : Packs Splitter := packsIn [.uplinkClassifier, .branchingPoint] .uplinkClassifier

/-- What an SMF does about an IP address leased by a DHCP or AAA server.
From: 29.244 5.21.2.2 -/
inductive LeaseAction where
  | requests
  | renews
  | releases
  | nothing
deriving DecidableEq
instance : Packs LeaseAction := packsIn [.requests, .renews, .releases, .nothing] .requests

/-- What some PDRs are for. `sharedTunnel`: the tunnel is one per UP function or PDN. `inGtp`: the packets that they match arrive as G-PDUs, with a GTP-U header; `ipv6`: over IPv6. `wholePacket`: the complete G-PDU is to be forwarded. `target`: the F-TEID assigned in the node to which the packets go, as TEID and IP address; `reused`: it is also assigned for another PFCP session or PDR. `qfis`: the QoS flows mapped to the E-RAB.
From: 29.244 5.3.1, 29.244 5.3.4.2, 29.244 5.17.3 -/
structure Provision where
  use : RuleUse
  sharedTunnel : Bool := false
  inGtp : Bool := true
  ipv6 : Bool := false
  wholePacket : Bool := false
  target : Octets := []
  reused : Bool := false
  qfis : List Nat := []
deriving DecidableEq
instance : Packs Provision where
  pack x := join [pack x.use, pack x.sharedTunnel, pack x.inGtp, pack x.ipv6, pack x.wholePacket, pack x.target, pack x.reused, pack x.qfis]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩

/-- A tunnel between a CP function and a UP function for user plane data. `epc`: in EPC, otherwise in 5GC. `scenario`: its number in Table 5.3.1-1. `per`: for what there is one.
From: 29.244 5.3.1 -/
structure TunnelSet where
  epc : Bool := false
  scenario : Nat
  per : TunnelGrain
deriving DecidableEq
instance : Packs TunnelSet where
  pack x := join [pack x.epc, pack x.scenario, pack x.per]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- A user plane packet that a node forwards. `epc`: in EPC, otherwise in 5GC. `scenario`: its number in Table 5.3.1-1, 0 for lawful interception. `sharedTunnel`: the tunnel is one per UP function or PDN. `encapsulated`: it travels in GTP-U; `fteid`: TEID and IP address in this header; `assigned`: the F-TEID uniquely assigned in the receiver for this tunnel.
`gPdu`: what is encapsulated is itself a G-PDU, otherwise a T-PDU. `towardsNetwork`: it is to be sent towards SGi or N6, otherwise over a bearer; `innerFteid`: the F-TEID in the inner GTP-U header; `bearerFteid`: the one that the downstream GTP-U peer assigned to this bearer.
`toKeep`: the types of the GTP-U extension headers that the sender received with it, or that a QER made it create; `extensions`: those of the packet sent.
From: 29.244 5.3.1, 29.244 5.3.3.2, 29.244 5.3.3.3, 29.244 5.3.4.3, 29.244 5.3.5.2, 29.244 5.7.2 -/
structure ForwardedPacket where
  leg : PacketLeg
  epc : Bool := false
  scenario : Nat
  sharedTunnel : Bool := false
  encapsulated : Bool := true
  fteid : Octets
  assigned : Octets
  gPdu : Bool := false
  towardsNetwork : Bool := false
  innerFteid : Octets := []
  bearerFteid : Octets := []
  toKeep : List Nat := []
  extensions : List Nat := []
deriving DecidableEq
instance : Packs ForwardedPacket where
  pack x := join [pack x.leg, pack x.epc, pack x.scenario, pack x.sharedTunnel, pack x.encapsulated, pack x.fteid, pack x.assigned, pack x.gPdu, pack x.towardsNetwork, pack x.innerFteid, pack x.bearerFteid, pack x.toKeep, pack x.extensions]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9, part l 10, part l 11, part l 12⟩

/-- What a node recognizes, the F-TEID in the header of the packet, or in the Error Indication Report, and the one by which it recognizes it.
From: 29.244 5.3.1, 29.244 5.7.2, 29.244 5.10 -/
structure FteidIdentification where
  what : Identified
  given : Octets
  used : Octets
deriving DecidableEq
instance : Packs FteidIdentification where
  pack x := join [pack x.what, pack x.given, pack x.used]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- An End Marker packet that a CP function constructed. `destination`: the F-TEID to which it is addressed, as TEID and IP address; `oldFteid`: the old F-TEID; `source`: its source IP address; `upAddress`: the one of the F-TEID of the UP function. `encapsulated`: it is sent inside a GTP-U packet; `sentTo`: the F-TEID to which this one goes; `assigned`: the F-TEID assigned in the UP function for the PFCP session that forwards End Marker packets. `afterSwitch`: the PFCP Session Modification Response that says that the UP function has switched to the new F-TEID had come.
From: 29.244 5.3.2 -/
structure BuiltEndMarker where
  destination : Octets
  oldFteid : Octets
  source : Octets
  upAddress : Octets
  encapsulated : Bool := true
  sentTo : Octets
  assigned : Octets
  afterSwitch : Bool := true
deriving DecidableEq
instance : Packs BuiltEndMarker where
  pack x := join [pack x.destination, pack x.oldFteid, pack x.source, pack x.upAddress, pack x.encapsulated, pack x.sentTo, pack x.assigned, pack x.afterSwitch]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩

/-- What a UP function does with something that it allocated, after a removal that the CP function asked for. `assignedTo`: to what it was assigned, and what was removed. `stillUsed`: another PDR has the same one. `freed`: it is free again.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
structure AllocationFreed where
  what : Allocated
  assignedTo : RemovedThing
  stillUsed : Bool := false
  freed : Bool
deriving DecidableEq
instance : Packs AllocationFreed where
  pack x := join [pack x.what, pack x.assignedTo, pack x.stillUsed, pack x.freed]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- An IPv6 prefix for a PDN connection or a PDU session. `delegation`: it is for IPv6 prefix delegation. `byUp`: the UP function is to assign it. `length`: the prefix length that the CP function determines; `none`: the UP function determines it.
From: 29.244 5.14, 29.244 5.21.3.1 -/
structure PrefixPlan where
  delegation : Bool
  byUp : Bool
  length : Option Nat
deriving DecidableEq
instance : Packs PrefixPlan where
  pack x := join [pack x.delegation, pack x.byUp, pack x.length]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- An IP address of a PDU session, leased by a DHCP or AAA server for an SMF set. `servers`: how many such servers the 5GC has. `action`: what an SMF does about the address. `sameSmf`: this SMF is the one that acted before for the address. `nearExpiry`: the lease time is approaching expiry. `sameAddress`: the IP address stays unchanged. `longTime`: the operator made the lease time long to minimize renewals.
From: 29.244 5.21.2.2 -/
structure AddressLease where
  servers : Nat := 1
  action : LeaseAction
  sameSmf : Bool := true
  nearExpiry : Bool := false
  sameAddress : Bool := true
  longTime : Bool := false
deriving DecidableEq
instance : Packs AddressLease where
  pack x := join [pack x.servers, pack x.action, pack x.sameSmf, pack x.nearExpiry, pack x.sameAddress, pack x.longTime]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩

/-- A packet that a UP function compares with a PDR. `uplink`: the PDR is for the uplink. `source`, `destination`: the IP addresses of the packet. `matched`: the UP function finds that it matches the framed routes of the PDR.
From: 29.244 5.16 -/
structure PacketMatch where
  pdr : Nat
  uplink : Bool
  source : Octets
  destination : Octets
  matched : Bool
deriving DecidableEq
instance : Packs PacketMatch where
  pack x := join [pack x.pdr, pack x.uplink, pack x.source, pack x.destination, pack x.matched]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- A packet that a UP function compares with a PDR for which pre-defined PDRs are activated. `endpoint`: it matches the traffic endpoint. `qfi`: it matches the QFI; `none`: none is provisioned. `predefined`: it matches one of the activated pre-defined PDRs. `matched`: the UP function finds that it matches the PDR.
From: 29.244 5.19 -/
structure PredefinedMatch where
  endpoint : Bool
  qfi : Option Bool := none
  predefined : Bool
  matched : Bool
deriving DecidableEq
instance : Packs PredefinedMatch where
  pack x := join [pack x.endpoint, pack x.qfi, pack x.predefined, pack x.matched]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- The rules that a UP function applies to the packets of a pre-defined PDR. `far`: the FAR that the CP function gave with the PDR; `ownFar`: the one of the pre-defined PDR. `others`, `ownOthers`: the URRs and QERs, in the same way. `appliedFar`, `applied`: what the UP function applies.
From: 29.244 5.19 -/
structure PredefinedUse where
  far : Option Nat
  ownFar : Option Nat
  others : List Nat := []
  ownOthers : List Nat := []
  appliedFar : Option Nat
  applied : List Nat := []
deriving DecidableEq
instance : Packs PredefinedUse where
  pack x := join [pack x.far, pack x.ownFar, pack x.others, pack x.ownOthers, pack x.appliedFar, pack x.applied]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩


/-! ### For the rules of a session: detection, usage, forwarding, buffering, quality, policy and charging, Ethernet -/

/-- Something that a function does or not when it handles the rules of a PFCP session, for `handles`. In the CP function:
* `storesTheFteid`: it updates the Traffic Endpoint that it has stored with the F-TEID that came in a response.
* `namesAnUnconfirmedEndpoint`: it uses the ID of a Traffic Endpoint that another message creates, before the UP function has confirmed it.
* `deletesTheSession`: it deletes a PFCP session whose deletion the UP function accepted.
* `waitsBeforeDeleting`: it waits for some time before it deletes the PFCP session.
* `modifiesAfterTheReport`: it starts the PFCP Session Modification procedure after a usage report.
* `findsTheFailedRules`: it determines, from the Partial Failure Information, which rules failed to be activated.
* `keepsTheBufferingTime`: it keeps the extended buffering time for itself, does not provision it, and goes on setting NOCP to 1.
* `asksToDropTheBuffer`: it sets DROBU to 1 in a PFCP Session Modification Request.
* `takesTheReport`: it is able to handle a usage report that comes from a predefined rule.
* `redirectsTheTraffic`: it redirects the traffic towards a redirect destination.
* `keepsTheChargingRequirements`: with a split architecture, it meets the charging requirements of TS 32.251.
* `followsTheSdfHandling`: the FAR that it names in the FAR ID for Quota Action does what the "sdfHandl" instruction of the PCF or the local policies say.
* `countsRedundantInTheQuota`: the quota that it provides counts redundant traffic.
* `asksForTheIncomingMarking`: it sets TLMIP to 1 in the FARs of a QoS flow.
* `startsApnControl`: it starts APN rate control.
* `stopsApnControl`: it stops APN rate control.
* `startsSmallDataControl`: it starts Small Data Rate Control.
* `stopsSmallDataControl`: it stops Small Data Rate Control.
* `answersForTheCache`: it responds to ARP or IPv6 Neighbour Solicitation from its cache.
* `servesBothGateways`: it uses one PFCP session of a combined SGW/PGW for the functions of both, or provisions for both at the same time in a session or a message.
* `ranksTheWildcardLast`: the UP function gives the lowest precedence to a PDR whose match fields are all wildcarded.
* `looksFurther`: after a PDR that matches, it goes on looking for PDRs of other PFCP sessions.
* `dropsTheUnmatched`: it drops a packet that no PDR matches.
* `keepsRuleIdsApart`: it handles the Rule IDs of different CP functions independently of each other.
* `translatesBeforeTheFar`: it translates the IP addresses of MPTCP traffic before it applies the FAR.
* `appliesTheFilterChange`: it applies a change of a bidirectional filter to all the PDRs of the session that use it.
* `keepsTheSharedFilter`: after a PDR with a bidirectional filter is deleted, it still applies the filter for the other PDRs that use it.
* `startsTimeMetering`: it starts to measure the time for a URR.
* `stopsMeasuring`: it stops the measurements for a URR.
* `keepsTheUrr`: it keeps the URR.
* `resetsTheCounts`: it resets the measurements of the URR.
* `storesTheCounts`: it stores the current counts, and resumes them when the URR is activated again.
* `continues`: it continues to apply what is provisioned in the URR or the SRR for which it reported.
* `comparesAfterEnforcement`: it compares the thresholds of a URR with the traffic usage after the enforcement of QoS.
* `usesTheOldDefinition`: it makes the usage report of a URR by its definition before the update that the same request brings.
* `countsRedundantPackets`: it counts redundant packets in the usage reports, so the same traffic more than once.
* `appliesTheNormalFar`: it applies the FAR of the PDR to the traffic buffered.
* `discardsTheEndMarker`: it discards the End Marker packets.
* `enrichesTheHeader`: it uses the Header Enrichment information of the FAR to enrich the header of the uplink traffic.
* `deletesTheBufferingParameters`: it stops applying the DL Buffering Duration and the DL Buffering Suggested Packet Count, and deletes them from the BAR.
* `stopsBuffering`: it stops buffering.
* `keepsTheBufferedPackets`: it neither drops nor forwards the packets that it had buffered.
* `supportsTheMar`: it supports the Multi-Access Rule.
* `distributesByTheMar`: it distributes the downlink traffic over the two accesses by the instructions of the MAR and the feedback of the UE.
* `choosesItsPercentages`: it takes its own percentages to split the traffic instead of the Weights of the MAR.
* `reportsToTheCpFunction`: it sends a session report for a provisioned event to the CP function.
* `detectsAStoppedEvent`: it detects and reports an event for which the CP function has asked to stop.
* `marksTheDscp`: it marks downlink application traffic with the DSCP of the DL Flow Level Marking.
* `addsTheServiceClass`: it sends downlink packets with the GTP-U Service Class Indicator Extension Header.
* `marksTheInnerHeader`: it carries this DSCP in the inner IP header.
* `takesTheGivenDestination`: it redirects to the destination that the CP function gave, not to the one that is preconfigured.
* `enforcesTheRedirection`: it redirects the traffic as the FAR says.
* `supportsTheRedirection`: it supports the enforcement of traffic redirection.
* `enforcesThePolicy`: it does what is necessary to enforce the forwarding policy that the FAR names.
* `tellsTheServiceLanTraffic`: it distinguishes by its local configuration the packets that come from the (S)Gi-LAN or N6-LAN.
* `enforcesThePredefined`: it enforces the predefined rules for the traffic that matches the PDRs with which they are associated.
* `keepsAnHttpPacket`: it has at least one HTTP packet left.
* `marksTheTransport`: it marks the packets with the DSCP of the Transport Level Marking.
* `marksByItsOwnLogic`: it does the transport level marking by its pre-configured logic.
* `keepsTheInactivePdr`: it keeps an inactive PDR stored, with its FAR, URRs and QERs.
* `appliesTheInactivePdr`: it treats packets by an inactive PDR.
* `reportsMacAddresses`: it reports UE MAC addresses, with their VLAN tags if there are any.
* `associatesTheAddresses`: it considers the MAC addresses, and VLAN tags, of an Ethernet Context Information as associated to the PDU session.
* `updatesTheSwitches`: it assists in the update of the forwarding tables of the Ethernet switches in the DN.
* `forwardsAddressResolution`: it forwards ARP or IPv6 Neighbour Solicitation to the SMF.
* `answersAddressResolution`: it responds to ARP or IPv6 Neighbour Solicitation from its cache.
* `supportsBothGateways`: it supports all the functionalities of Sxa and all those of Sxb over the association.
* `tellsItsSplit`: a UE informs the UPF how it distributes the uplink traffic.
* `buffersTheUplink`: it buffers the uplink packets of the traffic concerned.
* `buffersTheCountGiven`: it buffers as many packets, uplink and downlink ones together, as the Suggested Buffering Packets Count says, until new instructions come.
* `replacesTheAddresses`: it replaces the source or destination IP address, the port number or both of the inner packet, as the FAR says.
* `sharesTheN6Tunnel`: it uses one N6 tunnel for several HR-SBO PDU sessions.
* `takesTheTunnelFromTheProfile`: it selects the addresses, and the ports for UDP, of the N6 tunnel by the NF profiles of the V-EASDF and the V-UPF that the NRF gave.
* `matchesTheTunnelFirst`: it first matches a packet with the addresses of the N6 tunnel, then with the IP address of the terminal, to find the PFCP session.
* `assignsAMappedAddress`: it assigns a mapped N6 IP address.
* `replacesByTheMapping`: it replaces the source address of the uplink packets, the private one of the terminal, by the mapped address, and the destination address of the downlink packets as the FAR says.
* `measuresTheN6Delay`: it performs the measurements towards the endpoints named, with one of the protocols that the SMF says that they support.
* `takesOwampRoles`: it supports the roles Control-Client, Fetch-Client and Session-Sender of OWAMP.
* `takesTwampRoles`: it supports the roles Control-Client and Session-Sender of TWAMP.
* `takesTheStampRole`: it supports the role Session-Sender of STAMP.
* `reportsOneWayDelays`: the packet delays that it reports are those of one way.
* `sendsNodeReports`: it sends its N6 Delay Measurement Reports to the SMF in PFCP Node Report Requests.
* `reportsTheDelayFailure`: it reports, in a PFCP Node Report Request, that it cannot perform the measurements towards this endpoint.
* `goesOnMeasuringTheN6Delay`: it performs measurements of the N6 delay for an instance.
* `triesAgain`: it attempts again to perform the measurements.
* `reportsResults`: it sends a report with the results of the measurement.
* `reportsTheLastResults`: it sends at once a report with the most recent results.
* `allocatesPerSlice`: it allocates its resources by the Network Instance and, if there is one, the S-NSSAI.
* `allocatesPerInstance`: it allocates its resources by the Network Instance, without the S-NSSAI.
* `servesSeveralSlices`: it serves PDU sessions of different network slices.
* `knowsThatPfdsFailed`: it considers that the PFDs of some applications were not installed in the UP function.
* `storesTheFailedApplications`: it derives the applications that failed, and stores them.
* `logsTheError`: it logs the error.
* `provisionsFailedPfds`: it provisions the PFDs of the application.
* `countsForTheEnergy`: it takes the traffic into account in the information on the energy consumption.
* `keepsASessionForEachArea`: it establishes one PFCP session for each MBS session and MBS Session Area.
* `takesAnMbUpf`: it selects an MB-UPF, and requests it to allocate the resources by a new PFCP session.
* `filtersTheInnerLayer`: it takes the SDF Filters for the IP layer inside the tunnel.
* `joinsTheSourceTree`: it joins the multicast tree towards the source specific multicast address of the MBS session.
* `assignsOneIngressTunnel`: it assigns one ingress tunnel address, whatever the number of MBS QoS flows.
* `sendsToTheLowLayerAddress`: it forwards the MBS session data with the low layer multicast address and the C-TEID that it allocated.
* `replicatesToTheTunnels`: it forwards and replicates the MBS session data towards each of the tunnels given.
* `keepsTheMbsTunnels`: it keeps the unicast tunnels of the MBS session.
* `dropsTheMbsTunnels`: it deletes the unicast tunnels of the MBS session.
* `supportsSessionCharging`: it supports MBS session charging.
* `allocatesOneMbsTunnel`: it allocates one N19mb tunnel only for the MBS session, and the area if the service is location dependent.
* `joinsTheMulticastGroup`: it joins the multicast group of the low layer address.
* `givesTheTunnelItHas`: it returns the N19mb tunnel that it already has.
* `distributesToTheSessions`: it replicates the packet to all the PFCP sessions associated with the MBS session, and with the area if the service is location dependent.
* `keepsTheMbsSequence`: it leaves the DL MBS QFI Sequence Number of the packets as it received it.
* `leavesTheOldGroup`: it leaves the multicast address that was in use.
* `forgetsTheMbsSession`: it considers the PFCP session no longer associated with the MBS session, and deletes the MBS Session N4 Control Information.
* `setsNn19dt`: it sets NN19DT in its response.
* `setsJmti`: it sets JMTI in its response.
* `setsN19dtr`: it sets N19DTR in its PFCP Session Modification or Deletion Response.
* `takesTheTunnelAsOld`: it assumes that the UPF had already allocated the N19mb tunnel before the request.
* `hasTheCopiesStopped`: it requests the MB-SMF to have the MB-UPF stop sending MBS data to the N19mb tunnel.
* `hasTheCopiesStarted`: it requests the MB-SMF, or does so itself when it is combined with it, to instruct the MB-UPF to forward the MBS data to the N19mb tunnel.
* `findsItsMbsSession`: it determines that it serves the MBS session as its MB-UPF, by the PFCP session established for it.
* `choosesTunnelOrGroup`: it chooses between an N19mb tunnel, possibly an internal one, and telling that it has joined the multicast group.
* `actsAsIfApart`: it instructs, or responds, as if the UPF and the MB-UPF were not combined.
* `measuresTheTraffic`: it measures the traffic parameters that the indication names, for the QoS flow.
* `usesTheGivenPeriodicity`: it measures the N6 jitter with the DL Periodicity that it received.
* `usesTheMeasuredPeriodicity`: it measures the N6 jitter with the downlink periodicity that it has measured itself.
* `asksForPduSets`: it instructs the UPF to identify and mark PDU Sets.
* `stopsPduSets`: it instructs the UPF to stop identifying and marking PDU Sets.
* `asksForL4s`: it sets the indicator of the ECN marking for L4S to 1 in a QER.
* `stopsL4s`: it instructs the UPF to stop the ECN marking for L4S, by a PFCP Session Modification Request with this indicator set to 0.
* `readsTheCongestion`: it monitors the congestion that the NG-RAN gives in the PDU Session Containers of GTP-U packets.
* `marksForL4s`: it marks the ECN bits for L4S, in each direction asked for, of the percentage of the IP packets that this congestion gives.
* `identifiesPduSets`: it identifies the PDU Sets, with the Protocol Description if there is one, or by its own means.
* `sendsPduSetInformation`: with each downlink PDU of the QoS flow, it sends the PDU Set information that it has: the QFI, the number of the PDU Set, the number of the PDU in it, whether it is the last one, the importance of the PDU Set and its size in octets.
* `givesTheUnmarkedImportance`: it sets the PDU Set Importance to the value that the SMF gave for PDUs that are not marked over N6, and not to the one configured in the UPF.
* `marksTheEndOfABurst`: it identifies the last PDU of each data burst, and marks the End of Data Burst in its GTP-U packet.
* `sendsTheBurstSize`: it finds the size of a data burst in its first downlink packets, and sends it to the NG-RAN with the first PDUs of the burst.
* `sendsTheNextBurst`: it finds the time to the next data burst in the downlink packets, and sends it to the NG-RAN.
* `detectsTheExpedited`: it detects the Expedited Transfer Indication of the downlink packets, and processes each by the one of the two PDRs that fits.
* `findsUplinkByTheRelay`: it identifies the uplink traffic by the IP address of its MoQ relay, and handles it as a MoQ relay.
* `takesMoqMetadata`: it finds the PDU Sets from the MoQ metadata that its relay extracts from the downlink packets.
* `actsAsAnHttp3Client`: it acts as an HTTP/3 client that uses a UDP proxy, and establishes the connection to it with connect-UDP.
* `keepsTheProxyMapping`: it stores what it needs to map the traffic received over N6 to the PDU session and to write the IP header of the downlink packets.
* `takesMediaInformationFromN6`: it gets the media related information by an on-path signalling method over N6.
* `separatesTheRequests`: it creates a separate SRR, with its own parameters, for each request, even for the same QoS flow.
* `monitorsTheFlow`: it performs the QoS monitoring for the QoS flow.
* `reportsTheAverageRate`: it measures the data rate over the last averaging window of the Measurement Period, and reports the average throughput.
* `takesTheFlowWindow`: its window for the data rate is the averaging window of the GBR and MBR of the QoS flow.
* `takesTheSessionWindow`: its window for the data rate is the averaging window of the Session-AMBR.
* `takesTwoSeconds`: its averaging window is 2000 ms.
* `sendsTheBitrate`: it sends an event report with the available bitrate to the target NF.
* `reportsToTheConsumer`: it reports the QoS monitoring directly to the NF of the notification URI, with the UPF Event Exposure service.
* `reportsToTheSmf`: it reports the QoS monitoring to the SMF, with QoS Monitoring Report elements in a PFCP Session Report Request.
* `canReportCongestion`: it supports to report the congestion to the target NF or to the SMF.
* `canReportTheRate`: it supports to report the data rate to the target NF or to the SMF.
* `reportsTheRest`: it reports the results that were not reported yet.
* `concatenatesReports`: it sends several QoS monitoring reports of the PFCP session in one PFCP Session Report Request, or in one event notification to the same endpoint.
* `keepsTheActionOrder`: it detects first, then removes, then replaces, then inserts.
* `prefersTheDataGiven`: the data given take the place of what is configured in it for this reference.
* `reportsHeaderActions`: it reports the actions applied to the payload headers to the notification URI, with the UPF Event Exposure service.
* `reportsTheLastHeaderActions`: it reports the header handling actions that it had not reported yet.
* `queuesForEachPeer`: it has a queue of requests to send for each combination of local IP address, local UDP port and IP address of the peer.
* `holdsTheRequest`: it holds the request in the queue.
* `startsT1`: it starts the timer T1.
* `takesTheRequestAsLost`: it considers that the request was lost.
* `sendsItAgain`: it retransmits the request.
* `matchesTheResponse`: it finds the request of the response by the sequence number, the IP address and the UDP port.
* `discardsTheResponse`: it discards the response.
* `hasOthersWaiting`: it sends other requests, so that several wait for a response.
* `choosesT1AndN1`: it sets T1 and N1 by its own implementation.
* `tellsTheApplicationLayer`: it informs the PFCP application layer of the unsuccessful transfer.
* `answersAgain`: it sends another response to this request.
* `putsThemTogether`: it bundles the messages in one UDP packet.
* `treatsItAsAlone`: it applies the procedures to the message as if it were alone in its packet.
* `givesConditionalOptional`: it includes the conditional-optional element.
* `abortsTheProcedure`: it finds the error and aborts the procedure.
* `takesItAsAnError`: it handles the absence as an error.
* `leavesOutTheOthers`: it gives in the grouped element nothing but the Cause.
* `discardsSilently`: it discards the message without further processing.
* `logsTheFault`: it logs the error.
* `countsTheFault`: it includes the error in a statistical counter.
* `dropsTheElement`: it discards this element, or treats it as absent.
* `processesTheRest`: it goes on processing the message.
* `takesItAsInvalid`: it treats the element as invalid.
* `takesOnlyTheFirst`: it handles only the first of these elements, and ignores the others.
* `takesTheNumberSpecified`: it handles only as many of these elements as are specified, and ignores the others.
* `checksTheMandatory`: it checks that all the mandatory elements are there.
* `checksTheConditional`: it checks that the conditional elements are there, if it has the information for it.
* `stopsRepeating`: it stops the retransmissions of the request.
* `notifiesTheUpperLayer`: it notifies the PFCP application layer, or the upper layer, of the error or the response.
* `answersConditionalMissing`: it sends a response with the cause "Conditional IE missing", 67, and the type of the missing element.
* `discardsTheRequest`: it discards the request.
* `answersIncorrect`: it sends a response with the cause "Mandatory IE incorrect", 69, and the type and instance of the element.
* `checksTheSpare`: it checks the content of the field.
* `acceptsTheRestoredAllocation`: it accepts the F-TEIDs, UE IP addresses or MBS addresses that the CP function allocated in the request that restores the session.
* `refusesTheRestoration`: it rejects the request that restores the session with the cause "PFCP session restoration failure due to requested resource not available".
* `marksEveryFlowByPpi`: it inserts the PPI for the downlink packets of all the QoS flows of the session that match the DSCPs.
* `activatesAtOnce`: it activates the PDR as soon as the message comes.
* `keepsTheActivationStatus`: the PDR stays active, or inactive, as it was.
* `matchesAddressOrRoute`: it takes a packet as matching the PDR only if it matches the UE IP address or a framed route.
* `announcesFramedRoutes`: it announces the IP routes of the framed routes to the PDN, whatever the Framed-Routing says.
* `tunnelsAfterThePolicy`: it enforces the forwarding policy first, then puts the packets in the tunnel by the Outer Header Creation.
* `overwritesThePreconfigured`: the other attributes of the Header Handling Control Information replace what is configured in the UPF for the reference.
* `detectsBeforeTheAction`: it also detects the header, as if that were asked.
* `appliesTheDefaultAtTheQuota`: it behaves as if no FAR for the quota action were provisioned, and applies its locally configured behaviour when the quota is exhausted.
* `holdsADefaultWindow`: it has one default averaging window configured.
* `sendsFiveGInformationOnlyThere`: it chooses the access by the Destination Interface Type of the downlink FARs of the MAR, and puts the 5G information in the GTP-U packets only towards the access connected to 5GC.
* `leavesOutTheStandby`: it sets the Priority of the other access to "No Standby", or leaves out its forwarding action information.
* `givesOtherUrrs`: the URRs of the forwarding action information of an access are not those of the PDR.
* `reportsTheMonitoringFailure`: it reports a failure of the packet delay measurement to the SMF, the local NEF or the AF.
* `handlesTheOldCpFseid`: it handles the session related messages that come with the previous CP F-SEID for more than twice N1 times T1.
* `keepsTheAtsssResources`: it allocates no new values for the ATSSS resources that the session already has.
* `usesTheSessionAlternative`: it restores the session towards the Alternative SMF IP Address given for the session.
* `usesTheAssociationAlternative`: it selects the alternative SMF by the Alternative SMF IP Address or SMF Set ID given for the association.
* `relatesTheInstanceToTheAddress`: the Network Instance that it gives relates to the address of the Local F-TEID, or without it to the UE IP address, or for a PDI without both to the destination address of the SDF filter.
* `givesTypesOfTheFormat`: the RTP payload types that it gives are those of the RTP payload format given.
* `replacesWhatItHad`: it replaces what it had of this kind for the session by what comes.
* `ignoresTheTraceAddress`: it ignores the IP address of the trace collection entity in the Trace Information.
* `parsesAllRtp`: it parses all the RTP packets of the PDR.
* `parsesOnlyTheTypes`: it parses only the RTP packets whose payload type is one of those given.
* `putsTheMarkingExtensionFirst`: it gives first the RTP header extension for PDU set identification or end of data burst marking.
* `setsNonIpForEthernet`: it sets the PDN type to Non-IP for an Ethernet PDN connection.
* `setsOneReport`: it provisions the Number of Reports at 1.
* `reportsSoonAfterTheMonitoringTime`: soon after the Monitoring Time of a URR it sends the usage reports split at this time. The text gives no figure for soon: the act says whether it was.
* `discardsBeyondTheSuggestedCount`: it discards the packets beyond the Suggested Buffering Packets Count.
* `takesTheWeightsAsDefault`: it takes the weights of the MAR as percentages to start from, and not as fixed ones.
* `ordersTheServiceInformation`: in a Downlink Data Report it puts the Downlink Data Service Information of each PDR at the place that its PDR ID has among the PDR IDs.
* `copiesTheDscpIntoThePpi`: it writes the DSCP of the inner packet, from its TOS or TC, in the Paging Policy Indication.
* `sendsToTheNewTunnel`: it sends the data for the SMF to the new N4-u F-TEID.
From: 29.244 5.2, 29.244 5.4, 29.244 5.13, 29.244 5.32, 29.244 5.33, 29.244 5.34, 29.244 5.35, 29.244 5.36, 29.244 5.37, 29.244 5.38, 29.244 5.39, 29.244 5.40, 29.244 5.41, 29.244 5.42, 29.244 5.43, 29.244 6.4, 29.244 6.5, 29.244 7.2.3.2, 29.244 7.5, 29.244 7.6 -/
inductive RuleDeed where
  | storesTheFteid
  | namesAnUnconfirmedEndpoint
  | deletesTheSession
  | waitsBeforeDeleting
  | modifiesAfterTheReport
  | findsTheFailedRules
  | keepsTheBufferingTime
  | asksToDropTheBuffer
  | takesTheReport
  | redirectsTheTraffic
  | keepsTheChargingRequirements
  | followsTheSdfHandling
  | countsRedundantInTheQuota
  | asksForTheIncomingMarking
  | startsApnControl
  | stopsApnControl
  | startsSmallDataControl
  | stopsSmallDataControl
  | answersForTheCache
  | servesBothGateways
  | ranksTheWildcardLast
  | looksFurther
  | dropsTheUnmatched
  | keepsRuleIdsApart
  | translatesBeforeTheFar
  | appliesTheFilterChange
  | keepsTheSharedFilter
  | startsTimeMetering
  | stopsMeasuring
  | keepsTheUrr
  | resetsTheCounts
  | storesTheCounts
  | continues
  | comparesAfterEnforcement
  | usesTheOldDefinition
  | countsRedundantPackets
  | appliesTheNormalFar
  | discardsTheEndMarker
  | enrichesTheHeader
  | deletesTheBufferingParameters
  | stopsBuffering
  | keepsTheBufferedPackets
  | supportsTheMar
  | distributesByTheMar
  | choosesItsPercentages
  | reportsToTheCpFunction
  | detectsAStoppedEvent
  | marksTheDscp
  | addsTheServiceClass
  | marksTheInnerHeader
  | takesTheGivenDestination
  | enforcesTheRedirection
  | supportsTheRedirection
  | enforcesThePolicy
  | tellsTheServiceLanTraffic
  | enforcesThePredefined
  | keepsAnHttpPacket
  | marksTheTransport
  | marksByItsOwnLogic
  | keepsTheInactivePdr
  | appliesTheInactivePdr
  | reportsMacAddresses
  | associatesTheAddresses
  | updatesTheSwitches
  | forwardsAddressResolution
  | answersAddressResolution
  | supportsBothGateways
  | tellsItsSplit
  | buffersTheUplink
  | buffersTheCountGiven
  | replacesTheAddresses
  | sharesTheN6Tunnel
  | takesTheTunnelFromTheProfile
  | matchesTheTunnelFirst
  | assignsAMappedAddress
  | replacesByTheMapping
  | measuresTheN6Delay
  | takesOwampRoles
  | takesTwampRoles
  | takesTheStampRole
  | reportsOneWayDelays
  | sendsNodeReports
  | reportsTheDelayFailure
  | goesOnMeasuringTheN6Delay
  | triesAgain
  | reportsResults
  | reportsTheLastResults
  | allocatesPerSlice
  | allocatesPerInstance
  | servesSeveralSlices
  | knowsThatPfdsFailed
  | storesTheFailedApplications
  | logsTheError
  | provisionsFailedPfds
  | countsForTheEnergy
  | keepsASessionForEachArea
  | takesAnMbUpf
  | filtersTheInnerLayer
  | joinsTheSourceTree
  | assignsOneIngressTunnel
  | sendsToTheLowLayerAddress
  | replicatesToTheTunnels
  | keepsTheMbsTunnels
  | dropsTheMbsTunnels
  | supportsSessionCharging
  | allocatesOneMbsTunnel
  | joinsTheMulticastGroup
  | givesTheTunnelItHas
  | distributesToTheSessions
  | keepsTheMbsSequence
  | leavesTheOldGroup
  | forgetsTheMbsSession
  | setsNn19dt
  | setsJmti
  | setsN19dtr
  | takesTheTunnelAsOld
  | hasTheCopiesStopped
  | hasTheCopiesStarted
  | findsItsMbsSession
  | choosesTunnelOrGroup
  | actsAsIfApart
  | measuresTheTraffic
  | usesTheGivenPeriodicity
  | usesTheMeasuredPeriodicity
  | asksForPduSets
  | stopsPduSets
  | asksForL4s
  | stopsL4s
  | readsTheCongestion
  | marksForL4s
  | identifiesPduSets
  | sendsPduSetInformation
  | givesTheUnmarkedImportance
  | marksTheEndOfABurst
  | sendsTheBurstSize
  | sendsTheNextBurst
  | detectsTheExpedited
  | findsUplinkByTheRelay
  | takesMoqMetadata
  | actsAsAnHttp3Client
  | keepsTheProxyMapping
  | takesMediaInformationFromN6
  | separatesTheRequests
  | monitorsTheFlow
  | reportsTheAverageRate
  | takesTheFlowWindow
  | takesTheSessionWindow
  | takesTwoSeconds
  | sendsTheBitrate
  | reportsToTheConsumer
  | reportsToTheSmf
  | canReportCongestion
  | canReportTheRate
  | reportsTheRest
  | concatenatesReports
  | keepsTheActionOrder
  | prefersTheDataGiven
  | reportsHeaderActions
  | reportsTheLastHeaderActions
  | queuesForEachPeer
  | holdsTheRequest
  | startsT1
  | takesTheRequestAsLost
  | sendsItAgain
  | matchesTheResponse
  | discardsTheResponse
  | hasOthersWaiting
  | choosesT1AndN1
  | tellsTheApplicationLayer
  | answersAgain
  | putsThemTogether
  | treatsItAsAlone
  | givesConditionalOptional
  | abortsTheProcedure
  | takesItAsAnError
  | leavesOutTheOthers
  | discardsSilently
  | logsTheFault
  | countsTheFault
  | dropsTheElement
  | processesTheRest
  | takesItAsInvalid
  | takesOnlyTheFirst
  | takesTheNumberSpecified
  | checksTheMandatory
  | checksTheConditional
  | stopsRepeating
  | notifiesTheUpperLayer
  | answersConditionalMissing
  | discardsTheRequest
  | answersIncorrect
  | checksTheSpare
  | acceptsTheRestoredAllocation
  | refusesTheRestoration
  | marksEveryFlowByPpi
  | activatesAtOnce
  | keepsTheActivationStatus
  | matchesAddressOrRoute
  | announcesFramedRoutes
  | tunnelsAfterThePolicy
  | overwritesThePreconfigured
  | detectsBeforeTheAction
  | appliesTheDefaultAtTheQuota
  | holdsADefaultWindow
  | sendsFiveGInformationOnlyThere
  | leavesOutTheStandby
  | givesOtherUrrs
  | reportsTheMonitoringFailure
  | handlesTheOldCpFseid
  | keepsTheAtsssResources
  | usesTheSessionAlternative
  | usesTheAssociationAlternative
  | relatesTheInstanceToTheAddress
  | givesTypesOfTheFormat
  | replacesWhatItHad
  | ignoresTheTraceAddress
  | parsesAllRtp
  | parsesOnlyTheTypes
  | putsTheMarkingExtensionFirst
  | setsNonIpForEthernet
  | setsOneReport
  | reportsSoonAfterTheMonitoringTime
  | discardsBeyondTheSuggestedCount
  | takesTheWeightsAsDefault
  | ordersTheServiceInformation
  | copiesTheDscpIntoThePpi
  | sendsToTheNewTunnel
deriving DecidableEq
instance : Packs RuleDeed := packsIn [.storesTheFteid, .namesAnUnconfirmedEndpoint, .deletesTheSession, .waitsBeforeDeleting, .modifiesAfterTheReport, .findsTheFailedRules, .keepsTheBufferingTime, .asksToDropTheBuffer, .takesTheReport, .redirectsTheTraffic, .keepsTheChargingRequirements, .followsTheSdfHandling, .countsRedundantInTheQuota, .asksForTheIncomingMarking, .startsApnControl, .stopsApnControl, .startsSmallDataControl, .stopsSmallDataControl, .answersForTheCache, .servesBothGateways, .ranksTheWildcardLast, .looksFurther, .dropsTheUnmatched, .keepsRuleIdsApart, .translatesBeforeTheFar, .appliesTheFilterChange, .keepsTheSharedFilter, .startsTimeMetering, .stopsMeasuring, .keepsTheUrr, .resetsTheCounts, .storesTheCounts, .continues, .comparesAfterEnforcement, .usesTheOldDefinition, .countsRedundantPackets, .appliesTheNormalFar, .discardsTheEndMarker, .enrichesTheHeader, .deletesTheBufferingParameters, .stopsBuffering, .keepsTheBufferedPackets, .supportsTheMar, .distributesByTheMar, .choosesItsPercentages, .reportsToTheCpFunction, .detectsAStoppedEvent, .marksTheDscp, .addsTheServiceClass, .marksTheInnerHeader, .takesTheGivenDestination, .enforcesTheRedirection, .supportsTheRedirection, .enforcesThePolicy, .tellsTheServiceLanTraffic, .enforcesThePredefined, .keepsAnHttpPacket, .marksTheTransport, .marksByItsOwnLogic, .keepsTheInactivePdr, .appliesTheInactivePdr, .reportsMacAddresses, .associatesTheAddresses, .updatesTheSwitches, .forwardsAddressResolution, .answersAddressResolution, .supportsBothGateways, .tellsItsSplit, .buffersTheUplink, .buffersTheCountGiven, .replacesTheAddresses, .sharesTheN6Tunnel, .takesTheTunnelFromTheProfile, .matchesTheTunnelFirst, .assignsAMappedAddress, .replacesByTheMapping, .measuresTheN6Delay, .takesOwampRoles, .takesTwampRoles, .takesTheStampRole, .reportsOneWayDelays, .sendsNodeReports, .reportsTheDelayFailure, .goesOnMeasuringTheN6Delay, .triesAgain, .reportsResults, .reportsTheLastResults, .allocatesPerSlice, .allocatesPerInstance, .servesSeveralSlices, .knowsThatPfdsFailed, .storesTheFailedApplications, .logsTheError, .provisionsFailedPfds, .countsForTheEnergy, .keepsASessionForEachArea, .takesAnMbUpf, .filtersTheInnerLayer, .joinsTheSourceTree, .assignsOneIngressTunnel, .sendsToTheLowLayerAddress, .replicatesToTheTunnels, .keepsTheMbsTunnels, .dropsTheMbsTunnels, .supportsSessionCharging, .allocatesOneMbsTunnel, .joinsTheMulticastGroup, .givesTheTunnelItHas, .distributesToTheSessions, .keepsTheMbsSequence, .leavesTheOldGroup, .forgetsTheMbsSession, .setsNn19dt, .setsJmti, .setsN19dtr, .takesTheTunnelAsOld, .hasTheCopiesStopped, .hasTheCopiesStarted, .findsItsMbsSession, .choosesTunnelOrGroup, .actsAsIfApart, .measuresTheTraffic, .usesTheGivenPeriodicity, .usesTheMeasuredPeriodicity, .asksForPduSets, .stopsPduSets, .asksForL4s, .stopsL4s, .readsTheCongestion, .marksForL4s, .identifiesPduSets, .sendsPduSetInformation, .givesTheUnmarkedImportance, .marksTheEndOfABurst, .sendsTheBurstSize, .sendsTheNextBurst, .detectsTheExpedited, .findsUplinkByTheRelay, .takesMoqMetadata, .actsAsAnHttp3Client, .keepsTheProxyMapping, .takesMediaInformationFromN6, .separatesTheRequests, .monitorsTheFlow, .reportsTheAverageRate, .takesTheFlowWindow, .takesTheSessionWindow, .takesTwoSeconds, .sendsTheBitrate, .reportsToTheConsumer, .reportsToTheSmf, .canReportCongestion, .canReportTheRate, .reportsTheRest, .concatenatesReports, .keepsTheActionOrder, .prefersTheDataGiven, .reportsHeaderActions, .reportsTheLastHeaderActions, .queuesForEachPeer, .holdsTheRequest, .startsT1, .takesTheRequestAsLost, .sendsItAgain, .matchesTheResponse, .discardsTheResponse, .hasOthersWaiting, .choosesT1AndN1, .tellsTheApplicationLayer, .answersAgain, .putsThemTogether, .treatsItAsAlone, .givesConditionalOptional, .abortsTheProcedure, .takesItAsAnError, .leavesOutTheOthers, .discardsSilently, .logsTheFault, .countsTheFault, .dropsTheElement, .processesTheRest, .takesItAsInvalid, .takesOnlyTheFirst, .takesTheNumberSpecified, .checksTheMandatory, .checksTheConditional, .stopsRepeating, .notifiesTheUpperLayer, .answersConditionalMissing, .discardsTheRequest, .answersIncorrect, .checksTheSpare, .acceptsTheRestoredAllocation, .refusesTheRestoration, .marksEveryFlowByPpi, .activatesAtOnce, .keepsTheActivationStatus, .matchesAddressOrRoute, .announcesFramedRoutes, .tunnelsAfterThePolicy, .overwritesThePreconfigured, .detectsBeforeTheAction, .appliesTheDefaultAtTheQuota, .holdsADefaultWindow, .sendsFiveGInformationOnlyThere, .leavesOutTheStandby, .givesOtherUrrs, .reportsTheMonitoringFailure, .handlesTheOldCpFseid, .keepsTheAtsssResources, .usesTheSessionAlternative, .usesTheAssociationAlternative, .relatesTheInstanceToTheAddress, .givesTypesOfTheFormat, .replacesWhatItHad, .ignoresTheTraceAddress, .parsesAllRtp, .parsesOnlyTheTypes, .putsTheMarkingExtensionFirst, .setsNonIpForEthernet, .setsOneReport, .reportsSoonAfterTheMonitoringTime, .discardsBeyondTheSuggestedCount, .takesTheWeightsAsDefault, .ordersTheServiceInformation, .copiesTheDscpIntoThePpi, .sendsToTheNewTunnel] .storesTheFteid

/-- What is true when a function has the occasion for a `RuleDeed`:
* `carryOn`: the PDR that matched is in a session with a Packet Replication and Detection Carry-On Information.
* `ipMulticast`: the PDR that matched is a downlink PDR whose PDI has an IP multicast address.
* `sameMbsSession`: the PDR that matched is a downlink PDR whose PDI has an MBS Session Identifier; the other PDRs have the same.
* `ethernetSession`: the PDU session is an Ethernet one.
* `verified`: the packet is an uplink one received on a bearer or tunnel whose PDRs verify the binding.
* `immediateStart`: the URR has the flag ISTM set to 1, and it has just come.
* `firstPacket`: the first packet for the URR comes.
* `urrRemoved`: the CP function has the URR removed.
* `lastPdrRemoved`: the CP function has the last PDR of the URR removed.
* `madeInactive`: the CP function deactivates the measurement with the flag INAM.
* `urrReported`: a usage report was generated for the URR.
* `srrReported`: a session report was generated for the SRR.
* `moreToCome`: the response to the deletion had the cause "More Usage Report to send".
* `lastReportSeen`: a PFCP Session Report Request with PSDBU set to 1 has come since then.
* `allReportsSeen`: as many usage reports have come since then as the response to the deletion said.
* `timerExpired`: the timer of the implementation has expired since then.
* `pendingTold`: the response to the deletion had the flag PURU.
* `nonZeroQuota`: a non-zero quota came in a modification for a URR that had none left.
* `bufferedByQuotaFar`: the FAR for the quota action had the traffic buffered.
* `extendedBufferingEnds`: the extended buffering of downlink packets ends.
* `newInstruction`: a new instruction for the buffered packets has come from the CP function.
* `upBuffersForLong`: the UP function supports being configured with extended DL data buffering for the APN or DNN, or the S-NSSAI.
* `longBufferingAsked`: the AMF, MME or SGSN asked for extended buffering.
* `wantsFurtherReports`: the CP function wishes to receive further reports for other QoS flows or bearers.
* `keptTheTime`: the CP function has kept the extended buffering time for itself, and it has expired.
* `stillNoConnection`: the user plane connection is still not established.
* `atsssSupported`: the UP function supports the ATSSS feature.
* `autonomousBalance`: the Steering Mode Indicator has the autonomous load-balance flag.
* `ueAssistance`: the Steering Mode Indicator has the UE-assistance flag.
* `directReporting`: Direct Reporting of the QoS monitoring events to a consumer applies.
* `toTheCollector`: the Reporting Control Information sends the reports to the trace collection entity.
* `markingProvisioned`: the rule for this marking is provisioned, and neither removed nor emptied.
* `tunnelled`: a tunnelling protocol is used between the TDF-U and the PGW-U.
* `noMarkingInstruction`: the CP function has given no transport level marking instruction in the FARs.
* `redirectionNeeded`: the traffic that the UP function can support may be subject to traffic redirection.
* `finalQuotaReached`: the CP function was notified that the final quota has been reached, and the OCS has asked to redirect the traffic then.
* `httpAtTheQuota`: the Volume or Time Quota is reached by traffic for which an HTTP redirection is wanted.
* `anchorMarks`: the I-SMF or V-SMF was told by the anchor SMF that transport level marking is applied to QoS flows.
* `movedToEpc`: the UE has moved from 5GS to EPS.
* `movedTo5gc`: the UE has moved from EPS to 5GS.
* `apnControlRequired`: APN rate control is required for the PDN connections of the UE to the APN.
* `apnControlRan`: APN rate control was performed.
* `smallDataControlRequired`: Small Data Rate Control is required for the PDU session.
* `smallDataControlRan`: Small Data Rate Control was performed for the PDU session.
* `askedWithKnown`: the SMF has just asked to report the UE MAC addresses, and the UPF knows some already.
* `newAddress`: the SMF has asked to report the UE MAC addresses, and a new one is detected.
* `addressGone`: the SMF has asked to report them with an Ethernet Inactivity Timer, and an address was removed since no traffic came during this timer.
* `redirectedToSmf`: the SMF has asked to forward this traffic to itself.
* `leftToUpf`: the SMF has asked the UPF to respond to this traffic.
* `combinedSxaSxb`: the association is a combined Sxa/Sxb one, between a combined SGW/PGW-C and SGW/PGW-U.
* `betweenPlmns`: the UPF provides IPUPS for this user plane traffic, received over N9 between PLMNs.
* `quotaActionAnnounced`: the UP function announced the Quota Action, QUOAC.
* `quotaFarBuffers`: the FAR for Quota Action has the application traffic buffered when no quota is left.
* `zeroQuota`: the quota provisioned is zero.
* `quotaExhausted`: the quota is used up.
* `packetCountGiven`: the UP function announced UDBC, and the BAR has a Suggested Buffering Packets Count.
* `replacementAsked`: the FAR has an IP Address and Port Number Replacement.
* `overlappingAddresses`: the PDU sessions, of different home networks, slices or DNNs, use private addresses that overlap.
* `encapsulatingN6Tunnel`: the N6 tunnel is of the kind IP in IP or UDP over IP.
* `n6TunnelProvisioned`: the downlink PDR has an N6 Routing Information, or its Traffic Endpoint has one.
* `mappingAsked`: the V-SMF has asked for a mapped N6 IP address.
* `delayAsked`: measurements of the N6 delay towards an endpoint are asked for.
* `delayStopped`: the SMF has asked to stop these measurements of the N6 delay.
* `owampUsed`: OWAMP is the protocol of the N6 delay measurement.
* `twampUsed`: TWAMP is the protocol of the N6 delay measurement.
* `stampUsed`: STAMP is the protocol of the N6 delay measurement.
* `endpointUnreachable`: the measurements towards the endpoint cannot be performed.
* `measuresAgain`: measurements towards an endpoint for which a failure was reported can be performed again, and are.
* `delayMeasured`: it has results of the N6 delay to report.
* `failureReported`: the failure to measure towards the endpoint was reported, and the SMF has not asked to stop.
* `immediateReport`: an immediate report was asked for, and the first measurement of the N6 delay is done.
* `periodOver`: periodic reports were asked for, and the Measurement Period is over.
* `thresholdMet`: event triggered reports were asked for, no Minimum Wait Time runs, and a result matches or exceeds its threshold; for a traffic parameter, it exceeds it.
* `waitOver`: the Minimum Wait Time that followed a report is over.
* `metDuringTheWait`: results that match or exceed the threshold came during this time.
* `waitRunning`: the Minimum Wait Time after a report, for the same endpoint and type of measurement if it is about the N6 delay, is still running.
* `slicesInForce`: the UP function supports the allocation of resources by Network Instance and S-NSSAI, and the operator has configured it so.
* `slicesNotInForce`: the UP function does not support this allocation, or is not configured for it.
* `pfdsPartlyAccepted`: a PFCP PFD Management Response has just said that the request was accepted in part.
* `upWithoutPartialPfds`: the application is one whose PFDs failed, and the UP function did not announce PAPFD.
* `notIn3gppAccess`: the traffic is not over 3GPP access in 5GS.
* `locationDependent`: the MBS service is location dependent.
* `mbsSessionAsked`: the MB-SMF has received a request to create an MBS session.
* `tunnelledOverN6mb`: unicast transport is used over N6mb or Nmb9, and the PDR has SDF Filters.
* `joinAsked`: JMBSSM is set.
* `ingressTunnelAsked`: a Local Ingress Tunnel with CHOOSE is asked for.
* `lowLayerDelivery`: the FAR has FSSM.
* `unicastDelivery`: the FAR has MBSU.
* `tunnelsToDelete`: the MBS session was deactivated with DETEID.
* `tunnelsToKeep`: the MBS session was deactivated without DETEID.
* `mbsChargingSupported`: the MB-SMF supports MBS charging.
* `n19mbUnicast`: unicast transport applies over N19mb, and the SMF asks for a tunnel.
* `n19mbMulticast`: multicast transport applies over N19mb, and the UPF does not receive the data yet.
* `tunnelExists`: the UPF has an N19mb tunnel for this MBS session, and the area if the service is location dependent.
* `mbsDataArrives`: a packet of an MBS session comes, by the N19mb tunnel of the session or by its low layer multicast address.
* `multicastPdrsGone`: all the downlink PDRs that received the data of the MBS session have been removed from the PFCP session.
* `newTransport`: the SMF has given the transport address of a new MB-UPF.
* `tunnelNew`: the N19mb tunnel that it returns is newly allocated.
* `tunnelOld`: the N19mb tunnel that it returns had already been allocated.
* `joinedWithTransport`: the request had the Multicast Transport Information, and the UPF has joined the multicast tree.
* `notJoined`: the UPF has not joined the multicast tree.
* `lastSessionOfTheTunnel`: the PDRs for the MBS session were removed from the last PFCP session associated with the N19mb tunnel, or this session was deleted.
* `otherSessionsOfTheTunnel`: other PFCP sessions are still associated with the N19mb tunnel.
* `nn19dtMissing`: unicast transport is used over N19mb, and the response of the UPF has no NN19DT.
* `removalTold`: the response of the UPF has N19DTR.
* `combinedTellsNewTunnel`: a combined UPF and MB-UPF has returned an N19mb tunnel with NN19DT.
* `combinedMbUpf`: the UPF and the MB-UPF of the MBS session are combined.
* `trafficAsked`: it has a Traffic Parameter Measurement Control Information for the QoS flow.
* `trafficStopped`: the SMF has stopped the measurement of traffic parameters for the QoS flow.
* `jitterAsked`: the measurement of the N6 jitter is asked for.
* `periodicityGiven`: the SMF has given the DL Periodicity.
* `periodicityNotGiven`: the SMF has not given the DL Periodicity.
* `accessWithoutPduSets`: the 5G-AN has not indicated that it supports PDU Set based Handling.
* `handoverLosesPduSets`: a handover is complete, from an NG-RAN that supports PDU Set based Handling to one that does not.
* `handoverGainsPduSets`: a handover is complete, from an NG-RAN that does not support PDU Set based Handling to one that does.
* `outside3gppAccess`: the QoS flow is not over 3GPP access.
* `ranDoesNotReport`: the NG-RAN says at the establishment of the PDU session that its reporting for the ECN marking at the UPF is not active, and this marking was asked for.
* `targetDoesNotReport`: the source NG-RAN of a handover reports for the ECN marking at the UPF, and the target does not support it.
* `l4sAsked`: the ECN marking for L4S is asked for.
* `pduSetsAsked`: the marking of PDU Sets is asked for.
* `outsidePduSets`: the PDU does not belong to a PDU Set by the Protocol Description, and the QER has the PDU Set Importance for PDUs that are not marked over N6.
* `burstEndAsked`: the marking of the end of data bursts is asked for.
* `burstSizeAsked`: the marking of the size of data bursts is asked for.
* `nextBurstAsked`: the marking of the time to the next data burst is asked for.
* `expeditedPdrs`: it has PDRs with the Expedited Transfer Indication.
* `moqEnabled`: the MoQ relay is enabled for the PFCP session.
* `proxyAsked`: the FAR asks for a connection to a proxy with connect-UDP.
* `l4sStopped`: the SMF has the ECN marking for L4S stopped.
* `pduSetsStopped`: the SMF has the marking of PDU Sets stopped.
* `encryptedMedia`: the downlink traffic is encrypted from end to end.
* `severalRequesters`: several network functions ask at the same time for QoS monitoring and reporting of the same PDU session.
* `newMonitoring`: an Update SRR has brought new QoS Monitoring control information.
* `monitoringOn`: an SRR with QoS monitoring is provisioned, and no other instruction came.
* `monitoringOff`: the SMF has removed the SRR, or its QoS monitoring control information.
* `ratesAsked`: the monitoring of the data rate is asked for.
* `guaranteedFlow`: the QoS flow has a guaranteed bitrate.
* `otherFlow`: the QoS flow has no guaranteed bitrate.
* `noWindowSet`: no averaging window is provisioned or configured.
* `bitrateReceived`: the NG-RAN has given the available bitrate of a QoS flow whose monitoring is asked for.
* `directConsumer`: the SRR has a Direct Reporting Information.
* `directAndSmf`: the SRR has a Direct Reporting Information with DUPL.
* `noDirectConsumer`: the SRR has no Direct Reporting Information, and the measurements do not go to a trace collection entity.
* `bothDirectAndCongestion`: it announced DRQOS and QMCON.
* `bothDirectAndRate`: it announced DRQOS and QMDRM.
* `restIsWanted`: the N4 session is released, and the Remaining Data Reporting Indication, the local configuration or both ask to send the data not yet reported.
* `directOnly`: the SRR has a Direct Reporting Information without DUPL.
* `delayTolerant`: the Reporting Suggestion Info allows to delay the reports, and several reports of the PFCP session are ready.
* `severalHeaderActions`: several header handling actions are asked for on the traffic.
* `referenceAndData`: a Header Handling Control Information has a Header Handling Control Reference and other elements.
* `headerEventsWanted`: the Header Handling Control Rule has a Header Handling Reporting Control Info.
* `sessionReleased`: the N4 session is released, and the local configuration is so.
* `requestToSend`: it has a request to send to a peer.
* `requestWaits`: a request was sent, and neither has a response come nor has it given up.
* `requestJustSent`: it has just sent a request, for the first time or again.
* `t1Expired`: T1 has expired for a request, and no response to it has come.
* `triesLeft`: the number of retries is lower than N1.
* `noTriesLeft`: the number of retries has reached N1.
* `responseComes`: a response comes.
* `responseTwice`: another response to the same request has come before.
* `noSuchRequest`: the response matches no request that waits.
* `transferFailed`: it detects that a request could not be transferred.
* `requestAnswered`: it has sent a response to a request, and what it sends now is not the same response again.
* `differentPeers`: the messages are for different peer PFCP entities, whose F-SEIDs have different IP addresses.
* `messageBundled`: the message came bundled with others.
* `conditionMet`: the condition for a conditional-optional element is met, and the sender complies with the version of the specification that has this element.
* `mandatoryMissing`: a mandatory element is not in the request.
* `conditionalMissing`: a conditional element that it needs is not there, and it has enough information to tell.
* `conditionalOptionalAbsent`: a conditional-optional element is not there.
* `optionalAbsent`: an optional element is not there.
* `groupRefused`: the Cause in a grouped element says that this one was not handled correctly.
* `unsupportedVersion`: the message has a PFCP version that it does not support.
* `tooShort`: the message is too short for its PFCP header.
* `unknownMessageType`: the Message Type of the message is unknown.
* `unexpectedRequest`: the request is not defined for this interface, or not in this direction.
* `unknownElement`: an element of the message has a type that it does not know.
* `unexpectedElement`: an element has a known type, which is not defined for this message.
* `wrongOptional`: the value of an optional element is out of its range or semantically incorrect.
* `reservedValue`: the value of an element is a reserved one.
* `spareValue`: the value of an element is a spare one.
* `repeatedUnforeseen`: an element comes several times in a message or a grouped element that does not provide for a repetition.
* `repeatedTooOften`: an element comes more often than the number of repetitions specified.
* `requestReceived`: a request comes.
* `acceptanceReceived`: a response comes whose cause does not refuse the request.
* `wrongReply`: a response to a request that waits is erroneous: its length does not fit the packet, a mandatory element is missing in a response that does not refuse, or a conditional one that it can check, or it has another protocol error.
* `incorrectReply`: a mandatory element, or a conditional one that it can verify, has a semantically invalid value in a response.
* `missingToldByPeer`: a response says "Mandatory IE missing".
* `conditionalMissingInRequest`: a conditional element whose condition it can check is not in the request.
* `incorrectInRequest`: a mandatory element, or a conditional one that it can verify, has a semantically invalid or a reserved value in a request other than an Echo Request.
* `spareField`: a field of an element is defined as spare.
* `protocolErrorFound`: it has detected a protocol error.
* `unexpectedResponse`: a response comes for which no request waits.
* `restorationResourcesFree`: a request restores a session, with RESTI, and what the CP function allocated in it is available.
* `restorationResourcesTaken`: a request restores a session, with RESTI, and an F-TEID or UE IP address that the CP function allocated in it is not available.
* `mbsAddressesFree`: a request of the MB-SMF restores a session, with MBS RESTI, and the addresses that it asks for are available.
* `mbsAddressesTaken`: a request of the MB-SMF restores a session, with MBS RESTI, and one address that it asks for is not available.
* `ppiWithoutQfi`: a DSCP to PPI Control Information has no QFI.
* `noActivationTimes`: a Create PDR has neither Activation Time nor Deactivation Time.
* `updateWithoutActivationTimes`: an Update PDR has neither Activation Time nor Deactivation Time.
* `addressAndFramedRoutes`: a PDI or Traffic Endpoint has a UE IP address and framed routes.
* `framedRoutesGiven`: framed routes are provisioned.
* `headerAndPolicy`: a FAR has both an Outer Header Creation and a Forwarding Policy.
* `headerControlReference`: a Header Handling Control Information has a Header Handling Control Reference.
* `headerActionAsked`: the Header Handling Action is insert, replace or remove.
* `quotaFarRemoved`: the FAR that the FAR ID for Quota Action names is removed.
* `maAcrossEpcAnd5gc`: downlink packets match a downlink PDR with a MAR, in an MA PDU session with an access connected to EPC and one to 5GC.
* `noStandbyAccess`: the steering mode is Active-Standby and the network defines no Standby access.
* `urrsForEachAccess`: the forwarding action information of an access has URRs, for separate usage reports.
* `noTimestampInPeriod`: in packet delay monitoring, no uplink packet brought a time stamp for longer than the Measurement Period.
* `cpFseidChanged`: the CP function changed the CP F-SEID of an established session.
* `atsssAllocatedBefore`: the session already has ATSSS resources, such as a UE link-specific IP address.
* `smfFailedWithSessionAlternative`: the UPF restores the sessions of a failed SMF of a set, and has an Alternative SMF IP Address for the session, which it supports.
* `smfFailedWithoutSessionAlternative`: the UPF restores the sessions of a failed SMF of a set, and has no Alternative SMF IP Address for the session that it can use.
* `instanceProvisioned`: a PDI or Traffic Endpoint has a Network Instance.
* `payloadFormatGiven`: an RTP Payload Information has an RTP Payload Format.
* `atsssControlGiven`: a modification request has a Provide ATSSS Control Information.
* `groupIdGiven`: a modification request, or a report response during the restoration of the sessions of a Group Id, has a Group Id.
* `dscpToPpiGiven`: a modification request has a DSCP to PPI Control Information.
* `fqCsidGiven`: a report response during the restoration of the sessions of an FQ-CSID has a PGW-C/SMF FQ-CSID.
* `traceUriGiven`: a request has a Trace Collection Entity URI.
* `noPayloadTypes`: the RTP Payload Information is not there, or has no payload type.
* `payloadTypesGiven`: the RTP Payload Information has payload types.
* `severalHeaderExtensions`: the Protocol Description has at least two RTP header extensions.
* `ethernetPdnForLegacy`: an SGW-C sets up an Ethernet PDN connection, to interwork with a legacy SGW-U.
* `pauseOfChargingUrr`: a URR has a Dropped DL Traffic Threshold for the Pause of Charging, and the UP function supports NORP.
* `ddnThrottled`: a report of downlink data comes for which the CP function throttles the Downlink Data Notification, while the UP function buffers.
* `monitoringTimePassed`: the Monitoring Time of a URR has just occurred.
* `moreThanTheSuggestedCount`: the UP function buffers packets, its BAR has a Suggested Buffering Packets Count, and more packets have come than this count.
* `weightsGiven`: the Steering Mode is load balancing, with a weight for each access.
* `severalPdrsReported`: a Downlink Data Report has at least two PDR IDs and has Downlink Data Service Information.
* `pagedByPolicy`: the PFCP session is of an IP type, the UP function supports Paging Policy Differentiation, and a downlink packet triggers a Downlink Data Notification.
* `newTunnelToTheSmf`: an accepted PFCP Session Report Response has an N4-u F-TEID, and the UPF has data for the SMF.
From: 29.244 5.2, 29.244 5.4, 29.244 5.13, 29.244 5.27, 29.244 5.32, 29.244 5.33, 29.244 5.34, 29.244 5.35, 29.244 5.36, 29.244 5.37, 29.244 5.38, 29.244 5.39, 29.244 5.40, 29.244 5.41, 29.244 5.42, 29.244 5.43, 29.244 6.4, 29.244 6.5, 29.244 7.2.3.2, 29.244 7.6, 29.244 7.5
Differs: FiveG.Ngap.Circumstance, conditions on the elements of NGAP messages -/
inductive Circumstance where
  | carryOn
  | ipMulticast
  | sameMbsSession
  | ethernetSession
  | verified
  | immediateStart
  | firstPacket
  | urrRemoved
  | lastPdrRemoved
  | madeInactive
  | urrReported
  | srrReported
  | moreToCome
  | lastReportSeen
  | allReportsSeen
  | timerExpired
  | pendingTold
  | nonZeroQuota
  | bufferedByQuotaFar
  | extendedBufferingEnds
  | newInstruction
  | upBuffersForLong
  | longBufferingAsked
  | wantsFurtherReports
  | keptTheTime
  | stillNoConnection
  | atsssSupported
  | autonomousBalance
  | ueAssistance
  | directReporting
  | toTheCollector
  | markingProvisioned
  | tunnelled
  | noMarkingInstruction
  | redirectionNeeded
  | finalQuotaReached
  | httpAtTheQuota
  | anchorMarks
  | movedToEpc
  | movedTo5gc
  | apnControlRequired
  | apnControlRan
  | smallDataControlRequired
  | smallDataControlRan
  | askedWithKnown
  | newAddress
  | addressGone
  | redirectedToSmf
  | leftToUpf
  | combinedSxaSxb
  | betweenPlmns
  | quotaActionAnnounced
  | quotaFarBuffers
  | zeroQuota
  | quotaExhausted
  | packetCountGiven
  | replacementAsked
  | overlappingAddresses
  | encapsulatingN6Tunnel
  | n6TunnelProvisioned
  | mappingAsked
  | delayAsked
  | delayStopped
  | owampUsed
  | twampUsed
  | stampUsed
  | endpointUnreachable
  | measuresAgain
  | delayMeasured
  | failureReported
  | immediateReport
  | periodOver
  | thresholdMet
  | waitOver
  | metDuringTheWait
  | waitRunning
  | slicesInForce
  | slicesNotInForce
  | pfdsPartlyAccepted
  | upWithoutPartialPfds
  | notIn3gppAccess
  | locationDependent
  | mbsSessionAsked
  | tunnelledOverN6mb
  | joinAsked
  | ingressTunnelAsked
  | lowLayerDelivery
  | unicastDelivery
  | tunnelsToDelete
  | tunnelsToKeep
  | mbsChargingSupported
  | n19mbUnicast
  | n19mbMulticast
  | tunnelExists
  | mbsDataArrives
  | multicastPdrsGone
  | newTransport
  | tunnelNew
  | tunnelOld
  | joinedWithTransport
  | notJoined
  | lastSessionOfTheTunnel
  | otherSessionsOfTheTunnel
  | nn19dtMissing
  | removalTold
  | combinedTellsNewTunnel
  | combinedMbUpf
  | trafficAsked
  | trafficStopped
  | jitterAsked
  | periodicityGiven
  | periodicityNotGiven
  | accessWithoutPduSets
  | handoverLosesPduSets
  | handoverGainsPduSets
  | outside3gppAccess
  | ranDoesNotReport
  | targetDoesNotReport
  | l4sAsked
  | pduSetsAsked
  | outsidePduSets
  | burstEndAsked
  | burstSizeAsked
  | nextBurstAsked
  | expeditedPdrs
  | moqEnabled
  | proxyAsked
  | l4sStopped
  | pduSetsStopped
  | encryptedMedia
  | severalRequesters
  | newMonitoring
  | monitoringOn
  | monitoringOff
  | ratesAsked
  | guaranteedFlow
  | otherFlow
  | noWindowSet
  | bitrateReceived
  | directConsumer
  | directAndSmf
  | noDirectConsumer
  | bothDirectAndCongestion
  | bothDirectAndRate
  | restIsWanted
  | directOnly
  | delayTolerant
  | severalHeaderActions
  | referenceAndData
  | headerEventsWanted
  | sessionReleased
  | requestToSend
  | requestWaits
  | requestJustSent
  | t1Expired
  | triesLeft
  | noTriesLeft
  | responseComes
  | responseTwice
  | noSuchRequest
  | transferFailed
  | requestAnswered
  | differentPeers
  | messageBundled
  | conditionMet
  | mandatoryMissing
  | conditionalMissing
  | conditionalOptionalAbsent
  | optionalAbsent
  | groupRefused
  | unsupportedVersion
  | tooShort
  | unknownMessageType
  | unexpectedRequest
  | unknownElement
  | unexpectedElement
  | wrongOptional
  | reservedValue
  | spareValue
  | repeatedUnforeseen
  | repeatedTooOften
  | requestReceived
  | acceptanceReceived
  | wrongReply
  | incorrectReply
  | missingToldByPeer
  | conditionalMissingInRequest
  | incorrectInRequest
  | spareField
  | protocolErrorFound
  | unexpectedResponse
  | restorationResourcesFree
  | restorationResourcesTaken
  | mbsAddressesFree
  | mbsAddressesTaken
  | ppiWithoutQfi
  | noActivationTimes
  | updateWithoutActivationTimes
  | addressAndFramedRoutes
  | framedRoutesGiven
  | headerAndPolicy
  | headerControlReference
  | headerActionAsked
  | quotaFarRemoved
  | maAcrossEpcAnd5gc
  | noStandbyAccess
  | urrsForEachAccess
  | noTimestampInPeriod
  | cpFseidChanged
  | atsssAllocatedBefore
  | smfFailedWithSessionAlternative
  | smfFailedWithoutSessionAlternative
  | instanceProvisioned
  | payloadFormatGiven
  | atsssControlGiven
  | groupIdGiven
  | dscpToPpiGiven
  | fqCsidGiven
  | traceUriGiven
  | noPayloadTypes
  | payloadTypesGiven
  | severalHeaderExtensions
  | ethernetPdnForLegacy
  | pauseOfChargingUrr
  | ddnThrottled
  | monitoringTimePassed
  | moreThanTheSuggestedCount
  | weightsGiven
  | severalPdrsReported
  | pagedByPolicy
  | newTunnelToTheSmf
deriving DecidableEq
instance : Packs Circumstance := packsIn [.carryOn, .ipMulticast, .sameMbsSession, .ethernetSession, .verified, .immediateStart, .firstPacket, .urrRemoved, .lastPdrRemoved, .madeInactive, .urrReported, .srrReported, .moreToCome, .lastReportSeen, .allReportsSeen, .timerExpired, .pendingTold, .nonZeroQuota, .bufferedByQuotaFar, .extendedBufferingEnds, .newInstruction, .upBuffersForLong, .longBufferingAsked, .wantsFurtherReports, .keptTheTime, .stillNoConnection, .atsssSupported, .autonomousBalance, .ueAssistance, .directReporting, .toTheCollector, .markingProvisioned, .tunnelled, .noMarkingInstruction, .redirectionNeeded, .finalQuotaReached, .httpAtTheQuota, .anchorMarks, .movedToEpc, .movedTo5gc, .apnControlRequired, .apnControlRan, .smallDataControlRequired, .smallDataControlRan, .askedWithKnown, .newAddress, .addressGone, .redirectedToSmf, .leftToUpf, .combinedSxaSxb, .betweenPlmns, .quotaActionAnnounced, .quotaFarBuffers, .zeroQuota, .quotaExhausted, .packetCountGiven, .replacementAsked, .overlappingAddresses, .encapsulatingN6Tunnel, .n6TunnelProvisioned, .mappingAsked, .delayAsked, .delayStopped, .owampUsed, .twampUsed, .stampUsed, .endpointUnreachable, .measuresAgain, .delayMeasured, .failureReported, .immediateReport, .periodOver, .thresholdMet, .waitOver, .metDuringTheWait, .waitRunning, .slicesInForce, .slicesNotInForce, .pfdsPartlyAccepted, .upWithoutPartialPfds, .notIn3gppAccess, .locationDependent, .mbsSessionAsked, .tunnelledOverN6mb, .joinAsked, .ingressTunnelAsked, .lowLayerDelivery, .unicastDelivery, .tunnelsToDelete, .tunnelsToKeep, .mbsChargingSupported, .n19mbUnicast, .n19mbMulticast, .tunnelExists, .mbsDataArrives, .multicastPdrsGone, .newTransport, .tunnelNew, .tunnelOld, .joinedWithTransport, .notJoined, .lastSessionOfTheTunnel, .otherSessionsOfTheTunnel, .nn19dtMissing, .removalTold, .combinedTellsNewTunnel, .combinedMbUpf, .trafficAsked, .trafficStopped, .jitterAsked, .periodicityGiven, .periodicityNotGiven, .accessWithoutPduSets, .handoverLosesPduSets, .handoverGainsPduSets, .outside3gppAccess, .ranDoesNotReport, .targetDoesNotReport, .l4sAsked, .pduSetsAsked, .outsidePduSets, .burstEndAsked, .burstSizeAsked, .nextBurstAsked, .expeditedPdrs, .moqEnabled, .proxyAsked, .l4sStopped, .pduSetsStopped, .encryptedMedia, .severalRequesters, .newMonitoring, .monitoringOn, .monitoringOff, .ratesAsked, .guaranteedFlow, .otherFlow, .noWindowSet, .bitrateReceived, .directConsumer, .directAndSmf, .noDirectConsumer, .bothDirectAndCongestion, .bothDirectAndRate, .restIsWanted, .directOnly, .delayTolerant, .severalHeaderActions, .referenceAndData, .headerEventsWanted, .sessionReleased, .requestToSend, .requestWaits, .requestJustSent, .t1Expired, .triesLeft, .noTriesLeft, .responseComes, .responseTwice, .noSuchRequest, .transferFailed, .requestAnswered, .differentPeers, .messageBundled, .conditionMet, .mandatoryMissing, .conditionalMissing, .conditionalOptionalAbsent, .optionalAbsent, .groupRefused, .unsupportedVersion, .tooShort, .unknownMessageType, .unexpectedRequest, .unknownElement, .unexpectedElement, .wrongOptional, .reservedValue, .spareValue, .repeatedUnforeseen, .repeatedTooOften, .requestReceived, .acceptanceReceived, .wrongReply, .incorrectReply, .missingToldByPeer, .conditionalMissingInRequest, .incorrectInRequest, .spareField, .protocolErrorFound, .unexpectedResponse, .restorationResourcesFree, .restorationResourcesTaken, .mbsAddressesFree, .mbsAddressesTaken, .ppiWithoutQfi, .noActivationTimes, .updateWithoutActivationTimes, .addressAndFramedRoutes, .framedRoutesGiven, .headerAndPolicy, .headerControlReference, .headerActionAsked, .quotaFarRemoved, .maAcrossEpcAnd5gc, .noStandbyAccess, .urrsForEachAccess, .noTimestampInPeriod, .cpFseidChanged, .atsssAllocatedBefore, .smfFailedWithSessionAlternative, .smfFailedWithoutSessionAlternative, .instanceProvisioned, .payloadFormatGiven, .atsssControlGiven, .groupIdGiven, .dscpToPpiGiven, .fqCsidGiven, .traceUriGiven, .noPayloadTypes, .payloadTypesGiven, .severalHeaderExtensions, .ethernetPdnForLegacy, .pauseOfChargingUrr, .ddnThrottled, .monitoringTimePassed, .moreThanTheSuggestedCount, .weightsGiven, .severalPdrsReported, .pagedByPolicy, .newTunnelToTheSmf] .carryOn

/-- What a CP function wants to obtain with the rules of its last request, for `wants`. `ids`: the PDRs concerned, all of them, unless another meaning is written; `value`: what is written here, otherwise `[]`.
* `unmatchedPackets`: to control what is done with the packets that no other PDR matches.
* `usageMeasured`: the usage of network resources is measured and reported. `value`: one octet, the methods, as in a Measurement Method.
* `envelopeReporting`: Envelope Reporting for EPC.
* `unlimitedReports`: a URR that had a Number of Reports is to measure without limit. `ids`: the URR.
* `creditPool`: a Credit Pool for EPC. `ids`: the URRs that share it; `value`: the URR ID of the pool.
* `linkedReport`: a usage report for one URR whenever there is one for another. `ids`: the first; `value`: the URR ID of the other.
* `endMarkerAtNewUpf`: a new I-UPF replaces the old one, and tells when the End Marker comes from the old one. `ids`: the PDR for data from the anchor and the PDR for data buffered in the old I-UPF.
* `endMarkerAtAnchor`: the old I-UPF is removed without a new one, and the anchor UPF tells when the End Marker comes. `ids`: the PDR for data across N6 and the PDR for data buffered in the old I-UPF.
* `bufferedDataSent`: after the End Marker, the buffered downlink data is to be sent.
* `qosEnforced`: QoS enforcement for the traffic.
* `reflectiveQos`: Reflective QoS for the SDF of these downlink PDRs.
* `noReflectiveQos`: no more Reflective QoS for the SDF of these downlink PDRs.
* `noVerification`: the time after the end of Reflective QoS has passed, and the QoS flow binding is no longer to be verified for these uplink PDRs.
* `multiAccess`: an MA PDU session with an anchor UPF that supports ATSSS. `ids`: the downlink PDRs for non-GBR traffic, and those for GBR traffic whose Steering Mode is "Redundant".
* `separateSteering`: different steering functionalities for different packet flows. `ids`: one downlink PDR for each; `value`: for each, the functionality as in a Steering Functionality, 0 for the traffic that is not subject to MPTCP or MPQUIC.
* `directReporting`: the UPF reports QoS monitoring events directly to a consumer. `ids`: the SRR.
* `collectedMeasurements`: the UE level measurements go to the trace collection entity. `ids`: the SRR.
* `eventsStopped`: an event of an SRR is no longer to be reported. `ids`: the SRR; `value`: the IE type of its control information, in two octets.
* `serviceDetection`: the service data flow or the application of these PDRs is detected.
* `bearerMapping`: downlink traffic is mapped to a bearer, in EPC. `value`: the F-TEID downstream, as TEID and IP address.
* `flowMapping`: downlink traffic is mapped to a QoS flow, in 5GC. `value`: the QFI, then the F-TEID downstream.
* `bearerVerified`: uplink bearer binding verification, in EPC.
* `flowVerified`: uplink QoS flow binding verification, in 5GC. `value`: the QFI.
* `gating`: gating control. `value`: the Gate Status wanted.
* `sessionQos`: QoS enforcement at the level of the session. `ids`: all the PDRs defined for the session.
* `sharedQos`: QoS enforcement for one SDF or application, or for an aggregate of SDFs with the same GBR QCI or QFI.
* `applicationMarking`: the TDF marks downlink application traffic. `value`: the ToS or Traffic Class.
* `serviceClassMarking`: the PGW marks downlink traffic with a Service Class Indicator. `value`: the indicator.
* `noFlowMarking`: this marking stops.
* `markedTraffic`: the PGW-C applies policy and charging control to an application that the TDF detects and marks. `value`: the DSCP, as the ToS or Traffic Class.
* `usagePerKey`: usage monitoring or charging for one key. `value`: the URR ID for this key.
* `httpRedirection`: HTTP traffic goes to a redirect destination that the CP function provides.
* `otherRedirection`: other traffic goes to a redirect destination that the CP function provides.
* `configuredRedirection`: traffic goes to a redirect destination preconfigured in the UP function. `value`: the content of the Forwarding Policy.
* `steeringByPolicy`: traffic steering by a forwarding policy. `value`: the Traffic Steering Policy Identifier.
* `steeringByAddress`: traffic steering by N6 routing information. `value`: the destination IP address.
* `fromServiceLan`: the traffic that comes from the (S)Gi-LAN or N6-LAN is controlled.
* `predefinedPccRule`: a predefined PCC or ADC rule that the PCRF or PCF has activated. `value`: the URR IDs for its keys, four octets each.
* `namedRulesOff`: predefined rules activated by a Predefined Rule Name are deactivated. `value`: the name.
* `numberedRulesOff`: predefined rules activated by their IDs are deactivated. `ids`: these IDs; `value`: one octet for each: 3 a FAR, 6 a URR, 7 a QER.
* `quotaCharging`: online charging, or converged charging with quotas. `value`: one octet: bit 1 volume, bit 2 time, bit 3 a quota threshold was received. `ids`: the PDRs; the URR is the one for this key.
* `tariffChange`: the usage before and after a change of tariff is reported apart. `value`: the time of the change, four octets.
* `applicationReporting`: the start or stop of an application is reported. `value`: one octet: bit 1 the start, bit 2 the stop.
* `unsolicitedReporting`: unsolicited application reporting.
* `transportMarking`: transport level marking. `value`: the content of the Transport Level Marking.
* `deferredRule`: a PCC rule in deferred mode, when both functions support DPDRA. `value`: the activation time and the deactivation time, four octets each, zero when there is none.
* `packetRate`: packet rate enforcement.
* `servingPlmnRate`: Serving PLMN rate control. `value`: the downlink rate that it permits, a time unit and two octets, as in a Packet Rate.
* `smallDataRate`: Small Data Rate Control. `ids`: all the downlink and uplink PDRs of the PDU session, without those of S5/S8 tunnels.
* `apnRate`: APN rate control. `ids`: all the PDRs of this PDN connection.
* `bothRates`: Serving PLMN rate control and Small Data Rate Control, or APN rate control, at the same time. `ids`: the downlink PDRs.
* `sameQerAfterMove`: the QER that served one rate control serves the other after a move between 5GS and EPS.
* `interworkingTunnels`: additional PDRs for S5/S8 tunnels. `value`: the QER ID of the Small Data Rate Control.
* `ipsecTraffic`: QoS differentiation for the traffic of an IPsec child SA. `value`: one octet: 1 if the QoS flow for it is established.
* `ethernetSession`: a PFCP session for an Ethernet PDU session.
* `arpToSmf`: ARP traffic goes to the SMF.
* `neighbourToSmf`: IPv6 Neighbour Solicitation goes to the SMF.
* `arpByUpf`: the UPF responds to ARP.
* `neighbourByUpf`: the UPF responds to IPv6 Neighbour Solicitation.
* `macReporting`: the UPF starts to report the UE MAC addresses. `ids`: the PDR for the uplink traffic.
* `macReportingOff`: the UPF stops to report the UE MAC addresses.
* `allowedTags`: only allowed VLAN tags. `value`: one octet: 1 when they are C-TAGs, 2 when they are S-TAGs, 3 for both.
* `vlanHandling`: VLAN handling. `ids`: the uplink PDR and the downlink PDR; `value`: one octet: bit 1 a C-TAG, bit 2 an S-TAG is inserted and removed.
* `vlanHandlingAndTags`: a list of allowed VLAN tags and VLAN handling together. `ids`: the downlink PDR.
* `relocationBuffering`: the PSA buffers the uplink packets of service data flows for a new edge application server, while the application is relocated.
* `relocationDone`: the relocation is over: these uplink packets are forwarded.
* `targetServer`: the uplink traffic goes to the target edge application server. `value`: its IP address, its port, or both, as they stand in an IP Address and Port Number Replacement.
* `sourceServer`: the downlink traffic seems to come from the source edge application server. `value`: as for `targetServer`.
* `visitedResolver`: the UPF of the visited network sends the DNS queries for some names to the V-EASDF. `value`: the address, port or both of the V-EASDF, as for `targetServer`.
* `homeResolver`: the UPF of the visited network makes the DNS responses for some names seem to come from the DNS server of the home network. `value`: its address, port or both, as for `targetServer`.
* `localTrafficToTheAnchor`: the uplink classifier or branching point routes the traffic for the local data network, DNS queries included, to the local PSA.
* `dnsToTheAnchor`: the uplink classifier routes the DNS queries for some names to the local PSA.
* `dnsToTheLocalServer`: the local PSA sends the DNS queries for some names to the local DNS server.
* `dnsIntoN6Tunnel`: the visited UPF sends the DNS traffic to be offloaded locally into an N6 tunnel. `value`: the addresses and ports as in an N6 Routing Information without its first octet: the end of the UPF as the source, the one of the V-EASDF as the destination.
* `dnsFromN6Tunnel`: the visited UPF receives the DNS traffic of the V-EASDF from this tunnel. `value`: as for `dnsIntoN6Tunnel`, with the end of the V-EASDF as the source and the one of the UPF as the destination.
* `mappedDownlink`: the visited UPF allocates a mapped N6 IP address for these downlink PDRs, and replaces it by the private address of the terminal. `value`: this private IPv4 address.
* `mappedUplink`: the visited UPF replaces the private address of the terminal, in the DNS traffic to be offloaded locally, by the mapped N6 IP address.
* `oneMappedAddress`: the visited UPF allocates the same mapped N6 IP address to all these downlink PDRs.
* `pagingPolicy`: the UPF inserts a Paging Policy Indicator in the downlink packets with some code points. `ids`: the PDR for this indicator; `value`: the indicator, then each octet TOS or Traffic Class that is mapped to it.
* `subscribableSession`: the session is with a PSA to which consumers can subscribe directly for events.
* `energyVolumes`: the uplink and downlink data volumes of these PDRs are collected for the energy consumption.
* `volumesAtPathChange`: the user plane path of a PDU session whose volumes are collected for the energy consumption has changed. `ids`: the URRs.
* `energyNoLonger`: the PDU session is no longer in 5GS over 3GPP access. `ids`: the URRs for the energy consumption.
* `mbsDelivery`: the MB-UPF allocates the resources of a new MBS session and delivers its data. `ids`: a downlink PDR for each MBS QoS flow; `value`: one octet: bit 1 multicast transport over N6mb, bit 2 multicast transport over N3mb or N19mb, bit 3 unicast transport over N3mb or N19mb towards tunnels that are known, bit 4 a location dependent service, bit 5 a restoration after a restart of the MB-UPF.
* `mbsForwarding`: the MB-UPF delivers the data of an MBS session that exists in another way than before: tunnels have become known, or a multicast MBS session is activated again. `ids`, `value`: as for `mbsDelivery`; bit 6: the MB-UPF has deleted the tunnels at the deactivation.
* `mbsActivityWatched`: the MB-UPF reports when the MBS session has no more user plane traffic, or has some again. `ids`: its PDRs; `value`: one octet: 1 for the inactivity, 2 for the activity.
* `mbsDeactivated`: a multicast MBS session is deactivated. `ids`: its PDRs; `value`: one octet: 1 when the data that arrive are to trigger the activation, 2 when the AF asked for the deactivation.
* `mbsTunnelsDropped`: at the deactivation of a multicast MBS session, the MB-UPF deletes the unicast tunnels that the MB-SMF itself stores.
* `mbsInactivityTriggers`: a multicast MBS session is activated, and a report of its inactivity is to trigger its next deactivation.
* `mbsUsage`: the volume of the MBS data is measured for the charging, over N4mb or, for the multicast data sent to a PDU session, over N4. `ids`: the downlink PDRs.
* `multicastUsage`: an SMF that supports MBS charging decides on the measurement of the multicast MBS data sent to a PDU session. `ids`: the downlink PDRs that receive them.
* `multicastAssociated`: a PDU session is associated with a multicast MBS session, for the first time or when the MBS session is activated again and the PDRs had been removed. `ids`: the new downlink PDRs; `value`: one octet: bit 1 multicast transport over N19mb, bit 2 the first PDU session of the MBS session in this UPF, bit 3 a location dependent service, bit 4 the SMF knows the N19mb tunnel of the UPF.
* `multicastToTerminal`: the multicast MBS data received for a PDU session are forwarded to the terminal over its tunnel. `ids`: the downlink PDRs.
* `multicastSuspended`: the UPF goes on receiving the MBS data, and the delivery to this PDU session is suspended. `ids`: the downlink PDRs.
* `multicastFlows`: the QoS flows of a multicast MBS session get a different treatment. `ids`: a downlink PDR for each.
* `multicastFlowRenamed`: the packets of a multicast QoS flow get the QFI of the associated QoS flow. `ids`: the PDR; `value`: the QFI of the multicast QoS flow, then the one of the associated flow.
* `multicastLeft`: a PDU session is no longer to be associated with an MBS session, or this one is deactivated. `ids`: the downlink PDRs that receive its data; `value`: one octet, 1 when the UPF is to go on receiving the data, otherwise 0.
* `multicastResumed`: an MBS session is activated again, and the PDRs had been kept with a FAR that drops the packets. `ids`: these PDRs.
* `multicastSourceReplaced`: another MB-UPF takes the place of one that failed, and multicast transport is used over N19mb. `value`: a first octet 1 for a location dependent service, otherwise 0, then the content of the new Multicast Transport Information.
* `trafficMeasured`: the UPF measures traffic parameters of QoS flows. `ids`: the QFIs; `value`: two octets: 1 for periodic reports or 0 for reports beyond a threshold, then the parameters as in a Traffic Parameter Measurement Indication.
* `trafficNoLongerMeasured`: the measurement of traffic parameters for these QoS flows stops. `ids`: the QFIs.
* `jitterMeasured`: the UPF measures the N6 jitter of QoS flows. `ids`: the QFIs; `value`: a first octet, bit 1 when the PCF did not give the downlink periodicity, bit 2 when it did not give the uplink one, and then the DL Periodicity if it is available.
* `l4sMarking`: the UPF does the ECN marking for L4S of a QoS flow, in the uplink, the downlink or both, or stops it. `ids`: the PDRs of the flow; `value`: one octet, 1 to start, 0 to stop.
* `pduSetMarking`: the UPF identifies the PDU Sets of a QoS flow and marks them, or stops it. `ids`: the PDRs of the flow; `value`: one octet, 1 to start, 0 to stop.
* `burstEndMarking`: the UPF marks the last PDU of each data burst of a QoS flow. `ids`: the PDRs of the flow; `value`: one octet, 1 to start, 0 to stop.
* `burstSizeMarking`: the UPF marks the size of the data bursts of a QoS flow. `ids`: the PDRs of the flow; `value`: one octet, 1 to start, 0 to stop.
* `nextBurstMarking`: the UPF marks the time to the next data burst of a QoS flow. `ids`: the PDRs of the flow; `value`: one octet, 1 to start, 0 to stop.
* `unmarkedImportance`: the PCC rule has a PDU Set Importance for the PDUs that are not marked over N6, in a QoS flow with PDU Set marking. `ids`: the PDRs; `value`: this importance, as in the element of a QER.
* `assistedDetection`: the UPF gets a Protocol Description that helps it to find PDU Sets, the end and the size of the data bursts, the time to the next one, or the packets to expedite. `ids`: the downlink PDRs.
* `expeditedData`: the downlink packets with an Expedited Transfer Indication of a service data flow that has no guaranteed bitrate are expedited. `ids`: the PDR for these packets, then the PDR for the others.
* `moqRelaying`: the MoQ relay of the UPF serves the PFCP session. `ids`: the downlink PDRs of a QoS flow whose PDU Sets are to be marked, `[]` for none; `value`: one octet, 1 when the SMF wants the address of the relay, otherwise 0.
* `proxiedMedia`: the UPF connects to the proxy of the application server with connect-UDP. `ids`: the uplink PDR, then the downlink PDR of the UDP flows; `value`: one octet, 1 when the information comes in UDP options, otherwise 0.
* `flowsMonitored`: the CP function is asked for the QoS monitoring of QoS flows. `ids`: the QFIs; `value`: the parameters, as in a Requested QoS Monitoring.
* `directlyReported`: events of the QoS monitoring go directly to a consumer. `ids`: the SRR; `value`: one octet, 1 when the SMF is to have them too, otherwise 0; then the notification URI.
* `correlatedReports`: the Notification Correlation ID of a consumer to which the UPF reports directly is known. `ids`: the SRR; `value`: this ID.
* `remainingData`: the consumer has said what becomes of the data not yet reported when the N4 session is released. `ids`: the SRR; `value`: this, as in a Remaining Data Reporting Indication.
* `parametersTogether`: several QoS parameters of a QoS flow are measured with the same instructions. `ids`: the QFI.
* `parametersApart`: several QoS parameters of a QoS flow are measured with different instructions. `ids`: the QFI.
* `monitoringChanged`: other QoS parameters than before are measured by an SRR that exists. `ids`: the SRR; `value`: all the control information that is to hold, one element after the other.
* `monitoringEnds`: an on-going QoS monitoring is no longer wanted. `ids`: the SRR.
* `headerHandling`: the headers of the payload of these PDRs are handled, as the PCC rule says. `ids`: the PDRs.
* `headerReports`: events of the handling of payload headers are reported to a consumer, which may be the SMF by its own configuration. `ids`: the PDRs; `value`: the notification URI.
* `headerReportPause`: a Minimum Wait Time between two notifications is available. `ids`: the PDRs; `value`: it.
* `headerRuleDeleted`: a Header Handling Control Rule is deleted. `ids`: the FAR; `value`: the ID of the rule.
* `headerRulesAllDeleted`: all the Header Handling Control Rules of a FAR are deleted. `ids`: the FAR.
* `headerRuleChanged`: a Header Handling Control Rule that the FAR has is changed. `ids`: the FAR; `value`: its ID.
* `headerRuleAdded`: a FAR that exists gets one more Header Handling Control Rule. `ids`: the FAR; `value`: its ID.
From: 29.244 5.2, 29.244 5.4, 29.244 5.13, 29.244 5.32, 29.244 5.33, 29.244 5.34, 29.244 5.35, 29.244 5.36, 29.244 5.37, 29.244 5.38, 29.244 5.39, 29.244 5.40, 29.244 5.41, 29.244 5.42, 29.244 5.43 -/
inductive RuleGoal where
  | unmatchedPackets
  | usageMeasured
  | envelopeReporting
  | unlimitedReports
  | creditPool
  | linkedReport
  | endMarkerAtNewUpf
  | endMarkerAtAnchor
  | bufferedDataSent
  | qosEnforced
  | reflectiveQos
  | noReflectiveQos
  | noVerification
  | multiAccess
  | separateSteering
  | directReporting
  | collectedMeasurements
  | eventsStopped
  | serviceDetection
  | bearerMapping
  | flowMapping
  | bearerVerified
  | flowVerified
  | gating
  | sessionQos
  | sharedQos
  | applicationMarking
  | serviceClassMarking
  | noFlowMarking
  | markedTraffic
  | usagePerKey
  | httpRedirection
  | otherRedirection
  | configuredRedirection
  | steeringByPolicy
  | steeringByAddress
  | fromServiceLan
  | predefinedPccRule
  | namedRulesOff
  | numberedRulesOff
  | quotaCharging
  | tariffChange
  | applicationReporting
  | unsolicitedReporting
  | transportMarking
  | deferredRule
  | packetRate
  | servingPlmnRate
  | smallDataRate
  | apnRate
  | bothRates
  | sameQerAfterMove
  | interworkingTunnels
  | ipsecTraffic
  | ethernetSession
  | arpToSmf
  | neighbourToSmf
  | arpByUpf
  | neighbourByUpf
  | macReporting
  | macReportingOff
  | allowedTags
  | vlanHandling
  | vlanHandlingAndTags
  | relocationBuffering
  | relocationDone
  | targetServer
  | sourceServer
  | visitedResolver
  | homeResolver
  | localTrafficToTheAnchor
  | dnsToTheAnchor
  | dnsToTheLocalServer
  | dnsIntoN6Tunnel
  | dnsFromN6Tunnel
  | mappedDownlink
  | mappedUplink
  | oneMappedAddress
  | pagingPolicy
  | subscribableSession
  | energyVolumes
  | volumesAtPathChange
  | energyNoLonger
  | mbsDelivery
  | mbsForwarding
  | mbsActivityWatched
  | mbsDeactivated
  | mbsTunnelsDropped
  | mbsInactivityTriggers
  | mbsUsage
  | multicastUsage
  | multicastAssociated
  | multicastToTerminal
  | multicastSuspended
  | multicastFlows
  | multicastFlowRenamed
  | multicastLeft
  | multicastResumed
  | multicastSourceReplaced
  | trafficMeasured
  | trafficNoLongerMeasured
  | jitterMeasured
  | l4sMarking
  | pduSetMarking
  | burstEndMarking
  | burstSizeMarking
  | nextBurstMarking
  | unmarkedImportance
  | assistedDetection
  | expeditedData
  | moqRelaying
  | proxiedMedia
  | flowsMonitored
  | directlyReported
  | correlatedReports
  | remainingData
  | parametersTogether
  | parametersApart
  | monitoringChanged
  | monitoringEnds
  | headerHandling
  | headerReports
  | headerReportPause
  | headerRuleDeleted
  | headerRulesAllDeleted
  | headerRuleChanged
  | headerRuleAdded
deriving DecidableEq
instance : Packs RuleGoal := packsIn [.unmatchedPackets, .usageMeasured, .envelopeReporting, .unlimitedReports, .creditPool, .linkedReport, .endMarkerAtNewUpf, .endMarkerAtAnchor, .bufferedDataSent, .qosEnforced, .reflectiveQos, .noReflectiveQos, .noVerification, .multiAccess, .separateSteering, .directReporting, .collectedMeasurements, .eventsStopped, .serviceDetection, .bearerMapping, .flowMapping, .bearerVerified, .flowVerified, .gating, .sessionQos, .sharedQos, .applicationMarking, .serviceClassMarking, .noFlowMarking, .markedTraffic, .usagePerKey, .httpRedirection, .otherRedirection, .configuredRedirection, .steeringByPolicy, .steeringByAddress, .fromServiceLan, .predefinedPccRule, .namedRulesOff, .numberedRulesOff, .quotaCharging, .tariffChange, .applicationReporting, .unsolicitedReporting, .transportMarking, .deferredRule, .packetRate, .servingPlmnRate, .smallDataRate, .apnRate, .bothRates, .sameQerAfterMove, .interworkingTunnels, .ipsecTraffic, .ethernetSession, .arpToSmf, .neighbourToSmf, .arpByUpf, .neighbourByUpf, .macReporting, .macReportingOff, .allowedTags, .vlanHandling, .vlanHandlingAndTags, .relocationBuffering, .relocationDone, .targetServer, .sourceServer, .visitedResolver, .homeResolver, .localTrafficToTheAnchor, .dnsToTheAnchor, .dnsToTheLocalServer, .dnsIntoN6Tunnel, .dnsFromN6Tunnel, .mappedDownlink, .mappedUplink, .oneMappedAddress, .pagingPolicy, .subscribableSession, .energyVolumes, .volumesAtPathChange, .energyNoLonger, .mbsDelivery, .mbsForwarding, .mbsActivityWatched, .mbsDeactivated, .mbsTunnelsDropped, .mbsInactivityTriggers, .mbsUsage, .multicastUsage, .multicastAssociated, .multicastToTerminal, .multicastSuspended, .multicastFlows, .multicastFlowRenamed, .multicastLeft, .multicastResumed, .multicastSourceReplaced, .trafficMeasured, .trafficNoLongerMeasured, .jitterMeasured, .l4sMarking, .pduSetMarking, .burstEndMarking, .burstSizeMarking, .nextBurstMarking, .unmarkedImportance, .assistedDetection, .expeditedData, .moqRelaying, .proxiedMedia, .flowsMonitored, .directlyReported, .correlatedReports, .remainingData, .parametersTogether, .parametersApart, .monitoringChanged, .monitoringEnds, .headerHandling, .headerReports, .headerReportPause, .headerRuleDeleted, .headerRulesAllDeleted, .headerRuleChanged, .headerRuleAdded] .unmatchedPackets

/-- To what a PFCP session corresponds. `standalone`: it is not tied to any PDN connection, TDF session or PDU session.
From: 29.244 5.2.1 -/
inductive SessionMeaning where
  | pdnConnection
  | tdfSession
  | pduSession
  | mbsSession
  | standalone
deriving DecidableEq
instance : Packs SessionMeaning := packsIn [.pdnConnection, .tdfSession, .pduSession, .mbsSession, .standalone] .pdnConnection

/-- What a UP function does with a packet by the Apply Action of a FAR. `replicates`: it forwards and replicates MBS session data to GTP-U peers; `multicasts`: it forwards it to an LL SSM address. `copiesForRedundancy`, `eliminatesCopies`: for redundant transmission.
From: 29.244 5.2.1, 29.244 5.2.3.1 -/
inductive Treatment where
  | drops
  | forwards
  | buffers
  | duplicates
  | acceptsJoin
  | deniesJoin
  | copiesForRedundancy
  | eliminatesCopies
  | multicasts
  | replicates
deriving DecidableEq
instance : Packs Treatment := packsIn [.drops, .forwards, .buffers, .duplicates, .acceptsJoin, .deniesJoin, .copiesForRedundancy, .eliminatesCopies, .multicasts, .replicates] .drops

/-- What a URR measures. `dropped`: the downlink traffic that is being dropped.
From: 29.244 5.2.2.2.1 -/
inductive UsageMeasure where
  | volume
  | time
  | event
  | dropped
deriving DecidableEq
instance : Packs UsageMeasure := packsIn [.volume, .time, .event, .dropped] .volume

/-- Why a UP function generates a usage report for a URR. The trigger that is named is set in the URR.
* `volumeThreshold`: the Volume Threshold is reached, with VOLTH.
* `timeThreshold`: the Time Threshold is reached, with TIMTH.
* `eventThreshold`: the Event Threshold is reached, with EVETH.
* `volumeQuota`: the Volume Quota is reached, with VOLQU.
* `timeQuota`: the Time Quota is reached, with TIMQU.
* `eventQuota`: the Event Quota is reached, with EVEQU.
* `droppedTraffic`: the Dropped DL Traffic Threshold is reached, with DROTH.
* `period`: it is the time for a periodic report, with PERIO.
* `holdingTime`: the Quota Holding Time has expired, with QUHTI.
* `validityTime`: the Quota Validity Time has expired, with QUVTI.
* `inactivityTimer`: the User Plane Inactivity Timer has expired, with UPINT.
* `trafficStart`: the start of traffic is detected, with START.
* `trafficStop`: the stop of traffic is detected, with STOPT.
* `macAddresses`: UE MAC addresses are to be reported, with MACAR.
* `linkedReport`: a usage report is generated for a URR to which this one is linked, with LIUSA.
* `endMarker`: the End Marker is received, with REEMR.
* `idleTime`: the Inactivity Detection Time has expired, with ENVCL.
* `emptyInterval`: the first Base Time Interval without usage has passed, with CTP and ENVCL.
* `intervalEnd`: a Base Time Interval ends, with DTP and ENVCL.
* `monitoringTime`: the Monitoring Time has come.
* `query`: the CP function queries the URR, or one to which it is linked, and there are non-null measurements.
* `removal`: the CP function has the URR removed, or the last PDR of it, and there are non-null measurements.
* `sessionEnd`: the PFCP session ends, and resources were consumed since the last report.
* `zeroQuota`: a quota of zero has come, and there is usage since the last report.
From: 29.244 5.2.2.3.1, 29.244 5.2.2.2.1, 29.244 5.2.2.4, 29.244 5.2.2.5, 29.244 5.4.11, 29.244 5.13.5
Differs: FiveG.NrRlc.ReportCause, why an RLC entity sends a STATUS report -/
inductive ReportCause where
  | volumeThreshold
  | timeThreshold
  | eventThreshold
  | volumeQuota
  | timeQuota
  | eventQuota
  | droppedTraffic
  | period
  | holdingTime
  | validityTime
  | inactivityTimer
  | trafficStart
  | trafficStop
  | macAddresses
  | linkedReport
  | endMarker
  | idleTime
  | emptyInterval
  | intervalEnd
  | monitoringTime
  | query
  | removal
  | sessionEnd
  | zeroQuota
deriving DecidableEq
instance : Packs ReportCause := packsIn [.volumeThreshold, .timeThreshold, .eventThreshold, .volumeQuota, .timeQuota, .eventQuota, .droppedTraffic, .period, .holdingTime, .validityTime, .inactivityTimer, .trafficStart, .trafficStop, .macAddresses, .linkedReport, .endMarker, .idleTime, .emptyInterval, .intervalEnd, .monitoringTime, .query, .removal, .sessionEnd, .zeroQuota] .volumeThreshold

/-- Why a URR has no quota left. `zeroGiven`: the CP function provisioned a quota of zero. `holdingTime`, `validityTime`: the time expired; after the validity time, packets come.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1 -/
inductive QuotaEvent where
  | exhausted
  | zeroGiven
  | holdingTime
  | validityTime
deriving DecidableEq
instance : Packs QuotaEvent := packsIn [.exhausted, .zeroGiven, .holdingTime, .validityTime] .exhausted

/-- What a UP function does with packets when no quota is left. `limited`: it stops all but some limited user plane traffic, by operator policy. `quotaFar`: it applies the FAR of the FAR ID for Quota Action. `normalFar`: the FAR of the PDR.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1 -/
inductive QuotaFate where
  | stopped
  | limited
  | quotaFar
  | normalFar
deriving DecidableEq
instance : Packs QuotaFate := packsIn [.stopped, .limited, .quotaFar, .normalFar] .stopped

/-- How time is metered for a URR. `continuous`: without interruption. `idle`: suspended after an Inactivity Detection Time without packets. `ctp`, `dtp`: by Continuous or Discrete Time Periods.
From: 29.244 5.2.2.2.1 -/
inductive TimeMechanism where
  | continuous
  | idle
  | ctp
  | dtp
deriving DecidableEq
instance : Packs TimeMechanism := packsIn [.continuous, .idle, .ctp, .dtp] .continuous

/-- Why a URR is inactive: `flagged`: INAM went from 0 to 1; `reportsDone`: the Number of Reports was reached; `chargingPaused`: SUMPC was set and the URR has ASPOC; `noPdr`: its last PDR was removed.
From: 29.244 5.2.2.2.1 -/
inductive InactiveCause where
  | flagged
  | reportsDone
  | chargingPaused
  | noPdr
deriving DecidableEq
instance : Packs InactiveCause := packsIn [.flagged, .reportsDone, .chargingPaused, .noPdr] .flagged

/-- How a CP function resumes the measurement for a URR: `flag`: INAM set to 0; `newNumber`: a new Number of Reports, not zero, or with a null length; `flagWithCiam`: CIAM set to 1 and INAM to 0; `newPdr`: a PDR is associated with it.
From: 29.244 5.2.2.2.1 -/
inductive ResumeWay where
  | flag
  | newNumber
  | flagWithCiam
  | newPdr
deriving DecidableEq
instance : Packs ResumeWay := packsIn [.flag, .newNumber, .flagWithCiam, .newPdr] .flag

/-- The flags of an Apply Action that ask to notify the CP function about a downlink packet: `nocp`: about the first one that is buffered; `ddpn`: the first discarded for a service data flow; `bdpn`: the first buffered for a service data flow.
From: 29.244 5.2.3.1 -/
inductive ArrivalFlag where
  | nocp
  | ddpn
  | bdpn
deriving DecidableEq
instance : Packs ArrivalFlag := packsIn [.nocp, .ddpn, .bdpn] .nocp

/-- For what a CP function gives a QoS Enforcement Rule Correlation ID.
From: 29.244 5.2.1, 29.244 5.4.15.3 -/
inductive RateUse where
  | apnAmbr
  | apnRateControl
  | other
deriving DecidableEq
instance : Packs RateUse := packsIn [.apnAmbr, .apnRateControl, .other] .apnAmbr

/-- How a UP function finds the PDR for a packet. `session`: the PFCP session to which the packet corresponds; `searched`: the one whose PDRs it searches. `matching`: the PDRs provisioned there that match the packet, as PDR ID and Precedence one after the other; `selected`: the PDR that it takes.
From: 29.244 5.2.1 -/
structure PacketLookup where
  session : Nat
  searched : Nat
  matching : List (List Nat)
  selected : Option Nat
deriving DecidableEq
instance : Packs PacketLookup where
  pack x := join [pack x.session, pack x.searched, pack x.matching, pack x.selected]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- One match field of a PDI and a packet. `instances`: the values of the IEs with this type, each followed by its mask of the same length when it has one; `header`: what the packet has there.
From: 29.244 5.2.1 -/
structure FieldCompared where
  instances : List (List Octets)
  header : Octets
deriving DecidableEq
instance : Packs FieldCompared where
  pack x := join [pack x.instances, pack x.header]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- A UP function compares a packet with the match fields of a PDR, one entry for each IE type in the PDI. `matched`: it finds that the packet matches.
From: 29.244 5.2.1 -/
structure PacketCompared where
  fields : List FieldCompared
  matched : Bool
deriving DecidableEq
instance : Packs PacketCompared where
  pack x := join [pack x.fields, pack x.matched]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- What a UP function does with a packet by a FAR. `asked`: the content of the Apply Action. `treatments`: what it does. `forwarding`, `buffering`, `duplicating`: it uses these parameters of the FAR, or of its BAR, as far as there are any.
From: 29.244 5.2.1 -/
structure PacketTreated where
  asked : Octets
  treatments : List Treatment
  forwarding : Bool := false
  buffering : Bool := false
  duplicating : Bool := false
deriving DecidableEq
instance : Packs PacketTreated where
  pack x := join [pack x.asked, pack x.treatments, pack x.forwarding, pack x.buffering, pack x.duplicating]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- Two PFCP sessions of a CP function in one UP function. `overlap`: a packet can match a PDR of the one and a PDR of the other. `carryOn`: they have the Packet Replication and Detection Carry-On Information; `multicast`: the PDRs that overlap are downlink ones with an IP multicast address; `mbs`: they are downlink ones with an MBS Session Identifier; `wildcard`: one session is there for the packets that no other PDR matches, all the match fields of its PDR are wildcarded.
From: 29.244 5.2.1 -/
structure SessionsCompared where
  overlap : Bool
  carryOn : Bool := false
  multicast : Bool := false
  mbs : Bool := false
  wildcard : Bool := false
deriving DecidableEq
instance : Packs SessionsCompared where
  pack x := join [pack x.overlap, pack x.carryOn, pack x.multicast, pack x.mbs, pack x.wildcard]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- The QERs of several PFCP sessions to which a CP function gives the same QER Correlation ID. `ueInEpc`: the UE is in EPC; `mayMove`: the PDU session may move to EPC later. `contents`: what each QER has, without its QER ID. `concerned`: all the PDRs, by numbers of your choice, for the traffic to be limited together: for APN-AMBR those of the non-GBR bearers of all the PDN connections of the UE to the APN, for APN rate control all those of these PDN connections; `linked`: the PDRs with which these QERs are associated.
From: 29.244 5.2.1, 29.244 5.4.15.3 -/
structure QerCorrelation where
  use : RateUse
  ueInEpc : Bool := true
  mayMove : Bool := false
  contents : List Octets
  concerned : List Nat
  linked : List Nat
deriving DecidableEq
instance : Packs QerCorrelation where
  pack x := join [pack x.use, pack x.ueInEpc, pack x.mayMove, pack x.contents, pack x.concerned, pack x.linked]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩

/-- A packet filter that a CP function writes in a PDI. `received`: the Flow Description that came from the PCRF or PCF, `[]` when there is none. `written`: the one in the PDI. `side`: the Source Interface of the PDR. `towardsUe`: the traffic goes to the UE, otherwise to the PDN. `sourceIsOrigin`: the "source" of the filter is the CP function or SGi-LAN from which the traffic comes; `destinationIsTarget`: its "destination" is the UE, or the PDN, to which it goes. `asDownlink`: the source and destination MAC addresses are set as for downlink flows; `none`: there are none.
From: 29.244 5.2.1A.2A, 29.244 5.13.3A -/
structure FilterWritten where
  received : Octets := []
  written : Octets
  side : Nat
  towardsUe : Bool := true
  sourceIsOrigin : Bool := true
  destinationIsTarget : Bool := true
  asDownlink : Option Bool := none
deriving DecidableEq
instance : Packs FilterWritten where
  pack x := join [pack x.received, pack x.written, pack x.side, pack x.towardsUe, pack x.sourceIsOrigin, pack x.destinationIsTarget, pack x.asDownlink]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩

/-- A packet filter that a UP function applies. `side`: the Source Interface of the PDR. `mac`: it is about MAC addresses, otherwise about IP addresses and ports. `swapped`: the UP function exchanges source and destination.
From: 29.244 5.2.1A.2A, 29.244 5.13.3A, 29.244 5.13.4 -/
structure FilterUsed where
  side : Nat
  mac : Bool := false
  swapped : Bool
deriving DecidableEq
instance : Packs FilterUsed where
  pack x := join [pack x.side, pack x.mac, pack x.swapped]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- A UP function compares traffic with the PFDs of an application. `values`: for each PFD Contents, for each property that it has, whether the traffic matches each value of it. `detected`: it finds that this is the application.
From: 29.244 5.2.1A.4 -/
structure ApplicationLookup where
  values : List (List (List Bool))
  detected : Bool
deriving DecidableEq
instance : Packs ApplicationLookup where
  pack x := join [pack x.values, pack x.detected]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- The usage of a URR reaches a limit. `quota`: it is the quota, otherwise the threshold. `other`: the URR has the other one too. `trigger`: the reporting trigger for this limit is set. `reported`: the UP function generates a usage report for that.
From: 29.244 5.2.2.2.1 -/
structure LimitReached where
  measure : UsageMeasure
  quota : Bool
  other : Bool := false
  trigger : Bool := true
  reported : Bool
deriving DecidableEq
instance : Packs LimitReached where
  pack x := join [pack x.measure, pack x.quota, pack x.other, pack x.trigger, pack x.reported]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- What becomes of packets of a URR that has no quota left. `quotaFar`: the URR has a FAR ID for Quota Action; `exempted`: the packets match an Application ID or SDF Filter exempted from it.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1 -/
structure QuotaHandled where
  event : QuotaEvent
  quotaFar : Bool := false
  exempted : Bool := false
  fate : QuotaFate
deriving DecidableEq
instance : Packs QuotaHandled where
  pack x := join [pack x.event, pack x.quotaFar, pack x.exempted, pack x.fate]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- The time that a UP function has metered for a URR. `period`: the Inactivity Detection Time or the Base Time Interval. `packets`: when packets came, from the first after metering started, in order; `ends`: the time of the measurement, not before the last packet. The Base Time Interval that runs then is over. `metered`: the result. All in seconds.
From: 29.244 5.2.2.2.1 -/
structure TimeMetered where
  mechanism : TimeMechanism
  period : Nat := 0
  packets : List Nat
  ends : Nat
  metered : Nat
deriving DecidableEq
instance : Packs TimeMetered where
  pack x := join [pack x.mechanism, pack x.period, pack x.packets, pack x.ends, pack x.metered]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- A threshold of a URR at the monitoring time. `before`: its value before; `used`: the usage accumulated against it; `subsequent`: the Subsequent Threshold of the URR; `after`: the value that the UP function takes.
From: 29.244 5.2.2.2.1 -/
structure ThresholdMoved where
  before : Nat
  used : Nat
  subsequent : Option Nat := none
  after : Nat
deriving DecidableEq
instance : Packs ThresholdMoved where
  pack x := join [pack x.before, pack x.used, pack x.subsequent, pack x.after]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- The usage reports for a URR with a Number of Reports, or resumed. `received`: the Number of Reports in the request that provisioned or resumed it: `some 0` for a null length; `earlier`: the one provisioned before. `sent`: the reports since then. `split`: the URR has a Monitoring Time, or measures before QoS enforcement, which divide a report. `active`: the URR is still active.
From: 29.244 5.2.2.2.1, 29.244 5.2.2.3.1 -/
structure ReportsLimited where
  received : Option Nat := none
  earlier : Option Nat := none
  sent : Nat
  split : Bool := false
  active : Bool
deriving DecidableEq
instance : Packs ReportsLimited where
  pack x := join [pack x.received, pack x.earlier, pack x.sent, pack x.split, pack x.active]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- A URR just after a usage report. `byThreshold`: a threshold caused the report; `noQuotaLeft`: the triggers were QUHTI or QUVTI. `reported`: the usage reported. `provisioned`: the threshold in the URR; `running`: what the UP function used until now; `received`: a new threshold in the request that queried the URR. `quota`: what was left of the quota before. `count`, `threshold`, `quotaAfter`: what the UP function goes on with.
From: 29.244 5.2.2.3.1 -/
structure AfterReport where
  byThreshold : Bool := false
  noQuotaLeft : Bool := false
  reported : Nat
  provisioned : Option Nat := none
  running : Nat := 0
  received : Option Nat := none
  quota : Option Nat := none
  count : Nat
  threshold : Option Nat := none
  quotaAfter : Option Nat := none
deriving DecidableEq
instance : Packs AfterReport where
  pack x := join [pack x.byThreshold, pack x.noQuotaLeft, pack x.reported, pack x.provisioned, pack x.running, pack x.received, pack x.quota, pack x.count, pack x.threshold, pack x.quotaAfter]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7, part l 8, part l 9⟩

/-- A new threshold or quota comes for a measurement that is going on. `given`: the new value; `counted`: what is counted since the last report; `former`: what was left of the former limit; `left`: what may still come before the limit is reached.
From: 29.244 5.2.2.3.1 -/
structure NewLimit where
  given : Nat
  counted : Nat
  former : Nat
  left : Nat
deriving DecidableEq
instance : Packs NewLimit where
  pack x := join [pack x.given, pack x.counted, pack x.former, pack x.left]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- What a UP function makes of the events of a URR. `causes`: the reasons for a usage report that are there now, `[]` for none. `inactive`: the measurement is deactivated. `reported`: it generates a usage report. `trigger`: the content of the Usage Report Trigger.
From: 29.244 5.2.2.3.1 -/
structure UsageOccasion where
  causes : List ReportCause
  inactive : Bool := false
  reported : Bool
  trigger : Octets := []
deriving DecidableEq
instance : Packs UsageOccasion where
  pack x := join [pack x.causes, pack x.inactive, pack x.reported, pack x.trigger]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- The PFCP Session Report Requests with the usage reports that did not fit in the response to a modification or deletion. `deletion`: it was a deletion. `total`: how many usage reports they have. `announced`: the content of the Additional Usage Reports Information in the response, and `infos` in each of these requests, in order, `[]` for none. `last`: for each, whether PSDBU was 1.
From: 29.244 5.2.2.3.1 -/
structure RemainingReports where
  deletion : Bool := false
  total : Nat
  announced : Octets
  infos : List Octets
  last : List Bool := []
deriving DecidableEq
instance : Packs RemainingReports where
  pack x := join [pack x.deletion, pack x.total, pack x.announced, pack x.infos, pack x.last]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- A URR for a Credit Pool. `counts`: the usage and the Multiplier of each aggregated URR. `usage`: what the UP function calculates. `threshold`, `quota`: those of this URR. `reported`: it generates a report; `stopped`: it stops forwarding for all the aggregated URRs, or forwards only some limited traffic.
From: 29.244 5.2.2.3.2 -/
structure PoolCounted where
  counts : List (List Nat)
  usage : Nat
  threshold : Option Nat := none
  quota : Option Nat := none
  reported : Bool := false
  stopped : Bool := false
deriving DecidableEq
instance : Packs PoolCounted where
  pack x := join [pack x.counts, pack x.usage, pack x.threshold, pack x.quota, pack x.reported, pack x.stopped]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩

/-- How a CP function resumes the measurement of an inactive URR.
From: 29.244 5.2.2.2.1 -/
structure UrrResumed where
  cause : InactiveCause
  way : ResumeWay
deriving DecidableEq
instance : Packs UrrResumed where
  pack x := join [pack x.cause, pack x.way]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- The quota or threshold that a CP function gives to the URR of a Credit Pool. `shares`: the quota and the Multiplier of each Rating Group; `given`: the value in the URR.
From: 29.244 5.2.2.2.2 -/
structure PoolQuota where
  shares : List (List Nat)
  given : Nat
deriving DecidableEq
instance : Packs PoolQuota where
  pack x := join [pack x.shares, pack x.given]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- A downlink packet comes for a FAR that asks for a notification with `flag`, and is buffered, or discarded for `ddpn`. `epc`: in EPC, otherwise in 5GC. `firstOfFar`, `firstOfFlow`, `firstOfService`: it is the first such packet for the FAR, for its QoS flow under this FAR, and for its service data flow. `durationRuns`: a DL Buffering Duration is running for it; `extendedPolicy`: the BAR has EDBN set to 1. `notified`: the UP function reports it to the CP function.
From: 29.244 5.2.3.1, 29.244 5.2.4.1, 29.244 5.2.4.2 -/
structure DownlinkArrival where
  flag : ArrivalFlag
  epc : Bool := false
  firstOfFar : Bool
  firstOfFlow : Bool
  firstOfService : Bool
  durationRuns : Bool := false
  extendedPolicy : Bool := false
  notified : Bool
deriving DecidableEq
instance : Packs DownlinkArrival where
  pack x := join [pack x.flag, pack x.epc, pack x.firstOfFar, pack x.firstOfFlow, pack x.firstOfService, pack x.durationRuns, pack x.extendedPolicy, pack x.notified]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6, part l 7⟩

/-- The time between a downlink packet and the report about it, with the Downlink Data Notification Delay of the BAR, in milliseconds.
From: 29.244 5.2.4.2 -/
structure NotificationDelayed where
  delay : Nat
  waited : Nat
deriving DecidableEq
instance : Packs NotificationDelayed where
  pack x := join [pack x.delay, pack x.waited]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- A packet of a PDR whose QERs have a Gate Status. `source`: the Source Interface of the PDR; `destination`: the Destination Interface of its FAR. `gates`: the contents of the Gate Status of each QER. `discarded`: the UP function discards the packet because of a gate.
From: 29.244 5.4.3 -/
structure GateUsed where
  source : Nat
  destination : Option Nat := none
  gates : List Octets
  discarded : Bool
deriving DecidableEq
instance : Packs GateUsed where
  pack x := join [pack x.source, pack x.destination, pack x.gates, pack x.discarded]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- The bit rate that a UP function enforces for a packet by a QER. `source`, `destination`: as for a gate. `uplink`, `downlink`: the rates of the QER; `enforced`: the one that it applies.
From: 29.244 5.4.4 -/
structure RateUsed where
  source : Nat
  destination : Option Nat := none
  uplink : Nat
  downlink : Nat
  enforced : Nat
deriving DecidableEq
instance : Packs RateUsed where
  pack x := join [pack x.source, pack x.destination, pack x.uplink, pack x.downlink, pack x.enforced]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- The precedence of PCC rules, and of the PDRs of their service data flows, two by two. In both, a lower value goes first.
From: 29.244 5.4.4 -/
structure PrecedencesMapped where
  pairs : List (List Nat)
deriving DecidableEq
instance : Packs PrecedencesMapped where
  pack x := join [pack x.pairs]
  unpack o := let l := partsOf o; ⟨part l 0⟩

/-- The URRs that a CP function creates, for monitoring keys, or for charging keys and their combinations with other identities. `keys`: the key, by a number of your choice, and its URR ID.
From: 29.244 5.4.6, 29.244 5.4.9, 29.244 5.4.10 -/
structure KeysMeasured where
  keys : List (List Nat)
deriving DecidableEq
instance : Packs KeysMeasured where
  pack x := join [pack x.keys]
  unpack o := let l := partsOf o; ⟨part l 0⟩

/-- The report of the start or stop of an application. `reduced`: the URR has the flag RADI. `deducible`: the traffic flow information is deducible. `instanceTold`: an Application Instance Identifier was given with the start. `addressKnown`: the PDI has a UE IP address. `overlapping`: several PDNs with overlapping IP addresses are used. `report`: the content of the Usage Report.
From: 29.244 5.4.11 -/
structure ApplicationReport where
  start : Bool
  reduced : Bool := false
  deducible : Bool := true
  instanceTold : Bool := true
  addressKnown : Bool := true
  overlapping : Bool := false
  report : Octets
deriving DecidableEq
instance : Packs ApplicationReport where
  pack x := join [pack x.start, pack x.reduced, pack x.deducible, pack x.instanceTold, pack x.addressKnown, pack x.overlapping, pack x.report]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩

/-- The status of a PDR in a UP function. `activation`, `deactivation`: the times provisioned; `now`: the present time, all in seconds, not before the PDR came. `active`: the UP function uses it.
From: 29.244 5.4.14 -/
structure PdrStatus where
  activation : Option Nat := none
  deactivation : Option Nat := none
  now : Nat
  active : Bool
deriving DecidableEq
instance : Packs PdrStatus where
  pack x := join [pack x.activation, pack x.deactivation, pack x.now, pack x.active]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- A packet for which a QER limits the packet rate. `allowed`, `additional`: the numbers of packets allowed for one period, and in addition; `place`: the place of the packet in this period, from 1. `passed`: it is sent on at once, neither discarded nor delayed. The limits are those of the Packet Rate.
From: 29.244 5.4.15.2 -/
structure PacketLimited where
  allowed : Nat
  additional : Option Nat := none
  place : Nat
  passed : Bool
deriving DecidableEq
instance : Packs PacketLimited where
  pack x := join [pack x.allowed, pack x.additional, pack x.place, pack x.passed]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- By which limits a UP function handles a packet. `remaining`: how many packets the Packet Rate Status of the CP function still allows, `none` when it gave none; `valid`: its validity time has not expired. `byStatus`: the packet is handled by the Packet Rate Status, otherwise by the Packet Rate.
From: 29.244 5.4.15.2 -/
structure RateStatusUsed where
  remaining : Option Nat := none
  valid : Bool := true
  byStatus : Bool
deriving DecidableEq
instance : Packs RateStatusUsed where
  pack x := join [pack x.remaining, pack x.valid, pack x.byStatus]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- A downlink Ethernet packet that a UPF compares with a PDR that has an Ethernet PDU Session Information. `oneToOne`: the N6 interface is for this PDU session alone, otherwise several PDU sessions share it. `fromInterface`: the packet comes from the N6 interface of the session. `used`: its destination MAC address, or its tags, are those that the UE used in the uplink. `matched`: the UPF finds that it matches.
From: 29.244 5.13.1 -/
structure SessionTraffic where
  oneToOne : Bool
  fromInterface : Bool := true
  used : Bool
  matched : Bool
deriving DecidableEq
instance : Packs SessionTraffic where
  pack x := join [pack x.oneToOne, pack x.fromInterface, pack x.used, pack x.matched]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- A VLAN tag of a packet and the one of an Ethernet Packet Filter. `filter`: the content of the C-TAG or S-TAG IE. `priority`, `dropEligible`, `vlan`: PCP, DEI and VID of the packet, which has such a tag. `matched`: the UPF finds that they match.
From: 29.244 5.13.1 -/
structure TagCompared where
  filter : Octets
  priority : Nat
  dropEligible : Bool
  vlan : Nat
  matched : Bool
deriving DecidableEq
instance : Packs TagCompared where
  pack x := join [pack x.filter, pack x.priority, pack x.dropEligible, pack x.vlan, pack x.matched]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- An Ethernet packet of a PDU session with allowed VLAN tags. `allowed`: these tags; `outer`: the outer tag of the packet, the one closest to the source MAC address. `passed`: it is allowed.
From: 29.244 5.13.7 -/
structure TagAllowed where
  allowed : List Nat
  outer : Option Nat
  passed : Bool
deriving DecidableEq
instance : Packs TagAllowed where
  pack x := join [pack x.allowed, pack x.outer, pack x.passed]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-! ## The services of clauses 5.20 to 5.31 -/

/-- Something that a function does or not for one of the services of 5.20 to 5.31, for `serves`.
* `servesBothAccesses`: an MA PDU session uses a 3GPP access and a non-3GPP access.
* `usesTheNonThreeGppAccess`: an MA PDU session uses a non-3GPP access network connected to 5GC.
* `steersAFlowInTwoWays`: a packet flow of an MA PDU session is steered by more than one steering functionality.
* `speaksTheMultipathProtocol`: the UE and the proxy in the UPF communicate with a multipath protocol, MPTCP or QUIC.
* `usesThisTunnel`: the user plane of one access of an MA PDU session goes through a GTP-U tunnel.
* `addsTunnelsForBearers`: several GTP-U tunnels are established over S5-U, S8-U or S2b-U for the dedicated bearers of an access in EPC.
* `addsPdrsAndFarsForBearers`: the SMF provisions more than two uplink PDRs and downlink FARs for these bearers.
* `changesTheAtsssControl`: the SMF sends MPTCP, MPQUIC, ATSSS-LL or PMF Control Information with an updated value in a PFCP Session Modification Request.
* `proxiesTheConnection`: the proxy in the UPF stands between the UE and the remote host, for the establishment of the connection and the exchange of data.
* `usesTheSessionEntry`: the proxy handles a packet with what it stored in the session entry: it translates the addresses and ports for MPTCP, and forwards the packet for MPQUIC.
* `handsToTheProxy`: the UPF forwards the traffic internally to the MPTCP Proxy.
* `translatesWithARoutableAddress`: the UPF uses an N6 routable IP address, instead of the address of the UE in the MA PDU session, for the IP translation.
* `detectsMultipathByThePdr`: the UPF recognizes uplink MPTCP or MPQUIC traffic by the Multipath Applicable Indication of the PDR that it matches.
* `detectsMultipathByItsAddresses`: the UPF recognizes this uplink traffic by its source or destination address, after the GTP-U header is removed: a link-specific address, and the address of the proxy.
* `detectsMultipathByTheMar`: the UPF recognizes downlink traffic for MPTCP or MPQUIC by the steering functionality of the MAR.
* `detectsMultipathByItsDestination`: the UPF recognizes this downlink traffic by its destination address.
* `sendsTheUnwrappedPayload`: the MPQUIC proxy takes the UDP payload, the IP packet or the Ethernet frame out of the HTTP datagram that comes from the link-specific addresses, and sends it over N6, a UDP payload with a UDP/IP header from the PDU session address to the target host and port.
* `wrapsThePayload`: the MPQUIC proxy does the reverse with what comes from N6.
* `usesTheFamilyOfTheConnection`: in the UDP/IP header that it adds, the UPF puts the address of the PDU session of the IP version with which the multipath QUIC connection was established.
* `usesTheConnectionOfTheFlow`: the proxy sends downlink traffic through the multipath QUIC connection of its QoS flow.
* `sendsOnTheRemovedAccess`: the UPF sends traffic of an MA PDU session on an access.
* `sendsOnTheLostAccess`: the UPF sends downlink traffic of an MA PDU session on an access that it was told about.
* `measuresTheRtt`: an RTT measurement procedure of the PMF is started, for the whole session or for a QoS flow.
* `measuresTheLoss`: a Packet Loss Rate measurement procedure of the PMF is started, for the whole session or for a QoS flow.
* `reportsAnAccess`: an access available or unavailable report of the PMF is sent.
* `givesAssistanceData`: the UE Assistance Data provisioning procedure of the PMF is started.
* `asksAboutDuplication`: the procedure of the PMF to suspend or resume traffic duplication is started.
* `usesAnotherFlowForPmfp`: a PMFP message goes between the UE and the UPF through a QoS flow that is neither the default one nor a dedicated one for it.
* `learnsTheFlowOfThePmf`: the UPF learns the QFI of the QoS flow through which the PMFP messages of the UE come.
* `sendsPmfpOnTheLearntFlow`: the UPF sends a downlink PMFP message through the QoS flow that it learnt.
* `handsToThePmf`: the UPF forwards the PMFP message internally to its PMF functionality.
* `learnsTheAddressOfThePmf`: the PMF of the UPF learns where the PMF of the UE is: its IP address and UDP port, or its MAC address for Ethernet.
* `usesTheAddressOfThePmf`: the source and destination addresses of a PMFP message to the UE are set by what was learnt.
* `appliesTheSplitOfTheUe`: the UPF applies the split percentages of the UE Assistance Data to the downlink traffic for which the SMF enabled the UE assistance.
* `keepsTheOriginalSplit`: the UPF stores the split percentages that the SMF provisioned, the Weights of the MAR.
* `returnsToTheOriginalSplit`: the UPF applies the stored percentages again.
* `suspendsDuplication`: the UPF sends a PMFP TDS REQUEST, to have the traffic duplication over an access suspended.
* `resumesDuplication`: the UPF sends a PMFP TDR REQUEST, to have the traffic duplication resumed.
* `supportsSeveralAssociations`: the UPF supports the procedures with one association for each SMF of the set, the feature MPAS.
* `supportsOneAssociation`: the UPF supports the procedures with one association for the whole set, the feature SSET.
* `setsUpASecondAssociation`: an SMF of the set sets up one more PFCP association with the UPF.
* `setsUpItsAssociation`: an SMF sets up its own association with the UPF.
* `releasesItsAssociation`: an SMF releases its association with the UPF.
* `changesTheSessionOfAnother`: an SMF modifies or deletes a PFCP session that another SMF of its set established.
* `changesTheAssociationOfTheSet`: an SMF updates or releases the association that another SMF of its set established.
* `allowsTheOtherSmf`: the UPF accepts that a request for a PFCP session, or for the association of the whole set, comes from another SMF than before, or from the association of another one.
* `turnsToAnotherEntity`: the UPF sends the requests for a PFCP session, such as a PFCP Session Report Request, to another PFCP entity of the same SMF or to another SMF of the set.
* `takesTheSessionOver`: an SMF takes over the control of the PFCP session from the previous SMF of its set.
* `redirectsTheRequest`: the SMF rejects the request with the cause "Redirection Requested", to have it sent to another PFCP entity of the same SMF or to another SMF of the set.
* `forwardsTheRequest`: the SMF forwards the request to another PFCP entity of the same SMF or to another SMF of the set, which answers to the UPF.
* `startsTheSmfRestoration`: the UPF starts the restoration procedures for an SMF of a set, those of 4.4 of TS 23.527, for a PFCP session that several SMFs of the set can control.
* `movesItsSessions`: the PFCP sessions that an SMF served go on, and the UPF moves them to other SMFs of the set.
* `removesTheAssociation`: a function removes a PFCP association locally.
* `updatesItsSetId`: an SMF gives a new SMF Set ID in a PFCP Association Update.
* `keepsTheSessionsOfTheSmf`: the UPF maintains the PFCP sessions that the SMF serves.
* `usesTheNewSetId`: when it has to select another SMF for these sessions, the UPF goes by the new SMF Set ID.
* `storesTheGroupId`: the UP function stores the Group Id that a PFCP session was given.
* `asksToMoveSessions`: an SMF, the one that serves the sessions or another one of the set, sends a PFCP Session Set Modification Request with an Alternative SMF IP Address, to have the later PFCP Session Report Requests for these sessions sent there.
* `forwardsGroupUnicast`: the SMF instructs the UPF to forward unicast traffic within a 5G VN group.
* `forwardsGroupBroadcast`: the SMF instructs it to forward broadcast traffic within the group, with PDRs for the group-level N4 session and for the N4 session of each member.
* `correlatesTheGroupSessions`: the SMF correlates all the PDU sessions of the members to generate the PDRs and FARs of the group-level N4 session.
* `givesTheMacAddresses`: the SMF puts in the downlink PDRs the MAC addresses that the UPF detected.
* `reliesOnMacLearning`: the SMF relies on the MAC address learning of the UPF.
* `usesTheGroupForAPin`: 5G VN group communication is used for a PIN.
* `switchesPinTrafficLocally`: the local switching of the UPF is applied to the indirect communication of a PIN.
* `forwardsPinTrafficOverN6`: N6-based forwarding is applied for a PIN.
* `handlesOtherTrafficInternally`: the interface "5G VN Internal" of the UPF gets other traffic than the one between the UEs of the group.
* `terminatesIgmpAndMld`: the UPF terminates and manages the IGMP and MLD messages of the UE.
* `actsAsAMulticastRouter`: the UPF acts as a multicast router, by RFC 2236 and RFC 9776.
* `replicatesToTheMembers`: the UPF replicates IP multicast traffic from N6 over each PDU session that has joined the IP multicast group.
* `notifiesJoinsAndLeaves`: the UPF notifies the SMF that a PDU session has joined or left a multicast group.
* `addsTheSessionToTheTree`: the UPF adds the PDU session to the downlink replication tree of an IP multicast flow.
* `removesTheSessionFromTheTree`: the UPF takes the PDU session out of this tree.
* `freesTheSecondTunnel`: the UPF removes the local F-TEID and the remote F-TEID for redundant transmission.
* `stopsRedundancy`: the UPF stops to duplicate the downlink packets, and to detect and eliminate uplink duplicates.
* `selectsForRedundantTransport`: the CP function selects for a PDU session a UPF for its redundant transmission at the transport layer.
* `asksForDelayMonitoring`: the SMF asks the UPF, when it establishes or modifies a PFCP session, to monitor the packet delay per QoS flow per UE.
* `measuresTheDelay`: the UPF computes the packet delay from the time stamps and the delays in the PDU Session Container of an uplink packet.
* `reportsTheDelay`: the UPF generates a QoS monitoring report for the QoS flow, to the SMF, or directly to the local NEF or the AF when direct reporting applies.
* `reportsTheMissingDelay`: the UPF generates such a report, which says that the measurement of the packet delay failed.
* `comparesWithTheNewLimits`: the UPF judges its measurement under way by the new values, to decide when its next report is due.
* `reportsADelayAgain`: the UPF sends one more event triggered report of a delay above its threshold.
* `asksForPathMonitoring`: the SMF asks the UPF, when it sets up or updates the PFCP association, to measure the packet delay of the transport paths towards remote GTP-U peers.
* `sendsEchoRequests`: the UPF measures the round-trip time of the path with GTP-U Echo Requests, with each DSCP asked for, from the sending of the request to its response.
* `reportsThePathDelay`: the UPF reports the packet delay of the path to the SMF.
* `monitorsEveryMatchingPath`: the UPF monitors all the GTP-U paths of all the PFCP sessions that have a FAR with a matching Destination Interface Type.
* `reportsAThresholdAgain`: the UPF sends an event triggered report for a kind of measurement and a remote GTP-U peer for which it has already sent one.
* `monitorsByPaths`: the SMF has the packet delay of several QoS flows of a PDU session, or of one, monitored on the basis of GTP-U path monitoring.
* `asksForLocalSwitching`: the SMF configures the UPF to forward an uplink stream of one PDU session as a downlink stream of another one, by the procedures for Ethernet traffic or for 5G VN groups.
* `givesTheRouterId`: the UPF puts the Router ID in the User Plane Node ID value that it returns.
* `usesConfiguredIdentities`: the UPF takes the identities of the 5GS user plane node and of the UPF or NW-TT ports from its configuration.
* `sendsManagementInformation`: a function sends a PMIC, a UMIC or port numbers for the NW-TT in a message of a PFCP session: the SMF in a PFCP Session Modification Request, the UPF in its response or in a PFCP Session Report Request.
* `reportsEventsDirectly`: the UPF sends the management information of nodes and ports to the TSN AF or TSCTSF, with the UPF Event Exposure service and the notification URI that it was given.
* `reportsEventsToTheSmf`: the UPF sends this information to the SMF over PFCP.
* `asksForTheClockDrift`: the SMF asks the UPF, in a PFCP Association Setup or Update Request, to measure and report the clock drift between the 5GS time and one or more external time domains.
* `measuresEveryTimeDomain`: the UPF reports the clock drift for all the time domains that it is connected to.
* `measuresTheConfiguredDomain`: the UPF measures and reports the clock drift for the Time Domain Number configured in its NW-TTs.
* `reportsTheClockDrift`: the UPF sends a PFCP Node Report Request with one or more Clock Drift Reports.
* `speaksWithTheTalker`: the SMF/CUC communicates with the TSN talker and listener of the UPF, the CN-TL, by TL-Containers, to learn its capabilities or to configure TSN features.
* `appliesIpups`: the IPUPS functionality is active for user plane traffic.
* `usesReliableData`: the Reliable Data Service is used between the UE and the UP function.
* `asksForReliableData`: the CP function asks the UP function to apply the Reliable Data Service, with a Provide RDS Configuration Information in the PFCP Session Establishment Request.
* `confirmsReliableData`: the UP function sets the flag RDS in the RDS Configuration Information of the PFCP Session Establishment Response.
* `wrapsInReliableData`: the UP function places the downlink data from N6 or SGi in the payload of the RDS protocol, and this in the GTP-U payload, and does the reverse for the uplink.
* `tellsTheUeOfReliableData`: the CP function tells the UE in the Protocol Configuration Options that the service is used.
* `asksToSendThePause`: the SGW-C, or the I-SMF or V-SMF, sets SSPOC in a URR.
* `asksToObeyThePause`: the PGW-C, or the SMF or H-SMF, sets ASPOC in a URR.
* `sendsTheStartOfThePause`: the UP function sends a Start Pause of Charging indication to the upstream GTP-U entities in GTP-U Tunnel Status messages.
* `stopsTheMeasurement`: the UP function stops the usage measurement of the URR.
* `resumesTheMeasurement`: the UP function resumes the usage measurement of the URR.
* `startsTheMeasurement`: the UP function starts the usage measurement of the URR.
* `followsTheInactiveFlag`: the UP function takes INAM into account.
* `instructsTheDroppedReport`: the SGW-C or I/V-SMF asks its UP function for a usage report at the Dropped DL Traffic Threshold.
* `asksThePeerToPause`: the SGW-C or I/V-SMF asks the PGW-C or H-SMF to start or stop the pause of charging.
* `setsTheMeasurement`: the PGW-C or H-SMF instructs the UP function to inactivate or activate the measurement of the URRs for charging.
* `actsAsTheLac`: the UP function is the L2TP Access Concentrator.
* `asksForAnL2tpSession`: the CP function asks the UP function to set up an L2TP session with the LNS in the data network.
* `sharesTheL2tpTunnel`: several PDN connections or PDU sessions, created by the same CP function or by different ones, use one L2TP tunnel.
* `setsUpTheL2tpSessionOnly`: the UP function sets up a new L2TP session in the tunnel, and no new tunnel.
* `setsUpTunnelAndSession`: the UP function sets up the L2TP tunnel and the L2TP session.
* `forwardsThroughTheL2tpTunnel`: the UP function forwards the uplink packet through the L2TP tunnel towards the LNS.
* `releasesTheL2tpSession`: the UP function releases the L2TP session of the PFCP session.
* `releasesTheL2tpTunnel`: the UP function releases an L2TP tunnel by itself.
* `endsTheAffectedSessions`: the UP function terminates the PFCP sessions affected, and tells this to each CP function that controls one, with a PFCP Session Report Request for each session.
From: 29.244 5.20.1, 29.244 5.20.2.2, 29.244 5.20.2A.2, 29.244 5.20.3.1, 29.244 5.20.2.3, 29.244 5.20.2.4, 29.244 5.20.2A.3, 29.244 5.20.2A.4, 29.244 5.20.5, 29.244 5.20.6, 29.244 5.22.1, 29.244 5.22.2, 29.244 5.22.3, 29.244 5.22.4, 29.244 5.23.1, 29.244 5.23.2, 29.244 5.25, 29.244 5.24.2.2, 29.244 5.24.3, 29.244 5.24.4.1, 29.244 5.24.4.3, 29.244 5.24.5.2, 29.244 5.24.5.3, 29.244 5.26.1, 29.244 5.26.2, 29.244 5.26.3.1, 29.244 5.26.3.2, 29.244 5.26.4, 29.244 5.26A.1, 29.244 5.27, 29.244 5.29, 29.244 5.30, 29.244 5.31.1, 29.244 5.31.2, 29.244 5.31.3 -/
inductive ServiceDeed where
  | servesBothAccesses
  | usesTheNonThreeGppAccess
  | steersAFlowInTwoWays
  | speaksTheMultipathProtocol
  | usesThisTunnel
  | addsTunnelsForBearers
  | addsPdrsAndFarsForBearers
  | changesTheAtsssControl
  | proxiesTheConnection
  | usesTheSessionEntry
  | handsToTheProxy
  | translatesWithARoutableAddress
  | detectsMultipathByThePdr
  | detectsMultipathByItsAddresses
  | detectsMultipathByTheMar
  | detectsMultipathByItsDestination
  | sendsTheUnwrappedPayload
  | wrapsThePayload
  | usesTheFamilyOfTheConnection
  | usesTheConnectionOfTheFlow
  | sendsOnTheRemovedAccess
  | sendsOnTheLostAccess
  | measuresTheRtt
  | measuresTheLoss
  | reportsAnAccess
  | givesAssistanceData
  | asksAboutDuplication
  | usesAnotherFlowForPmfp
  | learnsTheFlowOfThePmf
  | sendsPmfpOnTheLearntFlow
  | handsToThePmf
  | learnsTheAddressOfThePmf
  | usesTheAddressOfThePmf
  | appliesTheSplitOfTheUe
  | keepsTheOriginalSplit
  | returnsToTheOriginalSplit
  | suspendsDuplication
  | resumesDuplication
  | supportsSeveralAssociations
  | supportsOneAssociation
  | setsUpASecondAssociation
  | setsUpItsAssociation
  | releasesItsAssociation
  | changesTheSessionOfAnother
  | changesTheAssociationOfTheSet
  | allowsTheOtherSmf
  | turnsToAnotherEntity
  | takesTheSessionOver
  | redirectsTheRequest
  | forwardsTheRequest
  | startsTheSmfRestoration
  | movesItsSessions
  | removesTheAssociation
  | updatesItsSetId
  | keepsTheSessionsOfTheSmf
  | usesTheNewSetId
  | storesTheGroupId
  | asksToMoveSessions
  | forwardsGroupUnicast
  | forwardsGroupBroadcast
  | correlatesTheGroupSessions
  | givesTheMacAddresses
  | reliesOnMacLearning
  | usesTheGroupForAPin
  | switchesPinTrafficLocally
  | forwardsPinTrafficOverN6
  | handlesOtherTrafficInternally
  | terminatesIgmpAndMld
  | actsAsAMulticastRouter
  | replicatesToTheMembers
  | notifiesJoinsAndLeaves
  | addsTheSessionToTheTree
  | removesTheSessionFromTheTree
  | freesTheSecondTunnel
  | stopsRedundancy
  | selectsForRedundantTransport
  | asksForDelayMonitoring
  | measuresTheDelay
  | reportsTheDelay
  | reportsTheMissingDelay
  | comparesWithTheNewLimits
  | reportsADelayAgain
  | asksForPathMonitoring
  | sendsEchoRequests
  | reportsThePathDelay
  | monitorsEveryMatchingPath
  | reportsAThresholdAgain
  | monitorsByPaths
  | asksForLocalSwitching
  | givesTheRouterId
  | usesConfiguredIdentities
  | sendsManagementInformation
  | reportsEventsDirectly
  | reportsEventsToTheSmf
  | asksForTheClockDrift
  | measuresEveryTimeDomain
  | measuresTheConfiguredDomain
  | reportsTheClockDrift
  | speaksWithTheTalker
  | appliesIpups
  | usesReliableData
  | asksForReliableData
  | confirmsReliableData
  | wrapsInReliableData
  | tellsTheUeOfReliableData
  | asksToSendThePause
  | asksToObeyThePause
  | sendsTheStartOfThePause
  | stopsTheMeasurement
  | resumesTheMeasurement
  | startsTheMeasurement
  | followsTheInactiveFlag
  | instructsTheDroppedReport
  | asksThePeerToPause
  | setsTheMeasurement
  | actsAsTheLac
  | asksForAnL2tpSession
  | sharesTheL2tpTunnel
  | setsUpTheL2tpSessionOnly
  | setsUpTunnelAndSession
  | forwardsThroughTheL2tpTunnel
  | releasesTheL2tpSession
  | releasesTheL2tpTunnel
  | endsTheAffectedSessions
deriving DecidableEq
instance : Packs ServiceDeed := packsIn [.servesBothAccesses, .usesTheNonThreeGppAccess, .steersAFlowInTwoWays, .speaksTheMultipathProtocol, .usesThisTunnel, .addsTunnelsForBearers, .addsPdrsAndFarsForBearers, .changesTheAtsssControl, .proxiesTheConnection, .usesTheSessionEntry, .handsToTheProxy, .translatesWithARoutableAddress, .detectsMultipathByThePdr, .detectsMultipathByItsAddresses, .detectsMultipathByTheMar, .detectsMultipathByItsDestination, .sendsTheUnwrappedPayload, .wrapsThePayload, .usesTheFamilyOfTheConnection, .usesTheConnectionOfTheFlow, .sendsOnTheRemovedAccess, .sendsOnTheLostAccess, .measuresTheRtt, .measuresTheLoss, .reportsAnAccess, .givesAssistanceData, .asksAboutDuplication, .usesAnotherFlowForPmfp, .learnsTheFlowOfThePmf, .sendsPmfpOnTheLearntFlow, .handsToThePmf, .learnsTheAddressOfThePmf, .usesTheAddressOfThePmf, .appliesTheSplitOfTheUe, .keepsTheOriginalSplit, .returnsToTheOriginalSplit, .suspendsDuplication, .resumesDuplication, .supportsSeveralAssociations, .supportsOneAssociation, .setsUpASecondAssociation, .setsUpItsAssociation, .releasesItsAssociation, .changesTheSessionOfAnother, .changesTheAssociationOfTheSet, .allowsTheOtherSmf, .turnsToAnotherEntity, .takesTheSessionOver, .redirectsTheRequest, .forwardsTheRequest, .startsTheSmfRestoration, .movesItsSessions, .removesTheAssociation, .updatesItsSetId, .keepsTheSessionsOfTheSmf, .usesTheNewSetId, .storesTheGroupId, .asksToMoveSessions, .forwardsGroupUnicast, .forwardsGroupBroadcast, .correlatesTheGroupSessions, .givesTheMacAddresses, .reliesOnMacLearning, .usesTheGroupForAPin, .switchesPinTrafficLocally, .forwardsPinTrafficOverN6, .handlesOtherTrafficInternally, .terminatesIgmpAndMld, .actsAsAMulticastRouter, .replicatesToTheMembers, .notifiesJoinsAndLeaves, .addsTheSessionToTheTree, .removesTheSessionFromTheTree, .freesTheSecondTunnel, .stopsRedundancy, .selectsForRedundantTransport, .asksForDelayMonitoring, .measuresTheDelay, .reportsTheDelay, .reportsTheMissingDelay, .comparesWithTheNewLimits, .reportsADelayAgain, .asksForPathMonitoring, .sendsEchoRequests, .reportsThePathDelay, .monitorsEveryMatchingPath, .reportsAThresholdAgain, .monitorsByPaths, .asksForLocalSwitching, .givesTheRouterId, .usesConfiguredIdentities, .sendsManagementInformation, .reportsEventsDirectly, .reportsEventsToTheSmf, .asksForTheClockDrift, .measuresEveryTimeDomain, .measuresTheConfiguredDomain, .reportsTheClockDrift, .speaksWithTheTalker, .appliesIpups, .usesReliableData, .asksForReliableData, .confirmsReliableData, .wrapsInReliableData, .tellsTheUeOfReliableData, .asksToSendThePause, .asksToObeyThePause, .sendsTheStartOfThePause, .stopsTheMeasurement, .resumesTheMeasurement, .startsTheMeasurement, .followsTheInactiveFlag, .instructsTheDroppedReport, .asksThePeerToPause, .setsTheMeasurement, .actsAsTheLac, .asksForAnL2tpSession, .sharesTheL2tpTunnel, .setsUpTheL2tpSessionOnly, .setsUpTunnelAndSession, .forwardsThroughTheL2tpTunnel, .releasesTheL2tpSession, .releasesTheL2tpTunnel, .endsTheAffectedSessions] .servesBothAccesses

/-- What is true when a function has the occasion for a `ServiceDeed`.
* `bothInFiveG`: both accesses are connected to 5GC.
* `threeGppInEpc`: the 3GPP access is connected to EPC and the non-3GPP access to 5GC.
* `nonThreeGppInEpc`: the non-3GPP access is connected to an ePDG and EPC, and the 3GPP access to 5GC.
* `ueSupportsTheCombination`: the UE supports this combination of accesses.
* `untrustedAccess`: the non-3GPP access network is untrusted.
* `trustedAccess`: it is trusted.
* `wirelineAccess`: it is a wireline 5G access network.
* `flowOfAnMaSession`: the packet flow belongs to an MA PDU session.
* `mptcpUsed`: the MPTCP steering functionality is used.
* `mpquicUsed`: an MPQUIC-based steering functionality is used.
* `accessInFiveG`: the access is connected to 5GC.
* `accessInEpc`: the access is connected to EPC.
* `overN3OrN9`: the tunnel is over N3 or N9.
* `overS5S8`: the tunnel is over S5-U or S8-U.
* `overS2b`: the tunnel is over S2b-U.
* `steeringRulesUpdated`: the SMF has new values for it, for example from ATSSS rules that the PCF updated.
* `mptcpTraffic`: traffic to which MPTCP applies is detected.
* `mpquicTraffic`: uplink MPQUIC traffic is received, or downlink MPQUIC traffic is to be sent.
* `uplinkMultipath`: the traffic is uplink, and MPTCP or an MPQUIC-based functionality applies to it.
* `downlinkMultipath`: the traffic is downlink, and MPTCP or an MPQUIC-based functionality applies to it.
* `mpquicUplink`: an MPQUIC proxy receives uplink HTTP datagrams.
* `mpquicDownlink`: traffic from N6 matches a downlink PDR whose MAR has an MPQUIC-based functionality.
* `udpInADualStackSession`: MPQUIC-UDP serves an MA PDU session of type IPv4v6.
* `accessRemoved`: the SMF removed the forwarding action information for this access from the MAR.
* `toldUnavailable`: the last thing that the UPF was told of this access, by the SMF or by the UE, is that it is unavailable for a time.
* `byTheUe`: the UE does it.
* `byTheUpf`: the UPF that is the PDU session anchor does it.
* `pmfpExchanged`: the UE and the UPF exchange PMFP messages.
* `pmfpReceived`: the UPF received an uplink PMFP message.
* `pmfpToSend`: the UPF sends a downlink PMFP message.
* `balancedWithAssistance`: the steering mode is Load Balancing with the UE Assistance Indicator set.
* `assistanceDataReceived`: the UPF received UE Assistance Data, and the UE has not ended the assistance since.
* `splitOfTheUeApplied`: the UPF applies split percentages of the UE.
* `assistanceEnded`: a PMF message says that the UE assistance is terminated.
* `redundantSteering`: the steering mode is Redundant.
* `duplicationSuspended`: the UPF had the duplication suspended.
* `controlledBySmfSets`: the UPF supports being controlled by an SMF set.
* `oneAssociationForTheSet`: the UPF has one association for the whole SMF set, as SSET has it.
* `associationForEachSmf`: each SMF of the set has its association with the UPF, as MPAS has it.
* `inTheSet`: the SMF belongs to a set with one association for each SMF, or is added to it.
* `leftTheSet`: the SMF is removed from such a set.
* `otherSmfOfTheSetAsks`: such a request comes from another SMF of the same set.
* `smfDoesNotRespond`: the address in the CP F-SEID of the session does not respond.
* `errorFromTheSmf`: the UPF received a GTP-U Error Indication from the SMF for the N4-u tunnel of the session.
* `heartbeatFailed`: a heartbeat failure is detected towards the address in the CP F-SEID.
* `askedWithTheOldFseid`: the SMF received a request of the UPF with a SEID of zero and the CP F-SEID of a previous SMF of the set.
* `otherSmfNeeded`: the request has to go to another SMF of the set, for example because of a high load, or because this one has taken over the session.
* `sessionRequestOfTheUpf`: the SMF received a PFCP session related request of a UPF.
* `associationReleased`: the association with this SMF was released.
* `failedPeerRemoved`: the association with this SMF was removed after a failure.
* `anotherAssociationRemains`: the UPF still has an association with another SMF of the set.
* `peerFailed`: it detects that the SMF or the UPF at the other end of the association has failed.
* `movesToAnotherSet`: the SMF moves to another SMF set together with its PFCP sessions.
* `newSetIdReceived`: the UPF received a new SMF Set ID in a PFCP Association Update Request.
* `groupIdReceived`: a request, or a response, gave the PFCP session a Group Id.
* `byFqCsid`: it names the sessions by one or more FQ-CSIDs.
* `byGroupId`: by one or more Group Ids.
* `byCpAddress`: by one or more IP addresses of the CP function in their CP F-SEID.
* `groupForwardingAnnounced`: the UPF announced GCOM.
* `overN19`: traffic of the group is forwarded over N19.
* `ethernetGroupUnicast`: the traffic is Ethernet unicast traffic of the group.
* `severalPegcs`: the PIN has more than one PEGC.
* `pegcsOnOneUpf`: PDU sessions for the PIN from different PEGCs are connected to the same UPF.
* `pinToTheDn`: the communication is between the PIN and the DN.
* `groupOfUesOnly`: the group communication is among the UEs of the 5G VN group only.
* `iptvSupported`: the UPF supports IPTV.
* `joinReportsAsked`: the SMF asked for reports about the joins and leaves.
* `sessionJoined`: the PDU session has joined the IP multicast group and has a downlink PDR for this traffic.
* `joinAccepted`: a request of the UE to join the flow is accepted.
* `leaveRequested`: the UE asks to leave the flow.
* `redundancyRemoved`: the SMF removed the redundant tunnel and set DFRT and EDRT to 0.
* `redundantTransportAnnounced`: this UPF announced RTTL.
* `sessionBeingEstablished`: a PDU session is being established at the request of the UE.
* `flowMonitoringAnnounced`: the UPF announced QFQM.
* `monitoredUplinkPacket`: an uplink packet of a monitored QoS flow comes with time stamps.
* `delayBeyondItsThreshold`: a packet delay is above its threshold, and the minimum waiting time since the last report, if there is one, is over.
* `eventReportingAsked`: event triggered reporting is required.
* `periodicReportingAsked`: periodic reporting is required.
* `measurementPeriodOver`: the Measurement Period is over, and a delay was measured.
* `monitoringStopped`: the SMF stops the monitoring under way.
* `noTimeStampForAPeriod`: no time stamp came in an uplink packet for longer than the Measurement Period.
* `newMonitoringLimits`: the SMF gives a new threshold, minimum waiting time or measurement period for a measurement under way.
* `waitingTimeOver`: the minimum waiting time since the last such report is over, or the SMF gave none.
* `pathMonitoringKnown`: the UPF is known to support GPQM.
* `pathMonitoringAsked`: the SMF asked for the monitoring of the GTP-U path.
* `pathsNamedByInterface`: the SMF named the paths by their interface types, N3 or N9.
* `immediateReportAsked`: the SMF asks for an immediate report.
* `pathPeriodOver`: the period of a periodic report is over.
* `pathThresholdExceeded`: the average, minimum or maximum packet delay exceeds its threshold, and event triggered reports are asked for.
* `firstPathReport`: there was no report yet for this kind of measurement and this remote GTP-U peer.
* `pathWaitingTimeOver`: the minimum waiting time since the last report for this kind of measurement and this peer is over.
* `delayWanted`: the SMF wants the uplink, downlink or round-trip delay of these QoS flows.
* `ueToUeTsc`: the time sensitive communication is between two UEs.
* `forADeterministicNetwork`: it was asked for router information, for an IETF Deterministic Network.
* `identitiesConfigured`: they were configured in the UPF beforehand, for this deployment.
* `fromTheSmf`: the SMF does it.
* `fromTheUpf`: the UPF does it.
* `sessionOfTheNwTt`: the PFCP session is one of those associated with this NW-TT.
* `noDirectReports`: the UPF has received no Direct Reporting Information in the TSC Management Information.
* `directReportsAsked`: it has received one.
* `managementEvent`: the UPF has management information of a user plane node or port to report.
* `timeFeatures`: the UPF supports TSN or TSCTS.
* `noTimeDomainNamed`: the Clock Drift Control Information has neither a Time Domain Number nor the Configured Time Domain.
* `configuredDomainAsked`: it has the Configured Time Domain with CTDI set.
* `driftBeyondItsThreshold`: a time offset or a cumulative rateRatio exceeds the threshold given.
* `talkerAnnounced`: the UPF announced CN-TL.
* `overN9BetweenPlmns`: the traffic comes over N9 from another PLMN.
* `policyAsksForIpups`: the policy of the operator asks for IPUPS.
* `unstructuredSession`: the PDU session is of the type Unstructured, in 5GS.
* `nonIpConnection`: the PDN connection is of the type Non-IP, in EPS.
* `ueSaidReliableData`: the UE said in the Protocol Configuration Options that it supports the service.
* `reliableDataAnnounced`: the UP function announced RDS.
* `reliableDataAccepted`: the UP function supports the service and accepts the request for it.
* `reliableDataConfigured`: the service is enabled in the configuration of the DNN and NSSAI, in 5GS, or of the APN, in EPS.
* `bothPause`: the CP function and the UP function both support NSPOC.
* `peersPause`: the peer CP function and the peer UP function are known to support it.
* `droppedThresholdGiven`: the Dropped DL Traffic Threshold is provisioned.
* `chargingUrr`: the URR is intended for charging.
* `droppedThresholdReached`: the Dropped DL Traffic Threshold is reached for a URR with SSPOC.
* `pauseIndicated`: a GTP-U Tunnel Status message from the downstream GTP-U entity has the Start Pause of Charging indication set.
* `obeysThePause`: the URR has ASPOC.
* `sumpcReceived`: a request has the flag SUMPC.
* `rumucReceived`: a request has the flag RUMUC.
* `updateWithInam`: an Update URR has the Measurement Information with INAM set.
* `updateWithoutInam`: an Update URR has the Measurement Information with INAM at 0.
* `ciamSet`: the Measurement Information received has CIAM set.
* `ciamCleared`: it has CIAM at 0.
* `urrCreated`: the URR is provisioned in a Create URR.
* `createdWithInam`: this Create URR has INAM set.
* `updateWithoutMeasurement`: an Update URR has no Measurement Information.
* `pauseOfChargingUsed`: the Pause of Charging applies, with or without NSPOC.
* `pauseStartsOrStops`: the pause has to start or to stop.
* `l2tpUsed`: L2TP is used for a PDN connection or PDU session.
* `l2tpWanted`: a PDN connection or PDU session is to use L2TP, and both functions support it.
* `sameInstanceAndParameters`: they use the same Network Instance for N6 or SGi, and the same L2TP parameters.
* `existingL2tpTunnelTaken`: an L2TP session is asked for, and the UP function decides to use an appropriate tunnel that is established already.
* `noExistingL2tpTunnelTaken`: an L2TP session is asked for, and the UP function uses no tunnel established already.
* `uplinkOfAnL2tpSession`: uplink traffic of a PFCP session with an L2TP session comes.
* `l2tpSessionDeleted`: the CP function asks to delete the PFCP session.
* `noL2tpSessionLeft`: no other L2TP session uses the tunnel.
* `lnsEndsTheSession`: the LNS terminates the L2TP session of the PFCP session.
* `lnsEndsTheTunnel`: the LNS terminates the L2TP tunnel that the PFCP sessions use.
* `lnsIsLost`: the UP function detects that the connectivity with the LNS is lost.
From: 29.244 5.20.1, 29.244 5.20.2.2, 29.244 5.20.2A.2, 29.244 5.20.3.1, 29.244 5.20.2.3, 29.244 5.20.2.4, 29.244 5.20.2A.3, 29.244 5.20.2A.4, 29.244 5.20.5, 29.244 5.20.6, 29.244 5.22.1, 29.244 5.22.2, 29.244 5.22.3, 29.244 5.22.4, 29.244 5.23.1, 29.244 5.23.2, 29.244 5.25, 29.244 5.24.2.2, 29.244 5.24.3, 29.244 5.24.4.1, 29.244 5.24.4.3, 29.244 5.24.5.2, 29.244 5.24.5.3, 29.244 5.26.1, 29.244 5.26.2, 29.244 5.26.3.1, 29.244 5.26.3.2, 29.244 5.26.4, 29.244 5.26A.1, 29.244 5.27, 29.244 5.29, 29.244 5.30, 29.244 5.31.1, 29.244 5.31.2, 29.244 5.31.3 -/
inductive ServiceCircumstance where
  | bothInFiveG
  | threeGppInEpc
  | nonThreeGppInEpc
  | ueSupportsTheCombination
  | untrustedAccess
  | trustedAccess
  | wirelineAccess
  | flowOfAnMaSession
  | mptcpUsed
  | mpquicUsed
  | accessInFiveG
  | accessInEpc
  | overN3OrN9
  | overS5S8
  | overS2b
  | steeringRulesUpdated
  | mptcpTraffic
  | mpquicTraffic
  | uplinkMultipath
  | downlinkMultipath
  | mpquicUplink
  | mpquicDownlink
  | udpInADualStackSession
  | accessRemoved
  | toldUnavailable
  | byTheUe
  | byTheUpf
  | pmfpExchanged
  | pmfpReceived
  | pmfpToSend
  | balancedWithAssistance
  | assistanceDataReceived
  | splitOfTheUeApplied
  | assistanceEnded
  | redundantSteering
  | duplicationSuspended
  | controlledBySmfSets
  | oneAssociationForTheSet
  | associationForEachSmf
  | inTheSet
  | leftTheSet
  | otherSmfOfTheSetAsks
  | smfDoesNotRespond
  | errorFromTheSmf
  | heartbeatFailed
  | askedWithTheOldFseid
  | otherSmfNeeded
  | sessionRequestOfTheUpf
  | associationReleased
  | failedPeerRemoved
  | anotherAssociationRemains
  | peerFailed
  | movesToAnotherSet
  | newSetIdReceived
  | groupIdReceived
  | byFqCsid
  | byGroupId
  | byCpAddress
  | groupForwardingAnnounced
  | overN19
  | ethernetGroupUnicast
  | severalPegcs
  | pegcsOnOneUpf
  | pinToTheDn
  | groupOfUesOnly
  | iptvSupported
  | joinReportsAsked
  | sessionJoined
  | joinAccepted
  | leaveRequested
  | redundancyRemoved
  | redundantTransportAnnounced
  | sessionBeingEstablished
  | flowMonitoringAnnounced
  | monitoredUplinkPacket
  | delayBeyondItsThreshold
  | eventReportingAsked
  | periodicReportingAsked
  | measurementPeriodOver
  | monitoringStopped
  | noTimeStampForAPeriod
  | newMonitoringLimits
  | waitingTimeOver
  | pathMonitoringKnown
  | pathMonitoringAsked
  | pathsNamedByInterface
  | immediateReportAsked
  | pathPeriodOver
  | pathThresholdExceeded
  | firstPathReport
  | pathWaitingTimeOver
  | delayWanted
  | ueToUeTsc
  | forADeterministicNetwork
  | identitiesConfigured
  | fromTheSmf
  | fromTheUpf
  | sessionOfTheNwTt
  | noDirectReports
  | directReportsAsked
  | managementEvent
  | timeFeatures
  | noTimeDomainNamed
  | configuredDomainAsked
  | driftBeyondItsThreshold
  | talkerAnnounced
  | overN9BetweenPlmns
  | policyAsksForIpups
  | unstructuredSession
  | nonIpConnection
  | ueSaidReliableData
  | reliableDataAnnounced
  | reliableDataAccepted
  | reliableDataConfigured
  | bothPause
  | peersPause
  | droppedThresholdGiven
  | chargingUrr
  | droppedThresholdReached
  | pauseIndicated
  | obeysThePause
  | sumpcReceived
  | rumucReceived
  | updateWithInam
  | updateWithoutInam
  | ciamSet
  | ciamCleared
  | urrCreated
  | createdWithInam
  | pauseOfChargingUsed
  | pauseStartsOrStops
  | l2tpUsed
  | l2tpWanted
  | sameInstanceAndParameters
  | existingL2tpTunnelTaken
  | noExistingL2tpTunnelTaken
  | uplinkOfAnL2tpSession
  | l2tpSessionDeleted
  | noL2tpSessionLeft
  | lnsEndsTheSession
  | lnsEndsTheTunnel
  | lnsIsLost
  | updateWithoutMeasurement
deriving DecidableEq
instance : Packs ServiceCircumstance := packsIn [.bothInFiveG, .threeGppInEpc, .nonThreeGppInEpc, .ueSupportsTheCombination, .untrustedAccess, .trustedAccess, .wirelineAccess, .flowOfAnMaSession, .mptcpUsed, .mpquicUsed, .accessInFiveG, .accessInEpc, .overN3OrN9, .overS5S8, .overS2b, .steeringRulesUpdated, .mptcpTraffic, .mpquicTraffic, .uplinkMultipath, .downlinkMultipath, .mpquicUplink, .mpquicDownlink, .udpInADualStackSession, .accessRemoved, .toldUnavailable, .byTheUe, .byTheUpf, .pmfpExchanged, .pmfpReceived, .pmfpToSend, .balancedWithAssistance, .assistanceDataReceived, .splitOfTheUeApplied, .assistanceEnded, .redundantSteering, .duplicationSuspended, .controlledBySmfSets, .oneAssociationForTheSet, .associationForEachSmf, .inTheSet, .leftTheSet, .otherSmfOfTheSetAsks, .smfDoesNotRespond, .errorFromTheSmf, .heartbeatFailed, .askedWithTheOldFseid, .otherSmfNeeded, .sessionRequestOfTheUpf, .associationReleased, .failedPeerRemoved, .anotherAssociationRemains, .peerFailed, .movesToAnotherSet, .newSetIdReceived, .groupIdReceived, .byFqCsid, .byGroupId, .byCpAddress, .groupForwardingAnnounced, .overN19, .ethernetGroupUnicast, .severalPegcs, .pegcsOnOneUpf, .pinToTheDn, .groupOfUesOnly, .iptvSupported, .joinReportsAsked, .sessionJoined, .joinAccepted, .leaveRequested, .redundancyRemoved, .redundantTransportAnnounced, .sessionBeingEstablished, .flowMonitoringAnnounced, .monitoredUplinkPacket, .delayBeyondItsThreshold, .eventReportingAsked, .periodicReportingAsked, .measurementPeriodOver, .monitoringStopped, .noTimeStampForAPeriod, .newMonitoringLimits, .waitingTimeOver, .pathMonitoringKnown, .pathMonitoringAsked, .pathsNamedByInterface, .immediateReportAsked, .pathPeriodOver, .pathThresholdExceeded, .firstPathReport, .pathWaitingTimeOver, .delayWanted, .ueToUeTsc, .forADeterministicNetwork, .identitiesConfigured, .fromTheSmf, .fromTheUpf, .sessionOfTheNwTt, .noDirectReports, .directReportsAsked, .managementEvent, .timeFeatures, .noTimeDomainNamed, .configuredDomainAsked, .driftBeyondItsThreshold, .talkerAnnounced, .overN9BetweenPlmns, .policyAsksForIpups, .unstructuredSession, .nonIpConnection, .ueSaidReliableData, .reliableDataAnnounced, .reliableDataAccepted, .reliableDataConfigured, .bothPause, .peersPause, .droppedThresholdGiven, .chargingUrr, .droppedThresholdReached, .pauseIndicated, .obeysThePause, .sumpcReceived, .rumucReceived, .updateWithInam, .updateWithoutInam, .ciamSet, .ciamCleared, .urrCreated, .createdWithInam, .pauseOfChargingUsed, .pauseStartsOrStops, .l2tpUsed, .l2tpWanted, .sameInstanceAndParameters, .existingL2tpTunnelTaken, .noExistingL2tpTunnelTaken, .uplinkOfAnL2tpSession, .l2tpSessionDeleted, .noL2tpSessionLeft, .lnsEndsTheSession, .lnsEndsTheTunnel, .lnsIsLost, .updateWithoutMeasurement] .bothInFiveG

/-- What a function wants to obtain, or to tell, with the last message that it sent, for `pursues`. `ids` and `value`: what is written here, else empty. A PDR is named by its ID.
* `multiAccessSession`: a session is established for an MA PDU session. `value`: one octet, 1 when the steering mode "Redundant" is needed, else 0.
* `eachAccessAnchored`: the two accesses of an MA PDU session get their own tunnels to the anchor, both being in 5GC. `ids`: the uplink PDR for the 3GPP access, the one for the non-3GPP access, and a downlink PDR.
* `oneAccessInEpc`: the same, with one access in EPC. `ids`: as for `eachAccessAnchored`, the PDRs of the bearer of the downlink PDR for the access in EPC.
* `flowsOnBearers`: downlink PDRs of an MA PDU session with an access in EPC. `ids`: these PDRs; `value`: which access is in EPC, 1 the 3GPP one and 2 the other, then for each PDR a number that stands for the EPS bearer to which its QoS flow is mapped.
* `steeringNeeded`: an MA PDU session is established that needs some steering functionalities. `value`: these: 0 ATSSS-LL, 1 MPTCP, 2 MPQUIC-UDP, 3 MPQUIC-IP, 4 MPQUIC-E.
* `multipathUplink`: uplink PDRs are provisioned for traffic of multipath protocols. `ids`: these PDRs; `value`: one octet: bit 1 MPTCP applies to it, bit 2 MPQUIC does.
* `performanceMeasured`: the PMF functionality is activated for an MA PDU session. `value`: 1 when access performance is also measured for single QoS flows, else 0; then the QFIs of these flows.
* `smallestDelayWithoutPmf`: the UPF is to steer by the smallest delay, for a UE that does not support RTT measurements with the PMF.
* `guaranteedWithoutRedundancy`: downlink PDRs for GBR traffic of an MA PDU session that does not use the steering mode "Redundant". `ids`: these PDRs.
* `accessChangeDetected`: the UPF detects that an access of an MA PDU session became available or unavailable. `value`: the access, 0 the 3GPP one and 1 the other; then 1 if it is now available, else 0.
* `accessGone`: an access of an MA PDU session became unavailable for good. `value`: the access, 0 the 3GPP one and 1 the other. `ids`: the MARs of the session that have it.
* `accessAdded`: a new access became available for an MA PDU session. `value`, `ids`: as for `accessGone`.
* `accessLost`: an access of an MA PDU session became unavailable for a time. `value`: the access, as for `accessGone`.
* `accessBack`: this access is available again. `value`: the access.
* `setWideAssociation`: an SMF sets up the association of the whole SMF set with a UPF, as SSET has it. `value`: the FQDN that stands for the set.
* `ownAssociation`: an SMF of a set sets up, or accepts from the UPF, its own association, as MPAS has it. `value`: the FQDN that stands for the set.
* `takesControl`: an SMF takes over the control of a PFCP session from another one of its set, with one association for each SMF. `value`: the content of its own Node ID.
* `movesTheSession`: an SMF gives a PFCP session a new CP F-SEID: the address of a new SMF, a new SEID of this SMF, or both.
* `towardsAnotherEntity`: the UPF sends a PFCP Session Report Request to another PFCP entity of the SMF, or to another SMF, than the one of the CP F-SEID of the session, by its own choice or after a redirection. `value`: the content of this CP F-SEID.
* `sessionTurnedAway`: the UPF sends a PFCP Session Report Request to move a PFCP session towards an alternative SMF. `value`: one octet: bit 1 it has another report to send, bit 2 uplink payload packets wait for a new N4-u tunnel.
* `answersInstead`: a PFCP entity, or an SMF, answers to the UPF a request that another one forwarded to it. `value`: its IP address, four octets or sixteen.
* `groupMember`: the traffic of a member of a 5G VN group, or of a PIN handled in this way, is forwarded within the group. `ids`: the PDR that detects packets from the member, over its session, N6 or N19, and the PDR that detects packets for the member; `value`: the Network Instance that stands for the group if the UPF serves more than one group, else empty.
* `learnsMacsOfTheGroup`: the SMF relies on the UPF to learn the MAC addresses of a 5G VN group. `ids`: the downlink PDRs at the interface "5G VN Internal".
* `memberWithoutN6`: a PFCP session of a UE in a 5G VN group whose traffic is not forwarded over N6. `ids`: the uplink PDR for the traffic of the group, the uplink PDR for other traffic, the PDR for the traffic of the group towards the UE, and the PDR for other traffic from the DN.
* `groupLevelSession`: the group-level N4 session of a 5G VN group with N19-based forwarding.
* `multicastControl`: the SMF controls the uplink IGMP or MLD traffic of a PDU session for IPTV. `ids`: the PDRs; `value`: one octet: 1 IGMP, 2 MLD; then one: 1 the requests to join are accepted, 0 they are denied.
* `multicastDelivery`: the SMF controls the downlink IP multicast traffic of a PDU session for IPTV. `ids`: the PDRs.
* `joinReport`: the UPF reports that the PDU session was added to the downlink replication tree of an IP multicast flow, or taken out of it. `ids`: 1 added, 0 taken out; `value`: the IPv4 address of the flow, then, if it is available, the source specific one.
* `redundantUplink`: uplink packets of QoS flows get redundant transmission over N3 or N9. `ids`: the uplink PDRs.
* `redundantDownlink`: downlink packets of a QoS flow get redundant transmission over N3 or N9. `ids`: the downlink PDRs; `value`: the Network Instance of the second tunnel if it is not that of the first one, else empty.
* `redundancyEnds`: the redundant transmission over N3 or N9 is no longer needed. `ids`: the uplink PDRs, then the downlink ones; `value`: one octet, how many are uplink.
* `delayMonitored`: the SMF has the packet delay of QoS flows monitored. `value`: one octet with the delays wanted, bit 1 downlink, bit 2 uplink, bit 3 round trip; one with the reporting, bit 1 triggered by events, bit 2 periodic; then the QFIs.
* `delayReported`: the UPF reports the packet delays of QoS flows to the SMF. `value`: one octet with the delays measured, bit 1 downlink, bit 2 uplink, bit 3 round trip, bit 4 the measurement failed; then the QFIs.
* `pathsMonitored`: the SMF has the packet delay of GTP-U paths measured. `ids`: 1 when the Network Instances by which the remote GTP-U peers that it names are reached are available, else empty; `value`: one octet with the reports wanted, bit 1 periodic, bit 2 when a threshold is exceeded, bit 3 immediate; then the DSCPs to measure with, as octets of a ToS or Traffic Class.
* `pathDelayReported`: the UPF reports the packet delay of a GTP-U path. `value`: the content of the Remote GTP-U Peer.
* `delayMonitoredByPaths`: the SMF has the packet delay of QoS flows monitored on the basis of GTP-U path monitoring. `ids`: the uplink PDRs of these flows in the UPF; `value`: one octet, 1 for the anchor and 0 for an intermediate UPF; then, for the anchor, the QFIs.
* `timeSensitiveSession`: the SMF establishes the PFCP session of a PDU session for time sensitive communication. `value`: one octet: 1 for TSN or TSCTS, 2 for DetNet.
* `managementTransferred`: the SMF, or the UPF, transfers management information of 5GS user plane nodes and ports for the NW-TT. `ids`: the ports for which there is port management information; `value`: one octet, 1 when there is also some for the user plane node, else 0.
* `directManagementReports`: the SMF has the events of TSC management information go from the UPF straight to a TSN AF or TSCTSF. `value`: the Notification Correlation ID, if one is available.
* `driftReported`: the UPF reports a clock drift. `value`: the content of the Time Domain Number.
* `trafficBetweenPlmns`: the SMF provisions a UPF for IPUPS. `ids`: the uplink and downlink PDRs.
* `deliveryStatus`: the CP function wants notifications about downlink data. `ids`: the downlink PDRs; `value`: one octet: 1 the first packet buffered, 2 the first one discarded, 3 both, 4 the packets are dropped at once, with a notification.
* `statusReported`: the UP function reports the first downlink packet buffered or discarded for a service data flow, for BDPN or DDPN. `ids`: the PDR; `value`: one octet: 1 discarded, 2 buffered, 0 dropped at once as the CP function asked.
* `l2tpSession`: the CP function needs an L2TP session for a PDN connection or PDU session. `value`: one octet: bit 1 the LNS allocates the address of the UE, bit 2 it gives DNS servers, bit 3 it gives NBNS servers, bit 4 the CP function has parameters for the L2TP tunnel.
* `endedWithL2tp`: the UP function reports the end of a PFCP session, because the LNS terminated the L2TP session or tunnel, or is lost.
From: 29.244 5.20.1, 29.244 5.20.2.1, 29.244 5.20.2.2, 29.244 5.20.2A.1, 29.244 5.20.2A.2, 29.244 5.20.3.1, 29.244 5.20.4.1, 29.244 5.20.4.2, 29.244 5.20.5, 29.244 5.22.2, 29.244 5.22.3, 29.244 5.23.1, 29.244 5.23.2, 29.244 5.25, 29.244 5.24.2.1, 29.244 5.24.2.2, 29.244 5.24.2.4, 29.244 5.24.2.3, 29.244 5.24.4.1, 29.244 5.24.4.2, 29.244 5.24.4.3, 29.244 5.24.5.2, 29.244 5.24.5.3, 29.244 5.26.2, 29.244 5.26.3.1, 29.244 5.26.3.2, 29.244 5.26.4, 29.244 5.27, 29.244 5.28.1, 29.244 5.31.2, 29.244 5.31.3 -/
inductive ServiceAim where
  | multiAccessSession
  | eachAccessAnchored
  | oneAccessInEpc
  | flowsOnBearers
  | steeringNeeded
  | multipathUplink
  | performanceMeasured
  | smallestDelayWithoutPmf
  | guaranteedWithoutRedundancy
  | accessChangeDetected
  | accessGone
  | accessAdded
  | accessLost
  | accessBack
  | setWideAssociation
  | ownAssociation
  | takesControl
  | movesTheSession
  | towardsAnotherEntity
  | sessionTurnedAway
  | answersInstead
  | groupMember
  | learnsMacsOfTheGroup
  | memberWithoutN6
  | groupLevelSession
  | multicastControl
  | multicastDelivery
  | joinReport
  | redundantUplink
  | redundantDownlink
  | redundancyEnds
  | delayMonitored
  | delayReported
  | pathsMonitored
  | pathDelayReported
  | delayMonitoredByPaths
  | timeSensitiveSession
  | managementTransferred
  | directManagementReports
  | driftReported
  | trafficBetweenPlmns
  | deliveryStatus
  | statusReported
  | l2tpSession
  | endedWithL2tp
deriving DecidableEq
instance : Packs ServiceAim := packsIn [.multiAccessSession, .eachAccessAnchored, .oneAccessInEpc, .flowsOnBearers, .steeringNeeded, .multipathUplink, .performanceMeasured, .smallestDelayWithoutPmf, .guaranteedWithoutRedundancy, .accessChangeDetected, .accessGone, .accessAdded, .accessLost, .accessBack, .setWideAssociation, .ownAssociation, .takesControl, .movesTheSession, .towardsAnotherEntity, .sessionTurnedAway, .answersInstead, .groupMember, .learnsMacsOfTheGroup, .memberWithoutN6, .groupLevelSession, .multicastControl, .multicastDelivery, .joinReport, .redundantUplink, .redundantDownlink, .redundancyEnds, .delayMonitored, .delayReported, .pathsMonitored, .pathDelayReported, .delayMonitoredByPaths, .timeSensitiveSession, .managementTransferred, .directManagementReports, .driftReported, .trafficBetweenPlmns, .deliveryStatus, .statusReported, .l2tpSession, .endedWithL2tp] .multiAccessSession

/-- The protocol of a multipath proxy in the UPF.
From: 29.244 5.20.2.3, 29.244 5.20.2A.3 -/
inductive ProxyProtocol where
  | mptcp
  | mpquicUdp
  | mpquicIp
  | mpquicEthernet
deriving DecidableEq
instance : Packs ProxyProtocol := packsIn [.mptcp, .mpquicUdp, .mpquicIp, .mpquicEthernet] .mptcp
/-- What a proxy stores of a connection. `linkAddresses`: the link-specific multipath addresses with their ports, for both accesses. `proxyAddress`: the address and port of the proxy. `ueAddress`: the address of the UE in the MA PDU session; `routableAddress`: an N6 routable address used instead of it; `sourcePort`: the port used with the one of the two that is the source towards the remote host. `remoteHost`: its address and port. `flowId`: the QFI of the multipath QUIC connection.
From: 29.244 5.20.2.3, 29.244 5.20.2A.3 -/
inductive ProxyItem where
  | linkAddresses
  | proxyAddress
  | ueAddress
  | routableAddress
  | sourcePort
  | remoteHost
  | flowId
deriving DecidableEq
instance : Packs ProxyItem := packsIn [.linkAddresses, .proxyAddress, .ueAddress, .routableAddress, .sourcePort, .remoteHost, .flowId] .linkAddresses
/-- The session entry that a proxy stores once a multipath connection is set up. `routable`: the proxy uses an N6 routable address towards the remote host, not the address of the UE.
From: 29.244 5.20.2.3, 29.244 5.20.2A.3 -/
structure ProxyEntry where
  protocol : ProxyProtocol
  routable : Bool
  stored : List ProxyItem
deriving DecidableEq
instance : Packs ProxyEntry where
  pack x := join [pack x.protocol, pack x.routable, pack x.stored]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- A CP F-SEID that an SMF of a set assigns when it establishes a PFCP session, and those of the other PFCP sessions of the SMFs of the set: the contents of the IE.
From: 29.244 5.22.2, 29.244 5.22.3 -/
structure FseidAssigned where
  fseid : Octets
  others : List Octets
deriving DecidableEq
instance : Packs FseidAssigned where
  pack x := join [pack x.fseid, pack x.others]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- How a UPF finds the PFCP entity to which it turns. `preferred`: an Alternative SMF IP Address with the PPE flag; `other`: one without it; `foundByTheName`: by the FQDN of the SMF set in the Node ID, for example with the DNS or the NRF; `associatedSmf`: an SMF with which the UPF has an association for the same SMF Set ID.
From: 29.244 5.22.2, 29.244 5.22.3 -/
inductive AlternativeWay where
  | preferred
  | other
  | foundByTheName
  | associatedSmf
deriving DecidableEq
instance : Packs AlternativeWay := packsIn [.preferred, .other, .foundByTheName, .associatedSmf] .preferred
/-- A UPF turns to another PFCP entity for a PFCP session. `single`: the SMF set has one association with the UPF. `preferredUsable`, `otherUsable`: there is an Alternative SMF IP Address with the PPE flag, or one without it, that can be used.
From: 29.244 5.22.2, 29.244 5.22.3 -/
structure AlternativeChosen where
  single : Bool
  preferredUsable : Bool
  otherUsable : Bool
  way : AlternativeWay
deriving DecidableEq
instance : Packs AlternativeChosen where
  pack x := join [pack x.single, pack x.preferredUsable, pack x.otherUsable, pack x.way]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3⟩

/-- Pairs of an IE type and a content. -/
instance : Packs (Nat × Octets) where
  pack x := join [pack x.1, pack x.2]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩
/-- A downlink packet and its duplicate for redundant transmission. `sequence`, `copySequence`: the sequence number in the PDU Session Container of each. `forwarding`, `redundant`: the elements of the Forwarding Parameters and of the Redundant Transmission Forwarding Parameters; `used`: those by which the duplicate was made.
From: 29.244 5.24.2.3 -/
structure RedundantCopy where
  sequence : Nat
  copySequence : Nat
  forwarding : List (Nat × Octets)
  redundant : List (Nat × Octets)
  used : List (Nat × Octets)
deriving DecidableEq
instance : Packs RedundantCopy where
  pack x := join [pack x.sequence, pack x.copySequence, pack x.forwarding, pack x.redundant, pack x.used]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- A downlink GTP-U packet that a UPF sends to monitor the delay of a QoS flow. `payloadAvailable`: there was a downlink payload packet of the flow; `payloadUsed`: it is one, not a dummy packet. `marked`: the flag QMP is 1. `timeStamp`: it has a time stamp. `qfi`: the QFI in its PDU Session Container. `monitored`: the QoS flows to monitor. `byPath`: the monitoring is based on GTP-U path monitoring.
From: 29.244 5.24.4.3, 29.244 5.24.5.4 -/
structure MonitoringPacket where
  payloadAvailable : Bool
  payloadUsed : Bool
  timeStamp : Bool
  marked : Bool
  qfi : Nat
  monitored : List Nat
  byPath : Bool
deriving DecidableEq
instance : Packs MonitoringPacket where
  pack x := join [pack x.payloadAvailable, pack x.payloadUsed, pack x.timeStamp, pack x.marked, pack x.qfi, pack x.monitored, pack x.byPath]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩

/-- The packet delay of a GTP-U path that a UPF computes, all in one unit of time: the round-trip time from an Echo Request to its response, the internal processing time, and the delay.
From: 29.244 5.24.5.2 -/
structure PathDelay where
  roundTrip : Nat
  processing : Nat
  delay : Nat
deriving DecidableEq
instance : Packs PathDelay where
  pack x := join [pack x.roundTrip, pack x.processing, pack x.delay]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- A UPF that was asked for it adds a transport delay for an uplink packet whose PDU Session Container has the uplink or downlink delay of the RAN, all in one unit of time. `received`: the N3/N9 delay in the packet, 0 without one; `path`: the delay of the GTP-U path from the preceding uplink entity. `sum`: the N3/N9 delay that an intermediate UPF writes in the packet that it forwards, or with which the anchor goes on. `intermediate`: it is an intermediate UPF. `ran`, `measured`: for the anchor, the uplink or downlink delay of the RAN and the one that it measures for the flow.
From: 29.244 5.24.5.3, 29.244 5.24.5.4 -/
structure TransportDelay where
  received : Nat
  path : Nat
  sum : Nat
  intermediate : Bool
  ran : Option Nat := none
  measured : Option Nat := none
deriving DecidableEq
instance : Packs TransportDelay where
  pack x := join [pack x.received, pack x.path, pack x.sum, pack x.intermediate, pack x.ran, pack x.measured]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5⟩

/-- Two values together. -/
instance {α β : Type} [Packs α] [Packs β] : Packs (α × β) := ⟨fun p => join [pack p.1, pack p.2], fun o => let l := partsOf o; (part l 0, part l 1)⟩

/-- Of what a UPF holds several instances, each with an ID, that a message can change one by one: N6 Delay Measurement Control Information; Header Handling Control Rules, and in them the control information and the reporting control information; and QoS Monitoring per QoS flow Control Information in an SRR.
From: 29.244 5.33.8.2, 29.244 5.39.2, 29.244 5.41.2 -/
inductive InstanceKind where
  | n6Delay
  | headerRule
  | headerControl
  | headerReporting
  | qosMonitoring
deriving DecidableEq
instance : Packs InstanceKind := packsIn [.n6Delay, .headerRule, .headerControl, .headerReporting, .qosMonitoring] .n6Delay

/-- The instances that a UPF holds, before and after a message that changes some. Each has its ID and the content of its element without the ID. `received`: the instances in the message; `[]` in the place of the content when there is only the ID. `allDeleted`: the message has the element with a null length, for all the instances.
From: 29.244 5.33.8.2, 29.244 5.39.2, 29.244 5.41.2 -/
structure InstanceUpdate where
  kind : InstanceKind
  before : List (Nat × Octets)
  received : List (Nat × Octets)
  after : List (Nat × Octets)
  allDeleted : Bool := false
deriving DecidableEq
instance : Packs InstanceUpdate where
  pack x := join [pack x.kind, pack x.before, pack x.received, pack x.after, pack x.allDeleted]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-! ### For the information elements of clause 8 -/

/-- What a node does with an information element, as clause 8 says it; the rules in `ElementHandling.lean` say when.
* `ignoresTheOctets`: it skips octets of an element that it does not know.
* `takesAsAnError`: it handles the element as an error.
* `ordersAsTheTables`: it puts the elements of a message, and those in a grouped element, in the order of the table that defines them.
* `handlesAnyOrder`: it handles a message whose elements come in another order than the one of the table.
* `evaluatesSpareBits`: it looks at spare bits to decide something.
* `treatsAsAnInvalidElement`: it handles the element as an invalid one.
* `givesCause n`: its response has the Cause value `n`.
* `setsBothInterfacesToAccess`: it sets the Source Interface of the PDR and the Destination Interface of its FAR to Access.
* `assignsAnFteid`: it allocates an F-TEID with an IPv4 address, an IPv6 address or both, as the V4 and V6 flags ask.
* `matchesTheSdfFilter`: it takes a packet as matching an SDF Filter. `matchesAnRtpInstance`: it takes a packet as matching one instance of (S)RTP Multiplexed Media Identification Information.
* `overlapsRtpInstances`: it gives one SDF Filter instances of (S)RTP Multiplexed Media Identification Information that overlap.
* `splitsRtpAndRtcpByPrecedence`: it gives PDRs of different precedence, one for the RTCP packets of a source and one for its RTP packets.
* `usesAFilterOfThisKind`: it writes an SDF Filter of the kind that the circumstance names.
* `reusesAnSdfFilterId`: it gives an SDF Filter the ID of another SDF Filter of the same session.
* `writesBidirectionalAsDownlink`: it writes the addresses and ports of a bidirectional SDF Filter as for downlink flows.
* `appliesTheBidirectionalFilter`: it applies the SDF Filter as clause 5.2.1A.2A says.
* `roundsUpTheBitRate`: it rounds a bit rate up to the next kilobit per second. `keepsTheBitRateRange`: it keeps the bit rate in the range that 36.413 gives.
* `assignsTheCorrelationId`: it allocates the QER Correlation ID itself, and gives it in each session whose QERs it correlates.
* `changesOnlyThePort`: it keeps the destination address of a packet and changes only its destination port to the Redirect Port.
* `acceptsAnUnsetMandatoryFeature`: it accepts a Features IE in which a feature that this release makes mandatory is not set.
* `buffersInTheUp`, `buffersInTheCp`: downlink data is buffered in the UP function, or in the CP function.
* `supportsTreu`, `supportsPdiOptimisation`, `supportsTheMandatoryFeatures`: it supports Traffic Redirection Enforcement, the PDI optimised signalling, or FTUP and EMPU.
* `setsZeroDelayToClear`: it sends a Downlink Data Notification Delay of zero.
* `dropsTheBufferedPackets`: it drops all the packets buffered for the session before it applies the Apply Action of the FARs.
* `sendsEndMarkers`: it builds End Marker packets and sends them to the old F-TEID of the downstream node when it switches to the new one.
* `reportsAllUrrsAtOnce`: it sends at once usage reports for all the URRs provisioned for the session.
* `removesTheCsid`: it sends an FQ-CSID with no CSID, Node-ID Type and Node-Address at zero, and the Node Type of the FQ-CSID to remove.
* `takesTheDefaultPrefix`: it takes the IPv6 prefix as a /64. `matchesOnThePrefix`: it compares only the prefix part of an IPv6 address, not the interface identifier.
* `choosesByLocalConfiguration`: it decides the value from its own configuration.
* `assignsAUeAddress`: it allocates the UE IPv4 address or IPv6 address that the CHOOSE flag asks for.
* `ignoresTheSdBit`: it pays no attention to the S/D bit.
* `takesCiamIntoAccount`: it acts on CIAM.
* `sendsToOneAddress`: it sends the packet to the IPv4 address or to the IPv6 address of the F-TEID.
* `asksBothGtpuFamilies`: it sets both bits for GTP-U over IPv4 and over IPv6 in an Outer Header Creation.
* `recreatesStoredExtensionHeaders`: it adds to the packet the GTP-U extension headers stored for it when the outer header was removed. `setsTheStoredMessageType`: it gives the GTP-U message the type stored then.
* `givesTheTunnelEndpointAddress`: the IP address of the Outer Header Creation is the one of the tunnel endpoint in the data network.
* `marksTheInterfaceOfOrigin`: it notes, inside, that the packet came from N19 or from N6.
* `buildsTheLowLayerSsmHeader`: it builds a GTP-U header with the C-TEID, and IP addresses from the Multicast Transport Information: the multicast distribution address as destination, the source address as source.
* `storesTheExtensionHeaders`: it keeps the GTP-U extension headers that are to be forwarded and that the GTP-U Extension Header Deletion does not ask to delete. `storesTheMessageType`: it keeps the type of a GTP-U signalling message to forward.
* `usesValue6ForGtpuRemoval`: it asks for the removal of GTP-U/UDP/IP with the value 6.
* `popsTheOuterTag`: it removes the outer VLAN tag: the S-TAG, or the only tag. `popsBothTags`: it removes the S-TAG and the C-TAG.
* `rejectsAsIncorrect`: it rejects the request with the cause 69 and an Offending IE that names the Outer Header Removal.
* `includesTheDeletionField`: it puts octet 6, the GTP-U Extension Header Deletion, in the Outer Header Removal.
* `deletesThePduSessionContainer`: it sets the bit of the PDU Session Container in the GTP-U Extension Header Deletion.
* `followsTheHttpFormat`: the Header Field Name and Value are as RFC 9110 clause 5 wants an HTTP header field.
* `usesThisValue`: it uses the value of an Outer Header Creation or Removal that the circumstance names. `asksToModifyTheContainer`: it asks the PSA UPF to change the PDU Session Container that it keeps, for example its QFI.
* Added for 8.2.76 to 8.2.282. `usesTheField`: it takes into account a field whose use a flag decides. `ignoresTheReservedBit`: it pays no attention to a reserved bit.
  `setsAoci`: it sets AOCI in the OCI Flags. `reportsNonZeroUsage`: it reports every usage that is not zero for the sessions that the release of the association concerns.
  `prefersTheAlternativeSmf`: it takes the alternative SMF address as the preferred one when it reselects a PFCP entity, as 5.22.2 and 5.22.3 say.
  `replicatesThePacket`: it makes a copy of the packet and applies its FAR, QER and URR. `continuesDetection`: it goes on looking for PDRs of other sessions that match the packet, as 5.2.1 says.
  `deletesTheSessionOnSmfFailure`: on an SMF failure it deletes the session as if there were no SMF set. `allocatesSteeringResources`: it allocates the resources of the steering function asked, as 5.20.2.1, 5.20.3.1 or 5.20.2A.1 says.
  `includesBothAddressFamilies`: it gives both the IPv4 and the IPv6 addresses of the proxy or of the link-specific addresses. `reportsRateControlStatus`: it reports the rate control status when the session is released.
  `requestsFromTheLns`: it asks the LNS for the address that the flag names. `replacesTheSourceAddress`: it puts the mapped N6 address in place of the private source address of the UE in traffic to N6.
  `alsoReportsOverN4`: it reports event notifications over N4 as well. `allocatesALowLayerSsm`: it allocates a low layer SSM and a C-TEID. `joinsTheMulticastTree`: it joins the multicast tree of the SSM of the MBS session.
  `assignsAUdpTunnel`: it allocates a UDP port with an IPv4 or IPv6 address as the V4 or V6 flag asks. `marksAsTheQerAsks`: it adds to the GTP-U packets the marking or information that the flag of the QER Indications names.
  `measuresTrafficParameters`: it measures, and for the uplink periodicity reports, the parameter that the flag names, as 5.38.4 says. `echoesTheIndication`: it puts the default flow indication in its QoS monitoring report.
  `assignsAMappedAddress`: it allocates an IPv4 address as mapped N6 address. `sendsToTheTraceCollectionEntity`: it sends the measurements to the trace collection entity, as 5.15A says.
  `derivesTheDscpFromIncoming`: it sets the outer DSCP of outgoing packets from the DSCP of the incoming ones, as 5.4.13 says. `carriesAnotherIdentity`: it puts in the SUPI, GPSI or PEI field an identity of another kind than the one that field is kept for.
  `movesTheIdentityToItsField`: it puts an IMSI, NAI, MSISDN or IMEI received inside another identity in the field of its own. `fillsTheMncWithOnes`: it writes 1111 for the third MNC digit.
  `givesTheFullApn`: it writes the APN or DNN with both its network and operator identifiers. `copiesTheFramedPool`: it copies the value of Framed-Pool or Framed-Ipv6-Pool into the pool identity.
  `writesThePortOnTwoOctets`: it writes the port number on the last two octets, the first two at zero. `disallowsPmfRtt`: it sets DRTTI. `setsUmn6rs`: it sets UMN6RS. `setsPduSetFlags`: it sets PSSAI or NPDSI.
  `usesTheSeparateRoamingValue`: it keeps the value shared by roaming and non-roaming interfaces for the non-roaming one, and uses the value of the roaming one for it.
  `usesAuthenticatedStamp`: it uses the authenticated mode of STAMP. `usesASecureTransport`: it uses a secure transport for STAMP. `usesUnauthenticatedStamp`: it uses the unauthenticated mode of STAMP.
  `usesTheRouterId`: it encodes the user plane node ID as a router ID. `provisionsDeepInspection`: it provisions or activates a PDR that needs deep packet inspection predefined in the UPF.
  `refersToAPtpPort`: the port number refers to a PTP port rather than an Ethernet port. `encodesAsAnNfInstanceId`: it encodes a Group Id as an NF Instance ID is.
From: 29.244 8.1.2, 29.244 8.2.1, 29.244 8.2.2, 29.244 8.2.3, 29.244 8.2.5, 29.244 8.2.8, 29.244 8.2.9, 29.244 8.2.10, 29.244 8.2.20, 29.244 8.2.24, 29.244 8.2.25, 29.244 8.2.28, 29.244 8.2.31, 29.244 8.2.32, 29.244 8.2.43, 29.244 8.2.56, 29.244 8.2.58, 29.244 8.2.62, 29.244 8.2.64, 29.244 8.2.67, 29.244 8.2.68
Differs: FiveG.Pfcp.RuleDeed, what a node does with the rules of a session; FiveG.Pfcp.ServiceDeed, what it does for the services of 5.20 to 5.31 -/
inductive ElementDeed where
  | ignoresTheOctets
  | takesAsAnError
  | ordersAsTheTables
  | handlesAnyOrder
  | evaluatesSpareBits
  | treatsAsAnInvalidElement
  | givesCause (n : Nat)
  | setsBothInterfacesToAccess
  | assignsAnFteid
  | matchesTheSdfFilter
  | matchesAnRtpInstance
  | overlapsRtpInstances
  | splitsRtpAndRtcpByPrecedence
  | usesAFilterOfThisKind
  | reusesAnSdfFilterId
  | writesBidirectionalAsDownlink
  | appliesTheBidirectionalFilter
  | roundsUpTheBitRate
  | keepsTheBitRateRange
  | assignsTheCorrelationId
  | changesOnlyThePort
  | acceptsAnUnsetMandatoryFeature
  | buffersInTheUp
  | buffersInTheCp
  | supportsTreu
  | supportsPdiOptimisation
  | supportsTheMandatoryFeatures
  | setsZeroDelayToClear
  | dropsTheBufferedPackets
  | sendsEndMarkers
  | reportsAllUrrsAtOnce
  | removesTheCsid
  | takesTheDefaultPrefix
  | matchesOnThePrefix
  | choosesByLocalConfiguration
  | assignsAUeAddress
  | ignoresTheSdBit
  | takesCiamIntoAccount
  | sendsToOneAddress
  | asksBothGtpuFamilies
  | recreatesStoredExtensionHeaders
  | setsTheStoredMessageType
  | givesTheTunnelEndpointAddress
  | marksTheInterfaceOfOrigin
  | buildsTheLowLayerSsmHeader
  | storesTheExtensionHeaders
  | storesTheMessageType
  | usesValue6ForGtpuRemoval
  | popsTheOuterTag
  | popsBothTags
  | rejectsAsIncorrect
  | includesTheDeletionField
  | deletesThePduSessionContainer
  | followsTheHttpFormat
  | usesThisValue
  | asksToModifyTheContainer
  | usesTheField
  | ignoresTheReservedBit
  | setsAoci
  | reportsNonZeroUsage
  | prefersTheAlternativeSmf
  | replicatesThePacket
  | continuesDetection
  | deletesTheSessionOnSmfFailure
  | allocatesSteeringResources
  | includesBothAddressFamilies
  | reportsRateControlStatus
  | requestsFromTheLns
  | replacesTheSourceAddress
  | alsoReportsOverN4
  | allocatesALowLayerSsm
  | joinsTheMulticastTree
  | assignsAUdpTunnel
  | marksAsTheQerAsks
  | measuresTrafficParameters
  | echoesTheIndication
  | assignsAMappedAddress
  | sendsToTheTraceCollectionEntity
  | derivesTheDscpFromIncoming
  | carriesAnotherIdentity
  | movesTheIdentityToItsField
  | fillsTheMncWithOnes
  | givesTheFullApn
  | copiesTheFramedPool
  | writesThePortOnTwoOctets
  | disallowsPmfRtt
  | setsUmn6rs
  | setsPduSetFlags
  | usesTheSeparateRoamingValue
  | usesAuthenticatedStamp
  | usesASecureTransport
  | usesUnauthenticatedStamp
  | usesTheRouterId
  | provisionsDeepInspection
  | refersToAPtpPort
  | encodesAsAnNfInstanceId
deriving DecidableEq
/-- The deeds without a number, in this order; `givesCause n` is written as 1000 + n. -/
def ElementDeed.plain : List ElementDeed := [.ignoresTheOctets, .takesAsAnError, .ordersAsTheTables, .handlesAnyOrder, .evaluatesSpareBits, .treatsAsAnInvalidElement,
  .setsBothInterfacesToAccess, .assignsAnFteid, .matchesTheSdfFilter, .matchesAnRtpInstance, .overlapsRtpInstances, .splitsRtpAndRtcpByPrecedence, .usesAFilterOfThisKind,
  .reusesAnSdfFilterId, .writesBidirectionalAsDownlink, .appliesTheBidirectionalFilter, .roundsUpTheBitRate, .keepsTheBitRateRange, .assignsTheCorrelationId, .changesOnlyThePort,
  .acceptsAnUnsetMandatoryFeature, .buffersInTheUp, .buffersInTheCp, .supportsTreu, .supportsPdiOptimisation, .supportsTheMandatoryFeatures, .setsZeroDelayToClear,
  .dropsTheBufferedPackets, .sendsEndMarkers, .reportsAllUrrsAtOnce, .removesTheCsid, .takesTheDefaultPrefix, .matchesOnThePrefix, .choosesByLocalConfiguration, .assignsAUeAddress,
  .ignoresTheSdBit, .takesCiamIntoAccount, .sendsToOneAddress, .asksBothGtpuFamilies, .recreatesStoredExtensionHeaders,
  .setsTheStoredMessageType, .givesTheTunnelEndpointAddress, .marksTheInterfaceOfOrigin, .buildsTheLowLayerSsmHeader, .storesTheExtensionHeaders, .storesTheMessageType,
  .usesValue6ForGtpuRemoval, .popsTheOuterTag, .popsBothTags, .rejectsAsIncorrect, .includesTheDeletionField, .deletesThePduSessionContainer, .followsTheHttpFormat, .usesThisValue, .asksToModifyTheContainer,
  .usesTheField, .ignoresTheReservedBit, .setsAoci, .reportsNonZeroUsage, .prefersTheAlternativeSmf, .replicatesThePacket, .continuesDetection, .deletesTheSessionOnSmfFailure, .allocatesSteeringResources, .includesBothAddressFamilies, .reportsRateControlStatus, .requestsFromTheLns, .replacesTheSourceAddress, .alsoReportsOverN4, .allocatesALowLayerSsm, .joinsTheMulticastTree, .assignsAUdpTunnel, .marksAsTheQerAsks, .measuresTrafficParameters, .echoesTheIndication, .assignsAMappedAddress, .sendsToTheTraceCollectionEntity, .derivesTheDscpFromIncoming, .carriesAnotherIdentity, .movesTheIdentityToItsField, .fillsTheMncWithOnes, .givesTheFullApn, .copiesTheFramedPool, .writesThePortOnTwoOctets, .disallowsPmfRtt, .setsUmn6rs, .setsPduSetFlags, .usesTheSeparateRoamingValue, .usesAuthenticatedStamp, .usesASecureTransport, .usesUnauthenticatedStamp, .usesTheRouterId, .provisionsDeepInspection, .refersToAPtpPort, .encodesAsAnNfInstanceId]
def ElementDeed.code : ElementDeed → Nat
  | .givesCause n => 1000 + n
  | d => FiveG.NrRlc.placeIn ElementDeed.plain d
instance : Packs ElementDeed := ⟨fun d => pack d.code, fun o => let k : Nat := unpack o; if 1000 ≤ k then .givesCause (k - 1000) else ElementDeed.plain.getD k .ignoresTheOctets⟩

/-- What a node knows when it does something with an information element.
* `unknownOctets`: the element has octets beyond those that the receiver knows. `nullLength`: the element has a length of zero. `elementsOutOfOrder`: the elements are not in the order of their table. `causeZero`: a Cause has the value 0.
* The reasons for a Cause. `partialPsucc`: both functions support PSUCC and an establishment or modification is accepted in part. `partialPapfd`: both support PAPFD and only some of the Application ID's PFDs of a PFD Management Request are accepted. `noSpecificReason`: a request is rejected for no reason that another value names. `unknownFseid`: the F-SEID of a Session Modification or Deletion Request is unknown. `conditionalMissing`: a conditional element is missing in a request. `mandatoryIncorrect`: a mandatory element of a request is incorrect: badly formed, or with a value that is invalid or not expected. `unknownForwardingPolicy`: a FAR names a Forwarding Policy that the UP function does not have. `incompatibleFteidOption`: a PDR asks for a way of allocating its F-TEID that differs from the one of PDRs already created, by this CP function or another, without the Restoration Indication. `noAssociation`: a message other than an Association Setup Request or a Heartbeat Request comes from a peer without association. `ruleNotApplied`: a rule that was received could not be stored and applied. `congestion`: the node is congested and its overload control does not let it process the request. `noResources`: resources to process the request are missing for a while. `ruleLacksResources`: a rule cannot be applied because the UP function lacks resources. `unsupportedRequest`: the message asks for a feature or service that the node does not support. `systemError`: the node has an error of its system. `otherSmfWanted`: the UPF is to send its request to another SMF. `addressesOccupied`: the UP function is to allocate the UE IP address, but all the addresses of the Network Instance or of the pool are taken. `unknownPredefinedRule`, `unknownApplicationId`: a rule cannot be applied because the predefined rule, or the Application ID, is unknown to the UP function. `l2tpTunnelFailure`, `l2tpSessionFailure`: an L2TP tunnel or session could not be established for another reason than those below. `tunnelAuthFailure`, `sessionAuthFailure`: because the authentication failed. `lnsUnreachable`: because the LNS cannot be reached. `l2tpTunnelReleased`, `l2tpSessionReleased`: the L2TP tunnel or session is released. `restorationResourceMissing`: the CP function asks to re-establish a session with the Restoration Indication, and the F-TEID or UE IP address that it gives cannot be assigned to any session any more. `mbsRestorationResourceMissing`: the same for the MB-SMF with MBS Restoration Indication, for the low layer SSM address or the ingress tunnel address. `pfdSyntaxError`, `pfdSemanticError`: the PFDs of an Application ID cannot be installed because of the syntax, or of the meaning, of a PFD Contents. `pfdApplicationUnknown`: the PFDs of an Application ID cannot be removed because the Application ID is unknown.
* `indirectForwardingInSgw`: the PDR and its FAR are for indirect data forwarding in a forwarding SGW. `httpRedirection`: the PDR matches uplink packets to redirect by HTTP, and its FAR enables the redirection.
* `chooseSet`: an F-TEID to create has CH set. `matchesAnInstanceAndTheRest`: the packet matches at least one instance of (S)RTP Multiplexed Media Identification Information of the filter and its other parameters; `matchesNoInstance`: it matches none. `allComponentsMatch`: the packet matches every component that the instance has; `componentDiffers`: it does not match one of them. `differentQosForRtpAndRtcp`: media of one source multiplexed in one IP flow need a QoS for RTP and another for RTCP.
* The kinds of SDF Filter: `fiveTuplePattern`, a pattern on the IP 5 tuple, possibly with ToS or Traffic Class; `destinationWithSpi`: destination address, protocol, ToS or Traffic Class and the SPI; `destinationWithFlowLabel`: destination address, ToS or Traffic Class and the Flow Label; `deeperInspection`: an inspection beyond these, predefined in the PGW-U; `multiplexedMedia`: with (S)RTP Multiplexed Media Identification Information.
* `otherFilterInSession`: the session has another SDF Filter. `bidirectionalFilter`: the SDF Filter is bidirectional. `convertedFromBps`: the bit rate comes in bits per second from another interface than GTPv2 and is converted. `correlatesQers`: the CP function correlates QERs of different sessions. `portRedirect`: the Redirect Address Type is Port.
* `mandatoryFeatureUnset`: a Features IE does not set a feature that this release makes mandatory. `cpBufferingWanted`: buffering in the CP function is wanted, for example for UEs that save power. `trafficMayBeRedirected`: the traffic that the UP function can support may be redirected. `compliesWithThisRelease`: the UP function complies with this release.
* `clearsTheDelay`: the CP function wants to cancel the Downlink Data Notification Delay set before. `drobuSet`, `sndemSet`, `qaurrSet`: the flag of this name is set. `removesAnFqCsid`: the CP function removes the FQ-CSID of a node type that it gave for the session.
* `noDelegationBits`: a UE IP Address with V6 or CHV6 in a PDI or Traffic Endpoint has IPv6D at 0. `ueIpInPdi`: the UE IP Address of a PDI is used to match packets. `zeroDelegationBits`, `zeroPrefixLength`: the IPv6 Prefix Delegation Bits, or the IPv6 Prefix Length, is 0. `chooseIpv4`, `chooseIpv6`: CHV4 or CHV6 is set. `ueIpOutsidePdi`: the UE IP Address is not in a PDI.
* `ciamWithoutAspoc`: the Measurement Information has CIAM for a URR without ASPOC.
* `bothGtpuFamilies`: the Outer Header Creation sets the bits of GTP-U over IPv4 and over IPv6. `peerGaveBothAddresses`: the GTP-U peer assigned an F-TEID with an IPv4 and an IPv6 address; `peerGaveOneFamily`: it assigned one with only one of them.
* `storedExtensionHeaders`, `storedMessageType`: extension headers, or a message type, were stored for the packet when the outer header was removed. `n6Tunnelling`: the outer header is for N6 traffic routing to a tunnel endpoint in the data network. `n19Indication`, `n6Indication`: the bit of this name is set. `lowLayerSsm`: the bit "Low Layer SSM and C-TEID" is set.
* `extensionHeadersToForward`: an incoming GTP-PDU has extension headers that are to be forwarded. `signallingToForward`: a GTP-U signalling message, such as an End Marker, is to be forwarded. `removesGtpuWhateverTheIp`: the CP function asks to remove GTP-U/UDP/IP whether it is IPv4 or IPv6. `vlanPop`, `vlanPopPop`: the Outer Header Removal Description is VLAN TAG POP, or VLAN TAGs POP-POP. `unknownRemovalValue`: the UP function does not know the value of the Outer Header Removal Description.
* `extensionHeadersNotForwarded`: extension headers of the incoming GTP-PDUs are not to be forwarded; `allExtensionHeadersStored`: all those to forward are to be stored. `forwardingTo4g`: the data are forwarded during a handover from 5GS to EPS, by a UPF that supports interworking. `httpHeaderEnrichment`: the Header Type is HTTP.
* For the values of the Outer Header Creation and Removal: `nonIpSgiTunnelling`, the packets are of a non-IP PDN connection with SGi tunnelling over UDP/IP, sent uplink by a PGW-U or received downlink by it; `ethernetSessionOverN6`, they are of an Ethernet PDU session, over N6; `n6RoutingGiven`, the SMF was given explicit N6 traffic routing information and the anchor UPF sends them uplink or receives them downlink over N6; `mbsDataOverN19mb`, they are MBS session data that the PSA UPF receives from the MB-UPF over N19mb.
* Added for 8.2.76 to 8.2.282. `fieldFlagged`, `fieldNotFlagged`: the flag that decides the use of a field is 1, or 0. `auriSet`: AURI is set.
  `ociTiedToNodeId`: the UP function gave Overload Control Information to tie to its Node ID. `ociInRejectedEstablishment`: it gave it in a Session Establishment Response with a rejection cause.
  `fromAnExcludedSource`: the packet comes from a source whose PRIUEAI, PRIN19I or PRIN6I flag is set: the PDU session of the UE, N19 or N6. `notFromAnExcludedSource`: it comes from none of them.
  `tciSet`, `pmfiSet`: the flag of this name is set. `mpquicProxyAsked`: CUDP, CIP or CETH is set. `ipv4v6MpquicUdpOrIp`: the PDU session is IPv4v6 and the session needs MPQUIC-UDP or MPQUIC-IP steering. `mpquicE`: it needs MPQUIC-E steering.
  `rateInKbps`: a data rate is written in kilobits per second. `rcsrSet`, `rcsrUnset`: RCSR is 1, or 0. `chooseTunnel`: CH of a Local Ingress Tunnel is set. `chooseMappedAddress`: CHV4 of a Mapped N6 IP Address is set.
  The other names ending in `Set`: the flag of this name is set (`dqfiSet`: DQFI; `iqfisnSet`, `edbmiSet`, `eml4sSet`, `pdusmSet`, `dbsmiSet`, `tnbmiSet`: the flags of the QER Indications; `ulpmiSet`, `dlpmiSet`, `n6jmiSet`: those of the Traffic Parameter Measurement Indication).
  `supiField`, `gpsiField`, `peiField`: the field of the User ID concerned. `imsiOrNaiInSupi`: the SMF received an IMSI or an NAI as SUPI. `msisdnReceived`: it received an MSISDN as SUPI or GPSI. `imeiInPei`: it received an IMEI as PEI.
  `twoDigitMnc`: the MNC has two digits. `poolFromExternalServer`: the CP function got the pool from an external server. `bridgeInfoAsked`: BII was set in the Create Bridge/Router Info.
  `ueWithoutPmfRtt`: the UE does not support PMF RTT measurements. `downlinkFar`, `uplinkFar`: the element is in a FAR for downlink, or uplink, traffic.
  `pduSetMarkingExtension`, `otherHeaderExtension`: the RTP header extension is the one for PDU Set marking, or another one. `roamingSplitWanted`: roaming and non-roaming traffic are to be told apart.
  `intpSet`, `intpUnset`, `conpSet`: INTP is 1, INTP is 0, CONP is 1. `withoutTsn`: IEEE TSN is not used. `dpidAnnounced`: the UPF announced DPID.
From: 29.244 8.1.2, 29.244 8.2.1, 29.244 8.2.2, 29.244 8.2.3, 29.244 8.2.5, 29.244 8.2.8, 29.244 8.2.10, 29.244 8.2.20, 29.244 8.2.24, 29.244 8.2.25, 29.244 8.2.28, 29.244 8.2.31, 29.244 8.2.43, 29.244 8.2.56, 29.244 8.2.62, 29.244 8.2.64, 29.244 8.2.67, 29.244 8.2.68
Differs: FiveG.Pfcp.Circumstance, the circumstances of the rules of a session; FiveG.Pfcp.ServiceCircumstance, those of the services of 5.20 to 5.31 -/
inductive ElementCircumstance where
  | unknownOctets
  | nullLength
  | elementsOutOfOrder
  | causeZero
  | partialPsucc
  | partialPapfd
  | noSpecificReason
  | unknownFseid
  | conditionalMissing
  | mandatoryIncorrect
  | unknownForwardingPolicy
  | incompatibleFteidOption
  | noAssociation
  | ruleNotApplied
  | congestion
  | noResources
  | ruleLacksResources
  | unsupportedRequest
  | systemError
  | otherSmfWanted
  | addressesOccupied
  | unknownPredefinedRule
  | unknownApplicationId
  | l2tpTunnelFailure
  | l2tpSessionFailure
  | tunnelAuthFailure
  | sessionAuthFailure
  | lnsUnreachable
  | l2tpTunnelReleased
  | l2tpSessionReleased
  | restorationResourceMissing
  | mbsRestorationResourceMissing
  | pfdSyntaxError
  | pfdSemanticError
  | pfdApplicationUnknown
  | indirectForwardingInSgw
  | httpRedirection
  | chooseSet
  | matchesAnInstanceAndTheRest
  | matchesNoInstance
  | allComponentsMatch
  | componentDiffers
  | differentQosForRtpAndRtcp
  | fiveTuplePattern
  | destinationWithSpi
  | destinationWithFlowLabel
  | deeperInspection
  | multiplexedMedia
  | otherFilterInSession
  | bidirectionalFilter
  | convertedFromBps
  | correlatesQers
  | portRedirect
  | mandatoryFeatureUnset
  | cpBufferingWanted
  | trafficMayBeRedirected
  | compliesWithThisRelease
  | clearsTheDelay
  | drobuSet
  | sndemSet
  | qaurrSet
  | removesAnFqCsid
  | noDelegationBits
  | ueIpInPdi
  | zeroDelegationBits
  | zeroPrefixLength
  | chooseIpv4
  | chooseIpv6
  | ueIpOutsidePdi
  | ciamWithoutAspoc
  | bothGtpuFamilies
  | peerGaveBothAddresses
  | peerGaveOneFamily
  | storedExtensionHeaders
  | storedMessageType
  | n6Tunnelling
  | n19Indication
  | n6Indication
  | lowLayerSsm
  | extensionHeadersToForward
  | signallingToForward
  | removesGtpuWhateverTheIp
  | vlanPop
  | vlanPopPop
  | unknownRemovalValue
  | extensionHeadersNotForwarded
  | allExtensionHeadersStored
  | forwardingTo4g
  | httpHeaderEnrichment
  | nonIpSgiTunnelling
  | ethernetSessionOverN6
  | n6RoutingGiven
  | mbsDataOverN19mb
  | fieldFlagged
  | fieldNotFlagged
  | auriSet
  | ociTiedToNodeId
  | ociInRejectedEstablishment
  | parpsSet
  | ppeSet
  | fromAnExcludedSource
  | notFromAnExcludedSource
  | dcaroniSet
  | epriSet
  | tciSet
  | pmfiSet
  | mpquicProxyAsked
  | ipv4v6MpquicUdpOrIp
  | mpquicE
  | rateInKbps
  | rcsrSet
  | rcsrUnset
  | reuiaSet
  | redsaSet
  | rensaSet
  | umn6rsSet
  | duplSet
  | pllssmSet
  | jmbssmSet
  | chooseTunnel
  | iqfisnSet
  | edbmiSet
  | eml4sSet
  | pdusmSet
  | dbsmiSet
  | tnbmiSet
  | ulpmiSet
  | dlpmiSet
  | n6jmiSet
  | dqfiSet
  | chooseMappedAddress
  | uelmSet
  | tlmipSet
  | supiField
  | gpsiField
  | peiField
  | imsiOrNaiInSupi
  | msisdnReceived
  | imeiInPei
  | twoDigitMnc
  | poolFromExternalServer
  | bridgeInfoAsked
  | ueWithoutPmfRtt
  | downlinkFar
  | uplinkFar
  | otherHeaderExtension
  | pduSetMarkingExtension
  | roamingSplitWanted
  | intpSet
  | conpSet
  | intpUnset
  | withoutTsn
  | dpidAnnounced
deriving DecidableEq
instance : Packs ElementCircumstance := packsIn [.unknownOctets, .nullLength, .elementsOutOfOrder, .causeZero, .partialPsucc, .partialPapfd, .noSpecificReason, .unknownFseid,
  .conditionalMissing, .mandatoryIncorrect, .unknownForwardingPolicy, .incompatibleFteidOption, .noAssociation, .ruleNotApplied, .congestion, .noResources, .ruleLacksResources,
  .unsupportedRequest, .systemError, .otherSmfWanted, .addressesOccupied, .unknownPredefinedRule, .unknownApplicationId, .l2tpTunnelFailure, .l2tpSessionFailure,
  .tunnelAuthFailure, .sessionAuthFailure, .lnsUnreachable, .l2tpTunnelReleased, .l2tpSessionReleased, .restorationResourceMissing, .mbsRestorationResourceMissing,
  .pfdSyntaxError, .pfdSemanticError, .pfdApplicationUnknown, .indirectForwardingInSgw, .httpRedirection, .chooseSet, .matchesAnInstanceAndTheRest, .matchesNoInstance,
  .allComponentsMatch, .componentDiffers, .differentQosForRtpAndRtcp, .fiveTuplePattern, .destinationWithSpi, .destinationWithFlowLabel, .deeperInspection, .multiplexedMedia,
  .otherFilterInSession, .bidirectionalFilter, .convertedFromBps, .correlatesQers, .portRedirect, .mandatoryFeatureUnset, .cpBufferingWanted, .trafficMayBeRedirected,
  .compliesWithThisRelease, .clearsTheDelay, .drobuSet, .sndemSet, .qaurrSet, .removesAnFqCsid, .noDelegationBits, .ueIpInPdi, .zeroDelegationBits, .zeroPrefixLength,
  .chooseIpv4, .chooseIpv6, .ueIpOutsidePdi, .ciamWithoutAspoc, .bothGtpuFamilies, .peerGaveBothAddresses, .peerGaveOneFamily, .storedExtensionHeaders,
  .storedMessageType, .n6Tunnelling, .n19Indication, .n6Indication, .lowLayerSsm, .extensionHeadersToForward, .signallingToForward, .removesGtpuWhateverTheIp, .vlanPop,
  .vlanPopPop, .unknownRemovalValue, .extensionHeadersNotForwarded, .allExtensionHeadersStored, .forwardingTo4g, .httpHeaderEnrichment, .nonIpSgiTunnelling, .ethernetSessionOverN6, .n6RoutingGiven, .mbsDataOverN19mb,
  .fieldFlagged, .fieldNotFlagged, .auriSet, .ociTiedToNodeId, .ociInRejectedEstablishment, .parpsSet, .ppeSet, .fromAnExcludedSource, .notFromAnExcludedSource, .dcaroniSet, .epriSet, .tciSet, .pmfiSet, .mpquicProxyAsked, .ipv4v6MpquicUdpOrIp, .mpquicE, .rateInKbps, .rcsrSet, .rcsrUnset, .reuiaSet, .redsaSet, .rensaSet, .umn6rsSet, .duplSet, .pllssmSet, .jmbssmSet, .chooseTunnel, .iqfisnSet, .edbmiSet, .eml4sSet, .pdusmSet, .dbsmiSet, .tnbmiSet, .ulpmiSet, .dlpmiSet, .n6jmiSet, .dqfiSet, .chooseMappedAddress, .uelmSet, .tlmipSet, .supiField, .gpsiField, .peiField, .imsiOrNaiInSupi, .msisdnReceived, .imeiInPei, .twoDigitMnc, .poolFromExternalServer, .bridgeInfoAsked, .ueWithoutPmfRtt, .downlinkFar, .uplinkFar, .otherHeaderExtension, .pduSetMarkingExtension, .roamingSplitWanted, .intpSet, .conpSet, .intpUnset, .withoutTsn, .dpidAnnounced] .unknownOctets

/-- A protocol above layer 2 between a CP function and a UP function.
From: 29.244 4.1 -/
inductive StackLayer where
  | pfcp
  | gtpu
  | udp
  | tcp
  | sctp
  | ip
  | other
deriving DecidableEq
instance : Packs StackLayer := packsIn [.pfcp, .gtpu, .udp, .tcp, .sctp, .ip, .other] .pfcp

/-- The protocols of a packet that goes from a CP function to a UP function or back. `on`: the reference point. `userPlane`: it carries user data; otherwise it is of the control plane. `layers`: the protocols above layer 2, the highest first; the layers below are in the two other fields. `ethernet`: layer 2 is Ethernet. `otherLayer2`: the operator chose another technology for layer 2.
From: 29.244 4.1, 29.244 4.2.1, 29.244 4.4 -/
structure StackUsed where
  on : Interface := .n4
  userPlane : Bool := false
  layers : List StackLayer
  ethernet : Bool := true
  otherLayer2 : Bool := false
deriving DecidableEq
instance : Packs StackUsed where
  pack x := join [pack x.on, pack x.userPlane, pack x.layers, pack x.ethernet, pack x.otherLayer2]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4⟩

/-- An IP address with a UDP port.
From: 29.244 4.2.2, 29.244 4.3.2 -/
structure Endpoint where
  address : Octets
  port : Nat
deriving DecidableEq
instance : Packs Endpoint where
  pack x := join [pack x.address, pack x.port]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1⟩

/-- The addresses and ports of a PFCP message that a node sends. `source`, `target`: those of the message. `own`, `peer`: the IP addresses of the sender and of the entity to which it writes. `ports`: the UDP ports that the sender has allocated.
`answers`: for a Response, the source and then the target of the Request that it answers; `[]` for a Request. `expectedAt`: for a Request about a session that exists, the IP address at which the peer said that it expects it, or the one of the entity that has taken its place; `none` for the others.
From: 29.244 4.2.2, 29.244 4.2.3, 29.244 4.3.2, 29.244 4.3.3 -/
structure MessageCarried where
  source : Endpoint
  target : Endpoint
  own : List Octets
  peer : List Octets
  ports : List Nat := []
  answers : List Endpoint := []
  expectedAt : Option Octets := none
deriving DecidableEq
instance : Packs MessageCarried where
  pack x := join [pack x.source, pack x.target, pack x.own, pack x.peer, pack x.ports, pack x.answers, pack x.expectedAt]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2, part l 3, part l 4, part l 5, part l 6⟩

/-- What the presence of an element means for a receiver.
From: 29.244 7.2.3.2
Differs: FiveG.Pfcp.Need, which is what a table of the node related messages asks of a sender; FiveG.Ngap.Presence, the presence in the tables of NGAP -/
inductive Presence where
  | mandatory
  | conditional
  | conditionalOptional
  | optional
deriving DecidableEq
instance : Packs Presence := packsIn [.mandatory, .conditional, .conditionalOptional, .optional] .mandatory

/-- What can happen in a node that speaks PFCP, and what it notes about the messages that it sends and receives. The header of this file says what each act changes.
From: none, it gathers what clauses 5 to 7 of 29.244 say of a CP function and a UP function -/
inductive PfcpAct where
  /-- What the node is. -/
  | configured (c : PfcpConfig)
  /-- The node starts again, at this time in seconds, written as in a Recovery Time Stamp. -/
  | restarted (startTime : Nat)
  /-- The node has had all the time that it needs for what came before. -/
  | settled
  /-- An association with `peer` exists since before the course. `nodeId`: the content of the Node ID that the peer gave. `mine`, `theirs`: the contents of the Features IEs that this node and the peer sent, `[]` when there was none. -/
  | associated (peer : String) (nodeId : Octets) (mine : Octets) (theirs : Octets)
  /-- Something is true, or not, in the node when it puts its messages together. -/
  | fact (f : Fact) (b : Bool)
  /-- A PFCP session exists in the node, as `s` says. -/
  | sessionSet (s : SessionFacts)
  /-- The PFCP session no longer exists in the node. -/
  | sessionGone (id : Nat)
  /-- The value that the node finds now: its load, the reduction of traffic that it wants, or the share of its UE IP addresses that are occupied. -/
  | computes (c : Control) (percent : Nat)
  /-- What calculating and sending this information costs. `significantLoad`: it adds significant load to the node or to its peers. `severeImpact`: it severely impacts the resources of the node. -/
  | calculationCosts (c : Control) (significantLoad : Bool) (severeImpact : Bool)
  /-- Whether the signalling traffic offered to the node exceeds its capacity. -/
  | overloadIs (o : Overload)
  /-- The PFDs provisioned in this UP function, all of them, one entry for each Application ID. -/
  | holdsPfds (l : List PfdSet)
  /-- The PFDs that this CP function is about to provision: for each Application ID, the full set. -/
  | wantsPfds (l : List PfdSet)
  /-- The node has done all that the last request received asks for, or could not. -/
  | handled (success : Bool)
  /-- Why the node sent its last message. -/
  | sentFor (p : Purpose)
  /-- Whether the last message sent exists only to carry this information. -/
  | sentOnlyToCarry (c : Control) (b : Bool)
  /-- Whether the elements of this type in the last message sent say what the specification wants there, and say it truly. -/
  | elementTrue (type : Nat) (b : Bool)
  /-- When the information of the last message sent was generated, as an unsigned integer. The node writes it because it takes its sequence numbers from the time. -/
  | generatedAt (c : Control) (time : Nat)
  /-- A parameter that a later version adds to this information, critical or not for the receiver. `knownSupported`: the node knows that the receiver supports it. `b`: the node includes it. -/
  | includesParameter (c : Control) (critical : Bool) (knownSupported : Bool) (b : Bool)
  /-- The content of the control information that the node holds for its peer, now that it has dealt with the last message received. -/
  | holdsInformation (c : Control) (content : Octets)
  /-- Whether the node takes the information of the last message received as different from what it had. -/
  | takesAsChanged (c : Control) (b : Bool)
  /-- Whether the node discards the information of the last message received and goes on with the reduction in force. -/
  | discards (c : Control) (b : Bool)
  /-- What the node associates the information of the last message received with. -/
  | linksTo (c : Control) (s : Scope)
  /-- The IE types of the parameters that the node takes into account, together, when it uses the information of the last message received. -/
  | usesParameters (c : Control) (types : List Nat)
  /-- Whether the node was able to act on the information of the last message received. -/
  | actsOn (c : Control) (b : Bool)
  /-- Whether the node, after the last response received, considers done what it had asked for: the PFDs are provisioned, the report is delivered. -/
  | believesDone (b : Bool)
  /-- Whether the CP function goes on as clause 5.42 says, after the last response received. -/
  | treatsAsPartial (b : Bool)
  /-- The contents of the IEs of this type that the node holds for its peer: all of them, in order. -/
  | holdsElement (peer : String) (type : Nat) (contents : List Octets)
  /-- The content of the Node ID under which the node stores its association with `peer`. -/
  | storesIdentifier (peer : String) (nodeId : Octets)
  /-- Whether the node considers that its association with `peer` is set up, and still holds what belongs to it. -/
  | associationHeld (peer : String) (b : Bool)
  /-- Whether the UPF does, for the last peer that asked, what the control information of this IE type is for: 203 clock drift reporting, 238 QoS monitoring of GTP-U paths, 355 N6 delay measurements. -/
  | measures (type : Nat) (b : Bool)
  /-- Whether the node supports this. -/
  | supports (c : Capability) (b : Bool)
  /-- Whether the node considers the information of `peer` as valid now: for `overload`, that the overload condition that it signalled still holds. -/
  | relies (c : Control) (peer : String) (b : Bool)
  /-- Over some time in which one reduction was in force: how many requests the node would have sent to `peer`, and how many of them it did not send. -/
  | reduces (peer : String) (would : Nat) (notSent : Nat)
  /-- A message that message throttling holds back. -/
  | throttles (x : ThrottledMessage)
  /-- Whether the node throttles by the algorithm Loss. -/
  | throttlesWithLoss (b : Bool)
  /-- Whether the node starts to mitigate an overload because of this information, received from a peer. -/
  | mitigatesFor (c : Control) (b : Bool)
  /-- Whether the overloaded node adjusts periodically the reduction that it asks for. -/
  | adjustsReduction (periodically : Bool)
  /-- Whether overload control, in this node, leaves room for a preferential treatment of this traffic. -/
  | spares (t : Traffic) (b : Bool)
  /-- From what the node derives the relative priority of a message. -/
  | derivesPriority (s : PrioritySource)
  /-- The Message Priority values that the node determines for two messages, each with its traffic. -/
  | ranks (t : Traffic) (priority : Nat) (t' : Traffic) (priority' : Nat)
  /-- For a message that affects several bearers: the ARP priority levels of the bearers, and the one from which the node determines the priority. 1 is the highest. -/
  | ranksByBearer (arps : List Nat) (used : Nat)
  /-- The node, overloaded, treats incoming messages by priority, on this basis. -/
  | prioritizes (b : IncomingBasis)
  /-- The priority under which the node treats the last message received, and its default priority. -/
  | appliesPriority (priority : Nat) (default : Nat)
  /-- Whether the message priority is supported in the same way by all CP functions and UP functions of the network to which this node belongs. -/
  | supportsPriority (everywhere : Bool)
  /-- The way in which the node chooses the messages that carry this information. -/
  | includesWhen (c : Control) (w : InclusionWay)
  /-- Whether new or updated information reached the CP functions that it is meant for with a delay that keeps it useful. -/
  | propagates (c : Control) (inTime : Bool)
  /-- The value changed a little. `useful`: advertising it brings the receiver a useful improvement. `b`: the node advertises it. -/
  | advertisesVariation (c : Control) (useful : Bool) (b : Bool)
  /-- The value changed by more than a small variation. `b`: the node considers this reason enough to advertise it. -/
  | enoughVariation (c : Control) (typicalConditions : Bool) (b : Bool)
  /-- Whether the PFDs provisioned by one CP function apply to a session controlled by a CP function, the same or another. -/
  | appliesPfds (provisionedBy : String) (controlledBy : String) (b : Bool)
  /-- A PFD that detected the traffic of an application of a session was removed or modified. `startReported`: the start of the application had been reported. `stops`: the application or its instance stops because of that, or can no longer be detected. -/
  | stopsDetecting (startReported : Bool) (stops : Bool)
  /-- Whether the node reports the stop of the application to the CP function. -/
  | reportsStop (b : Bool)
  /-- Whether it is possible to accept the last request received in part. -/
  | couldAcceptPart (b : Bool)
  /-- Whether the node retrieved an IP address of `peer` before it sends it an Association Setup Request. -/
  | looksUp (peer : String) (b : Bool)
  /-- How the CP function determines whether a UP function supports Sxa, Sxb, Sxc or combined Sxa and Sxb. -/
  | learnsInterfaces (w : LearningWay)
  /-- The sessions with `peer` that the node still has, now that it has dealt with the last message. Write it before the `sessionGone` of the others. -/
  | sessionsHeld (peer : String) (ids : List Nat)
  /-- The Graceful Release Period that the UP function gave to `peer`, or its configurable timer after the URSS flag, expires. -/
  | releaseExpires (peer : String)
  /-- Whether the UP function then releases the association locally, as if the PFCP Association Release Request had been received. -/
  | releasesLocally (peer : String) (b : Bool)
  /-- The IP address to which the UP function sends a PFCP Session Report Request for this session. -/
  | reportsTo (session : Nat) (address : Octets)
  /-- The rules that the node holds for the PFCP session of the last request received or, for a CP function, of its last accepted request, now that it has dealt with it: each as the IE that would create it. `none`: it has no such session. -/
  | holdsRules (rules : Option (List Octets))
  /-- The rules that the CP function wants the PFCP session of its next PFCP Session Modification Request to have after it, written in the same way. -/
  | wantsRules (rules : List Octets)
  /-- The first rule of the last request that the node could not store or apply: its Rule ID Type and its Rule ID (8.2.80). -/
  | couldNotApply (kind id : Nat)
  /-- Whether the node did this. -/
  | did (d : Deed) (b : Bool)
  /-- What the CP function wants with these PDRs, by PDR ID, of its last PFCP Session Establishment or Modification Request; one act for each bearer, PDU session or E-RAB. -/
  | provisionsFor (x : Provision) (pdrs : List Nat)
  /-- The CP function sets up a tunnel for user plane data. -/
  | setsTunnel (x : TunnelSet)
  /-- The node forwards a user plane packet. -/
  | forwards (x : ForwardedPacket)
  /-- The node recognizes to what something belongs. -/
  | identifies (x : FteidIdentification)
  /-- Which function constructs End Marker packets by the configuration of the network, and which does. -/
  | endMarkersBuiltBy (configured builder : Side)
  /-- The CP function sends an End Marker packet that it constructed. -/
  | sendsEndMarker (x : BuiltEndMarker)
  /-- The CP function establishes a PFCP session to forward End Marker packets through a UP function. `existing`: it has one there already. `tied`: this one is tied to a PDN connection or a PDU session. -/
  | setsMarkerSession (existing tied : Bool)
  /-- What becomes of something that the UP function had allocated. -/
  | frees (x : AllocationFreed)
  /-- The UP function has this to report for the PFCP session with this CP SEID. `content`: what the report has to have: of an Error Indication Report, the remote F-TEID; otherwise the content of the element of the report, `[]` when it does not matter. -/
  | mustReport (r : ReportReason) (seid : Nat) (content : Octets)
  /-- The UP function needs to delete this PFCP session. -/
  | endsSession (id : Nat)
  /-- The UP function tells for how long no user plane packet came for the session with this UP SEID, or, with a URR ID other than 0, for the PDRs associated with this URR. -/
  | idleFor (seid urr seconds : Nat)
  /-- The IP addresses of `peer` that the node found when it looked it up. -/
  | finds (peer : String) (addresses : List Octets)
  /-- The IP address to which the node sent its last message. -/
  | sendsTo (address : Octets)
  /-- The UP function detects that the user plane path to this remote GTP-U peer has failed, or has recovered. `peer`: the IP address. -/
  | pathChanges (recovered : Bool) (peer : Octets)
  /-- The PGW-C receives a Suspend Notification for the PDN connection of the session that it modifies next, or, with `false`, a request to resume it, which nothing forbids. -/
  | suspends (b : Bool)
  /-- What the CP function has to delete after the Error Indication Report that it received. -/
  | losesBearer (l : BearerLoss)
  /-- All the UE IP addresses and prefixes that the node has assigned to the PDR or Traffic Endpoint of its next message, 4 octets for IPv4 and 16 for IPv6. -/
  | hasAssigned (addresses : List Octets)
  /-- The IPv6 prefix that the last request sent is to provision or to ask for. -/
  | wantsPrefix (x : PrefixPlan)
  /-- Which function allocates the UE IP addresses by the configuration of the network, and which one the CP function chooses. -/
  | allocatorIs (configured used : Side)
  /-- The entities that control one IP address pool: SMF or PGW-C, UPF or PGW-U, external servers. -/
  | poolHas (controllers : List String)
  /-- The SMF deals with an IP address leased for its SMF set. -/
  | leases (x : AddressLease)
  /-- The configured threshold: beyond this ratio of occupied UE IP addresses, the UP function reports their usage. -/
  | usageThreshold (percent : Nat)
  /-- The CP function received a request to start collecting UE level measurements of these types, with this time period, for the session of its next request; or, with `[]`, a request to stop. -/
  | wantsMeasurements (types : List Nat) (seconds : Nat)
  /-- The Measurement Types that the UPF supports, and those of the UE level measurements that it performs now for the PFCP session of the last request received. -/
  | measuresUe (supported performed : List Nat)
  /-- The names of the pre-defined PDRs, and groups of them, that are configured in the UP function. -/
  | knowsPredefined (names : List Octets)
  /-- The UP function compares a packet with the framed routes of a PDR. -/
  | matchesRoutes (x : PacketMatch)
  /-- The UP function compares a packet with a PDR that has pre-defined PDRs. -/
  | matchesPredefined (x : PredefinedMatch)
  /-- The UP function applies rules to the packets of a pre-defined PDR. -/
  | appliesPredefined (x : PredefinedUse)
  /-- Whether the F-SEIDs of the PFCP session deleted last are released. -/
  | releasesSeid (b : Bool)
  /-- Whether the SMF inserts, or removes, this in a PDU session with its last request. -/
  | changesClassifier (x : Splitter) (insert : Bool) (b : Bool)
  /-- Whether downlink data is forwarded directly, or indirectly, during a handover between 5GS and EPS. -/
  | handsOver (direct indirect : Bool)
  /-- How the CP function finds the packet inspection capabilities of the UPF that sent the last message. -/
  | learnsInspection (w : InspectionLearning)
  /-- Whether the UPF supports one or more packet inspection capabilities. -/
  | inspects (b : Bool)
  /-- The slice specific inactivity timer of the PDU session whose session the SMF modifies next is updated to this. -/
  | sliceTimerIs (seconds : Nat)
  /-- The function had the occasion for `d`, and did it or not. `known`: all the circumstances that hold, of those that `Circumstance` has for this deed. -/
  | handles (d : RuleDeed) (known : List Circumstance) (done : Bool)
  /-- What the CP function wants to obtain with the last request that it sent for a PFCP session. -/
  | wants (g : RuleGoal) (ids : List Nat) (value : Octets)
  /-- To what the PFCP session of the last request corresponds, in EPC or in 5GC. -/
  | sessionStandsFor (epc : Bool) (x : SessionMeaning)
  /-- The UP function looks for the PDR of a packet. -/
  | looksUpPdr (x : PacketLookup)
  /-- The UP function compares a packet with a PDR. -/
  | comparesPacket (x : PacketCompared)
  /-- The UP function applies a FAR to a packet. -/
  | treatsPacket (x : PacketTreated)
  /-- Whether two PFCP sessions of the CP function overlap. -/
  | comparesSessions (x : SessionsCompared)
  /-- The CP function gives a QER Correlation ID. -/
  | correlatesQers (x : QerCorrelation)
  /-- How the CP function wrote a packet filter of its last request. -/
  | writesFilter (x : FilterWritten)
  /-- How the UP function applies a packet filter. -/
  | usesFilter (x : FilterUsed)
  /-- The UP function compares traffic with PFDs. -/
  | looksForApplication (x : ApplicationLookup)
  /-- The usage of a URR reaches a threshold or a quota. -/
  | reachesLimit (x : LimitReached)
  /-- What the UP function does with packets without quota. -/
  | handlesWithoutQuota (x : QuotaHandled)
  /-- How much time the UP function has metered. -/
  | metersTime (x : TimeMetered)
  /-- What becomes of a threshold at the monitoring time. -/
  | movesThreshold (x : ThresholdMoved)
  /-- How many usage reports the UP function has sent for a URR. -/
  | limitsReports (x : ReportsLimited)
  /-- What the UP function has for a URR just after a usage report. -/
  | goesOnAfterReport (x : AfterReport)
  /-- A new threshold or quota comes while the UP function measures. -/
  | takesLimit (x : NewLimit)
  /-- Whether the UP function generates a usage report for a URR. -/
  | findsUsage (x : UsageOccasion)
  /-- The UP function has sent all the usage reports that did not fit in its response. -/
  | sentRemaining (x : RemainingReports)
  /-- The UP function calculates the usage of a Credit Pool. -/
  | countsPool (x : PoolCounted)
  /-- The CP function resumes a measurement with its last request. -/
  | resumesUrr (x : UrrResumed)
  /-- The CP function gives a limit for a Credit Pool. -/
  | givesPoolQuota (x : PoolQuota)
  /-- A downlink packet comes that is buffered, or discarded. -/
  | seesArrival (x : DownlinkArrival)
  /-- The UP function reports a downlink packet after a delay. -/
  | delaysNotification (x : NotificationDelayed)
  /-- The UP function applies gating control to a packet. -/
  | usesGate (x : GateUsed)
  /-- The UP function enforces a bit rate. -/
  | usesRate (x : RateUsed)
  /-- The CP function gives precedences to the PDRs of PCC rules. -/
  | mapsPrecedences (x : PrecedencesMapped)
  /-- The CP function creates URRs for its keys. -/
  | measuresKeys (x : KeysMeasured)
  /-- The UP function reports the start or stop of an application. -/
  | reportsApplication (x : ApplicationReport)
  /-- Whether a PDR is active. -/
  | statusOfPdr (x : PdrStatus)
  /-- The UP function counts a packet against a packet rate. -/
  | limitsPacket (x : PacketLimited)
  /-- The UP function handles a packet by the Packet Rate Status or the Packet Rate. -/
  | usesRateStatus (x : RateStatusUsed)
  /-- The UPF compares a downlink Ethernet packet with an Ethernet PDU Session Information. -/
  | comparesSessionTraffic (x : SessionTraffic)
  /-- The UPF compares a VLAN tag with the one of a filter. -/
  | comparesTag (x : TagCompared)
  /-- The UPF checks the outer VLAN tag of a packet. -/
  | checksTag (x : TagAllowed)
  /-- How many usage reports do not fit in the response to the last request. -/
  | leavesReports (n : Nat)
  /-- The function had the occasion for `d`, and did it or not. `known`: all the circumstances that hold, of those that `ServiceCircumstance` has for this deed. -/
  | serves (d : ServiceDeed) (known : List ServiceCircumstance) (done : Bool)
  /-- What the function wants to obtain, or to tell, with the last message that it sent. If it sent none for it, say this when the message should have come: the last one is then judged, and does not do it. -/
  | pursues (a : ServiceAim) (ids : List Nat) (value : Octets)
  /-- The multipath proxy of the UPF stores a session entry. -/
  | storesProxyEntry (x : ProxyEntry)
  /-- An SMF of a set assigns a CP F-SEID. -/
  | assignsFseid (x : FseidAssigned)
  /-- The UPF turns to another PFCP entity. -/
  | choosesAlternative (x : AlternativeChosen)
  /-- The UPF duplicates a downlink packet for redundant transmission. -/
  | makesARedundantCopy (x : RedundantCopy)
  /-- The UPF sends a downlink packet to monitor a delay. -/
  | sendsAMonitoringPacket (x : MonitoringPacket)
  /-- The UPF computes the packet delay of a GTP-U path. -/
  | computesAPathDelay (x : PathDelay)
  /-- The UPF adds the delay of a GTP-U path for an uplink packet. -/
  | addsAPathDelay (x : TransportDelay)
  /-- What the node did with an information element, in these circumstances: `done` says whether it did it. -/
  | treatsElement (d : ElementDeed) (known : List ElementCircumstance) (done : Bool)
  /-- Of the elements of this type in the message that the node has just sent, it says whether this fact was so. -/
  | meant (type : Nat) (fact : String) (yes : Bool)
  /-- The node took the value `written` of this field, in an element of this type that it received, as if it were `taken`. -/
  | takesValue (type : Nat) (field : String) (written : Nat) (taken : Nat)
  /-- A UPF has changed the instances that it holds, as a message says. -/
  | updatesInstances (x : InstanceUpdate)
  /-- The node has written this value in a field of a message, with these octets, the first one sent first. -/
  | writesField (value : Nat) (written : Octets)
  /-- The node takes the presence of an element inside a grouped one: `outer`, `inner`: what the tables say for the group and for the element; `taken`: what it is for the node. -/
  | takesPresence (outer : Presence) (inner : Presence) (taken : Presence)
  /-- A case that a condition of the tables of the session related messages speaks of is true, or not, for the node when it puts its next messages together: `what` names it in the words of `SessionTables*.lean`. -/
  | circumstance (what : String) (b : Bool)
  /-- A packet between the node and its peer is carried by these protocols. -/
  | usesStack (x : StackUsed)
  /-- The node sends a PFCP message from and to these addresses and ports. -/
  | sendsBetween (x : MessageCarried)
  /-- The node has selected the IP address at which it expects the next requests of a PFCP session. `changes`: the session exists and had another one, `told`: the address that the node gave to its peer, in a message of the procedure that establishes the session or that modifies it; `none` when it gave none. -/
  | selectsItsAddress (changes : Bool) (address : Octets) (told : Option Octets)
deriving DecidableEq

instance : Said PfcpAct where
  words
    | .configured .. => "PFCP is configured"
    | .restarted .. => "PFCP restarts"
    | .settled => "PFCP has had its time"
    | .associated .. => "PFCP has an association"
    | .fact .. => "PFCP is in this case"
    | .sessionSet .. => "PFCP has a session"
    | .sessionGone .. => "PFCP has deleted a session"
    | .computes .. => "PFCP computes a percentage"
    | .calculationCosts .. => "PFCP spends on control information"
    | .overloadIs .. => "PFCP is in this state of overload"
    | .holdsPfds .. => "PFCP holds these PFDs"
    | .wantsPfds .. => "PFCP wants these PFDs"
    | .handled .. => "PFCP has dealt with the request"
    | .sentFor .. => "PFCP sent the message for this"
    | .sentOnlyToCarry .. => "PFCP sent the message only for this"
    | .elementTrue .. => "PFCP wrote what the element is for"
    | .generatedAt .. => "PFCP generated the information then"
    | .includesParameter .. => "PFCP has a new parameter for the information"
    | .holdsInformation .. => "PFCP holds this information"
    | .takesAsChanged .. => "PFCP compares the information"
    | .discards .. => "PFCP discards the information"
    | .linksTo .. => "PFCP links the information to this"
    | .usesParameters .. => "PFCP uses these parameters"
    | .actsOn .. => "PFCP can act on the information"
    | .believesDone .. => "PFCP takes the request as done"
    | .treatsAsPartial .. => "PFCP goes on as after a partial success"
    | .holdsElement .. => "PFCP holds these elements"
    | .storesIdentifier .. => "PFCP identifies the association"
    | .associationHeld .. => "PFCP considers an association"
    | .measures .. => "PFCP measures"
    | .supports .. => "PFCP supports"
    | .relies .. => "PFCP relies on the information"
    | .reduces .. => "PFCP has reduced its requests"
    | .throttles .. => "PFCP throttles a message"
    | .throttlesWithLoss .. => "PFCP throttles by the Loss algorithm"
    | .mitigatesFor .. => "PFCP mitigates an overload"
    | .adjustsReduction .. => "PFCP adjusts the reduction"
    | .spares .. => "PFCP treats traffic with preference"
    | .derivesPriority .. => "PFCP derives a priority"
    | .ranks .. => "PFCP ranks two messages"
    | .ranksByBearer .. => "PFCP ranks by a bearer"
    | .prioritizes .. => "PFCP prioritizes incoming messages"
    | .appliesPriority .. => "PFCP applies a priority"
    | .supportsPriority .. => "PFCP supports the message priority"
    | .includesWhen .. => "PFCP includes the information this way"
    | .propagates .. => "PFCP has propagated new information"
    | .advertisesVariation .. => "PFCP advertises a variation"
    | .enoughVariation .. => "PFCP considers a larger variation"
    | .appliesPfds .. => "PFCP applies PFDs to a session"
    | .stopsDetecting .. => "PFCP has lost a PFD in use"
    | .reportsStop .. => "PFCP reports the application stop"
    | .couldAcceptPart .. => "PFCP could accept a part"
    | .looksUp .. => "PFCP looks up a peer"
    | .learnsInterfaces .. => "PFCP learns the reference points"
    | .sessionsHeld .. => "PFCP has these sessions left"
    | .releaseExpires .. => "PFCP waited for the release"
    | .releasesLocally .. => "PFCP releases by itself"
    | .reportsTo .. => "PFCP sends a session report"
    | .holdsRules .. => "PFCP holds these rules"
    | .wantsRules .. => "PFCP wants these rules"
    | .couldNotApply .. => "PFCP could not apply a rule"
    | .did .. => "PFCP did this"
    | .provisionsFor .. => "PFCP gives rules for this"
    | .setsTunnel .. => "PFCP sets up a tunnel"
    | .forwards .. => "PFCP forwards user data"
    | .identifies .. => "PFCP identifies by an F-TEID"
    | .endMarkersBuiltBy .. => "PFCP builds End Markers here"
    | .sendsEndMarker .. => "PFCP sends an End Marker"
    | .setsMarkerSession .. => "PFCP sets up a session for End Markers"
    | .frees .. => "PFCP frees what it allocated"
    | .mustReport .. => "PFCP has something to report"
    | .endsSession .. => "PFCP ends a session by itself"
    | .idleFor .. => "PFCP sees no packet"
    | .finds .. => "PFCP found these addresses"
    | .sendsTo .. => "PFCP sent it to this address"
    | .pathChanges .. => "PFCP sees a path change"
    | .suspends .. => "PFCP is asked to suspend"
    | .losesBearer .. => "PFCP finds what is lost"
    | .hasAssigned .. => "PFCP has assigned addresses"
    | .wantsPrefix .. => "PFCP wants a prefix"
    | .allocatorIs .. => "PFCP chooses who allocates"
    | .poolHas .. => "PFCP sees who controls a pool"
    | .leases .. => "PFCP deals with a lease"
    | .usageThreshold .. => "PFCP has a usage threshold"
    | .wantsMeasurements .. => "PFCP is asked for measurements"
    | .measuresUe .. => "PFCP measures for a UE"
    | .knowsPredefined .. => "PFCP has pre-defined rules"
    | .matchesRoutes .. => "PFCP compares a packet with framed routes"
    | .matchesPredefined .. => "PFCP compares a packet with pre-defined rules"
    | .appliesPredefined .. => "PFCP applies pre-defined rules"
    | .releasesSeid .. => "PFCP releases an F-SEID"
    | .changesClassifier .. => "PFCP changes an Uplink Classifier"
    | .handsOver .. => "PFCP forwards during a handover"
    | .learnsInspection .. => "PFCP learns packet inspection"
    | .inspects .. => "PFCP inspects packets"
    | .sliceTimerIs .. => "PFCP has a new inactivity timer"
    | .handles .. => "PFCP handles rules this way"
    | .wants .. => "PFCP wants this from its rules"
    | .sessionStandsFor .. => "PFCP set up a session for this"
    | .looksUpPdr .. => "PFCP looks up a PDR"
    | .comparesPacket .. => "PFCP compares a packet with a PDR"
    | .treatsPacket .. => "PFCP treats a packet"
    | .comparesSessions .. => "PFCP has two sessions"
    | .correlatesQers .. => "PFCP correlates QERs"
    | .writesFilter .. => "PFCP writes a packet filter"
    | .usesFilter .. => "PFCP uses a packet filter"
    | .looksForApplication .. => "PFCP looks for an application"
    | .reachesLimit .. => "PFCP reaches a limit"
    | .handlesWithoutQuota .. => "PFCP has no quota left"
    | .metersTime .. => "PFCP meters time"
    | .movesThreshold .. => "PFCP passes a monitoring time"
    | .limitsReports .. => "PFCP limits its usage reports"
    | .goesOnAfterReport .. => "PFCP goes on after a usage report"
    | .takesLimit .. => "PFCP takes a new limit"
    | .findsUsage .. => "PFCP finds a reason to report usage"
    | .sentRemaining .. => "PFCP sent the remaining usage reports"
    | .updatesInstances .. => "PFCP updates its instances"
    | .writesField .. => "PFCP writes a field"
    | .takesPresence .. => "PFCP takes a presence"
    | .circumstance .. => "PFCP is in this circumstance"
    | .countsPool .. => "PFCP counts a credit pool"
    | .resumesUrr .. => "PFCP resumes a measurement"
    | .givesPoolQuota .. => "PFCP gives a pool quota"
    | .seesArrival .. => "PFCP sees downlink data"
    | .delaysNotification .. => "PFCP delays a notification"
    | .usesGate .. => "PFCP applies a gate"
    | .usesRate .. => "PFCP enforces a bit rate"
    | .mapsPrecedences .. => "PFCP maps precedences"
    | .measuresKeys .. => "PFCP measures by key"
    | .reportsApplication .. => "PFCP reports an application"
    | .statusOfPdr .. => "PFCP has a PDR with this status"
    | .limitsPacket .. => "PFCP limits the packet rate"
    | .usesRateStatus .. => "PFCP uses a packet rate status"
    | .comparesSessionTraffic .. => "PFCP compares an Ethernet packet"
    | .comparesTag .. => "PFCP compares a VLAN tag"
    | .checksTag .. => "PFCP checks an allowed tag"
    | .leavesReports .. => "PFCP has more usage reports than fit"
    | .serves .. => "PFCP serves this way"
    | .pursues .. => "PFCP pursues this with its message"
    | .storesProxyEntry .. => "PFCP stores a proxy entry"
    | .assignsFseid .. => "PFCP assigns an F-SEID in a set"
    | .choosesAlternative .. => "PFCP chooses another entity"
    | .makesARedundantCopy .. => "PFCP makes a redundant copy"
    | .sendsAMonitoringPacket .. => "PFCP sends a monitoring packet"
    | .computesAPathDelay .. => "PFCP computes a path delay"
    | .addsAPathDelay .. => "PFCP adds a path delay"
    | .treatsElement .. => "PFCP treats an element this way"
    | .meant .. => "PFCP meant this by an element"
    | .takesValue .. => "PFCP takes a value of an element as another"
    | .usesStack .. => "PFCP is carried by these protocols"
    | .sendsBetween .. => "PFCP sends between these addresses"
    | .selectsItsAddress .. => "PFCP selects its address for a session"
  data
    | .configured c => join [pack c]
    | .restarted startTime => join [pack startTime]
    | .settled => []
    | .associated peer nodeId mine theirs => join [pack peer, pack nodeId, pack mine, pack theirs]
    | .fact f b => join [pack f, pack b]
    | .sessionSet s => join [pack s]
    | .sessionGone id => join [pack id]
    | .computes c percent => join [pack c, pack percent]
    | .calculationCosts c significantLoad severeImpact => join [pack c, pack significantLoad, pack severeImpact]
    | .overloadIs o => join [pack o]
    | .holdsPfds l => join [pack l]
    | .wantsPfds l => join [pack l]
    | .handled success => join [pack success]
    | .sentFor p => join [pack p]
    | .sentOnlyToCarry c b => join [pack c, pack b]
    | .elementTrue type b => join [pack type, pack b]
    | .generatedAt c time => join [pack c, pack time]
    | .includesParameter c critical knownSupported b => join [pack c, pack critical, pack knownSupported, pack b]
    | .holdsInformation c content => join [pack c, pack content]
    | .takesAsChanged c b => join [pack c, pack b]
    | .discards c b => join [pack c, pack b]
    | .linksTo c s => join [pack c, pack s]
    | .usesParameters c types => join [pack c, pack types]
    | .actsOn c b => join [pack c, pack b]
    | .believesDone b => join [pack b]
    | .treatsAsPartial b => join [pack b]
    | .holdsElement peer type contents => join [pack peer, pack type, pack contents]
    | .storesIdentifier peer nodeId => join [pack peer, pack nodeId]
    | .associationHeld peer b => join [pack peer, pack b]
    | .measures type b => join [pack type, pack b]
    | .supports c b => join [pack c, pack b]
    | .relies c peer b => join [pack c, pack peer, pack b]
    | .reduces peer would notSent => join [pack peer, pack would, pack notSent]
    | .throttles x => join [pack x]
    | .throttlesWithLoss b => join [pack b]
    | .mitigatesFor c b => join [pack c, pack b]
    | .adjustsReduction periodically => join [pack periodically]
    | .spares t b => join [pack t, pack b]
    | .derivesPriority s => join [pack s]
    | .ranks t priority t' priority' => join [pack t, pack priority, pack t', pack priority']
    | .ranksByBearer arps used => join [pack arps, pack used]
    | .prioritizes b => join [pack b]
    | .appliesPriority priority default => join [pack priority, pack default]
    | .supportsPriority everywhere => join [pack everywhere]
    | .includesWhen c w => join [pack c, pack w]
    | .propagates c inTime => join [pack c, pack inTime]
    | .advertisesVariation c useful b => join [pack c, pack useful, pack b]
    | .enoughVariation c typicalConditions b => join [pack c, pack typicalConditions, pack b]
    | .appliesPfds provisionedBy controlledBy b => join [pack provisionedBy, pack controlledBy, pack b]
    | .stopsDetecting startReported stops => join [pack startReported, pack stops]
    | .reportsStop b => join [pack b]
    | .couldAcceptPart b => join [pack b]
    | .looksUp peer b => join [pack peer, pack b]
    | .learnsInterfaces w => join [pack w]
    | .sessionsHeld peer ids => join [pack peer, pack ids]
    | .releaseExpires peer => join [pack peer]
    | .releasesLocally peer b => join [pack peer, pack b]
    | .reportsTo session address => join [pack session, pack address]
    | .holdsRules rules => join [pack rules]
    | .wantsRules rules => join [pack rules]
    | .couldNotApply kind id => join [pack kind, pack id]
    | .did d b => join [pack d, pack b]
    | .provisionsFor x pdrs => join [pack x, pack pdrs]
    | .setsTunnel x => join [pack x]
    | .forwards x => join [pack x]
    | .identifies x => join [pack x]
    | .endMarkersBuiltBy configured builder => join [pack configured, pack builder]
    | .sendsEndMarker x => join [pack x]
    | .setsMarkerSession existing tied => join [pack existing, pack tied]
    | .frees x => join [pack x]
    | .mustReport r seid content => join [pack r, pack seid, pack content]
    | .endsSession id => join [pack id]
    | .idleFor seid urr seconds => join [pack seid, pack urr, pack seconds]
    | .finds peer addresses => join [pack peer, pack addresses]
    | .sendsTo address => join [pack address]
    | .pathChanges recovered peer => join [pack recovered, pack peer]
    | .suspends b => join [pack b]
    | .losesBearer l => join [pack l]
    | .hasAssigned addresses => join [pack addresses]
    | .wantsPrefix x => join [pack x]
    | .allocatorIs configured used => join [pack configured, pack used]
    | .poolHas controllers => join [pack controllers]
    | .leases x => join [pack x]
    | .usageThreshold percent => join [pack percent]
    | .wantsMeasurements types seconds => join [pack types, pack seconds]
    | .measuresUe supported performed => join [pack supported, pack performed]
    | .knowsPredefined names => join [pack names]
    | .matchesRoutes x => join [pack x]
    | .matchesPredefined x => join [pack x]
    | .appliesPredefined x => join [pack x]
    | .releasesSeid b => join [pack b]
    | .changesClassifier x insert b => join [pack x, pack insert, pack b]
    | .handsOver direct indirect => join [pack direct, pack indirect]
    | .learnsInspection w => join [pack w]
    | .inspects b => join [pack b]
    | .sliceTimerIs seconds => join [pack seconds]
    | .handles d known done => join [pack d, pack known, pack done]
    | .wants g ids value => join [pack g, pack ids, pack value]
    | .sessionStandsFor epc x => join [pack epc, pack x]
    | .looksUpPdr x => join [pack x]
    | .comparesPacket x => join [pack x]
    | .treatsPacket x => join [pack x]
    | .comparesSessions x => join [pack x]
    | .correlatesQers x => join [pack x]
    | .writesFilter x => join [pack x]
    | .usesFilter x => join [pack x]
    | .looksForApplication x => join [pack x]
    | .reachesLimit x => join [pack x]
    | .handlesWithoutQuota x => join [pack x]
    | .metersTime x => join [pack x]
    | .movesThreshold x => join [pack x]
    | .limitsReports x => join [pack x]
    | .goesOnAfterReport x => join [pack x]
    | .takesLimit x => join [pack x]
    | .findsUsage x => join [pack x]
    | .sentRemaining x => join [pack x]
    | .updatesInstances x => join [pack x]
    | .writesField a b => join [pack a, pack b]
    | .takesPresence a b c => join [pack a, pack b, pack c]
    | .circumstance w b => join [pack w, pack b]
    | .countsPool x => join [pack x]
    | .resumesUrr x => join [pack x]
    | .givesPoolQuota x => join [pack x]
    | .seesArrival x => join [pack x]
    | .delaysNotification x => join [pack x]
    | .usesGate x => join [pack x]
    | .usesRate x => join [pack x]
    | .mapsPrecedences x => join [pack x]
    | .measuresKeys x => join [pack x]
    | .reportsApplication x => join [pack x]
    | .statusOfPdr x => join [pack x]
    | .limitsPacket x => join [pack x]
    | .usesRateStatus x => join [pack x]
    | .comparesSessionTraffic x => join [pack x]
    | .comparesTag x => join [pack x]
    | .checksTag x => join [pack x]
    | .leavesReports n => join [pack n]
    | .serves d known done => join [pack d, pack known, pack done]
    | .pursues a ids value => join [pack a, pack ids, pack value]
    | .storesProxyEntry x => join [pack x]
    | .assignsFseid x => join [pack x]
    | .choosesAlternative x => join [pack x]
    | .makesARedundantCopy x => join [pack x]
    | .sendsAMonitoringPacket x => join [pack x]
    | .computesAPathDelay x => join [pack x]
    | .addsAPathDelay x => join [pack x]
    | .treatsElement d k b => join [pack d, pack k, pack b]
    | .meant t f b => join [pack t, pack f, pack b]
    | .takesValue t f w v => join [pack t, pack f, pack w, pack v]
    | .usesStack x => join [pack x]
    | .sendsBetween x => join [pack x]
    | .selectsItsAddress c a told => join [pack c, pack a, pack told]
  ofWords w o :=
    let l := partsOf o
    match w with
    | "PFCP is configured" => some (.configured (part l 0))
    | "PFCP restarts" => some (.restarted (part l 0))
    | "PFCP has had its time" => some .settled
    | "PFCP has an association" => some (.associated (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP is in this case" => some (.fact (part l 0) (part l 1))
    | "PFCP has a session" => some (.sessionSet (part l 0))
    | "PFCP has deleted a session" => some (.sessionGone (part l 0))
    | "PFCP computes a percentage" => some (.computes (part l 0) (part l 1))
    | "PFCP spends on control information" => some (.calculationCosts (part l 0) (part l 1) (part l 2))
    | "PFCP is in this state of overload" => some (.overloadIs (part l 0))
    | "PFCP holds these PFDs" => some (.holdsPfds (part l 0))
    | "PFCP wants these PFDs" => some (.wantsPfds (part l 0))
    | "PFCP has dealt with the request" => some (.handled (part l 0))
    | "PFCP sent the message for this" => some (.sentFor (part l 0))
    | "PFCP sent the message only for this" => some (.sentOnlyToCarry (part l 0) (part l 1))
    | "PFCP wrote what the element is for" => some (.elementTrue (part l 0) (part l 1))
    | "PFCP generated the information then" => some (.generatedAt (part l 0) (part l 1))
    | "PFCP has a new parameter for the information" => some (.includesParameter (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP holds this information" => some (.holdsInformation (part l 0) (part l 1))
    | "PFCP compares the information" => some (.takesAsChanged (part l 0) (part l 1))
    | "PFCP discards the information" => some (.discards (part l 0) (part l 1))
    | "PFCP links the information to this" => some (.linksTo (part l 0) (part l 1))
    | "PFCP uses these parameters" => some (.usesParameters (part l 0) (part l 1))
    | "PFCP can act on the information" => some (.actsOn (part l 0) (part l 1))
    | "PFCP takes the request as done" => some (.believesDone (part l 0))
    | "PFCP goes on as after a partial success" => some (.treatsAsPartial (part l 0))
    | "PFCP holds these elements" => some (.holdsElement (part l 0) (part l 1) (part l 2))
    | "PFCP identifies the association" => some (.storesIdentifier (part l 0) (part l 1))
    | "PFCP considers an association" => some (.associationHeld (part l 0) (part l 1))
    | "PFCP measures" => some (.measures (part l 0) (part l 1))
    | "PFCP supports" => some (.supports (part l 0) (part l 1))
    | "PFCP relies on the information" => some (.relies (part l 0) (part l 1) (part l 2))
    | "PFCP has reduced its requests" => some (.reduces (part l 0) (part l 1) (part l 2))
    | "PFCP throttles a message" => some (.throttles (part l 0))
    | "PFCP throttles by the Loss algorithm" => some (.throttlesWithLoss (part l 0))
    | "PFCP mitigates an overload" => some (.mitigatesFor (part l 0) (part l 1))
    | "PFCP adjusts the reduction" => some (.adjustsReduction (part l 0))
    | "PFCP treats traffic with preference" => some (.spares (part l 0) (part l 1))
    | "PFCP derives a priority" => some (.derivesPriority (part l 0))
    | "PFCP ranks two messages" => some (.ranks (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP ranks by a bearer" => some (.ranksByBearer (part l 0) (part l 1))
    | "PFCP prioritizes incoming messages" => some (.prioritizes (part l 0))
    | "PFCP applies a priority" => some (.appliesPriority (part l 0) (part l 1))
    | "PFCP supports the message priority" => some (.supportsPriority (part l 0))
    | "PFCP includes the information this way" => some (.includesWhen (part l 0) (part l 1))
    | "PFCP has propagated new information" => some (.propagates (part l 0) (part l 1))
    | "PFCP advertises a variation" => some (.advertisesVariation (part l 0) (part l 1) (part l 2))
    | "PFCP considers a larger variation" => some (.enoughVariation (part l 0) (part l 1) (part l 2))
    | "PFCP applies PFDs to a session" => some (.appliesPfds (part l 0) (part l 1) (part l 2))
    | "PFCP has lost a PFD in use" => some (.stopsDetecting (part l 0) (part l 1))
    | "PFCP reports the application stop" => some (.reportsStop (part l 0))
    | "PFCP could accept a part" => some (.couldAcceptPart (part l 0))
    | "PFCP looks up a peer" => some (.looksUp (part l 0) (part l 1))
    | "PFCP learns the reference points" => some (.learnsInterfaces (part l 0))
    | "PFCP has these sessions left" => some (.sessionsHeld (part l 0) (part l 1))
    | "PFCP waited for the release" => some (.releaseExpires (part l 0))
    | "PFCP releases by itself" => some (.releasesLocally (part l 0) (part l 1))
    | "PFCP sends a session report" => some (.reportsTo (part l 0) (part l 1))
    | "PFCP holds these rules" => some (.holdsRules (part l 0))
    | "PFCP wants these rules" => some (.wantsRules (part l 0))
    | "PFCP could not apply a rule" => some (.couldNotApply (part l 0) (part l 1))
    | "PFCP did this" => some (.did (part l 0) (part l 1))
    | "PFCP gives rules for this" => some (.provisionsFor (part l 0) (part l 1))
    | "PFCP sets up a tunnel" => some (.setsTunnel (part l 0))
    | "PFCP forwards user data" => some (.forwards (part l 0))
    | "PFCP identifies by an F-TEID" => some (.identifies (part l 0))
    | "PFCP builds End Markers here" => some (.endMarkersBuiltBy (part l 0) (part l 1))
    | "PFCP sends an End Marker" => some (.sendsEndMarker (part l 0))
    | "PFCP sets up a session for End Markers" => some (.setsMarkerSession (part l 0) (part l 1))
    | "PFCP frees what it allocated" => some (.frees (part l 0))
    | "PFCP has something to report" => some (.mustReport (part l 0) (part l 1) (part l 2))
    | "PFCP ends a session by itself" => some (.endsSession (part l 0))
    | "PFCP sees no packet" => some (.idleFor (part l 0) (part l 1) (part l 2))
    | "PFCP found these addresses" => some (.finds (part l 0) (part l 1))
    | "PFCP sent it to this address" => some (.sendsTo (part l 0))
    | "PFCP sees a path change" => some (.pathChanges (part l 0) (part l 1))
    | "PFCP is asked to suspend" => some (.suspends (part l 0))
    | "PFCP finds what is lost" => some (.losesBearer (part l 0))
    | "PFCP has assigned addresses" => some (.hasAssigned (part l 0))
    | "PFCP wants a prefix" => some (.wantsPrefix (part l 0))
    | "PFCP chooses who allocates" => some (.allocatorIs (part l 0) (part l 1))
    | "PFCP sees who controls a pool" => some (.poolHas (part l 0))
    | "PFCP deals with a lease" => some (.leases (part l 0))
    | "PFCP has a usage threshold" => some (.usageThreshold (part l 0))
    | "PFCP is asked for measurements" => some (.wantsMeasurements (part l 0) (part l 1))
    | "PFCP measures for a UE" => some (.measuresUe (part l 0) (part l 1))
    | "PFCP has pre-defined rules" => some (.knowsPredefined (part l 0))
    | "PFCP compares a packet with framed routes" => some (.matchesRoutes (part l 0))
    | "PFCP compares a packet with pre-defined rules" => some (.matchesPredefined (part l 0))
    | "PFCP applies pre-defined rules" => some (.appliesPredefined (part l 0))
    | "PFCP releases an F-SEID" => some (.releasesSeid (part l 0))
    | "PFCP changes an Uplink Classifier" => some (.changesClassifier (part l 0) (part l 1) (part l 2))
    | "PFCP forwards during a handover" => some (.handsOver (part l 0) (part l 1))
    | "PFCP learns packet inspection" => some (.learnsInspection (part l 0))
    | "PFCP inspects packets" => some (.inspects (part l 0))
    | "PFCP has a new inactivity timer" => some (.sliceTimerIs (part l 0))
    | "PFCP handles rules this way" => some (.handles (part l 0) (part l 1) (part l 2))
    | "PFCP wants this from its rules" => some (.wants (part l 0) (part l 1) (part l 2))
    | "PFCP set up a session for this" => some (.sessionStandsFor (part l 0) (part l 1))
    | "PFCP looks up a PDR" => some (.looksUpPdr (part l 0))
    | "PFCP compares a packet with a PDR" => some (.comparesPacket (part l 0))
    | "PFCP treats a packet" => some (.treatsPacket (part l 0))
    | "PFCP has two sessions" => some (.comparesSessions (part l 0))
    | "PFCP correlates QERs" => some (.correlatesQers (part l 0))
    | "PFCP writes a packet filter" => some (.writesFilter (part l 0))
    | "PFCP uses a packet filter" => some (.usesFilter (part l 0))
    | "PFCP looks for an application" => some (.looksForApplication (part l 0))
    | "PFCP reaches a limit" => some (.reachesLimit (part l 0))
    | "PFCP has no quota left" => some (.handlesWithoutQuota (part l 0))
    | "PFCP meters time" => some (.metersTime (part l 0))
    | "PFCP passes a monitoring time" => some (.movesThreshold (part l 0))
    | "PFCP limits its usage reports" => some (.limitsReports (part l 0))
    | "PFCP goes on after a usage report" => some (.goesOnAfterReport (part l 0))
    | "PFCP takes a new limit" => some (.takesLimit (part l 0))
    | "PFCP finds a reason to report usage" => some (.findsUsage (part l 0))
    | "PFCP sent the remaining usage reports" => some (.sentRemaining (part l 0))
    | "PFCP updates its instances" => some (.updatesInstances (part l 0))
    | "PFCP writes a field" => some (.writesField (part l 0) (part l 1))
    | "PFCP takes a presence" => some (.takesPresence (part l 0) (part l 1) (part l 2))
    | "PFCP is in this circumstance" => some (.circumstance (part l 0) (part l 1))
    | "PFCP counts a credit pool" => some (.countsPool (part l 0))
    | "PFCP resumes a measurement" => some (.resumesUrr (part l 0))
    | "PFCP gives a pool quota" => some (.givesPoolQuota (part l 0))
    | "PFCP sees downlink data" => some (.seesArrival (part l 0))
    | "PFCP delays a notification" => some (.delaysNotification (part l 0))
    | "PFCP applies a gate" => some (.usesGate (part l 0))
    | "PFCP enforces a bit rate" => some (.usesRate (part l 0))
    | "PFCP maps precedences" => some (.mapsPrecedences (part l 0))
    | "PFCP measures by key" => some (.measuresKeys (part l 0))
    | "PFCP reports an application" => some (.reportsApplication (part l 0))
    | "PFCP has a PDR with this status" => some (.statusOfPdr (part l 0))
    | "PFCP limits the packet rate" => some (.limitsPacket (part l 0))
    | "PFCP uses a packet rate status" => some (.usesRateStatus (part l 0))
    | "PFCP compares an Ethernet packet" => some (.comparesSessionTraffic (part l 0))
    | "PFCP compares a VLAN tag" => some (.comparesTag (part l 0))
    | "PFCP checks an allowed tag" => some (.checksTag (part l 0))
    | "PFCP has more usage reports than fit" => some (.leavesReports (part l 0))
    | "PFCP serves this way" => some (.serves (part l 0) (part l 1) (part l 2))
    | "PFCP pursues this with its message" => some (.pursues (part l 0) (part l 1) (part l 2))
    | "PFCP stores a proxy entry" => some (.storesProxyEntry (part l 0))
    | "PFCP assigns an F-SEID in a set" => some (.assignsFseid (part l 0))
    | "PFCP chooses another entity" => some (.choosesAlternative (part l 0))
    | "PFCP makes a redundant copy" => some (.makesARedundantCopy (part l 0))
    | "PFCP sends a monitoring packet" => some (.sendsAMonitoringPacket (part l 0))
    | "PFCP computes a path delay" => some (.computesAPathDelay (part l 0))
    | "PFCP adds a path delay" => some (.addsAPathDelay (part l 0))
    | "PFCP treats an element this way" => some (.treatsElement (part l 0) (part l 1) (part l 2))
    | "PFCP meant this by an element" => some (.meant (part l 0) (part l 1) (part l 2))
    | "PFCP takes a value of an element as another" => some (.takesValue (part l 0) (part l 1) (part l 2) (part l 3))
    | "PFCP is carried by these protocols" => some (.usesStack (part l 0))
    | "PFCP sends between these addresses" => some (.sendsBetween (part l 0))
    | "PFCP selects its address for a session" => some (.selectsItsAddress (part l 0) (part l 1) (part l 2))
    | _ => none

/-! ## Writing messages -/

/-- An information element: type and length in two octets each, then the content. -/
def ie (type : Nat) (content : Octets) : Octets := octets 2 type ++ octets 2 content.length ++ content
/-- A grouped information element, from the elements in it. -/
def group (type : Nat) (elements : List Octets) : Octets := ie type elements.flatten
/-- A node related message of version 1 with these elements. -/
def nodeMessage (kind : MessageKind) (sequence : Nat) (elements : List Octets) : Message := compose 0x20 kind.value.toUInt8 none (octets 3 sequence) 0 elements.flatten
/-- A session related message of version 1. `seid`: the SEID of its header. -/
def sessionMessage (kind : MessageKind) (seid sequence : Nat) (elements : List Octets) : Message := compose 0x21 kind.value.toUInt8 (some (octets 8 seid)) (octets 3 sequence) 0 elements.flatten
/-- The event that `message` goes from one node to another. The time is in microseconds. -/
def passes (number time : Nat) (source target : String) (message : Message) : Event := .packet ⟨number, time, "pfcp", source, target, message.octets, none⟩

/-- The act that an event says, with the node, if it is of this vocabulary. -/
def PfcpAct.ofEvent : Event → Option (String × PfcpAct)
  | .inside _ _ node what data => (_root_.FiveG.Gtpu.Said.ofWords what data).map (node, ·)
  | .packet _ => none

end FiveG.Pfcp
