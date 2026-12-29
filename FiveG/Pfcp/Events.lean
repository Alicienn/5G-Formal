import FiveG.Gtpu.Events
import FiveG.Pfcp.Seid

/-! What can happen to the nodes that speak PFCP (29.244), CP functions and UP functions, and how to write it down.
The rules of the node related procedures (6.2, 7.4) and of the PFCP sessions (5.3 to 5.21, 6.3) read their situations from this vocabulary. The rules of the header (`Header.lean`, `Seid.lean`) read only the messages.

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
* **What decides a message is written before it**: `fact`, `computes`, `overloadIs`, `wantsPfds`, `looksUp`, `finds`, `handled`, `couldAcceptPart`, `couldNotApply`, `wantsRules`, `hasAssigned`, `suspends`, `losesBearer`, `wantsMeasurements`, `sliceTimerIs`, `mustReport`, `pathChanges`, `endsSession`.
* **What a node says of a message that it sent is written after it**, before its next message: `sentFor`, `sentOnlyToCarry`, `elementTrue`, `generatedAt`, `includesParameter`, `provisionsFor`, `wantsPrefix`, `sendsTo`, `changesClassifier`.
* **What a node does with a message that it received is written after it**, before the next message that it receives: `handled`, `holdsInformation`, `takesAsChanged`, `discards`, `linksTo`, `usesParameters`, `actsOn`, `believesDone`, `treatsAsPartial`, `holdsElement`, `storesIdentifier`, `sessionsHeld`, `associationHeld`, `measures`, `appliesPriority`, `holdsRules`, `did`, `measuresUe`, `learnsInspection`. `holdsRules` comes after the response, since this says what was accepted. `holdsPfds` is also the result of a PFD Management Request when it comes after `handled`.
* **Say `settled` when the node has had all the time that it needs**: a request that it did not answer, a report or a release that it owes and did not send, will not come any more. Without it, an answer is missed only when this node sends something else more than ten seconds after the request, or when a minute has passed.

## What the nodes remember, and what changes it

* `configured`: the first one makes the node known. A later one replaces the whole configuration and nothing else.
* `restarted`: replaces the start time of the configuration. The node forgets its sessions, its PFDs and what it computed, and may start its control sequence numbers again; its associations are gone. The facts and the configuration stay. What its peers remember stays too.
* `associated`: the association exists from now on, with these features announced on both sides. It replaces what an earlier one with the same peer said. No session is deleted.
* `fact f b`: replaces what was said of the same `f`, until the next one.
* `sessionSet s`: one more session, or, if the node has one with this `id`, `s` replaces all that was said of it, also what `s` leaves by default. `sessionGone id`: it is no longer there.
* `computes c n`: replaces the last value for the same `c`. `overloadIs`: replaces the last state. `holdsPfds l`, `wantsPfds l`: replace the whole list.
* `handled`, `couldAcceptPart`, `couldNotApply`: hold for the last request received, and are forgotten when the next message comes.
* `wantsRules`, `suspends`, `losesBearer`, `sliceTimerIs`: hold until the next PFCP Session Modification Request of the node, `losesBearer` also until its next Session Deletion Request, `wantsMeasurements` until its next Session Establishment or Modification Request; `hasAssigned` until its next message. Each replaces the last one that waits.
* `finds`, `usageThreshold`, `knowsPredefined`: replace what was said before, for the same peer in the case of `finds`.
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
* **A Session Report Request** marks the session of its CP SEID as reported; a **Session Deletion Request**, the one of its UP SEID as asked for deletion. No other session message changes the list of the sessions of a node: `sessionSet` and `sessionGone` tell it.
* **The rules of a session** are remembered apart, for the UP function and the UP SEID, from the messages alone. An Establishment Response with the cause "success" starts them with what its request creates. A Modification Response with this cause changes them as its request says: Create adds, Remove takes away the rule and what refers to it, Update replaces the IEs that it has, and takes away those that it has with a null length; the rest stays. After a partial acceptance they are unknown. An accepted Deletion Response ends them, and so does an accepted answer to a Session Report Request with PSDBU. A rejection changes nothing. `sessionSet` with `rules` in a UP function replaces them; without `rules`, it leaves them.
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
From: 29.244 5.3.2, 29.244 5.5.1, 29.244 5.15, 29.244 5.15A.1, 29.244 5.16, 29.244 5.18.1, 29.244 5.19, 29.244 5.21.1, 29.244 5.21.3.2, 29.244 6.2.3.1, 29.244 6.2.4.1, 29.244 6.2.5.1, 29.244 6.2.6.1 -/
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
deriving DecidableEq
instance : Packs Capability := packsIn [.loadControl, .overloadControl, .loadSequenceNumber, .loadMetric, .overloadSequenceNumber, .reductionMetric, .periodOfValidity, .lossAlgorithm, .pfdManagement, .setupByCp, .setupByUp, .endMarkersByUp, .fteidByUp, .addressesByCp, .addressesByUp, .enhancedRelease, .predefinedPdrs, .addressUsageReporting, .trace, .ueMeasurements, .framedRouting] .loadControl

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
