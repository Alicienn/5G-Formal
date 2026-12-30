import FiveG.UserPlane.Writing

/-! The selection of the CP and UP functions in EPC (29.244 annex B), PFCP over N16a for an I-SMF that offloads traffic (29.244 annex D), and the data link layer of 38.414.

Every act of this vocabulary is told with `annexSays`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). The values that a node writes are told with `annexWrites` (`Writing.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What a node does to select a CP or UP function, or for the traffic that a UPF of the I-SMF offloads (29.244 annexes B and D), and with which data link protocol (38.414 4).
* `usesDataLinkProtocol`: the node uses this data link protocol under NG-U
* `selectsAsWithoutSplit`: the SGW-C or PGW-C is selected by the principles of 29.303 for an SGW or PGW
* `selectsSecondSgwC`: a second SGW-C is selected for a user that has one
* `alignsServiceAreas`: the service area of the SGW-C corresponds to that of its SGW-Us
* `meshesWithRadio`: every SGW-U of the service area is connected with all the eNBs of its TAs and all the RNCs or BSCs of its RAs
* `loadCountsBothPlanes`: the dynamic load reported takes into account the operating status of the resources of the CP function and of its UP functions
* `declaresDedicated`: the SGW-C or PGW-C is declared in the DNS as dedicated to these mapped UE usage types
* `provisionsCommonUsageTypes`: the DNS has for the CP function all the mapped UE usage types that it and its UP functions both support
* `canSelectForNr`: the MME or SGSN is able to select an SGW-C and a PGW-C optimized for NR, as 29.303 says
* `combinesNrGateways`: the SGW-C and the PGW-C optimized for NR are one combined function
* `selectsItsUpFunction`: the SGW-C, PGW-C or TDF-C selects the SGW-U, PGW-U or TDF-U itself
* `takesOtherSgwUForOtherPdn`: the SGW-C selects another SGW-U for another PDN connection of the same user
* `canWeighSgwU`: the SGW-C is able to consider for the selection the location of the SGW-U and of the user, the capabilities of the SGW-U and those required, the mapped UE usage type, the dynamic load, the relative static capacity, and the flags that ask for an SGW-U optimized for NR
* `canWeighPgwU`: the PGW-C is able to consider for the selection the APN requested, the location of the PGW-U and of the user, the capabilities of the PGW-U and those required, the mapped UE usage type, the dynamic load, the relative static capacity, a PDN connection that exists for the same UE and APN, and the flags that ask for a PGW-U optimized for NR
* `listsSgwUByLocation`: the SGW-C takes the location of the user into account for its list of candidate SGW-Us
* `listsPgwUByApn`: the PGW-C takes the APN requested into account for its list of candidate PGW-Us
* `selectsCapableUpFunction`: the CP function takes a candidate that supports all the capabilities required for the session, as the PFCP Association Setup told them
* `selectsIncapableUpFunction`: the CP function selects this candidate
* `keepsThePgwU`: the PGW-C selects the same PGW-U for the new PDN connection
* `selectsPgwUForAddress`: the PGW-C selects a PGW-U that can support the IP address or prefix requested
* `canSelectCombinedUp`: the combined SGW-C/PGW-C is able to select a combined SGW-U/PGW-U, for all the PDN connections of the UE
* `selectsBestCouple`: the combined SGW-C/PGW-C selects, for the APN requested, the best couple of SGW-U and PGW-U among all the couples of candidates
* `selectsPartsAlone`: the combined SGW-C/PGW-C selects the SGW-U and the PGW-U independently of each other
* `canSelectTdfU`: the TDF-C is able to select the TDF-U as 23.214 5.12.5 says
* `supportsDnsSelection`: the CP function selects the UP function with the DNS
* `capacityInDns`: the DNS has the relative static capacity of the SGW-U and PGW-U
* `usesCanonicalNodeId`: the Node ID of the SGW-U or PGW-U is a canonical node name
* `fetchesSgwUFromDns`: the SGW-C retrieves the candidate SGW-Us from the DNS with the location of the user, as 29.303 says
* `fetchesPgwUFromDns`: the PGW-C retrieves the candidate PGW-Us from the DNS with the APN requested, as 29.303 says
* `triesCollocatedSgwU`: the SGW-C tries to select an SGW-U collocated with the PGW-U
* `prefersCollocation`: the PGW-C prefers first a PGW-U collocated with the SGW-U, then the pair whose canonical node names have the most labels in common
* `givesSgwUNodeId`: the SGW-C gives the PGW-C the Node ID of the SGW-U
* `exchangesSessionMessages`: the SMF and the I-SMF exchange PFCP session related messages, for the N4 information of the SMF and the usage reports of the I-SMF
* `supportsAllSessionMessages`: all the PFCP session related messages of 29.244 7.5 are supported over N16a
* `appliesSessionRequirements`: the requirements of 29.244 for PFCP session related procedures and messages are applied to N16a, where annex D says nothing else
* `showsUpfLayout`: the I-SMF lets the SMF see whether one UPF is both the UL CL and PSA2
* `assumesTwoUpfs`: the node treats the UL CL and PSA2 as separate UPFs over N16a, with separate messages for each
* `translatesForUpfs`: the I-SMF translates the N4 information of the SMF into N4 rules for the UL CL and PSA2
* `mergesForOneUpf`: the I-SMF merges the N4 information received for the UL CL and for PSA2
* `exchangesOffloadRules`: the N4 information over N16a has the rules for the traffic offloaded by PSA2
* `exchangesOtherRules`: the N4 information over N16a has rules for the traffic that goes by PSA1
* `makesPsa1Rules`: the I-SMF makes by itself the N4 rules for the traffic between the AN and PSA1, and sends them to the UL CL with those that come from the SMF
* `sendsNodeMessage`: the node sends a PFCP node related message over N16a
* `givesLoadOrOverload`: the node gives PFCP load or overload control information over N16a
* `forwardsDataOverN16a`: the node uses the data forwarding procedures of 29.244 5.3 over N16a
* `sendsInBinaryPart`: the PFCP session related message is in a binary body part of an HTTP multipart message of Nsmf_PDUSession
* `saysWhichUpf`: the JSON body part says whether the message is about the UL CL or about PSA2
* `establishesWithNewUpfs`: the I-SMF establishes PFCP sessions with the new UPFs that it selected, the UL CL, PSA2 or both
* `ulClUplinkRules`: the I-SMF creates in the UL CL at least a UL PDR for the traffic from the AN and a UL FAR that forwards it to PSA1
* `ulClDownlinkRules`: the I-SMF creates in the UL CL a DL PDR for the traffic from PSA1 and a DL FAR that forwards it to the AN
* `psa2UplinkRules`: the I-SMF creates in PSA2 at least a UL PDR for the traffic from the UL CL and a UL FAR that forwards it to the DN
* `psa2DownlinkRules`: the I-SMF creates in PSA2 a DL PDR for the traffic from the DN and a DL FAR that forwards it to the UL CL
* `asksForBothUpfs`: the SMF sends the I-SMF two PFCP Session Establishment Requests, one for the UL CL and one for PSA2
* `givesUplinkEndpoint`: the request has one Create Traffic Endpoint IE for the uplink, with just a Traffic Endpoint ID
* `givesDownlinkEndpoint`: the request has one Create Traffic Endpoint IE for the downlink, with a Traffic Endpoint ID and, for PSA2, any other information that defines the N6 endpoint
* `givesUplinkPdr`: the request has at least one UL PDR with the Source Interface Access, the uplink Traffic Endpoint, any other detection information needed for the UL CL, and the IDs of the FAR, URR and QER that apply
* `givesDownlinkPdr`: the request has at least one DL PDR with the Source Interface Core, the downlink Traffic Endpoint, any other detection information needed for PSA2, and the IDs of the FAR, URR and QER that apply
* `givesUplinkFar`: the request has one UL FAR that forwards or drops the traffic, with the Destination Interface Core
* `givesDownlinkFar`: the request has one DL FAR that forwards or drops the traffic, with the Destination Interface Access
* `givesQersAndUrrs`: the request has the QERs and URRs that apply
* `namesAnchorInFar`: the UL FAR for the UL CL has the Data Network Access Identifier of the local anchor to which the traffic goes
* `mapsEndpoints`: the I-SMF maps the traffic endpoints that the SMF asks for to those that it created in the UL CL and in PSA2
* `updatesAnchorEndpoint`: the I-SMF updates the downlink traffic endpoint in PSA2
* `addsHeaderRemoval`: the I-SMF adds the Outer Header Removal IE to the UL PDR of the UL CL
* `addsHeaderCreation`: the I-SMF adds to the DL traffic of the UL CL an Outer Header Creation IE for a GTP-U header with the F-TEID of the 5G-AN
* `addsNetworkInstance`: the I-SMF adds a Network Instance IE there
* `addsN9Information`: the I-SMF puts the N9 protocol information in the UL FAR of the UL CL and the DL FAR of PSA2
* `findsAnchorByDnai`: the I-SMF finds the local anchor for the uplink traffic by the Data Network Access Identifier in the UL FAR
* `overwritesApplyAction`: the I-SMF overwrites the Apply Action of the DL FAR of the SMF by the state of the user plane connection of the PDU session
* `answersForBothUpfs`: the I-SMF returns two PFCP Session Establishment Responses, for the UL CL and for PSA2
* `passesNodeIdAndSeid`: the I-SMF sets the Node ID and the UP F-SEID of the responses to those that the UL CL and PSA2 gave
* `deletesForBothUpfs`: the SMF sends the I-SMF two PFCP Session Deletion Requests, for the UL CL and for the local anchor
* `answersDeletions`: the I-SMF returns a PFCP Session Deletion Response for each, with the usage reports if there are any
* `establishesForNewDnai`: the SMF sends the I-SMF a PFCP Session Establishment Request for the new DNAI
* `deletesForOldDnai`: the SMF sends the I-SMF a PFCP Session Deletion Request for the old DNAI
* `modifiesUlCl`: the SMF sends the I-SMF a PFCP Session Modification Request for the UL CL
* `answersEachChange`: the I-SMF returns the PFCP Session Establishment and Deletion Responses, and the Modification Response if there was such a request
* `asksForUsage`: the SMF asks the I-SMF to report the usage of the traffic
* `reportsUsage`: the I-SMF reports the usage in PFCP Session Report Requests, Session Modification Responses and Session Deletion Responses
* `sendsUpdatedRules`: the SMF sends a PFCP Session Modification Request with updated rules for the UL CL or for PSA2
* `answersModification`: the I-SMF returns a PFCP Session Modification Response
* `deletesInUpfsFirst`: the I-SMF deletes the PFCP sessions of the UL CL and the local anchor before it sends the Release Request to the SMF, to get their usage reports
* `reportsInRelease`: the Release Request has one PFCP Session Report Request for the UL CL, for the local anchor or for each, as there is usage to report
* `answersInRelease`: the Release Response of the SMF has the PFCP Session Report Responses
* `updatesBeforeRelease`: the I-SMF sends one or more Update Requests to the SMF before the Release Request
* `takesSessionsAsDeleted`: the SMF considers that the PFCP sessions between the I-SMF and the UL CL and the local anchor are deleted
* `reportsInUpdate`: the Update Request has one PFCP Session Report Request for the UL CL, for the local anchor or for each, as there is usage to report
* `answersInUpdate`: the Update Response of the SMF has the PFCP Session Report Responses
* `deletesInUpdate`: the Update Request of the SMF that triggers the release has two PFCP Session Deletion Requests, for the UL CL and for the local anchor
* `answersDeletionInUpdate`: the Update Response of the I-SMF has the PFCP Session Deletion Responses, with the usage reports if there are any
* `announcesMoreReports`: a PFCP Session Deletion Response says that more usage reports are to come
* `sendsMoreReports`: the I-SMF sends more Update Requests with PFCP Session Report Requests
* `answersMoreReports`: the SMF returns Update Responses with the PFCP Session Report Responses
* `tellsReleaseAtTheEnd`: the SMF notifies the I-SMF that the PDU session is released
* `asksForNewUpfs`: the SMF sends the I-SMF a PFCP Session Establishment Request for the new DNAI and one for the new UL CL
* `deletesForOldUpfs`: the SMF sends the I-SMF a PFCP Session Deletion Request for the old DNAI and one for the old UL CL
* `answersForAllUpfs`: the I-SMF returns two PFCP Session Establishment Responses and two PFCP Session Deletion Responses
* `givesForwardingPdr`: the request for the new UL CL has UL PDRs for the traffic that goes to the old UL CL, with the Source Interface Access, the uplink Traffic Endpoint, any other detection information needed, and the IDs that apply
* `givesForwardingFar`: the request for the new UL CL has one UL FAR that forwards this traffic to the old UL CL, with the Destination Interface Core
* `givesForwardingInUpdate`: the Update Request says that an N9 forwarding tunnel is required, and has the Rule IDs of these UL PDRs and the timer that detects the end of the activity on the tunnel
* `addsRemovalToForwarding`: the I-SMF adds the Outer Header Removal IE to these UL PDRs for the new UL CL
* `pointsForwardingToOldTunnel`: the I-SMF adds to this UL FAR for the new UL CL an Outer Header Creation IE with the old N3 UL F-TEID of the old UL CL
* `receivesForwardedDownlink`: the I-SMF gives the new UL CL a DL PDR for the traffic from the old one and a DL FAR that forwards it to the NG-RAN
* `assignsForwardingTunnel`: the new UL CL assigns a new N9 DL F-TEID for the old one
* `turnsOldDownlink`: the I-SMF of the old UL CL updates the Outer Header Creation IE in its DL FAR with the F-TEID that the new UL CL assigned
* `updatesOldUplinkPdrs`: the I-SMF updates the UL PDRs of the old UL CL for the traffic from the new one
* `watchesOldTunnel`: the I-SMF of the old UL CL gives it the time received in a User Plane Inactivity Timer IE, so that it reports the inactivity of the forwarding tunnel
* `pointsForwardingToNewTunnel`: the I-SMF adds to the UL FAR of the new UL CL an Outer Header Creation IE with the new F-TEID that the old one assigned
* `addsInstanceToForwarding`: the I-SMF adds a Network Instance IE to this UL FAR
* `removesForwardingAndOldUpfs`: the I-SMF removes the UL PDRs of the Rule IDs received from the new UL CL, and the PFCP sessions in the old UL CL and the old anchor
* `asksTargetForContinuity`: the SMF gives the target I-SMF the additional information for the N9 forwarding, as step 4 of D.2.7 defines it
* `watchesNewTunnel`: the target I-SMF gives the new UL CL a URR with the User Plane Inactivity Timer received from the SMF, and associates it with the PDRs for the traffic to and from the old UL CL
* `mapsTheForwardingRules`: the target I-SMF maps the rules of the SMF for the new UL CL as steps 5 and 6 of D.2.7 say
* `asksSourceForTunnel`: the target I-SMF sends the source I-SMF an Nsmf_PDUSession_UpdateSMContext Request that says that an N9 forwarding tunnel is required, with the tunnel information of the target UL CL and the timer
* `answersWithTunnel`: the source I-SMF gives the target I-SMF its information, such as the F-TEID in the old UL CL for the uplink traffic from the new one
* `reusesOldUplinkTunnel`: the F-TEID given is the old N3 UL F-TEID
* `givesNewUplinkTunnel`: the F-TEID given is a new N9 UL F-TEID that the old UL CL assigned
* `updatesForwardingFar`: the target I-SMF updates with the F-TEID received the UL FAR for the forwarding in the new UL CL
* `releasesForwardingRules`: the target I-SMF releases in the new UL CL the UL PDRs for the traffic to the old one and the DL PDRs for the traffic from it
* `deletesAtTheSource`: the SMF sends the source I-SMF a PFCP Session Deletion Request for the old DNAI and one for the old UL CL
* `removesOldSessions`: the source I-SMF removes the PFCP sessions in the old UL CL and the old anchor
* `indicatesInsertion`: the I-SMF tells the SMF that it inserted a UL CL and PSA
* `indicatesBothChanged`: the I-SMF tells the SMF of a change of the UL CL and PSA
* `indicatesRemoval`: the I-SMF tells the SMF that it removes the old UL CL and PSA
From: 29.244 B.1, 29.244 B.2, 29.244 D.1, 29.244 D.2, 38.414 4 -/
inductive AnnexDeed where
  | usesDataLinkProtocol
  | selectsAsWithoutSplit
  | selectsSecondSgwC
  | alignsServiceAreas
  | meshesWithRadio
  | loadCountsBothPlanes
  | declaresDedicated
  | provisionsCommonUsageTypes
  | canSelectForNr
  | combinesNrGateways
  | selectsItsUpFunction
  | takesOtherSgwUForOtherPdn
  | canWeighSgwU
  | canWeighPgwU
  | listsSgwUByLocation
  | listsPgwUByApn
  | selectsCapableUpFunction
  | selectsIncapableUpFunction
  | keepsThePgwU
  | selectsPgwUForAddress
  | canSelectCombinedUp
  | selectsBestCouple
  | selectsPartsAlone
  | canSelectTdfU
  | supportsDnsSelection
  | capacityInDns
  | usesCanonicalNodeId
  | fetchesSgwUFromDns
  | fetchesPgwUFromDns
  | triesCollocatedSgwU
  | prefersCollocation
  | givesSgwUNodeId
  | exchangesSessionMessages
  | supportsAllSessionMessages
  | appliesSessionRequirements
  | showsUpfLayout
  | assumesTwoUpfs
  | translatesForUpfs
  | mergesForOneUpf
  | exchangesOffloadRules
  | exchangesOtherRules
  | makesPsa1Rules
  | sendsNodeMessage
  | givesLoadOrOverload
  | forwardsDataOverN16a
  | sendsInBinaryPart
  | saysWhichUpf
  | establishesWithNewUpfs
  | ulClUplinkRules
  | ulClDownlinkRules
  | psa2UplinkRules
  | psa2DownlinkRules
  | asksForBothUpfs
  | givesUplinkEndpoint
  | givesDownlinkEndpoint
  | givesUplinkPdr
  | givesDownlinkPdr
  | givesUplinkFar
  | givesDownlinkFar
  | givesQersAndUrrs
  | namesAnchorInFar
  | mapsEndpoints
  | updatesAnchorEndpoint
  | addsHeaderRemoval
  | addsHeaderCreation
  | addsNetworkInstance
  | addsN9Information
  | findsAnchorByDnai
  | overwritesApplyAction
  | answersForBothUpfs
  | passesNodeIdAndSeid
  | deletesForBothUpfs
  | answersDeletions
  | establishesForNewDnai
  | deletesForOldDnai
  | modifiesUlCl
  | answersEachChange
  | asksForUsage
  | reportsUsage
  | sendsUpdatedRules
  | answersModification
  | deletesInUpfsFirst
  | reportsInRelease
  | answersInRelease
  | updatesBeforeRelease
  | takesSessionsAsDeleted
  | reportsInUpdate
  | answersInUpdate
  | deletesInUpdate
  | answersDeletionInUpdate
  | announcesMoreReports
  | sendsMoreReports
  | answersMoreReports
  | tellsReleaseAtTheEnd
  | asksForNewUpfs
  | deletesForOldUpfs
  | answersForAllUpfs
  | givesForwardingPdr
  | givesForwardingFar
  | givesForwardingInUpdate
  | addsRemovalToForwarding
  | pointsForwardingToOldTunnel
  | receivesForwardedDownlink
  | assignsForwardingTunnel
  | turnsOldDownlink
  | updatesOldUplinkPdrs
  | watchesOldTunnel
  | pointsForwardingToNewTunnel
  | addsInstanceToForwarding
  | removesForwardingAndOldUpfs
  | asksTargetForContinuity
  | watchesNewTunnel
  | mapsTheForwardingRules
  | asksSourceForTunnel
  | answersWithTunnel
  | reusesOldUplinkTunnel
  | givesNewUplinkTunnel
  | updatesForwardingFar
  | releasesForwardingRules
  | deletesAtTheSource
  | removesOldSessions
  | indicatesInsertion
  | indicatesBothChanged
  | indicatesRemoval
deriving DecidableEq

def AnnexDeed.all : List AnnexDeed := [.usesDataLinkProtocol, .selectsAsWithoutSplit, .selectsSecondSgwC, .alignsServiceAreas, .meshesWithRadio, .loadCountsBothPlanes, .declaresDedicated, .provisionsCommonUsageTypes, .canSelectForNr, .combinesNrGateways, .selectsItsUpFunction, .takesOtherSgwUForOtherPdn, .canWeighSgwU, .canWeighPgwU, .listsSgwUByLocation, .listsPgwUByApn, .selectsCapableUpFunction, .selectsIncapableUpFunction, .keepsThePgwU, .selectsPgwUForAddress, .canSelectCombinedUp, .selectsBestCouple, .selectsPartsAlone, .canSelectTdfU, .supportsDnsSelection, .capacityInDns, .usesCanonicalNodeId, .fetchesSgwUFromDns, .fetchesPgwUFromDns, .triesCollocatedSgwU, .prefersCollocation, .givesSgwUNodeId, .exchangesSessionMessages, .supportsAllSessionMessages, .appliesSessionRequirements, .showsUpfLayout, .assumesTwoUpfs, .translatesForUpfs, .mergesForOneUpf, .exchangesOffloadRules, .exchangesOtherRules, .makesPsa1Rules, .sendsNodeMessage, .givesLoadOrOverload, .forwardsDataOverN16a, .sendsInBinaryPart, .saysWhichUpf, .establishesWithNewUpfs, .ulClUplinkRules, .ulClDownlinkRules, .psa2UplinkRules, .psa2DownlinkRules, .asksForBothUpfs, .givesUplinkEndpoint, .givesDownlinkEndpoint, .givesUplinkPdr, .givesDownlinkPdr, .givesUplinkFar, .givesDownlinkFar, .givesQersAndUrrs, .namesAnchorInFar, .mapsEndpoints, .updatesAnchorEndpoint, .addsHeaderRemoval, .addsHeaderCreation, .addsNetworkInstance, .addsN9Information, .findsAnchorByDnai, .overwritesApplyAction, .answersForBothUpfs, .passesNodeIdAndSeid, .deletesForBothUpfs, .answersDeletions, .establishesForNewDnai, .deletesForOldDnai, .modifiesUlCl, .answersEachChange, .asksForUsage, .reportsUsage, .sendsUpdatedRules, .answersModification, .deletesInUpfsFirst, .reportsInRelease, .answersInRelease, .updatesBeforeRelease, .takesSessionsAsDeleted, .reportsInUpdate, .answersInUpdate, .deletesInUpdate, .answersDeletionInUpdate, .announcesMoreReports, .sendsMoreReports, .answersMoreReports, .tellsReleaseAtTheEnd, .asksForNewUpfs, .deletesForOldUpfs, .answersForAllUpfs, .givesForwardingPdr, .givesForwardingFar, .givesForwardingInUpdate, .addsRemovalToForwarding, .pointsForwardingToOldTunnel, .receivesForwardedDownlink, .assignsForwardingTunnel, .turnsOldDownlink, .updatesOldUplinkPdrs, .watchesOldTunnel, .pointsForwardingToNewTunnel, .addsInstanceToForwarding, .removesForwardingAndOldUpfs, .asksTargetForContinuity, .watchesNewTunnel, .mapsTheForwardingRules, .asksSourceForTunnel, .answersWithTunnel, .reusesOldUplinkTunnel, .givesNewUplinkTunnel, .updatesForwardingFar, .releasesForwardingRules, .deletesAtTheSource, .removesOldSessions, .indicatesInsertion, .indicatesBothChanged, .indicatesRemoval]
instance : Packs AnnexDeed := packsInTwo AnnexDeed.all .usesDataLinkProtocol

/-- What holds when a node acts, in the annexes B and D of 29.244 and in 38.414 4. The UL CL stands for the uplink classifier or the branching point, PSA2 for the local PDU session anchor.
* `meetsUpperLayer`: the protocol fulfils the requirements towards the upper layer
* `failsUpperLayer`: the protocol does not fulfil the requirements towards the upper layer
* `selectingGatewayC`: the SGW-C or PGW-C is selected in a network with separate control and user planes
* `userHasSgwC`: the user has an SGW-C already
* `reportingGatewayLoad`: the dynamic load of the SGW or PGW is reported to the MME, SGSN, TWAN or ePDG
* `cpIsDedicated`: the CP function is dedicated to certain mapped UE usage types
* `allItsUpAreDedicated`: all the UP functions that the CP function controls are dedicated to certain mapped UE usage types
* `selectingSgwU`: the SGW-C selects an SGW-U
* `selectingPgwU`: the PGW-C selects a PGW-U
* `selectingUp`: a UP function is to be selected for the session
* `locationRequired`: the local policy requires the location of the user for the selection
* `candidateLacksCapability`: the candidate lacks a capability required for the session
* `pgwUForTheApn`: the PGW-C has assigned a PGW-U to the UE for the same APN
* `addressRequested`: the PAA of the Create Session Request has a non-null IPv4 address or an IPv6 prefix
* `noAddressRequested`: the PAA has no such address or prefix
* `combinedCp`: the CP function is a combined SGW-C/PGW-C
* `dnsUsed`: the DNS procedures for the selection are supported
* `notRoamingOrLbo`: the user does not roam, or roams with local breakout
* `pgwUSelectedBefore`: the PGW-U is already selected
* `nearNodePreferred`: a collocated or topologically closer node is preferred
* `sessionOffloaded`: the I-SMF has inserted a UL CL and PSA2 in the PDU session
* `oneUpfForBoth`: one UPF is both the UL CL and PSA2
* `pfcpMessageOverN16a`: the node sends a PFCP session related message over N16a
* `aboutPsa2`: the message is about PSA2
* `aboutUlCl`: the message is about the UL CL
* `allocatingIds`: the node allocates an ID for a rule
* `settingPrecedence`: the node sets the Precedence of a PDR
* `selectsNewUpfs`: the I-SMF decides to select a new PSA2, UL CL or both for the PDU session
* `ulClEstablished`: the I-SMF establishes the PFCP session with the UL CL
* `psa2Established`: the I-SMF establishes the PFCP session with PSA2
* `insertionIndicated`: the I-SMF told the SMF that it inserted a UL CL and PSA2
* `requestForUlCl`: the SMF sends the PFCP Session Establishment Request for the UL CL
* `requestForPsa2`: the SMF sends the PFCP Session Establishment Request for PSA2
* `rulesApply`: some QERs or URRs apply
* `severalAnchors`: the I-SMF inserted more than one local anchor
* `oneAnchor`: the I-SMF inserted one local anchor
* `instructionsReceived`: the I-SMF received the requests of the SMF for the UL CL and PSA2
* `endpointNeedsUpdate`: this is necessary, for example for a framed route received from the SMF
* `networkInstanceNeeded`: a Network Instance is needed
* `separateUpfs`: the UL CL and PSA2 are different UPFs
* `removalIndicated`: the I-SMF told the SMF that it removes the UL CL and PSA2
* `deletionsReceived`: the I-SMF received the two PFCP Session Deletion Requests of the SMF
* `offloadChangeIndicated`: the I-SMF told the SMF of a change of the traffic offload
* `ulClChangeNeeded`: the rules of the UL CL have to change
* `changeRequestsReceived`: the I-SMF received the requests of the SMF for this change
* `usageAsked`: the SMF asked for usage reports
* `modificationReceived`: the I-SMF received a PFCP Session Modification Request of the SMF
* `releaseByRequest`: the I-SMF ends the PDU session with a Release Request to the SMF
* `usageToReport`: the I-SMF has usage of the UL CL or of the local anchor to report to the SMF
* `moreUsageToReport`: there are more usage measurements than the Release Request can carry
* `releaseRequestReceived`: the SMF received the Release Request of the I-SMF
* `reportsInTheRequest`: the request has PFCP Session Report Requests
* `releaseByUpdate`: the I-SMF asks for the release with an Update Request to the SMF
* `updateRequestReceived`: the SMF received an Update Request of the I-SMF
* `releaseTriggeredBySmf`: the SMF triggers the release of the PDU session with an Update Request to the I-SMF
* `releaseUpdateReceived`: the I-SMF received this Update Request
* `moreReportsAnnounced`: a PFCP Session Deletion Response said that more usage reports were to come
* `moreReportsReceived`: the SMF received these further reports
* `lastReportReceived`: the SMF received the last usage report
* `oneISmf`: the same I-SMF controls the old and the new UPFs
* `twoISmfs`: a target I-SMF controls the new UPFs and a source I-SMF the old ones
* `changeOfBothIndicated`: the I-SMF told the SMF of a change of the UL CL and PSA
* `insertionOfNewIndicated`: the I-SMF told the SMF of the insertion of a new UL CL and PSA
* `targetInsertionIndicated`: the target I-SMF told the SMF of the insertion of the UL CL and PSA
* `continuityRequired`: data forwarding between the new and the old UL CL is required for the continuity of the EAS session
* `continuityNotRequired`: such data forwarding is not required
* `bothSupportN9fsc`: the I-SMF and the SMF both support N9FSC
* `sameDetection`: the same detection information applies to both
* `allFourRequestsReceived`: the I-SMF received the two establishment requests and the two deletion requests of the SMF
* `forwardingRulesReceived`: the I-SMF received from the SMF the rules for the N9 forwarding
* `oldTunnelReusable`: the old N3 UL F-TEID can be used again
* `oldUlClAssignsTunnel`: the old UL CL assigns a new F-TEID for the traffic from the new one
* `removalOfOldIndicated`: the I-SMF told the SMF that it removes the old UL CL and PSA
* `oldRemovalReceived`: the I-SMF received the requests of the SMF to delete the sessions of the old UL CL and PSA
* `continuityAskedOfSource`: the source I-SMF received from the target I-SMF the request for the N9 forwarding tunnel
* `sourceAnswered`: the target I-SMF received the answer of the source I-SMF
* `inactivityOfNew`: the new UL CL reported that the N9 forwarding tunnel is inactive
* `removalBySourceIndicated`: the source I-SMF told the SMF that it removes the old UL CL and PSA
* `newUpfsReady`: the PFCP sessions with the UL CL and PSA2 that the I-SMF adds to the PDU session are established
* `replacementReady`: the I-SMF established the PFCP sessions with a new UL CL and PSA in the place of others that it controls
* `oneLacksN9fsc`: the I-SMF or the SMF does not support N9FSC
* `targetReady`: the target I-SMF established the PFCP sessions with the new UL CL and PSA
* `inactivityOfOld`: the old UL CL reported that the N9 forwarding tunnel is inactive
From: 29.244 B.1, 29.244 B.2, 29.244 D.1, 29.244 D.2, 38.414 4 -/
inductive AnnexCase where
  | meetsUpperLayer
  | failsUpperLayer
  | selectingGatewayC
  | userHasSgwC
  | reportingGatewayLoad
  | cpIsDedicated
  | allItsUpAreDedicated
  | selectingSgwU
  | selectingPgwU
  | selectingUp
  | locationRequired
  | candidateLacksCapability
  | pgwUForTheApn
  | addressRequested
  | noAddressRequested
  | combinedCp
  | dnsUsed
  | notRoamingOrLbo
  | pgwUSelectedBefore
  | nearNodePreferred
  | sessionOffloaded
  | oneUpfForBoth
  | pfcpMessageOverN16a
  | aboutPsa2
  | aboutUlCl
  | allocatingIds
  | settingPrecedence
  | selectsNewUpfs
  | ulClEstablished
  | psa2Established
  | insertionIndicated
  | requestForUlCl
  | requestForPsa2
  | rulesApply
  | severalAnchors
  | oneAnchor
  | instructionsReceived
  | endpointNeedsUpdate
  | networkInstanceNeeded
  | separateUpfs
  | removalIndicated
  | deletionsReceived
  | offloadChangeIndicated
  | ulClChangeNeeded
  | changeRequestsReceived
  | usageAsked
  | modificationReceived
  | releaseByRequest
  | usageToReport
  | moreUsageToReport
  | releaseRequestReceived
  | reportsInTheRequest
  | releaseByUpdate
  | updateRequestReceived
  | releaseTriggeredBySmf
  | releaseUpdateReceived
  | moreReportsAnnounced
  | moreReportsReceived
  | lastReportReceived
  | oneISmf
  | twoISmfs
  | changeOfBothIndicated
  | insertionOfNewIndicated
  | targetInsertionIndicated
  | continuityRequired
  | continuityNotRequired
  | bothSupportN9fsc
  | sameDetection
  | allFourRequestsReceived
  | forwardingRulesReceived
  | oldTunnelReusable
  | oldUlClAssignsTunnel
  | removalOfOldIndicated
  | oldRemovalReceived
  | continuityAskedOfSource
  | sourceAnswered
  | inactivityOfNew
  | removalBySourceIndicated
  | newUpfsReady
  | replacementReady
  | oneLacksN9fsc
  | targetReady
  | inactivityOfOld
deriving DecidableEq

def AnnexCase.all : List AnnexCase := [.meetsUpperLayer, .failsUpperLayer, .selectingGatewayC, .userHasSgwC, .reportingGatewayLoad, .cpIsDedicated, .allItsUpAreDedicated, .selectingSgwU, .selectingPgwU, .selectingUp, .locationRequired, .candidateLacksCapability, .pgwUForTheApn, .addressRequested, .noAddressRequested, .combinedCp, .dnsUsed, .notRoamingOrLbo, .pgwUSelectedBefore, .nearNodePreferred, .sessionOffloaded, .oneUpfForBoth, .pfcpMessageOverN16a, .aboutPsa2, .aboutUlCl, .allocatingIds, .settingPrecedence, .selectsNewUpfs, .ulClEstablished, .psa2Established, .insertionIndicated, .requestForUlCl, .requestForPsa2, .rulesApply, .severalAnchors, .oneAnchor, .instructionsReceived, .endpointNeedsUpdate, .networkInstanceNeeded, .separateUpfs, .removalIndicated, .deletionsReceived, .offloadChangeIndicated, .ulClChangeNeeded, .changeRequestsReceived, .usageAsked, .modificationReceived, .releaseByRequest, .usageToReport, .moreUsageToReport, .releaseRequestReceived, .reportsInTheRequest, .releaseByUpdate, .updateRequestReceived, .releaseTriggeredBySmf, .releaseUpdateReceived, .moreReportsAnnounced, .moreReportsReceived, .lastReportReceived, .oneISmf, .twoISmfs, .changeOfBothIndicated, .insertionOfNewIndicated, .targetInsertionIndicated, .continuityRequired, .continuityNotRequired, .bothSupportN9fsc, .sameDetection, .allFourRequestsReceived, .forwardingRulesReceived, .oldTunnelReusable, .oldUlClAssignsTunnel, .removalOfOldIndicated, .oldRemovalReceived, .continuityAskedOfSource, .sourceAnswered, .inactivityOfNew, .removalBySourceIndicated, .newUpfsReady, .replacementReady, .oneLacksN9fsc, .targetReady, .inactivityOfOld]
instance : Packs AnnexCase := packsInTwo AnnexCase.all .meetsUpperLayer

/-- What the SMF or an I-SMF sends, sets or chooses for the traffic that a UPF of the I-SMF offloads, when annex D of 29.244 says which values it has.
* `idsOfISmf`: the PDR, FAR, URR and QER IDs that the I-SMF allocates
* `idsOfSmf`: those that the SMF allocates
* `precedenceOfISmf`: the Precedence of the PDRs that the I-SMF sets
* `precedenceOfSmf`: the Precedence of the PDRs that the SMF sets
* `n16aMessage`: the message that carries a PFCP session related message over N16a
* `uplinkEndpoint`: the Create Traffic Endpoint IE of the SMF for the uplink
* `downlinkEndpoint`: the Create Traffic Endpoint IE of the SMF for the downlink
* `uplinkPdr`: a UL PDR of the SMF for the traffic offloaded
* `downlinkPdr`: a DL PDR of the SMF for the traffic offloaded
* `uplinkFar`: the UL FAR of the SMF for the traffic offloaded
* `downlinkFar`: the DL FAR of the SMF for the traffic offloaded
* `ulClDownlink`: the DL FAR for the traffic offloaded that the I-SMF gives the UL CL
* `anchorChoice`: the local anchor to which the I-SMF sends the uplink traffic
* `responseForUpf`: a PFCP Session Establishment Response of the I-SMF
* `newAnchorRequest`: the PFCP Session Establishment Request of the SMF for the new local anchor
* `oldAnchorDeletion`: the PFCP Session Deletion Request of the SMF for the old local anchor
* `forwardingPdr`: a UL PDR of the SMF for the traffic that goes to the old UL CL
* `forwardingFar`: the UL FAR of the SMF for this traffic
* `forwardingRequest`: the Update Request of the SMF that asks for the N9 forwarding
* `remoteAnchorTunnel`: the tunnel information that the SMF gives PSA1 for the downlink
* `newUlClForwarding`: the UL FAR of the new UL CL for the traffic that goes to the old one
* `oldUlClForwarding`: the DL FAR of the old UL CL for the traffic that goes to the new one
* `oldUlClTimer`: the User Plane Inactivity Timer that the old UL CL gets for the forwarding tunnel
* `newUlClTimer`: the one that the new UL CL gets
* `requestToSource`: the Nsmf_PDUSession_UpdateSMContext Request of the target I-SMF to the source I-SMF
* `forwardingRemoval`: the removal of UL PDRs from the new UL CL after the forwarding
From: 29.244 B.1, 29.244 B.2, 29.244 D.1, 29.244 D.2, 38.414 4 -/
inductive AnnexMessage where
  | idsOfISmf
  | idsOfSmf
  | precedenceOfISmf
  | precedenceOfSmf
  | n16aMessage
  | uplinkEndpoint
  | downlinkEndpoint
  | uplinkPdr
  | downlinkPdr
  | uplinkFar
  | downlinkFar
  | ulClDownlink
  | anchorChoice
  | responseForUpf
  | newAnchorRequest
  | oldAnchorDeletion
  | forwardingPdr
  | forwardingFar
  | forwardingRequest
  | remoteAnchorTunnel
  | newUlClForwarding
  | oldUlClForwarding
  | oldUlClTimer
  | newUlClTimer
  | requestToSource
  | forwardingRemoval
deriving DecidableEq

def AnnexMessage.all : List AnnexMessage := [.idsOfISmf, .idsOfSmf, .precedenceOfISmf, .precedenceOfSmf, .n16aMessage, .uplinkEndpoint, .downlinkEndpoint, .uplinkPdr, .downlinkPdr, .uplinkFar, .downlinkFar, .ulClDownlink, .anchorChoice, .responseForUpf, .newAnchorRequest, .oldAnchorDeletion, .forwardingPdr, .forwardingFar, .forwardingRequest, .remoteAnchorTunnel, .newUlClForwarding, .oldUlClForwarding, .oldUlClTimer, .newUlClTimer, .requestToSource, .forwardingRemoval]
instance : Packs AnnexMessage := packsInTwo AnnexMessage.all .idsOfISmf

/-- A value that the SMF or an I-SMF writes, or that it had to go by, in annex D of 29.244. One that ends in `Mark` is only there or not.
* `ruleIds`: the rule IDs
* `otherRuleIds`: the rule IDs of the other of the two, SMF or I-SMF, for the same PDU session
* `precedence`: the Precedence value; the smaller one goes first
* `otherPrecedences`: the Precedence values of the other of the two for the same PDU session
* `dnaiIe`: the DNAI IE
* `endpointId`: the Traffic Endpoint ID
* `networkInstance`: the Network Instance IE
* `localFteid`: the Local F-TEID IE
* `sourceInterface`: the Source Interface: 0 Access, 1 Core
* `destinationInterface`: the Destination Interface: 0 Access, 1 Core
* `uplinkEndpointId`: the ID of the uplink traffic endpoint
* `downlinkEndpointId`: the ID of the downlink traffic endpoint
* `applyAction`: the flag set in the Apply Action, by its bit: 1 DROP, 2 FORW
* `headerRemoval`: the Outer Header Removal IE
* `headerCreation`: the F-TEID in the Outer Header Creation IE
* `anchorDnai`: the DNAI of the local anchor to which the traffic is to go
* `dnaiReceived`: the DNAI in the UL FAR of the SMF
* `anFteid`: the F-TEID of the 5G-AN
* `createdPdr`: the Created PDR IE
* `createdEndpoint`: the Created Traffic Endpoint IE
* `newDnai`: the new DNAI
* `oldDnai`: the old DNAI
* `offloadPrecedence`: the Precedence of the UL PDR for the traffic offloaded to PSA2
* `forwardingMark`: the statement that an N9 forwarding tunnel between the UL CLs is required
* `forwardingRuleIds`: the Rule IDs of the UL PDRs for the forwarding
* `timer`: the timer that detects the end of the activity on the forwarding tunnel
* `timerReceived`: the timer received
* `tunnel`: the tunnel information in the message
* `newUlClDownlinkTunnel`: the DL tunnel information of the new UL CL for PSA1
* `oldUplinkFteid`: the old N3 UL F-TEID of the old UL CL
* `newUplinkFteid`: the new N9 UL F-TEID that the old UL CL assigned
* `fteidOfTheSource`: the F-TEID received from the source I-SMF
* `forwardingFteid`: the F-TEID that the new UL CL assigned for the traffic from the old one
From: 29.244 B.1, 29.244 B.2, 29.244 D.1, 29.244 D.2, 38.414 4 -/
inductive AnnexItem where
  | ruleIds
  | otherRuleIds
  | precedence
  | otherPrecedences
  | dnaiIe
  | endpointId
  | networkInstance
  | localFteid
  | sourceInterface
  | destinationInterface
  | uplinkEndpointId
  | downlinkEndpointId
  | applyAction
  | headerRemoval
  | headerCreation
  | anchorDnai
  | dnaiReceived
  | anFteid
  | createdPdr
  | createdEndpoint
  | newDnai
  | oldDnai
  | offloadPrecedence
  | forwardingMark
  | forwardingRuleIds
  | timer
  | timerReceived
  | tunnel
  | newUlClDownlinkTunnel
  | oldUplinkFteid
  | newUplinkFteid
  | fteidOfTheSource
  | forwardingFteid
deriving DecidableEq

def AnnexItem.all : List AnnexItem := [.ruleIds, .otherRuleIds, .precedence, .otherPrecedences, .dnaiIe, .endpointId, .networkInstance, .localFteid, .sourceInterface, .destinationInterface, .uplinkEndpointId, .downlinkEndpointId, .applyAction, .headerRemoval, .headerCreation, .anchorDnai, .dnaiReceived, .anFteid, .createdPdr, .createdEndpoint, .newDnai, .oldDnai, .offloadPrecedence, .forwardingMark, .forwardingRuleIds, .timer, .timerReceived, .tunnel, .newUlClDownlinkTunnel, .oldUplinkFteid, .newUplinkFteid, .fteidOfTheSource, .forwardingFteid]
instance : Packs AnnexItem := packsInTwo AnnexItem.all .ruleIds

/-- The words under which the values that a node writes are told. -/
def annexPapers : String := "5G UP selection and offload: values"
/-- The event in which `node` writes `m` while the circumstances `k` hold, with the values that it had to go by and those that it wrote. -/
def annexWrites (n : Nat) (node : String) (m : AnnexMessage) (k : List AnnexCase) (g h : List (AnnexItem × List Nat)) (b : Bool) : Event := written annexPapers n node m k g h b
/-- The writings of this vocabulary of one of `kinds`. -/
def annexWritings (kinds : List AnnexMessage) (es : List Event) : List (Nat × Writing AnnexMessage AnnexItem AnnexCase kinds) := writings annexPapers kinds es

/-- The words of the acts of this vocabulary. -/
def annexWords : String := "5G UP selection and offload"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def annexSays (n : Nat) (node : String) (d : AnnexDeed) (k : List AnnexCase) (b : Bool) : Event := told annexWords n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def annexConducts (deeds : List AnnexDeed) (es : List Event) : List (Nat × Conduct AnnexDeed AnnexCase deeds) := conducts annexWords deeds es

end FiveG.UserPlane
