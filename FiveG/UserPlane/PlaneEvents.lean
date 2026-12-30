import FiveG.UserPlane.Writing

/-! What the SMF, the UPF, the UE and the functions around them decide and do in the user plane management of 23.501 5.8: the deeds that its rules judge, and the circumstances that decide them.

Every act of this vocabulary is told with `planeSays`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). The values that a node writes are told with `planeWrites` (`Writing.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What a node decides or does in the user plane management (23.501 5.8).
* `answersResolutionItself`: the UPF itself answers an ARP request or an IPv6 Neighbour Solicitation, instead of passing it on
* `steersByDetection`: the SMF uses the detection of traffic by the UPF to steer a feature of the UPF
* `allocatesAnotherAddress`: the SMF gives the PDU session one more IPv4 address or IPv6 prefix than the one it has
* `listsRefusedTypes`: the SMF, answering the UE, names the PDU session types that are not allowed for the DNN and S-NSSAI
* `requestsARefusedType`: the UE asks the same DNN and S-NSSAI for one more PDU session of a type that the network named as not allowed
* `requestsTheOtherVersion`: the UE starts one more PDU session establishment to the same DNN and S-NSSAI for the other single IP version
* `managesAddressesByTheType`: the SMF runs the IP address management according to the PDU session type that was selected
* `allocatesAnIpv4Address`: an IPv4 address is allocated to the UE
* `allocatesAnIpv6Prefix`: an IPv6 prefix is allocated to the UE
* `handlesAddressMessages`: the SMF processes the UE IP address management messages, keeps their state and sends the UE the responses
* `allocatesPrefixByAutoconfiguration`: a /64 IPv6 prefix is allocated through IPv6 stateless address autoconfiguration
* `configuresByStatelessDhcpv6`: IPv6 parameters are configured through stateless DHCPv6
* `delegatesByDhcpv6`: further IPv6 prefixes of the PDU session are allocated through prefix delegation with DHCPv6
* `asksIpv4InEstablishment`: the UE says in the Protocol Configuration Options that it wants its IPv4 address during the PDU session establishment
* `asksIpv4ByDhcpv4`: the UE says in the Protocol Configuration Options that it wants its IPv4 address through DHCPv4 after the establishment
* `givesTheNullIpv4`: the network answers with the allocated IPv4 address set to 0.0.0.0
* `acceptsTheGivenIpv4`: the UE takes the IPv4 address that the establishment gave it
* `tellsThePcfTheIpv4`: the SMF informs the PCF of the IPv4 address allocated
* `tellsThePcfTheIpv4Release`: the SMF informs the PCF that the IPv4 address was de-allocated
* `servesDhcpToTheUe`: the SMF acts as the DHCP server towards the UE
* `actsAsDhcpClient`: the SMF acts as the DHCP client towards the DHCP server of the external data network
* `allocatesStaticAddress`: the 5GC allocates a static IPv4 address or IPv6 prefix
* `provisionsStaticThroughNef`: the 5GC provisions a static IPv4 address or IPv6 prefix in the subscription in the UDM through the NEF parameter provisioning service
* `releasesForReestablishment`: the SMF triggers the release of the PDU session with a cause asking for its re-establishment
* `givesTheIpIndex`: the UDM, or the PCF, gives the SMF a Subscriber's IP Index
* `choosesAllocationByIndex`: the SMF uses the Subscriber's IP Index to choose how the IP address is allocated
* `allocatesFromAnchorPool`: the SMF allocates the IP address from a pool of the selected PDU session anchor
* `takesAddressFromUpf`: the UE IP address is obtained from the UPF
* `takesAddressFromDn`: the UE IP address is obtained from the external data network
* `asksTheUpfOverN4`: the SMF obtains a suitable IP address from the UPF through N4 procedures
* `sendsAddressRequestsToDn`: the SMF also sends the allocation, renewal and release requests to the DHCP or DN-AAA server and keeps their state
* `givesAPoolId`: the SMF puts an IP address pool ID in its allocation request to the DHCP or DN-AAA server
* `selectsUpfByAllocation`: the SMF chooses a UPF by its support of the allocation of UE IP addresses
* `allocatesItselfInstead`: the SMF allocates the UE IP addresses itself
* `givesDnsServerInformation`: the UPF, allocating a UE IP address, gives the SMF DNS server information, and possibly DNS security information, for the network instance
* `translatesAddresses`: the UPF puts NAT between the UE and the data network
* `solicitsAdvertisement`: the UE sends a Router Solicitation to obtain a Router Advertisement
* `givesAnInterfaceIdentifier`: the SMF gives the UE an interface identifier
* `baseIdentifierOnUeIds`: the UE builds its interface identifier from identifiers defined in 23.003
* `changesTheIdentifier`: the UE changes, for privacy and without the network, the interface identifier with which it builds full IPv6 addresses
* `checksReachability`: the UE sends Neighbor Solicitations to check that the SMF can still be reached
* `answersNeighborSolicitation`: the SMF answers with a Neighbor Advertisement
* `assignsAShorterPrefix`: one network prefix shorter than /64 is assigned to the PDU session
* `takesDelegationSpace`: the SMF obtains the prefix to delegate from a local pool, from the PSA UPF or from the external data network, as configured
* `keepsSpaceAggregatable`: the whole IPv6 space of the PDU session, its prefix and its pool for delegation, can be summed up as one IPv6 prefix
* `excludesTheSessionPrefix`: the SMF uses the prefix exclusion of RFC 6603 for the delegation
* `asksPrefixExclusion`: the UE puts the option code OPTION_PD_EXCLUDE in an OPTION_ORO option
* `followsRfc6603`: the prefix exclusion is done as RFC 6603 says
* `asksRapidCommit`: the UE puts the RAPID_COMMIT option in its DHCPv6 Solicit
* `asksTunnelAllocation`: the SMF asks the UPF over N4 to allocate CN Tunnel Info for the N3 or N9 reference point concerned
* `asksTunnelRelease`: the SMF asks the UPF to release the CN Tunnel Info of the PDU session
* `managesTunnelSpace`: the UPF manages the space of its CN Tunnel Info
* `treatsByThePdr`: the UPF treats the packet as the other parameters of the PDR say
* `asksMacForwarding`: the SMF asks the PSA UPF to route the traffic by the MAC addresses that it detects
* `floodsToSessionsOfInstance`: the UPF sends the frame to every PDU session of the N6 network instance
* `floodsToN6AndOtherSessions`: the UPF sends the frame to N6 and down to every other PDU session of the same N6 network instance
* `floodsUnknownDestination`: the UPF sends the frame to every PDU session of the same N6 network instance and to N6
* `repeatsOnTheIncomingPort`: the UPF sends a copy back on the PDU session or N6 interface on which the frame came
* `crossesVlans`: the UPF sends the frame to an N6 interface or PDU session of another VLAN ID
* `dropsTheFrame`: the UPF drops the frame
* `followsTheResolutionRequest`: the UPF answers from its cache, or redirects to the SMF, as the SMF asked, rather than forwarding by MAC address
* `asksMacReports`: the SMF asks to be notified of the source MAC addresses that the UE uses
* `setsEthernetSessionInformation`: the SMF puts the Ethernet PDU Session Information in a downlink PDR of each PDU session of the network instance
* `givesMacForwardingRules`: the SMF gives the UPF forwarding rules for the MAC addresses that the UPF reported
* `sendsEndMarkersAfterLastPdu`: the UPF builds end markers and sends one on each GTP-U tunnel of the old path after the last PDU on it
* `relaysEndMarkers`: the source UPF passes the end markers on, one on each N3 GTP-U tunnel towards the source NG-RAN
* `replacesTunnelAfterLastPdu`: the UPF puts the new tunnel info in the place of the old one after sending the last PDU on the old path
* `tunnelsPerSession`: the 5GC tunnels each PDU session on N3 and on N9
* `releasesTheN3Upf`: the SMF releases the UPF terminating N3
* `keepsTheIntermediateUpf`: the SMF keeps the intermediate UPF
* `removesInterUpfTunnel`: the SMF removes the tunnel between the UPFs, taking the intermediate UPF away
* `reallocatesInterUpfTunnel`: the SMF reallocates the tunnel between the UPFs, with another intermediate UPF
* `asksToBuffer`: the SMF tells the UPF to start buffering the packets of the PDU session
* `asksArrivalReport`: the SMF also asks the UPF to report the arrival of the first downlink packet of the service data flow
* `asksDataSize`: the SMF asks the UPF to report the size of the downlink data with the arrival of the first downlink packet
* `reportsFirstArrival`: the UPF informs the SMF of the first downlink packet
* `checksFirstForTheFlow`: the SMF checks whether the report is the first one for the QoS flow of the PDR
* `appliesDownlinkNotification`: the SMF goes on as 5.4.3.1 says
* `reportsFirstDiscard`: the UPF informs the SMF of the first discarded downlink packet
* `stopsBuffering`: the SMF tells the UPF to stop buffering for the PDU session
* `controlsUplinkBuffering`: the SMF tells the UPF to start or stop buffering the uplink packets of an application of the PCC rule
* `flushesUplinkFirst`: the UPF forwards all the uplink packets that it buffered before any new uplink packet
* `asksDownlinkToSmf`: the SMF tells the UPF to forward the downlink packets to the SMF
* `sendsBufferedToUpf`: the SMF sends the packets that it buffered to the UPF, to be relayed to the UE
* `supportsChfAndPcf`: the SMF supports interfaces towards the CHF and the PCF
* `asksUpfBeyondUsage`: the SMF asks the UPF for information other than usage information, such as QoS flow, PDU session or subscriber information
* `givesUrrs`: the SMF gives the UPF Usage Reporting Rules that say how usage is reported
* `asksMonitoringReports`: the SMF asks for the reports of usage for usage monitoring, by Monitoring Keys and triggers of 23.503
* `makesUrrPerMonitoringKey`: the SMF makes one Usage Reporting Rule for each Monitoring-key of the active PCC rules
* `asksChargingReports`: the SMF asks for the reports of usage for offline and online charging, by Charging keys and triggers of 32.255
* `makesUrrPerChargingKey`: the SMF makes one Usage Reporting Rule for each Charging key, with the Sponsor Identity if any, of the active PCC rules
* `linksSeveralUrrs`: several Usage Reporting Rules are associated with one PDR
* `givesReportingTriggers`: the SMF gives the UPF the events that trigger the reports of usage
* `supportsBothTriggerLevels`: the reporting triggers are supported at the level of the PDU session and at the level of a rule
* `givesVolumeTimeOrEvent`: the triggers are given as a volume, a time or an event
* `basesThresholds`: the SMF decides the thresholds from the allowance of the PCF or CHF, or from local configuration
* `asksReportWithDefaultThreshold`: the SMF asks for the report of usage for the Charging key, with the Sponsor Identity if any, and gives the UPF a default threshold
* `supportsTrigger`: the UPF can report usage on this trigger
* `keepsAggregationLevels`: the SMF makes the granularity of the reporting keys meet the PDU session level and the traffic flow level, without the UPF knowing them
* `combinesForMonitoring`: the SMF combines the usage reported with the session and subscriber information that it has, by the mapping of the Monitoring key, and reports over N7
* `combinesForCharging`: the SMF combines the usage reported with the session and subscriber information that it has, by the mapping of the Charging key and Sponsor Identity, and reports over the charging interfaces
* `collectsAndReportsUsage`: the UPF collects the usage information and reports it to the SMF by Monitoring Keys and triggers
* `weighsPduSetImportance`: the SMF also takes the PDU Set Importance into account for the transport level packet marking values
* `asksToCopyMarking`: the I-SMF asks the I-UPF to derive the marking of the outgoing N3 downlink packet from that of the incoming N9 downlink packet
* `givesAveragingWindow`: the SMF gives the UPF the Averaging window
* `activatesL4sMarking`: the SMF activates ECN marking for L4S by the PSA UPF for the QoS flow
* `sendsL4sIndicator`: the SMF sends the PSA UPF an ECN marking for L4S indicator
* `activatesHandlingPolicies`: the SMF activates the traffic handling policies configured in the UPF through their rule IDs
* `decidesWhatToGive`: the SMF decides what to give the UPF from where filters, steering policies, handling policies or redirection are configured and enforced
* `keepsPccToPdrMapping`: the SMF keeps the mapping between the PCC rule and the PDRs of the flow on N4
* `enforcesRedirection`: the redirection of the uplink traffic of an application is enforced in this function
* `forwardsTrafficToSmf`: the SMF tells the UPF to forward the traffic concerned to the SMF
* `givesPfdsToSmf`: the NEF (PFDF) gives the SMF the PFDs
* `usesPfdAnalytics`: the NEF (PFDF) subscribes to the NWDAF, or asks it, for PFD determination analytics
* `changesPfdsByAnalytics`: the NEF (PFDF) decides to create, update or delete PFDs from the analytics
* `givesPfdsToUpf`: the SMF gives the UPF the PFDs of the application identifier
* `givesUpdatedPfds`: the SMF gives the UPF the updated PFD set of the application identifier with the PFD management message
* `overwritesStoredPfds`: the UPF puts the PFDs received last in the place of those that it stored for the application identifier
* `retrievesPfds`: the SMF retrieves PFDs from the NEF (PFDF)
* `notifiesHeaderEvents`: the UPF sends notifications of the Handling of Payload Headers to the SMF, the NEF or the AF
* `mixesForwardingMethods`: the SMF has the UPFs forward traffic of one 5G VN group in different ways, locally, over N19 or to N6
* `connectsAcrossSmfSets`: some UPFs of an SMF set are configured with N6 or N19 connectivity for 5G VN communication across SMF sets
* `setsEthernetInfoOnInternalPdr`: the SMF sets the Ethernet PDU Session Information in the downlink PDR of the 5G VN internal interface of the group
* `updatesGroupRulesForMovedUe`: the SMF changes the rules of the group-level N4 session so that packets reach a UE whose PSA UPF changed while its address stayed
* `givesUnknownDestinationRules`: the SMF gives the group-level N4 session a PDR with Source Interface 5G VN internal, a filter that matches all and the lowest precedence
* `sendsUnknownToN6`: the FAR of that PDR has the Destination Interface core side, towards N6
* `dropsUnknown`: the FAR of that PDR drops the traffic
* `spreadsBroadcastToLocalMembers`: the UPF gives the broadcast packet to all the members of the group connected to it
* `spreadsBroadcastFromUe`: the UPF gives the broadcast packet to the other members connected to it, to the members on other UPFs over N19 or N6, and to the devices on the DN over N6
* `returnsBroadcastToSource`: the UPF gives a copy of the broadcast packet back to the UE that sent it
* `processesACopy`: the UPF copies the packet and applies the FAR, QER and URR of the PDR to the copy
* `tagsBroadcastWithIngress`: the UPF hands the broadcast packet to the internal interface with the N19 or N6 indication
* `installsMulticastRules`: the SMF installs the PDRs for the multicast address, in the sessions of the members of the multicast group only
* `installsIgmpDetection`: the SMF installs in the session of each member a PDR that detects IGMP or MLD signalling, and a URR with the trigger IGMP reporting or MLD reporting
* `adjustsMulticastPdrs`: the SMF adds or deletes the PDR of the reported multicast address in the member's session, and in the group-level sessions if needed
* `exposesEvents`: the UPF exposes information through its UPF Event Exposure service over a service based interface
* `registersExposure`: the UPF registers in the NRF a profile with the UPF Event Exposure services and their Event IDs
* `subscribesDirectly`: the consumer subscribes to the UPF Event Exposure service of the UPF directly
* `subscribesThroughSmf`: the consumer subscribes through the SMF
* `notifiesTermination`: the UPF sends the event consumer a notification with a subscription termination indication, and possibly a cause
* `sendsRemainingData`: the UPF reports to the consumer the data collected and not yet sent
* `reportsBeforeWindowEnds`: the UPF reports the event before the last valid time of the Reporting window
* `givesReportingSuggestion`: the event subscription has Reporting suggestion information
* `exposesPrivateAddress`: the UPF exposes UE information through Nupf_GetUEPrivateIPaddrAndIdentifiers
* `givesPrivateAddress`: the UPF gives the NEF the 5GC UE IP address for a public IP address and port
* `givesPublicAddress`: the UPF gives the consumer the public IP address and port of the UE
* `configuresQosMonitoring`: the SMF has the UPF monitor the QoS of a QoS flow and report, through a Session Reporting Rule
* `reportsMeasurementFailure`: the UPF reports a measurement failure
* `reportsEachPeriod`: the UPF sends a report at the end of each reporting period
* `reportsReachedThreshold`: the UPF sends a report
* `sendsSubsequentReport`: the UPF sends a further report
* `reportsToTarget`: the UPF sends the reports to the NF of the Target of reporting
* `reportsToSmf`: the UPF sends the reports to the SMF
* `forwardsDefaultFlowIndication`: the UPF passes on, in Nupf_EventExposure_Notify, that the report is for the QoS flow of the default QoS rule
* `usesQosMonitoringReports`: the UPF reports with QoS Monitoring Reports of 5.8.5.12
* `usesExposureNotify`: the UPF reports with Nupf_EventExposure_Notify
* `activatesTrace`: the SMF activates a trace session, giving the UPF Trace Requirements, in an N4 Session Establishment or Modification
* `deactivatesTrace`: the SMF deactivates the trace session with an N4 Session Modification
* `startsSecondTrace`: a second trace session is activated for the N4 session
* `addsAccessTunnel`: the SMF adds the tunnel information of another access by updating the MAR with the ID of a FAR that has it, in an N4 Session Modification
* `asksAccessAvailability`: the SMF asks for the Access Availability report of the N4 session, in an N4 Session Establishment or Modification
* `exchangesContainers`: the SMF and the UPF exchange transparent user plane node and Port Management Information Containers over the N4 session
* `givesFarAndMar`: the PDR has both a FAR ID and a MAR ID
* `asksUpfForAddress`: the SMF asks the UPF in the PDR to allocate one IPv4 address or IPv6 prefix
* `givesPrefixLength`: the SMF also gives the IPv6 prefix length
* `givesProtocolDescription`: the SMF gives a Protocol Description in the PDR
* `matchesByProtocolDescription`: the UPF uses the Protocol Description to match packets to the PDR
* `givesExpeditedIndication`: the PDR has an Expedited Transfer Indication
* `matchesFqdnOnCiphered`: the UPF uses the FQDN filter on a DNS query that is ciphered, or on traffic other than a DNS query
* `storesExtensionHeaders`: the UPF keeps the extension headers of the packet
* `addsStoredExtensionHeaders`: the UPF adds the extension headers kept for this packet
* `storesIncomingMarking`: the UPF keeps the transport level marking of the incoming packet when it removes the outer header
* `givesEpcOnlyQerFields`: the QER has a QoS Enforcement Rule correlation ID or a Packet rate
* `insertsPpiUplink`: the UPF inserts the Paging Policy Indicator in an uplink packet
* `stopsTimeMeasurement`: the UPF stops the time measurement of the URR
* `addsTimestamps`: the UPF adds time stamps in the GTP-U header
* `pairsEndMarkersWithNewTunnel`: the SMF sends the parameter for end markers together with the outer header creation of the new CN tunnel info
* `proxiesAddressResolution`: the UPF proxies ARP or IPv6 Neighbour Solicitation as 5.6.10.2 says
* `enrichesDownlink`: the UPF uses the container for header enrichment on downlink packets
* `givesBufferingActionRule`: the FAR refers to a Buffering Action Rule
* `appliesPolicyBeforeHeader`: the UPF enforces the Forwarding Policy before it creates the outer header
* `givesSecondImportanceList`: the FAR has more than one list of marking values by PDU Set Importance
* `sendsImportanceListToIsmf`: the SMF sends the list of marking values by PDU Set Importance to the I-SMF over N16a
* `givesHeaderValue`: the header handling action comes with a Header Value
* `givesTransportMode`: the MAR has a Transport Mode
* `givesThresholds`: the MAR has Threshold values
* `givesRttAndLoss`: the Threshold values have both a Maximum RTT and a Maximum Packet Loss Rate
* `givesIndicatorAndThresholds`: the MAR has both a Steering Mode Indicator and Threshold values
* `pairsLowLayerWithRedundant`: the MAR has the Steering functionality ATSSS-LL with the Steering Mode Redundant
* `weightsSumToHundred`: the Weights of all the FARs of the MAR add up to 100
* `reportsSessionEvent`: the UPF detects and reports the event that the Session Reporting Rule asks for
* `givesTargetInSrr`: the QoS Monitoring per QoS Flow Control Information has a Notification Target Address
* `givesDlPeriodicity`: the N6 Traffic Parameter Measurement Control Information has the DL Periodicity
* `forwardsN9Packet`: the UPF with IPUPS forwards a GTP-U packet that came over N9
* `supportsTunnelHandling`: the UPF applies the N3 and N9 tunnel handling, encapsulation
* `supportsSmfForwarding`: the UPF forwards traffic to and from the SMF
* `supportsDnRequestContainer`: the UPF forwards the SM PDU DN Request Container from the SMF to the DN-AAA server
* `supportsLocalSteering`: the UPF forwards traffic by locally configured policy for traffic steering
* `supportsVnGroupForwarding`: the UPF forwards traffic by the N4 rules of a 5G VN group
* `supportsEasdfForwarding`: the UPF forwards traffic to and from the EASDF
* `namesPdrInUsageReport`: the Rule ID of the Usage Report names a PDR
* `namesUrrInUsageReport`: the Rule ID of the Usage Report names a URR
* `givesStartEndTimes`: the Usage Report has a start time and an end time
* `givesUsableIpv4`: the network gives the UE an IPv4 address other than 0.0.0.0 during the PDU session establishment
* `startsDhcpv4`: the UE starts the allocation of its IPv4 address with DHCPv4 over the connectivity with the 5GC
* `choosesDhcpByDnnConfiguration`: the SMF determines from the configuration of the DNN whether DHCPv4 is used between the UE and itself
* `asksAnchorToForwardDhcp`: the SMF tells the PSA UPF of the PDU session to forward the DHCP packets between the UE and the SMF over the user plane
* `asksN6UpfToForwardDhcp`: the SMF tells a UPF with N6 connectivity to forward the DHCP packets between the UE, the SMF and the external DHCP server over the user plane
* `playsADhcpPart`: the UPF itself acts as a DHCP server, client or relay agent, beyond the forwarding of the packets
* `retrievesStaticFromUdm`: the SMF retrieves the static address or prefix from the UDM
* `retrievesStaticFromServer`: the SMF retrieves the address or prefix of the UE from the DHCP or DN-AAA server
* `allocatesFromForeignPool`: the entity allocates an address from an IP address pool that another entity controls
* `learnsUpfSupport`: the SMF finds out whether the UPF supports the feature, through the NRF or through the negotiation of capabilities in the N4 Association Setup
* `releasesTheAddress`: the SMF releases the IP address or prefix of the PDU session
* `choosesSourceByRoutingRules`: the UE selects the source IPv6 prefix by the IPv6 multi-homed routing rules, received or pre-configured
* `prefersPreconfiguredRule`: the UE follows the pre-configured routing rule rather than the one received from the network
* `generatesRulesFromSdfTemplates`: the SMF generates the routing rules for the source prefix from the SDF templates of the PCC rules that have the DNAI of the newly assigned prefix
* `generatesRoutingRules`: the SMF generates IPv6 multi-homed routing rules for the UE
* `sendsRoutingRules`: the SMF sends the UE these routing rules in Router Advertisement messages, as RFC 4191 says
* `sendsRulesThroughTheUpf`: the messages with the routing rules go through the UPF
* `sendsTheAdvertisement`: the SMF sends the UE a Router Advertisement, solicited or not
* `choosesOtherIdentifier`: the UE chooses by itself an interface identifier for addresses that are not link-local
* `sendsIpv6MessagesOverUpf`: the message goes between the SMF and the UE through the UPF or UPFs
* `sendsIpv6MessagesOverAmf`: the message goes between the SMF and the UE through the AMF, with the Mobile Terminated Data Transport of the Control Plane CIoT 5GS Optimisation
* `takesDefaultFromTheShorter`: the default /64 prefix for the stateless autoconfiguration comes out of the shorter prefix assigned to the PDU session
* `solicitsMorePrefixes`: the UE sends a DHCPv6 Solicit for prefixes in addition to its default prefix
* `servesPrefixDelegation`: the SMF acts as the DHCP server and as the Delegating Router of RFC 8415
* `detectsUnstructuredFlows`: the UPF detects traffic at the level of the QoS flow for QoS enforcement
* `keepsOldMacAssociation`: the UPF still takes the MAC address as reached through this PDU session or interface
* `buildsEndMarkers`: the SMF builds the end marker packets and sends them to the UPF whose path was switched, the PSA UPF when the UPF terminating N3 changed
* `forwardsMarkersToTheOldPath`: the UPF passes the end markers of the SMF on over the old path: to the source NG-RAN, or, for the PSA UPF, to the source UPF
* `acknowledgesPathSwitch`: the UPF answers with an N4 Session Modification Response that says that the path is switched
* `releasesTunnelsAtIdle`: a tunnel between UPFs of the PDU session is released because the UE enters CM-IDLE
* `passesToTheBufferingUpf`: the PSA UPF forwards the downlink packets over N9 to the UPF that buffers
* `buffersDownlink`: this UPF buffers the downlink packets
* `establishesForwardingTunnel`: a data forwarding tunnel is established between the UPF that has buffered packets and the new UPF
* `transfersBufferedPackets`: the old UPF sends the packets that it buffered to the new UPF through the data forwarding tunnel
* `supportsBuffering`: the node supports the buffering of downlink packets of deactivated PDU sessions
* `choosesSmfBuffering`: the SMF activates buffering in the SMF instead of the UPF
* `decidesWhoCountsTheBuffer`: the SMF decides whether the UPF or the SMF handles the buffering timers or the amount of downlink data
* `reportsLaterArrival`: the UPF reports to the SMF the arrival of a downlink packet after the first one
* `reportsLaterDiscard`: the UPF reports to the SMF a discarded downlink packet after the first one of the configured period
* `tellsTheNewBufferingState`: the SMF tells the UPF of the change of the buffering state
* `forwardsBufferedToTheRan`: the UPF forwards the buffered downlink packets to the (R)AN
* `usesOneUrrForBoth`: one Usage Reporting Rule, or one reported measurement, serves both usage monitoring and charging
* `hasTheAppId`: the application identifier is configured in this node
* `hasTheSteeringIds`: the traffic steering policy identifiers are configured in this node
* `hasTheSteeringPolicy`: the traffic steering policy information is configured in this node
* `cachesPfdsWithTimer`: the SMF caches the PFDs and runs a caching timer for them
* `reportsExecutedActions`: the UPF reports the events of the header handling actions that it executed
* `followsTheSuggestion`: the UPF delays and joins its header handling reports as 5.8.2.17 says
* `reportsRepeatedAction`: the UPF reports a later occurrence of the action for the packet flow
* `turnsReportingOn`: the SMF sets the Header Handling Reporting of the actions concerned to yes
* `coordinatesForwarding`: the SMF coordinates the local switching, the N6-based and the N19-based forwarding of the group
* `avoidsForwardingLoops`: the SMF sets the forwarding rules of the UPFs so that no forwarding loop arises
* `reactsToTopology`: the SMF changes the forwarding rules after the change of the topology of the Ethernet network
* `keepsUeAddress`: the address of the UE stays unchanged
* `configuresTargetAnchor`: the SMF gives the N4 session of the UE on the target PSA UPF the PDR and FAR to detect and forward the traffic to the UE through the tunnel of its PDU session
* `addsNewPdrBeforeDeletion`: the SMF adds in the group-level N4 session of a UPF the PDR with the new N19 tunnel before it has deleted the old one for the UE
* `instructsUpfReplication`: the SMF has the UPF replicate the traffic by its internal functions: broadcast by 5.8.2.5, or IP multicast by 4.6.6 and 7.7.1 of 23.316
* `sendsPimToSession`: the UPF sends PIM signalling towards the PDU session that supports the source address of the multicast traffic
* `sendsPimToSomeSession`: the UPF sends PIM signalling towards a PDU session
* `receivesAnyMulticast`: the member receives any multicast traffic associated with the DNN and S-NSSAI of the group
* `meshesTheUpfs`: the N19 tunnels between the UPFs controlled by each SMF set of the group form a full mesh
* `forwardsUnknownSource`: the UPF forwards the broadcast or multicast packet
* `usesSecondN6`: the UPF uses a second N6 interface instance towards the data network
* `endsSubscriptions`: the UPF ends the subscriptions for the UE of this N4 session
* `notifiesOfEndedSubscription`: the UPF sends the consumer an event notification for a subscription of this UE, other than the termination notification and the remaining data
* `joinsReports`: the UPF puts several reports of the same event to the same endpoint in one notification message
* `givesIndicatorElsewhere`: the MAR has a Steering Mode Indicator
* `leavesValueToIsmf`: the SMF says that the I-SMF is to determine the CN tunnel info of the PDR, or the value of the attribute of the FAR, itself
* `choosesResourcesByContext`: the UPF determines its internal resources with parameters of the N4 session context, such as the S-NSSAI or the Network Instance
* `sharesQosResources`: the UPF applies the bitrates of the QER to the traffic of all these PDRs together
* `enforcesBitrates`: the UPF enforces the maximum and guaranteed bitrates of the QER, calculated over the Averaging window
* `restartsInactivityTimer`: the UPF starts the timer of the Inactivity detection time again
* `sendsFinalUsageReport`: the UPF sends a final Usage Report for the URR
* `addsMetadata`: the UPF adds the Metadata to the traffic that it sends over the service function chain
* `asksProxying`: the FAR has the Request for Proxying in UPF
* `notifiesTheAf`: the UPF notifies the AF of what it detected, possibly through a local NEF
* `givesTscTarget`: the TSC Management Information has the notification target address of the PCF for the PMIC and UMIC events
* `reportsTscDirectly`: the UPF reports the TSC management information to the TSNAF or TSCTSF with Nupf_EventExposure_Notify
* `placesIpups`: the SMF activates the IPUPS functionality in a UPF of the path beside other functions, or inserts a separate UPF for it
* `deploysIpups`: the operator deploys UPFs with the IPUPS functionality at the border of its network
* `setsL2tpUp`: the UPF sets up an L2TP tunnel towards an LNS for the PDU session and sends the traffic through it
* `givesL2tpInformation`: the SMF gives the UPF L2TP information, from the configuration of the DNN or from the DN-AAA server
* `givesPapChap`: the SMF gives the UPF PAP or CHAP authentication information for the L2TP session
* `selectsUpfByL2tp`: the SMF selects a UPF by its support of L2TP
* `takesAddressFromLns`: the UPF retrieves the UE IP address from the LNS
* `asksLnsForDns`: the UPF asks the LNS for DNS addresses
* `reportsDnsOfLns`: the UPF reports to the SMF the DNS addresses that it got from the LNS
* `supportsOperatorFeatures`: the UPF supports features that the operator defines, or standard features in part
* `tellsOperatorCapabilities`: the UPF tells the SMF in the N4 association setup or update, or the NRF at its registration or its update, that it supports these features
* `selectsUpfByCapabilities`: the SMF considers these capabilities when it selects a UPF
* `retrievesEdi`: the SMF retrieves the EAS Deployment Information to configure the candidate UPFs
* `asksN6DelayOfCandidates`: the SMF asks the candidate UPFs over N4 association procedures to measure the N6 delay towards the endpoint and to report it
* `triggersN6Delay`: the AF asks through AF influence that the N6 delay be considered
* `triggersN6DelayByItself`: the SMF triggers the N6 delay measurement by its local configuration
* `reselectsByN6Delay`: the SMF selects the PSA UPF again, or triggers a new EAS discovery, considering the N6 delay measured
* `givesN6DelayByEdi`: the AF gives the information for the N6 delay measurement through the EAS Deployment Information Management
From: 23.501 5.8 -/
inductive PlaneDeed where
  | answersResolutionItself
  | steersByDetection
  | allocatesAnotherAddress
  | listsRefusedTypes
  | requestsARefusedType
  | requestsTheOtherVersion
  | managesAddressesByTheType
  | allocatesAnIpv4Address
  | allocatesAnIpv6Prefix
  | handlesAddressMessages
  | allocatesPrefixByAutoconfiguration
  | configuresByStatelessDhcpv6
  | delegatesByDhcpv6
  | asksIpv4InEstablishment
  | asksIpv4ByDhcpv4
  | givesTheNullIpv4
  | acceptsTheGivenIpv4
  | tellsThePcfTheIpv4
  | tellsThePcfTheIpv4Release
  | servesDhcpToTheUe
  | actsAsDhcpClient
  | allocatesStaticAddress
  | provisionsStaticThroughNef
  | releasesForReestablishment
  | givesTheIpIndex
  | choosesAllocationByIndex
  | allocatesFromAnchorPool
  | takesAddressFromUpf
  | takesAddressFromDn
  | asksTheUpfOverN4
  | sendsAddressRequestsToDn
  | givesAPoolId
  | selectsUpfByAllocation
  | allocatesItselfInstead
  | givesDnsServerInformation
  | translatesAddresses
  | solicitsAdvertisement
  | givesAnInterfaceIdentifier
  | baseIdentifierOnUeIds
  | changesTheIdentifier
  | checksReachability
  | answersNeighborSolicitation
  | assignsAShorterPrefix
  | takesDelegationSpace
  | keepsSpaceAggregatable
  | excludesTheSessionPrefix
  | asksPrefixExclusion
  | followsRfc6603
  | asksRapidCommit
  | asksTunnelAllocation
  | asksTunnelRelease
  | managesTunnelSpace
  | treatsByThePdr
  | asksMacForwarding
  | floodsToSessionsOfInstance
  | floodsToN6AndOtherSessions
  | floodsUnknownDestination
  | repeatsOnTheIncomingPort
  | crossesVlans
  | dropsTheFrame
  | followsTheResolutionRequest
  | asksMacReports
  | setsEthernetSessionInformation
  | givesMacForwardingRules
  | sendsEndMarkersAfterLastPdu
  | relaysEndMarkers
  | replacesTunnelAfterLastPdu
  | tunnelsPerSession
  | releasesTheN3Upf
  | keepsTheIntermediateUpf
  | removesInterUpfTunnel
  | reallocatesInterUpfTunnel
  | asksToBuffer
  | asksArrivalReport
  | asksDataSize
  | reportsFirstArrival
  | checksFirstForTheFlow
  | appliesDownlinkNotification
  | reportsFirstDiscard
  | stopsBuffering
  | controlsUplinkBuffering
  | flushesUplinkFirst
  | asksDownlinkToSmf
  | sendsBufferedToUpf
  | supportsChfAndPcf
  | asksUpfBeyondUsage
  | givesUrrs
  | asksMonitoringReports
  | makesUrrPerMonitoringKey
  | asksChargingReports
  | makesUrrPerChargingKey
  | linksSeveralUrrs
  | givesReportingTriggers
  | supportsBothTriggerLevels
  | givesVolumeTimeOrEvent
  | basesThresholds
  | asksReportWithDefaultThreshold
  | supportsTrigger
  | keepsAggregationLevels
  | combinesForMonitoring
  | combinesForCharging
  | collectsAndReportsUsage
  | weighsPduSetImportance
  | asksToCopyMarking
  | givesAveragingWindow
  | activatesL4sMarking
  | sendsL4sIndicator
  | activatesHandlingPolicies
  | decidesWhatToGive
  | keepsPccToPdrMapping
  | enforcesRedirection
  | forwardsTrafficToSmf
  | givesPfdsToSmf
  | usesPfdAnalytics
  | changesPfdsByAnalytics
  | givesPfdsToUpf
  | givesUpdatedPfds
  | overwritesStoredPfds
  | retrievesPfds
  | notifiesHeaderEvents
  | mixesForwardingMethods
  | connectsAcrossSmfSets
  | setsEthernetInfoOnInternalPdr
  | updatesGroupRulesForMovedUe
  | givesUnknownDestinationRules
  | sendsUnknownToN6
  | dropsUnknown
  | spreadsBroadcastToLocalMembers
  | spreadsBroadcastFromUe
  | returnsBroadcastToSource
  | processesACopy
  | tagsBroadcastWithIngress
  | installsMulticastRules
  | installsIgmpDetection
  | adjustsMulticastPdrs
  | exposesEvents
  | registersExposure
  | subscribesDirectly
  | subscribesThroughSmf
  | notifiesTermination
  | sendsRemainingData
  | reportsBeforeWindowEnds
  | givesReportingSuggestion
  | exposesPrivateAddress
  | givesPrivateAddress
  | givesPublicAddress
  | configuresQosMonitoring
  | reportsMeasurementFailure
  | reportsEachPeriod
  | reportsReachedThreshold
  | sendsSubsequentReport
  | reportsToTarget
  | reportsToSmf
  | forwardsDefaultFlowIndication
  | usesQosMonitoringReports
  | usesExposureNotify
  | activatesTrace
  | deactivatesTrace
  | startsSecondTrace
  | addsAccessTunnel
  | asksAccessAvailability
  | exchangesContainers
  | givesFarAndMar
  | asksUpfForAddress
  | givesPrefixLength
  | givesProtocolDescription
  | matchesByProtocolDescription
  | givesExpeditedIndication
  | matchesFqdnOnCiphered
  | storesExtensionHeaders
  | addsStoredExtensionHeaders
  | storesIncomingMarking
  | givesEpcOnlyQerFields
  | insertsPpiUplink
  | stopsTimeMeasurement
  | addsTimestamps
  | pairsEndMarkersWithNewTunnel
  | proxiesAddressResolution
  | enrichesDownlink
  | givesBufferingActionRule
  | appliesPolicyBeforeHeader
  | givesSecondImportanceList
  | sendsImportanceListToIsmf
  | givesHeaderValue
  | givesTransportMode
  | givesThresholds
  | givesRttAndLoss
  | givesIndicatorAndThresholds
  | pairsLowLayerWithRedundant
  | weightsSumToHundred
  | reportsSessionEvent
  | givesTargetInSrr
  | givesDlPeriodicity
  | forwardsN9Packet
  | supportsTunnelHandling
  | supportsSmfForwarding
  | supportsDnRequestContainer
  | supportsLocalSteering
  | supportsVnGroupForwarding
  | supportsEasdfForwarding
  | namesPdrInUsageReport
  | namesUrrInUsageReport
  | givesStartEndTimes
  | givesUsableIpv4
  | startsDhcpv4
  | choosesDhcpByDnnConfiguration
  | asksAnchorToForwardDhcp
  | asksN6UpfToForwardDhcp
  | playsADhcpPart
  | retrievesStaticFromUdm
  | retrievesStaticFromServer
  | allocatesFromForeignPool
  | learnsUpfSupport
  | releasesTheAddress
  | choosesSourceByRoutingRules
  | prefersPreconfiguredRule
  | generatesRulesFromSdfTemplates
  | generatesRoutingRules
  | sendsRoutingRules
  | sendsRulesThroughTheUpf
  | sendsTheAdvertisement
  | choosesOtherIdentifier
  | sendsIpv6MessagesOverUpf
  | sendsIpv6MessagesOverAmf
  | takesDefaultFromTheShorter
  | solicitsMorePrefixes
  | servesPrefixDelegation
  | detectsUnstructuredFlows
  | keepsOldMacAssociation
  | buildsEndMarkers
  | forwardsMarkersToTheOldPath
  | acknowledgesPathSwitch
  | releasesTunnelsAtIdle
  | passesToTheBufferingUpf
  | buffersDownlink
  | establishesForwardingTunnel
  | transfersBufferedPackets
  | supportsBuffering
  | choosesSmfBuffering
  | decidesWhoCountsTheBuffer
  | reportsLaterArrival
  | reportsLaterDiscard
  | tellsTheNewBufferingState
  | forwardsBufferedToTheRan
  | usesOneUrrForBoth
  | hasTheAppId
  | hasTheSteeringIds
  | hasTheSteeringPolicy
  | cachesPfdsWithTimer
  | reportsExecutedActions
  | followsTheSuggestion
  | reportsRepeatedAction
  | turnsReportingOn
  | coordinatesForwarding
  | avoidsForwardingLoops
  | reactsToTopology
  | keepsUeAddress
  | configuresTargetAnchor
  | addsNewPdrBeforeDeletion
  | instructsUpfReplication
  | sendsPimToSession
  | sendsPimToSomeSession
  | receivesAnyMulticast
  | meshesTheUpfs
  | forwardsUnknownSource
  | usesSecondN6
  | endsSubscriptions
  | notifiesOfEndedSubscription
  | joinsReports
  | givesIndicatorElsewhere
  | leavesValueToIsmf
  | choosesResourcesByContext
  | sharesQosResources
  | enforcesBitrates
  | restartsInactivityTimer
  | sendsFinalUsageReport
  | addsMetadata
  | asksProxying
  | notifiesTheAf
  | givesTscTarget
  | reportsTscDirectly
  | placesIpups
  | deploysIpups
  | setsL2tpUp
  | givesL2tpInformation
  | givesPapChap
  | selectsUpfByL2tp
  | takesAddressFromLns
  | asksLnsForDns
  | reportsDnsOfLns
  | supportsOperatorFeatures
  | tellsOperatorCapabilities
  | selectsUpfByCapabilities
  | retrievesEdi
  | asksN6DelayOfCandidates
  | triggersN6Delay
  | triggersN6DelayByItself
  | reselectsByN6Delay
  | givesN6DelayByEdi
deriving DecidableEq

def PlaneDeed.all : List PlaneDeed := [.answersResolutionItself, .steersByDetection, .allocatesAnotherAddress, .listsRefusedTypes, .requestsARefusedType, .requestsTheOtherVersion, .managesAddressesByTheType, .allocatesAnIpv4Address, .allocatesAnIpv6Prefix, .handlesAddressMessages, .allocatesPrefixByAutoconfiguration, .configuresByStatelessDhcpv6, .delegatesByDhcpv6, .asksIpv4InEstablishment, .asksIpv4ByDhcpv4, .givesTheNullIpv4, .acceptsTheGivenIpv4, .tellsThePcfTheIpv4, .tellsThePcfTheIpv4Release, .servesDhcpToTheUe, .actsAsDhcpClient, .allocatesStaticAddress, .provisionsStaticThroughNef, .releasesForReestablishment, .givesTheIpIndex, .choosesAllocationByIndex, .allocatesFromAnchorPool, .takesAddressFromUpf, .takesAddressFromDn, .asksTheUpfOverN4, .sendsAddressRequestsToDn, .givesAPoolId, .selectsUpfByAllocation, .allocatesItselfInstead, .givesDnsServerInformation, .translatesAddresses, .solicitsAdvertisement, .givesAnInterfaceIdentifier, .baseIdentifierOnUeIds, .changesTheIdentifier, .checksReachability, .answersNeighborSolicitation, .assignsAShorterPrefix, .takesDelegationSpace, .keepsSpaceAggregatable, .excludesTheSessionPrefix, .asksPrefixExclusion, .followsRfc6603, .asksRapidCommit, .asksTunnelAllocation, .asksTunnelRelease, .managesTunnelSpace, .treatsByThePdr, .asksMacForwarding, .floodsToSessionsOfInstance, .floodsToN6AndOtherSessions, .floodsUnknownDestination, .repeatsOnTheIncomingPort, .crossesVlans, .dropsTheFrame, .followsTheResolutionRequest, .asksMacReports, .setsEthernetSessionInformation, .givesMacForwardingRules, .sendsEndMarkersAfterLastPdu, .relaysEndMarkers, .replacesTunnelAfterLastPdu, .tunnelsPerSession, .releasesTheN3Upf, .keepsTheIntermediateUpf, .removesInterUpfTunnel, .reallocatesInterUpfTunnel, .asksToBuffer, .asksArrivalReport, .asksDataSize, .reportsFirstArrival, .checksFirstForTheFlow, .appliesDownlinkNotification, .reportsFirstDiscard, .stopsBuffering, .controlsUplinkBuffering, .flushesUplinkFirst, .asksDownlinkToSmf, .sendsBufferedToUpf, .supportsChfAndPcf, .asksUpfBeyondUsage, .givesUrrs, .asksMonitoringReports, .makesUrrPerMonitoringKey, .asksChargingReports, .makesUrrPerChargingKey, .linksSeveralUrrs, .givesReportingTriggers, .supportsBothTriggerLevels, .givesVolumeTimeOrEvent, .basesThresholds, .asksReportWithDefaultThreshold, .supportsTrigger, .keepsAggregationLevels, .combinesForMonitoring, .combinesForCharging, .collectsAndReportsUsage, .weighsPduSetImportance, .asksToCopyMarking, .givesAveragingWindow, .activatesL4sMarking, .sendsL4sIndicator, .activatesHandlingPolicies, .decidesWhatToGive, .keepsPccToPdrMapping, .enforcesRedirection, .forwardsTrafficToSmf, .givesPfdsToSmf, .usesPfdAnalytics, .changesPfdsByAnalytics, .givesPfdsToUpf, .givesUpdatedPfds, .overwritesStoredPfds, .retrievesPfds, .notifiesHeaderEvents, .mixesForwardingMethods, .connectsAcrossSmfSets, .setsEthernetInfoOnInternalPdr, .updatesGroupRulesForMovedUe, .givesUnknownDestinationRules, .sendsUnknownToN6, .dropsUnknown, .spreadsBroadcastToLocalMembers, .spreadsBroadcastFromUe, .returnsBroadcastToSource, .processesACopy, .tagsBroadcastWithIngress, .installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs, .exposesEvents, .registersExposure, .subscribesDirectly, .subscribesThroughSmf, .notifiesTermination, .sendsRemainingData, .reportsBeforeWindowEnds, .givesReportingSuggestion, .exposesPrivateAddress, .givesPrivateAddress, .givesPublicAddress, .configuresQosMonitoring, .reportsMeasurementFailure, .reportsEachPeriod, .reportsReachedThreshold, .sendsSubsequentReport, .reportsToTarget, .reportsToSmf, .forwardsDefaultFlowIndication, .usesQosMonitoringReports, .usesExposureNotify, .activatesTrace, .deactivatesTrace, .startsSecondTrace, .addsAccessTunnel, .asksAccessAvailability, .exchangesContainers, .givesFarAndMar, .asksUpfForAddress, .givesPrefixLength, .givesProtocolDescription, .matchesByProtocolDescription, .givesExpeditedIndication, .matchesFqdnOnCiphered, .storesExtensionHeaders, .addsStoredExtensionHeaders, .storesIncomingMarking, .givesEpcOnlyQerFields, .insertsPpiUplink, .stopsTimeMeasurement, .addsTimestamps, .pairsEndMarkersWithNewTunnel, .proxiesAddressResolution, .enrichesDownlink, .givesBufferingActionRule, .appliesPolicyBeforeHeader, .givesSecondImportanceList, .sendsImportanceListToIsmf, .givesHeaderValue, .givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant, .weightsSumToHundred, .reportsSessionEvent, .givesTargetInSrr, .givesDlPeriodicity, .forwardsN9Packet, .supportsTunnelHandling, .supportsSmfForwarding, .supportsDnRequestContainer, .supportsLocalSteering, .supportsVnGroupForwarding, .supportsEasdfForwarding, .namesPdrInUsageReport, .namesUrrInUsageReport, .givesStartEndTimes, .givesUsableIpv4, .startsDhcpv4, .choosesDhcpByDnnConfiguration, .asksAnchorToForwardDhcp, .asksN6UpfToForwardDhcp, .playsADhcpPart, .retrievesStaticFromUdm, .retrievesStaticFromServer, .allocatesFromForeignPool, .learnsUpfSupport, .releasesTheAddress, .choosesSourceByRoutingRules, .prefersPreconfiguredRule, .generatesRulesFromSdfTemplates, .generatesRoutingRules, .sendsRoutingRules, .sendsRulesThroughTheUpf, .sendsTheAdvertisement, .choosesOtherIdentifier, .sendsIpv6MessagesOverUpf, .sendsIpv6MessagesOverAmf, .takesDefaultFromTheShorter, .solicitsMorePrefixes, .servesPrefixDelegation, .detectsUnstructuredFlows, .keepsOldMacAssociation, .buildsEndMarkers, .forwardsMarkersToTheOldPath, .acknowledgesPathSwitch, .releasesTunnelsAtIdle, .passesToTheBufferingUpf, .buffersDownlink, .establishesForwardingTunnel, .transfersBufferedPackets, .supportsBuffering, .choosesSmfBuffering, .decidesWhoCountsTheBuffer, .reportsLaterArrival, .reportsLaterDiscard, .tellsTheNewBufferingState, .forwardsBufferedToTheRan, .usesOneUrrForBoth, .hasTheAppId, .hasTheSteeringIds, .hasTheSteeringPolicy, .cachesPfdsWithTimer, .reportsExecutedActions, .followsTheSuggestion, .reportsRepeatedAction, .turnsReportingOn, .coordinatesForwarding, .avoidsForwardingLoops, .reactsToTopology, .keepsUeAddress, .configuresTargetAnchor, .addsNewPdrBeforeDeletion, .instructsUpfReplication, .sendsPimToSession, .sendsPimToSomeSession, .receivesAnyMulticast, .meshesTheUpfs, .forwardsUnknownSource, .usesSecondN6, .endsSubscriptions, .notifiesOfEndedSubscription, .joinsReports, .givesIndicatorElsewhere, .leavesValueToIsmf, .choosesResourcesByContext, .sharesQosResources, .enforcesBitrates, .restartsInactivityTimer, .sendsFinalUsageReport, .addsMetadata, .asksProxying, .notifiesTheAf, .givesTscTarget, .reportsTscDirectly, .placesIpups, .deploysIpups, .setsL2tpUp, .givesL2tpInformation, .givesPapChap, .selectsUpfByL2tp, .takesAddressFromLns, .asksLnsForDns, .reportsDnsOfLns, .supportsOperatorFeatures, .tellsOperatorCapabilities, .selectsUpfByCapabilities, .retrievesEdi, .asksN6DelayOfCandidates, .triggersN6Delay, .triggersN6DelayByItself, .reselectsByN6Delay, .givesN6DelayByEdi]
instance : Packs PlaneDeed := packsInTwo PlaneDeed.all .answersResolutionItself

/-- What holds when a node acts, in the user plane management (23.501 5.8).
* `proxyAskedForEthernetDnn`: the SMF asked the UPF to proxy ARP or IPv6 Neighbour Solicitation for an Ethernet DNN
* `resolutionRequestArrives`: an ARP request or IPv6 Neighbour Solicitation arrives at the UPF
* `detectionFeature`: the feature is traffic detection
* `reportingFeature`: the feature is traffic reporting
* `qosFeature`: the feature is QoS enforcement
* `routingFeature`: the feature is traffic routing
* `singleAddressSession`: the PDU session is of type IPv4, IPv4v6, or IPv6 without multi-homing
* `severalAnchorsByUlCl`: several PDU session anchors serve the PDU session because an uplink classifier was inserted
* `matchingRuleWithIpType`: a URSP rule other than the one that matches everything, or a UE local configuration, matches and gives the type IPv4, IPv6 or IPv4v6
* `noSpecificRuleMatches`: neither a URSP rule other than the one that matches everything, nor a UE local configuration, matches with an IP type
* `matchAllRuleExists`: a URSP rule with the traffic descriptor that matches everything exists
* `noMatchAllRule`: no URSP rule with the traffic descriptor that matches everything exists
* `typeInIpStack`: the IP stack of the UE supports this PDU session type
* `stackBothVersions`: the UE supports IPv4 and IPv6
* `stackOnlyIpv4`: the UE supports IPv4 only
* `stackOnlyIpv6`: the UE supports IPv6 only
* `stackUnknown`: the UE does not know which IP versions it supports, such as an MT that does not know the capability of its TE
* `answeringTheUe`: the SMF answers a PDU session establishment request of the UE
* `typeNamedNotAllowed`: the network named this type as not allowed for this DNN and S-NSSAI
* `needsOtherSingleVersion`: the first PDU session was established with one type and the UE needs a PDU session of another single IP version
* `typeSelected`: the SMF selected a PDU session type
* `ipv4Selected`: the selected type is IPv4
* `ipv6Selected`: the selected type is IPv6
* `ipv4v6Selected`: the selected type is IPv4v6
* `addressMessageFromUe`: a UE IP address management message comes from the UE
* `ipv6Supported`: IPv6 is supported
* `sessionEstablishing`: the UE establishes a PDU session
* `ueAskedDhcpv4`: the UE said that it wants its IPv4 address through DHCPv4 after the establishment
* `dhcpv4Allowed`: the 5GC supports DHCPv4 and allows it
* `ipv4GivenInEstablishment`: the network gave an IPv4 address during the establishment
* `dynamicPolicy`: dynamic policy provisioning is deployed
* `pcfNotToldAtEstablishment`: the PCF was not told the IPv4 address during the PDU session establishment
* `ipv4Allocated`: an IPv4 address was allocated
* `ipv4Released`: the IPv4 address was released
* `dhcpConfiguration`: the IP address is configured with DHCP
* `externalDhcp`: DHCP serves the addressing and parameter configuration assigned by the external data network
* `staticInSubscription`: the subscription in the UDM holds a static address or prefix
* `staticConfigured`: a static address or prefix is configured for the subscriber, the DNN and the S-NSSAI
* `staticAddressChanged`: the UDM notified a change of subscription that adds, removes or changes the static address or prefix
* `ipSessionEstablishing`: a PDU session of type IPv4, IPv6 or IPv4v6 is being established
* `pcfAddressNotYetKnown`: the PCF was not yet given an allocated UE IP address when the SMF starts the SM policy association
* `pcfAddressKnown`: the UE IP address was already allocated and given to the PCF when the SMF starts the SM policy association
* `fromThePcf`: the index comes from the PCF
* `indexFromBoth`: the SMF received a Subscriber's IP Index from both the UDM and the PCF
* `severalAllocationWays`: several allocation methods, or several instances of one, are supported
* `noStaticAddress`: no static IP address is used for the PDU session
* `addressFromUpf`: the UE IP address is obtained from the UPF
* `addressFromDn`: the UE IP address is obtained from the external data network
* `configuredForUpfAddresses`: the SMF is configured to obtain the UE IP addresses from the UPF
* `noFittingUpfAllocates`: no appropriate UPF supports the allocation of UE IP addresses
* `configuredToAllocate`: the SMF is configured to allocate UE IP addresses
* `notConfiguredToAllocate`: the SMF is not configured to allocate UE IP addresses
* `allocatingAddress`: the UPF allocates a UE IP address
* `dnsInformationConfigured`: the UPF has DNS server information for the network instance in its local configuration
* `noDnsInformationConfigured`: the UPF has no DNS server information for the network instance in its local configuration
* `statelessAutoconfiguration`: IPv6 stateless address autoconfiguration allocates the IPv6 address
* `afterEstablishment`: the PDU session is established
* `firstPrefixOfSession`: the prefix is the one allocated at the establishment of the PDU session
* `prefixForNewAnchor`: a new IPv6 prefix is allocated for a new PDU session anchor of a multi-homed PDU session
* `identifierGiven`: the SMF gave an interface identifier
* `buildsInterfaceIdentifier`: the UE builds an interface identifier
* `prefixAllocated`: an IPv6 prefix was allocated
* `solicitationFromUe`: a Neighbor Solicitation of the UE arrives
* `delegationSpaceGiven`: an IPv6 address space for delegation is given to the PDU session
* `ueSupportsExclusion`: the UE indicated that it supports prefix exclusion
* `delegatedHoldsSessionPrefix`: the prefix to delegate includes the /64 prefix of the PDU session
* `solicitsPrefixes`: the UE sends a DHCPv6 Solicit for more prefixes
* `exclusionUsed`: prefix exclusion is used
* `tunnelInfoNeeded`: new CN Tunnel Info is needed
* `sessionReleased`: the PDU session is released
* `upfLeavesThePath`: the UPF is removed from the user plane path of the PDU session
* `servesSessions`: the UPF serves PDU sessions
* `packetMatchesPdr`: a packet matches the detection information of a PDR
* `ethernetAnchor`: the UPF is the PSA of an Ethernet PDU session
* `macForwardingAsked`: the SMF asked the UPF to route by the MAC addresses that it detects
* `groupDestinationFromN6`: a downlink frame with a broadcast or multicast destination comes on an N6 network instance
* `groupDestinationFromSession`: an uplink frame with a broadcast or multicast destination comes on a PDU session over N3 or N9
* `unknownUnicastDestination`: a unicast frame comes whose destination MAC address was not learnt
* `floodsAFrame`: the UPF sends a frame to several PDU sessions or interfaces
* `taggedWithVlan`: the frame came with a VLAN ID
* `vlanNotRemoved`: the UPF was not told to remove the VLAN ID of incoming traffic
* `destinationIsIncomingPort`: the destination MAC address is on the PDU session or N6 interface on which the frame came
* `resolutionTraffic`: the frame is ARP or IPv6 Neighbour Solicitation traffic
* `smfAskedCacheOrRedirect`: the SMF asked to answer it from the local cache or to redirect it to the SMF
* `forEachSessionOfInstance`: the PDU sessions belong to the network instance and MAC learning in the UPF is wanted
* `unicastTraffic`: the traffic is unicast
* `macsReported`: the UPF reported the MAC addresses
* `handoverWithoutUpfChange`: an inter NG-RAN handover keeps the UPF
* `handoverWithN3UpfChange`: an inter NG-RAN handover changes the UPF terminating N3
* `upfBuildsMarkers`: the UPF builds the end markers (5.8.2.9.1)
* `smfBuildsMarkers`: the SMF builds the end markers (5.8.2.9.2)
* `endMarkersAsked`: the SMF asked the UPF to send end markers on the old path
* `oldN3Path`: the old path is N3, towards the source NG-RAN
* `oldN9Path`: the old path is N9, towards the source UPF
* `endMarkersOnN9`: end markers arrive on an N9 GTP-U tunnel
* `pathSwitchAsked`: the SMF asked the UPF to switch the path to new tunnel info
* `upConnectionDeactivated`: the UP connection of the PDU session is deactivated
* `ueLeftIntermediateArea`: the SMF, subscribed to location changes, learns that the UE left the service area of the intermediate UPF
* `bufferingInUpfDecided`: the SMF decided to buffer in the UPF
* `sdfBufferedWithDiscardReport`: the SMF asks the UPF to buffer the downlink packets of a service data flow and to report the first discarded one
* `arrivalReported`: the SMF asks for the report of the arrival of the first downlink packet
* `bufferingStarted`: the UPF has started buffering
* `firstDownlinkArrives`: the first downlink packet of a QoS flow or service data flow arrives
* `arrivalReportAsked`: the UPF is set up to report the arrival
* `noArrivalReportAsked`: the UPF is not set up to report the arrival
* `sdfReportReceived`: the SMF receives a Downlink Data Report for a service data flow
* `firstReportForFlow`: the report is the first one for the QoS flow
* `firstDiscardInPeriod`: the first buffered downlink packet of a service data flow in the configured period is discarded because the buffering time or amount is exceeded
* `discardReportAsked`: the UPF is set up to report the discard
* `noDiscardReportAsked`: the UPF is not set up to report the discard
* `longDeactivation`: the UP connection has been deactivated for a long time
* `applicationOfPccRule`: the uplink packets are those of an application associated to the PCC rule
* `uplinkBufferingStopped`: the buffering of uplink packets stops
* `bufferingInSmfDecided`: the SMF supports buffering and decided to buffer in the SMF
* `upConnectionActivated`: the UP connection of the PDU session is activated
* `bufferedStillValid`: the SMF holds buffered downlink packets whose buffering time has not run out
* `bufferedExpired`: the buffering time of the packets that the SMF holds has run out
* `pccOrQuotaTrigger`: PCC rules, preconfigured information or the quota management of the CHF call for usage reporting
* `usageMonitoring`: usage monitoring is needed
* `monitoringKeyInActiveRule`: an active PCC rule, preconfigured or from the PCF, has a Monitoring-key
* `chargingNeeded`: offline or online charging is needed
* `chargingKeyInActiveRule`: an active PCC rule, preconfigured or from the PCF, has a Charging key
* `urrGiven`: the SMF gives a Usage Reporting Rule
* `settingThreshold`: the SMF sets a threshold
* `nonBlockingAwaitingQuota`: the PCC rule says non-blocking for the service data flow handling while credit is requested, and the quota of the CHF has not come
* `periodicTrigger`: the trigger is periodic, with the period from the SMF
* `thresholdTrigger`: the trigger is a usage threshold from the SMF
* `onDemandTrigger`: the trigger is a report on demand from the SMF
* `settingReportingKeys`: the SMF sets the reporting keys of the Usage Reporting Rules
* `monitoringReported`: usage for a Monitoring key was reported
* `chargingReported`: usage for a Charging key was reported
* `forChargingOrPolicy`: the information serves charging or policy
* `qosFlowSetUp`: a QoS flow is set up
* `pduSetHandling`: PDU Set based Handling is active for the QoS flow
* `noPduSetHandling`: PDU Set based Handling is not active for the QoS flow
* `configuredForImportance`: the network is configured to take the PDU Set Importance into account for the marking
* `notConfiguredForImportance`: the network is not configured to take the PDU Set Importance into account for the marking
* `importanceListGiven`: the FAR has a list of marking values by PDU Set Importance
* `pduWithImportance`: the UPF handles a PDU with a PDU Set Importance value
* `intermediateSmfInserted`: an I-SMF and I-UPF are inserted in the PDU session
* `markingIndicationReceived`: the SMF told the I-SMF, with the Transport Level Marking Indication, that marking is applied to the QoS flow
* `noMarkingIndication`: the I-SMF did not get the Transport Level Marking Indication for the QoS flow
* `pduSessionSetUp`: a PDU session is set up
* `gbrFlow`: the QoS flow is a GBR QoS flow
* `windowNotConfigured`: the UPF has no Averaging window configured
* `windowDiffersFromDefault`: the Averaging window differs from the default one configured in the UPF
* `windowSameAsDefault`: the Averaging window is the default one configured in the UPF
* `threeGppAccess`: the QoS flow is on 3GPP access
* `nonThreeGppAccess`: the QoS flow is on non-3GPP access
* `l4sActivated`: the SMF decided to activate ECN marking for L4S
* `predefinedRuleChanges`: the PCF activates or deactivates a predefined PCC rule
* `appFiltersInUpf`: the application detection filters of the application identifier are configured in the UPF
* `appFiltersInSmf`: the application detection filter is configured in the SMF
* `ruleHasSteeringIds`: the rule has traffic steering policy identifiers
* `ruleHasSdfFilters`: the rule has service data flow filters
* `handlingPoliciesInUpf`: the rule has parameters for which traffic handling policies are configured in the UPF
* `dynamicRuleWithAppOrHandling`: a dynamic PCC rule from the PCF has an application identifier or parameters for traffic handling in the UPF
* `pccRuleReceived`: a PCC rule came over Npcf
* `redirectInformation`: the SMF receives redirect information in a dynamic PCC rule, or the PCF activates or deactivates a predefined redirection policy
* `redirectInSmf`: the redirection is enforced in the SMF
* `redirectInUpf`: the redirection is enforced in the UPF
* `destinationFromRuleOrSmf`: the redirect destination comes from the dynamic PCC rule or is configured in the SMF
* `smfPullsPfds`: the SMF asks for the PFDs
* `pushManagement`: the NEF manages the PFDs by pushing them
* `analyticsReceived`: the NEF (PFDF) got PFD determination analytics
* `activePdrWithAppId`: the UPF has active PDRs with the application identifier of the PFDs
* `pdrForNewAppId`: a PDR is given for an application identifier whose PFDs the UPF has not got
* `pfdUpdateFromNef`: the SMF receives an update of PFDs from the NEF (PFDF), pushed or pulled
* `pfdsReceived`: the UPF receives PFDs for an application identifier, from the same SMF or another one
* `pfdsToProvide`: the SMF gives PFDs of an application identifier
* `pfdsByLocalOam`: the PFDs are managed by local O&M procedures
* `headerValueRefersToSmf`: the Header Value refers to information that the SMF is to add
* `wantsHeaderNotifications`: the SMF wants notifications of the Handling of Payload Headers
* `headerReportingGiven`: the Header Handling Control Rule has Header Handling Reporting information
* `noHeaderReporting`: the Header Handling Control Rule has no Header Handling Reporting information
* `vnGroup`: the traffic is that of a 5G VN group
* `acrossSmfSets`: the 5G VN group spans several SMF sets
* `severalVnGroups`: more than one 5G VN group is supported in the PLMN
* `groupOnOnePsaOrNoN19`: all the PDU sessions of the group are on one PSA, or on several PSAs not linked by N19
* `vnMember`: the PDU session is that of a member of a 5G VN group
* `n19Forwarding`: N19-based forwarding is applied
* `memberViaN6`: a member is connected through N6
* `memberOrDeviceViaN6`: a member or a device is reached through N6
* `psaChangedSameAddress`: the PSA UPF of a UE was reallocated and its address stayed
* `unknownDestinationRuleGiven`: the SMF gives the rules for unknown destinations
* `n6ForwardingApplied`: N6-based forwarding is applied
* `n6ForwardingNotApplied`: local configuration of the SMF says that N6-based forwarding is not applied
* `replicationByPdrs`: the SMF replicates broadcast or multicast traffic with PDRs and FARs (5.8.2.13.3.2)
* `broadcastFromN19OrN6`: a broadcast packet of the group comes from N19 or N6
* `broadcastFromUe`: a broadcast packet comes from a UE over its PDU session of the group
* `broadcastPdrMatches`: a PDR that detects the broadcast packet matches
* `skipNotMatched`: the packet does not match the packet replication skip information
* `skipMatched`: the packet matches the packet replication skip information
* `multicastByPdrs`: the SMF replicates multicast traffic with PDRs and FARs
* `joinOrLeaveReported`: the UPF reported an IP multicast join or leave
* `supportsExposure`: the UPF supports data exposure over the service based interface
* `anyUeTarget`: the target of the collection of User Data Usage events is any UE
* `ipTargetWithoutArea`: the target of the collection of User Data Usage events is a UE IP address, and the subscription has no AoI, BSSID, SSID nor DNAI
* `ipTargetWithArea`: the target is a UE IP address and the subscription has an AoI, BSSID, SSID or DNAI
* `otherTarget`: the target of the collection of User Data Usage events is neither any UE nor a UE IP address
* `n4SessionReleased`: the N4 session is released
* `terminationIndicationReceived`: the UPF received the Subscription termination reporting indication
* `remainingDataIndication`: the UPF received the Remaining data reporting indication
* `remainingDataByConfiguration`: local configuration of the UPF asks for it
* `delayTolerant`: the Reporting urgency information says delay tolerant
* `naptDeployed`: the UPF is deployed with NAPT
* `nefAsksPrivateAddress`: the NEF asks with a public IP address and port
* `natDeployed`: the UPF is deployed with NAT
* `subscribeAsksPublicAddress`: a Nupf_EventExposure_Subscribe asks for it
* `noResultInPeriod`: no measurement result is available to the UPF within the reporting period
* `failureApplies`: the QoS monitoring parameter is one for which a measurement failure is reported
* `failureNotApplicable`: the QoS monitoring parameter is one for which a measurement failure report does not apply, such as congestion, PDV, data rate or available bitrate
* `periodicReporting`: the Reporting frequency is periodic
* `periodOver`: the reporting period is over
* `eventTriggered`: the Reporting frequency is event triggered
* `resultReachesThreshold`: the measurement result matches or exceeds the Reporting threshold
* `firstCrossing`: no report was sent for this threshold before
* `withinWaitingTime`: the Minimum waiting time since the last report is not over
* `waitingTimeOver`: the Minimum waiting time since the last report is over
* `targetGiven`: a Target of reporting was given
* `duplicateAsked`: the Duplicated notification information was given
* `noDuplicateAsked`: the Duplicated notification information was not given
* `noTargetGiven`: no Target of reporting was given
* `defaultFlowIndicated`: the indication of the QoS flow of the default QoS rule was given
* `notifyingReport`: the UPF sends a report in Nupf_EventExposure_Notify
* `reportToSmf`: the UPF reports to the SMF
* `reportToOtherNf`: the UPF reports to another NF than the SMF
* `upfSupportsTrace`: the UPF said that it supports Trace
* `upfWithoutTrace`: the UPF did not say that it supports Trace
* `traceActive`: a trace session is active for the N4 session
* `maSession`: the PDU session is an MA PDU session
* `bridgeSessionEstablished`: an N4 session for bridge or router management is established
* `pdrGiven`: the SMF gives a PDR
* `asksIpv6Prefix`: the SMF asks the UPF for an IPv6 prefix
* `unencryptedWithMarking`: the traffic is not encrypted and PDU Set identification, end of data burst, data burst size or time to next burst marking applies to the PDR
* `encryptedTraffic`: the traffic is encrypted end to end
* `matchingPackets`: the UPF matches packets to PDRs
* `sourceNotCore`: the Source interface of the PDR is not core side
* `fqdnFilterGiven`: the PDR has an FQDN filter for DNS queries
* `notPlainDnsQuery`: the packet is not a DNS query in the clear
* `removesOuterHeader`: the PDR asks to remove outer headers
* `createsOuterHeader`: the FAR asks to create an outer header
* `extensionKept`: extension headers were kept for this packet
* `deriveMarkingAsked`: the FAR asks to derive the outgoing marking from the incoming one
* `noEpcInterworking`: the QER does not serve interworking with EPC
* `uplinkPacket`: the packet is uplink
* `downlinkPacket`: the packet is downlink
* `noPacketsForInactivityTime`: no packets came for the Inactivity detection time
* `delayMonitoringEnabled`: QoS monitoring of packet delay is enabled for the traffic of the PDR
* `endMarkersAskedInFar`: the FAR asks to send end markers
* `proxyingRequested`: the FAR has the Request for Proxying in UPF
* `actionBuffer`: the action of the FAR is buffering
* `policyAndOuterHeader`: the FAR has a Forwarding policy and an Outer header creation
* `importanceListInFar`: the FAR has a list of marking values by PDU Set Importance
* `farToIsmf`: the SMF sends the FAR to the I-SMF over N16a
* `replaceAction`: the header handling action is Replace
* `mpquicSteering`: the Steering functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E
* `priorityBased`: the Steering Mode is Priority-based
* `fixedLoadBalancing`: the Steering Mode is Load Balancing with fixed split percentages
* `redundantMode`: the Steering Mode is Redundant
* `marGiven`: the SMF gives a MAR
* `loadBalancing`: the Steering Mode is Load Balancing
* `srrQosMonitoring`: the Session Reporting Rule asks for QoS monitoring per QoS flow
* `srrAccessAvailability`: the Session Reporting Rule asks for the changes of availability of an access of an MA PDU session
* `srrN6Measurement`: the Session Reporting Rule asks for N6 traffic parameter measurements of a QoS flow
* `periodicityFromPcf`: the SMF received the DL Periodicity from the PCF
* `packetOfNoActiveSession`: the packet belongs to no active PDU session
* `packetMalformed`: the packet is malformed
* `startStopTrigger`: the reporting trigger of the Usage Report is the start or stop of traffic detection
* `otherUsageTrigger`: the reporting trigger of the Usage Report is another one than the start or stop of traffic detection
* `noAllocationRequest`: the UE sent no request about the way to allocate its IP address
* `noUsableIpv4`: the UE got no IPv4 address in the PDU session establishment
* `staticNotInSubscription`: the subscription in the UDM holds no static address or prefix
* `staticInServer`: the DHCP or DN-AAA server has a static address or prefix configured for the subscriber, the DNN and the S-NSSAI
* `poolOfAnother`: the address belongs to an IP address pool that another entity controls, of the SMF, the UPF and an external server
* `l2tpWanted`: L2TP is to be used for the PDU session
* `asksBothVersions`: the UE asked for the type IPv4v6
* `asksOneVersion`: the UE asked for the type IPv4 or IPv6
* `dnnSupportsIt`: the DNN supports the IP version asked for
* `homeRoutedSession`: the PDU session is home routed
* `multiHomedSession`: the UE has an IPv6 multi-homed PDU session
* `bothRulesApply`: a routing rule received and a pre-configured one apply to the same traffic
* `makingRoutingRules`: the SMF generates routing rules for a source IPv6 prefix
* `sendingRoutingRules`: the SMF sends the UE routing rules
* `ipv6MessageExchanged`: a Router Solicitation, Router Advertisement, Neighbor Solicitation or Neighbor Advertisement is exchanged between the SMF and the UE
* `controlPlaneCiot`: the Control Plane CIoT 5GS Optimisation is enabled for the PDU session
* `advertisementReceived`: the UE received a Router Advertisement
* `shorterPrefixAssigned`: a network prefix shorter than /64 is assigned to the PDU session
* `autoconfigurationNotDone`: the UE has not completed the stateless autoconfiguration
* `solicitReceived`: the SMF received a DHCPv6 Solicit for more prefixes
* `delegating`: the SMF delegates prefixes to the UE
* `unstructuredSession`: the PDU session is of the Unstructured type
* `macUnseenForTheTime`: the MAC address was not seen as a source address in uplink traffic there for the pre-defined time
* `macSeenElsewhere`: the MAC address was seen under another PDU session or interface
* `frameFromN6`: a downlink frame comes on an N6 network instance
* `frameFromSession`: an uplink frame comes on a PDU session
* `knownUnicastDestination`: a unicast frame comes whose destination MAC address was learnt
* `pathSwitchDone`: the UPF answered that the path is switched
* `markersOfTheSmf`: end marker packets built by the SMF come to the UPF
* `ueEntersIdle`: the UE enters CM-IDLE
* `severalUpfs`: several UPFs serve the PDU session
* `mtTrafficAtAnchor`: mobile terminated traffic arrives at the PSA UPF
* `otherUpfBuffers`: another UPF of the PDU session buffers the downlink packets
* `n3UpfReleased`: the UPF that terminated N3 was released
* `n3UpfKept`: the UPF that terminates N3 was not released
* `connectedToTheReleased`: this UPF, a branching point, uplink classifier or anchor, was the one connected to the released UPF
* `terminatesN3`: this UPF terminates N3
* `activatedByDownlinkData`: the UP connection is activated because downlink data arrived
* `newN3Upf`: a new UPF is allocated to terminate N3
* `holdsBufferedPackets`: this UPF has buffered packets
* `smfWithoutBuffering`: the SMF does not support buffering
* `smfWithBuffering`: the SMF supports buffering
* `arrivalAlreadyReported`: the arrival of the first downlink packet of this QoS flow or service data flow was reported since the buffering was last activated
* `discardAlreadyReported`: the first discarded packet of this service data flow in the configured period was already reported
* `bufferingReactivated`: the SMF ended the buffering at the UPF and then activated it again
* `upfWasBuffering`: the UPF was buffering for the PDU session
* `smfBufferedArrives`: downlink packets that the SMF had buffered come to the UPF
* `sameMeasurementFits`: the same PDRs, measurement method, trigger and threshold apply for usage monitoring and for charging
* `steeringPolicyUsed`: traffic steering policies are used
* `pfdsRetrieved`: PFDs were retrieved from the NEF (PFDF)
* `noPfdsCached`: the SMF has no PFDs cached for the application identifier
* `nefPfdsExist`: there are PFDs retrieved from the NEF (PFDF) for the application identifier
* `nefPfdsRemoved`: all the PFDs retrieved from the NEF (PFDF) for the application identifier are removed
* `importanceWeighed`: the SMF took the PDU Set Importance into account for the marking values
* `headerControlInRule`: a PCC rule has Header Handling Control information
* `actionExecuted`: the UPF executed a header handling action for which reporting is requested
* `suggestionReceived`: the header handling reporting has Reporting suggestion information
* `oneTimeReport`: One-time-report was indicated for the action
* `occurrenceReported`: the first occurrence of the action for the packet flow was reported
* `oneSmfServes`: a single SMF serves the DNN and S-NSSAI of the group
* `severalPsas`: PDU sessions of the group are on different PSA UPFs
* `groupOverN19`: the group is on several PSAs linked by N19
* `macsGivenInPdrs`: the SMF gives in downlink PDRs the MAC addresses reported by the UPF
* `topologyChanges`: the topology of the Ethernet network changes
* `psaChanged`: the PSA UPF of a UE of the group changes
* `noN6Forwarding`: N6-based forwarding is not used
* `oldPdrStillThere`: the PDR that detects the traffic towards the UE by its old path is still in the group-level N4 session of this UPF
* `ipMulticastManaged`: the SMF had the UPF manage the IP multicast traffic
* `multicastArrives`: IP multicast traffic comes from a PDU session or the N6 interface
* `sourceSpecific`: the IGMP or MLD signalling is for Source Specific Multicast
* `notSourceSpecific`: the IGMP or MLD signalling is not for Source Specific Multicast
* `n19Used`: N19 is used
* `sourceUnknown`: the SMF and the UPF do not know the source address of the broadcast or multicast packet
* `internalInterfaceRules`: a rule of a 5G VN group is about the internal interface of the UPF
* `userDataUsage`: the subscription is to User Data Usage events, measures or trends
* `otherEvent`: the subscription is to an event that is not a User Data Usage event
* `concatenationAllowed`: the Reporting suggestion information allows the joining of reports
* `concatenationNotAllowed`: no Reporting suggestion information allows the joining of reports
* `severalReports`: several reports of the same event are due to the same notification endpoint
* `subscribedThroughSmf`: the SMF received a subscription of a consumer to the QoS monitoring event of the UPF
* `terminationSent`: the UPF sends a notification with a subscription termination indication
* `farForwards`: the action of the FAR is to forward
* `farDuplicates`: the action of the FAR is to duplicate
* `notLoadBalancing`: the Steering Mode is not Load Balancing
* `activatingTrace`: the SMF activates a trace session
* `n4SessionSetUp`: an N4 session is set up
* `ruleOverN16a`: the SMF sends the rule to an I-SMF over N16a, in the architecture of 5.34
* `notOverN16a`: the rule goes to a UPF over N4
* `severalPdrsOneQer`: several PDRs refer to the same QER
* `qerHasQfi`: the QER of the packet has a QFI
* `qerHasPpi`: the QER of the packet has a Paging Policy Indicator
* `qerHasBitrates`: the QER has a maximum or guaranteed bitrate
* `unmarkedPdu`: the PDU does not belong to a PDU Set
* `packetSent`: a packet has been transmitted
* `inactivityTimeGiven`: the URR has an Inactivity detection time
* `urrRemoved`: the URR is removed
* `urrNoLongerNamed`: no PDR of the N4 session refers to the URR any more
* `metadataInFar`: the FAR has Metadata
* `notEthernet`: the PDU session is not of the Ethernet type
* `actionWithoutReference`: a header handling action is requested without a Header Handling Control Reference
* `pmicPresent`: the TSC Management Information has a Port Management Information Container
* `upfRedirectsTsc`: the UPF supports the direct reporting of TSC management events through Nupf
* `upfCannotRedirectTsc`: the UPF does not support the direct reporting of TSC management events through Nupf
* `tscTargetGiven`: the SMF gave the notification target address for the PMIC and UMIC events
* `noTscTarget`: the SMF gave no notification target address for the PMIC and UMIC events
* `srrEventDetected`: the UPF detected an event of a Session Reporting Rule
* `interPlmnSession`: the user plane of the PDU session crosses the border to another PLMN
* `l2tpAsked`: the SMF asked for L2TP in the N4 session establishment
* `l2tpNotAsked`: the SMF did not ask for L2TP
* `papChapFromUe`: the UE gave PAP or CHAP information in its PDU session establishment request
* `noPapChapFromUe`: the UE gave no PAP or CHAP information
* `addressAskedOfUpf`: the SMF asked the UPF to allocate the UE IP address
* `dnsAskedOfUpf`: the SMF asked the UPF for DNS addresses
* `dnsOfLnsReceived`: the UPF got DNS addresses from the LNS after the SMF asked for them
* `hasOperatorFeatures`: the UPF supports features that the operator defines, or standard features in part
* `capabilitiesKnown`: the SMF knows the operator configurable capabilities of UPFs
* `n6DelayWanted`: the N6 delay is to be measured
* `assistanceProvided`: the SMF has the N6 delay measurement assistance information of the EAS Deployment Information
* `n6DelayReported`: the SMF has N6 delay measurement results
* `givesDelayInformation`: the AF provides the information to support the N6 delay measurement
From: 23.501 5.8 -/
inductive PlaneCase where
  | proxyAskedForEthernetDnn
  | resolutionRequestArrives
  | detectionFeature
  | reportingFeature
  | qosFeature
  | routingFeature
  | singleAddressSession
  | severalAnchorsByUlCl
  | matchingRuleWithIpType
  | noSpecificRuleMatches
  | matchAllRuleExists
  | noMatchAllRule
  | typeInIpStack
  | stackBothVersions
  | stackOnlyIpv4
  | stackOnlyIpv6
  | stackUnknown
  | answeringTheUe
  | typeNamedNotAllowed
  | needsOtherSingleVersion
  | typeSelected
  | ipv4Selected
  | ipv6Selected
  | ipv4v6Selected
  | addressMessageFromUe
  | ipv6Supported
  | sessionEstablishing
  | ueAskedDhcpv4
  | dhcpv4Allowed
  | ipv4GivenInEstablishment
  | dynamicPolicy
  | pcfNotToldAtEstablishment
  | ipv4Allocated
  | ipv4Released
  | dhcpConfiguration
  | externalDhcp
  | staticInSubscription
  | staticConfigured
  | staticAddressChanged
  | ipSessionEstablishing
  | pcfAddressNotYetKnown
  | pcfAddressKnown
  | fromThePcf
  | indexFromBoth
  | severalAllocationWays
  | noStaticAddress
  | addressFromUpf
  | addressFromDn
  | configuredForUpfAddresses
  | noFittingUpfAllocates
  | configuredToAllocate
  | notConfiguredToAllocate
  | allocatingAddress
  | dnsInformationConfigured
  | noDnsInformationConfigured
  | statelessAutoconfiguration
  | afterEstablishment
  | firstPrefixOfSession
  | prefixForNewAnchor
  | identifierGiven
  | buildsInterfaceIdentifier
  | prefixAllocated
  | solicitationFromUe
  | delegationSpaceGiven
  | ueSupportsExclusion
  | delegatedHoldsSessionPrefix
  | solicitsPrefixes
  | exclusionUsed
  | tunnelInfoNeeded
  | sessionReleased
  | upfLeavesThePath
  | servesSessions
  | packetMatchesPdr
  | ethernetAnchor
  | macForwardingAsked
  | groupDestinationFromN6
  | groupDestinationFromSession
  | unknownUnicastDestination
  | floodsAFrame
  | taggedWithVlan
  | vlanNotRemoved
  | destinationIsIncomingPort
  | resolutionTraffic
  | smfAskedCacheOrRedirect
  | forEachSessionOfInstance
  | unicastTraffic
  | macsReported
  | handoverWithoutUpfChange
  | handoverWithN3UpfChange
  | upfBuildsMarkers
  | smfBuildsMarkers
  | endMarkersAsked
  | oldN3Path
  | oldN9Path
  | endMarkersOnN9
  | pathSwitchAsked
  | upConnectionDeactivated
  | ueLeftIntermediateArea
  | bufferingInUpfDecided
  | sdfBufferedWithDiscardReport
  | arrivalReported
  | bufferingStarted
  | firstDownlinkArrives
  | arrivalReportAsked
  | noArrivalReportAsked
  | sdfReportReceived
  | firstReportForFlow
  | firstDiscardInPeriod
  | discardReportAsked
  | noDiscardReportAsked
  | longDeactivation
  | applicationOfPccRule
  | uplinkBufferingStopped
  | bufferingInSmfDecided
  | upConnectionActivated
  | bufferedStillValid
  | bufferedExpired
  | pccOrQuotaTrigger
  | usageMonitoring
  | monitoringKeyInActiveRule
  | chargingNeeded
  | chargingKeyInActiveRule
  | urrGiven
  | settingThreshold
  | nonBlockingAwaitingQuota
  | periodicTrigger
  | thresholdTrigger
  | onDemandTrigger
  | settingReportingKeys
  | monitoringReported
  | chargingReported
  | forChargingOrPolicy
  | qosFlowSetUp
  | pduSetHandling
  | noPduSetHandling
  | configuredForImportance
  | notConfiguredForImportance
  | importanceListGiven
  | pduWithImportance
  | intermediateSmfInserted
  | markingIndicationReceived
  | noMarkingIndication
  | pduSessionSetUp
  | gbrFlow
  | windowNotConfigured
  | windowDiffersFromDefault
  | windowSameAsDefault
  | threeGppAccess
  | nonThreeGppAccess
  | l4sActivated
  | predefinedRuleChanges
  | appFiltersInUpf
  | appFiltersInSmf
  | ruleHasSteeringIds
  | ruleHasSdfFilters
  | handlingPoliciesInUpf
  | dynamicRuleWithAppOrHandling
  | pccRuleReceived
  | redirectInformation
  | redirectInSmf
  | redirectInUpf
  | destinationFromRuleOrSmf
  | smfPullsPfds
  | pushManagement
  | analyticsReceived
  | activePdrWithAppId
  | pdrForNewAppId
  | pfdUpdateFromNef
  | pfdsReceived
  | pfdsToProvide
  | pfdsByLocalOam
  | headerValueRefersToSmf
  | wantsHeaderNotifications
  | headerReportingGiven
  | noHeaderReporting
  | vnGroup
  | acrossSmfSets
  | severalVnGroups
  | groupOnOnePsaOrNoN19
  | vnMember
  | n19Forwarding
  | memberViaN6
  | memberOrDeviceViaN6
  | psaChangedSameAddress
  | unknownDestinationRuleGiven
  | n6ForwardingApplied
  | n6ForwardingNotApplied
  | replicationByPdrs
  | broadcastFromN19OrN6
  | broadcastFromUe
  | broadcastPdrMatches
  | skipNotMatched
  | skipMatched
  | multicastByPdrs
  | joinOrLeaveReported
  | supportsExposure
  | anyUeTarget
  | ipTargetWithoutArea
  | ipTargetWithArea
  | otherTarget
  | n4SessionReleased
  | terminationIndicationReceived
  | remainingDataIndication
  | remainingDataByConfiguration
  | delayTolerant
  | naptDeployed
  | nefAsksPrivateAddress
  | natDeployed
  | subscribeAsksPublicAddress
  | noResultInPeriod
  | failureApplies
  | failureNotApplicable
  | periodicReporting
  | periodOver
  | eventTriggered
  | resultReachesThreshold
  | firstCrossing
  | withinWaitingTime
  | waitingTimeOver
  | targetGiven
  | duplicateAsked
  | noDuplicateAsked
  | noTargetGiven
  | defaultFlowIndicated
  | notifyingReport
  | reportToSmf
  | reportToOtherNf
  | upfSupportsTrace
  | upfWithoutTrace
  | traceActive
  | maSession
  | bridgeSessionEstablished
  | pdrGiven
  | asksIpv6Prefix
  | unencryptedWithMarking
  | encryptedTraffic
  | matchingPackets
  | sourceNotCore
  | fqdnFilterGiven
  | notPlainDnsQuery
  | removesOuterHeader
  | createsOuterHeader
  | extensionKept
  | deriveMarkingAsked
  | noEpcInterworking
  | uplinkPacket
  | downlinkPacket
  | noPacketsForInactivityTime
  | delayMonitoringEnabled
  | endMarkersAskedInFar
  | proxyingRequested
  | actionBuffer
  | policyAndOuterHeader
  | importanceListInFar
  | farToIsmf
  | replaceAction
  | mpquicSteering
  | priorityBased
  | fixedLoadBalancing
  | redundantMode
  | marGiven
  | loadBalancing
  | srrQosMonitoring
  | srrAccessAvailability
  | srrN6Measurement
  | periodicityFromPcf
  | packetOfNoActiveSession
  | packetMalformed
  | startStopTrigger
  | otherUsageTrigger
  | noAllocationRequest
  | noUsableIpv4
  | staticNotInSubscription
  | staticInServer
  | poolOfAnother
  | l2tpWanted
  | asksBothVersions
  | asksOneVersion
  | dnnSupportsIt
  | homeRoutedSession
  | multiHomedSession
  | bothRulesApply
  | makingRoutingRules
  | sendingRoutingRules
  | ipv6MessageExchanged
  | controlPlaneCiot
  | advertisementReceived
  | shorterPrefixAssigned
  | autoconfigurationNotDone
  | solicitReceived
  | delegating
  | unstructuredSession
  | macUnseenForTheTime
  | macSeenElsewhere
  | frameFromN6
  | frameFromSession
  | knownUnicastDestination
  | pathSwitchDone
  | markersOfTheSmf
  | ueEntersIdle
  | severalUpfs
  | mtTrafficAtAnchor
  | otherUpfBuffers
  | n3UpfReleased
  | n3UpfKept
  | connectedToTheReleased
  | terminatesN3
  | activatedByDownlinkData
  | newN3Upf
  | holdsBufferedPackets
  | smfWithoutBuffering
  | smfWithBuffering
  | arrivalAlreadyReported
  | discardAlreadyReported
  | bufferingReactivated
  | upfWasBuffering
  | smfBufferedArrives
  | sameMeasurementFits
  | steeringPolicyUsed
  | pfdsRetrieved
  | noPfdsCached
  | nefPfdsExist
  | nefPfdsRemoved
  | importanceWeighed
  | headerControlInRule
  | actionExecuted
  | suggestionReceived
  | oneTimeReport
  | occurrenceReported
  | oneSmfServes
  | severalPsas
  | groupOverN19
  | macsGivenInPdrs
  | topologyChanges
  | psaChanged
  | noN6Forwarding
  | oldPdrStillThere
  | ipMulticastManaged
  | multicastArrives
  | sourceSpecific
  | notSourceSpecific
  | n19Used
  | sourceUnknown
  | internalInterfaceRules
  | userDataUsage
  | otherEvent
  | concatenationAllowed
  | concatenationNotAllowed
  | severalReports
  | subscribedThroughSmf
  | terminationSent
  | farForwards
  | farDuplicates
  | notLoadBalancing
  | activatingTrace
  | n4SessionSetUp
  | ruleOverN16a
  | notOverN16a
  | severalPdrsOneQer
  | qerHasQfi
  | qerHasPpi
  | qerHasBitrates
  | unmarkedPdu
  | packetSent
  | inactivityTimeGiven
  | urrRemoved
  | urrNoLongerNamed
  | metadataInFar
  | notEthernet
  | actionWithoutReference
  | pmicPresent
  | upfRedirectsTsc
  | upfCannotRedirectTsc
  | tscTargetGiven
  | noTscTarget
  | srrEventDetected
  | interPlmnSession
  | l2tpAsked
  | l2tpNotAsked
  | papChapFromUe
  | noPapChapFromUe
  | addressAskedOfUpf
  | dnsAskedOfUpf
  | dnsOfLnsReceived
  | hasOperatorFeatures
  | capabilitiesKnown
  | n6DelayWanted
  | assistanceProvided
  | n6DelayReported
  | givesDelayInformation
deriving DecidableEq

def PlaneCase.all : List PlaneCase := [.proxyAskedForEthernetDnn, .resolutionRequestArrives, .detectionFeature, .reportingFeature, .qosFeature, .routingFeature, .singleAddressSession, .severalAnchorsByUlCl, .matchingRuleWithIpType, .noSpecificRuleMatches, .matchAllRuleExists, .noMatchAllRule, .typeInIpStack, .stackBothVersions, .stackOnlyIpv4, .stackOnlyIpv6, .stackUnknown, .answeringTheUe, .typeNamedNotAllowed, .needsOtherSingleVersion, .typeSelected, .ipv4Selected, .ipv6Selected, .ipv4v6Selected, .addressMessageFromUe, .ipv6Supported, .sessionEstablishing, .ueAskedDhcpv4, .dhcpv4Allowed, .ipv4GivenInEstablishment, .dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated, .ipv4Released, .dhcpConfiguration, .externalDhcp, .staticInSubscription, .staticConfigured, .staticAddressChanged, .ipSessionEstablishing, .pcfAddressNotYetKnown, .pcfAddressKnown, .fromThePcf, .indexFromBoth, .severalAllocationWays, .noStaticAddress, .addressFromUpf, .addressFromDn, .configuredForUpfAddresses, .noFittingUpfAllocates, .configuredToAllocate, .notConfiguredToAllocate, .allocatingAddress, .dnsInformationConfigured, .noDnsInformationConfigured, .statelessAutoconfiguration, .afterEstablishment, .firstPrefixOfSession, .prefixForNewAnchor, .identifierGiven, .buildsInterfaceIdentifier, .prefixAllocated, .solicitationFromUe, .delegationSpaceGiven, .ueSupportsExclusion, .delegatedHoldsSessionPrefix, .solicitsPrefixes, .exclusionUsed, .tunnelInfoNeeded, .sessionReleased, .upfLeavesThePath, .servesSessions, .packetMatchesPdr, .ethernetAnchor, .macForwardingAsked, .groupDestinationFromN6, .groupDestinationFromSession, .unknownUnicastDestination, .floodsAFrame, .taggedWithVlan, .vlanNotRemoved, .destinationIsIncomingPort, .resolutionTraffic, .smfAskedCacheOrRedirect, .forEachSessionOfInstance, .unicastTraffic, .macsReported, .handoverWithoutUpfChange, .handoverWithN3UpfChange, .upfBuildsMarkers, .smfBuildsMarkers, .endMarkersAsked, .oldN3Path, .oldN9Path, .endMarkersOnN9, .pathSwitchAsked, .upConnectionDeactivated, .ueLeftIntermediateArea, .bufferingInUpfDecided, .sdfBufferedWithDiscardReport, .arrivalReported, .bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked, .noArrivalReportAsked, .sdfReportReceived, .firstReportForFlow, .firstDiscardInPeriod, .discardReportAsked, .noDiscardReportAsked, .longDeactivation, .applicationOfPccRule, .uplinkBufferingStopped, .bufferingInSmfDecided, .upConnectionActivated, .bufferedStillValid, .bufferedExpired, .pccOrQuotaTrigger, .usageMonitoring, .monitoringKeyInActiveRule, .chargingNeeded, .chargingKeyInActiveRule, .urrGiven, .settingThreshold, .nonBlockingAwaitingQuota, .periodicTrigger, .thresholdTrigger, .onDemandTrigger, .settingReportingKeys, .monitoringReported, .chargingReported, .forChargingOrPolicy, .qosFlowSetUp, .pduSetHandling, .noPduSetHandling, .configuredForImportance, .notConfiguredForImportance, .importanceListGiven, .pduWithImportance, .intermediateSmfInserted, .markingIndicationReceived, .noMarkingIndication, .pduSessionSetUp, .gbrFlow, .windowNotConfigured, .windowDiffersFromDefault, .windowSameAsDefault, .threeGppAccess, .nonThreeGppAccess, .l4sActivated, .predefinedRuleChanges, .appFiltersInUpf, .appFiltersInSmf, .ruleHasSteeringIds, .ruleHasSdfFilters, .handlingPoliciesInUpf, .dynamicRuleWithAppOrHandling, .pccRuleReceived, .redirectInformation, .redirectInSmf, .redirectInUpf, .destinationFromRuleOrSmf, .smfPullsPfds, .pushManagement, .analyticsReceived, .activePdrWithAppId, .pdrForNewAppId, .pfdUpdateFromNef, .pfdsReceived, .pfdsToProvide, .pfdsByLocalOam, .headerValueRefersToSmf, .wantsHeaderNotifications, .headerReportingGiven, .noHeaderReporting, .vnGroup, .acrossSmfSets, .severalVnGroups, .groupOnOnePsaOrNoN19, .vnMember, .n19Forwarding, .memberViaN6, .memberOrDeviceViaN6, .psaChangedSameAddress, .unknownDestinationRuleGiven, .n6ForwardingApplied, .n6ForwardingNotApplied, .replicationByPdrs, .broadcastFromN19OrN6, .broadcastFromUe, .broadcastPdrMatches, .skipNotMatched, .skipMatched, .multicastByPdrs, .joinOrLeaveReported, .supportsExposure, .anyUeTarget, .ipTargetWithoutArea, .ipTargetWithArea, .otherTarget, .n4SessionReleased, .terminationIndicationReceived, .remainingDataIndication, .remainingDataByConfiguration, .delayTolerant, .naptDeployed, .nefAsksPrivateAddress, .natDeployed, .subscribeAsksPublicAddress, .noResultInPeriod, .failureApplies, .failureNotApplicable, .periodicReporting, .periodOver, .eventTriggered, .resultReachesThreshold, .firstCrossing, .withinWaitingTime, .waitingTimeOver, .targetGiven, .duplicateAsked, .noDuplicateAsked, .noTargetGiven, .defaultFlowIndicated, .notifyingReport, .reportToSmf, .reportToOtherNf, .upfSupportsTrace, .upfWithoutTrace, .traceActive, .maSession, .bridgeSessionEstablished, .pdrGiven, .asksIpv6Prefix, .unencryptedWithMarking, .encryptedTraffic, .matchingPackets, .sourceNotCore, .fqdnFilterGiven, .notPlainDnsQuery, .removesOuterHeader, .createsOuterHeader, .extensionKept, .deriveMarkingAsked, .noEpcInterworking, .uplinkPacket, .downlinkPacket, .noPacketsForInactivityTime, .delayMonitoringEnabled, .endMarkersAskedInFar, .proxyingRequested, .actionBuffer, .policyAndOuterHeader, .importanceListInFar, .farToIsmf, .replaceAction, .mpquicSteering, .priorityBased, .fixedLoadBalancing, .redundantMode, .marGiven, .loadBalancing, .srrQosMonitoring, .srrAccessAvailability, .srrN6Measurement, .periodicityFromPcf, .packetOfNoActiveSession, .packetMalformed, .startStopTrigger, .otherUsageTrigger, .noAllocationRequest, .noUsableIpv4, .staticNotInSubscription, .staticInServer, .poolOfAnother, .l2tpWanted, .asksBothVersions, .asksOneVersion, .dnnSupportsIt, .homeRoutedSession, .multiHomedSession, .bothRulesApply, .makingRoutingRules, .sendingRoutingRules, .ipv6MessageExchanged, .controlPlaneCiot, .advertisementReceived, .shorterPrefixAssigned, .autoconfigurationNotDone, .solicitReceived, .delegating, .unstructuredSession, .macUnseenForTheTime, .macSeenElsewhere, .frameFromN6, .frameFromSession, .knownUnicastDestination, .pathSwitchDone, .markersOfTheSmf, .ueEntersIdle, .severalUpfs, .mtTrafficAtAnchor, .otherUpfBuffers, .n3UpfReleased, .n3UpfKept, .connectedToTheReleased, .terminatesN3, .activatedByDownlinkData, .newN3Upf, .holdsBufferedPackets, .smfWithoutBuffering, .smfWithBuffering, .arrivalAlreadyReported, .discardAlreadyReported, .bufferingReactivated, .upfWasBuffering, .smfBufferedArrives, .sameMeasurementFits, .steeringPolicyUsed, .pfdsRetrieved, .noPfdsCached, .nefPfdsExist, .nefPfdsRemoved, .importanceWeighed, .headerControlInRule, .actionExecuted, .suggestionReceived, .oneTimeReport, .occurrenceReported, .oneSmfServes, .severalPsas, .groupOverN19, .macsGivenInPdrs, .topologyChanges, .psaChanged, .noN6Forwarding, .oldPdrStillThere, .ipMulticastManaged, .multicastArrives, .sourceSpecific, .notSourceSpecific, .n19Used, .sourceUnknown, .internalInterfaceRules, .userDataUsage, .otherEvent, .concatenationAllowed, .concatenationNotAllowed, .severalReports, .subscribedThroughSmf, .terminationSent, .farForwards, .farDuplicates, .notLoadBalancing, .activatingTrace, .n4SessionSetUp, .ruleOverN16a, .notOverN16a, .severalPdrsOneQer, .qerHasQfi, .qerHasPpi, .qerHasBitrates, .unmarkedPdu, .packetSent, .inactivityTimeGiven, .urrRemoved, .urrNoLongerNamed, .metadataInFar, .notEthernet, .actionWithoutReference, .pmicPresent, .upfRedirectsTsc, .upfCannotRedirectTsc, .tscTargetGiven, .noTscTarget, .srrEventDetected, .interPlmnSession, .l2tpAsked, .l2tpNotAsked, .papChapFromUe, .noPapChapFromUe, .addressAskedOfUpf, .dnsAskedOfUpf, .dnsOfLnsReceived, .hasOperatorFeatures, .capabilitiesKnown, .n6DelayWanted, .assistanceProvided, .n6DelayReported, .givesDelayInformation]
instance : Packs PlaneCase := packsInTwo PlaneCase.all .proxyAskedForEthernetDnn

/-- What a node sends, stores, chooses or forwards in the user plane management, when 23.501 5.8 says which values it has.
* `typeRequest`: the PDU session establishment request of the UE
* `typeChoice`: the PDU session type that the SMF selects
* `createRequestToHome`: the request of the V-SMF to the H-SMF for the PDU session
* `acceptToUe`: the acceptance of the PDU session that goes to the UE
* `addressAllocation`: the allocation of an address or prefix to the PDU session
* `allocationChoice`: the choice of the way in which the IP address is allocated
* `routerAdvertisement`: a Router Advertisement of the SMF
* `fullAddress`: a full IPv6 address that the UE builds
* `identifierForUe`: the interface identifier that the SMF gives the UE
* `linkLocalAddress`: the link-local address of the UE
* `prefixRecord`: what the SMF records of an allocated prefix
* `delegatedSpace`: the prefixes that the SMF delegates
* `dhcpv6Reply`: the DHCPv6 Reply to a Solicit
* `detectionRule`: a PDR that the SMF gives the UPF
* `forwardingRule`: a FAR that the SMF gives the UPF for the traffic of a PDR
* `macEntry`: an entry of the MAC addresses that the UPF has learnt
* `forwardedFrame`: a unicast frame that the UPF forwards
* `pathSwitchRequest`: the N4 Session Modification Request that switches a path
* `newPath`: the tunnel towards which the UPF sends after the switch of the path
* `endMarkerSet`: the tunnels on which the UPF sends end markers
* `keyRecord`: what the SMF keeps of the relation between a key and its Usage Reporting Rule
* `usageRule`: a Usage Reporting Rule that the SMF gives the UPF
* `markingBasis`: what the SMF goes by for the transport level marking value of a QoS flow
* `flowRules`: the N4 rules for the PDU session and its QoS flows
* `outgoingPacket`: a packet that the UPF sends into a tunnel
* `predefinedRuleParts`: what the SMF gives the UPF for a predefined PCC rule
* `dynamicRuleParts`: what the SMF gives the UPF for a dynamic PCC rule
* `redirectionRule`: what the SMF gives the UPF for the redirection
* `pfdSet`: the PFDs of an application identifier that the SMF gives the UPF
* `uplinkFarOfRule`: the FAR of the UL PDR of the PCC rule
* `downlinkFarOfRule`: the FAR of the DL PDR of the PCC rule
* `headerRule`: a Header Handling Control Rule of the SMF
* `groupSessions`: the group-level N4 sessions that the SMF creates for a 5G VN group
* `internalPdr`: a PDR whose Source Interface is 5G VN internal
* `internalFar`: a FAR whose Destination Interface is 5G VN internal
* `memberUplinkPdr`: the PDR for the packets from a member
* `memberUplinkFar`: its FAR
* `memberDownlinkPdr`: the PDR for the packets to a member
* `memberDownlinkFar`: its FAR
* `n19InPdr`: the PDR for the packets from an N19 tunnel
* `n19InFar`: its FAR
* `n19OutPdr`: the PDR for the packets to members anchored at the UPF behind an N19 tunnel
* `n19OutFar`: its FAR
* `n6InPdr`: the PDR for the packets from a member connected through N6
* `n6InFar`: its FAR
* `n6OutPdr`: the PDR for the packets to a member or device reached through N6
* `n6OutFar`: its FAR
* `unknownPdr`: the PDR for the packets with an unknown destination address
* `deletedPdrs`: the UPFs in whose group-level session the SMF deletes the PDR for the traffic towards the UE
* `movedPdrs`: the UPFs in whose group-level session the SMF then adds or updates this PDR, with its FAR
* `replicatedMulticast`: the copies of an IP multicast packet that the UPF sends
* `memberBroadcastPdr`: the PDR for the broadcast packets to a member
* `memberBroadcastFar`: its FAR
* `n19BroadcastInPdr`: the PDR for the broadcast packets from an N19 tunnel
* `n19BroadcastInFar`: its FAR
* `n19BroadcastOutPdr`: the PDR for the broadcast packets to the other UPFs
* `n19BroadcastOutFar`: its FAR
* `n6BroadcastInPdr`: the PDR for the broadcast packets from N6
* `n6BroadcastInFar`: its FAR
* `n6BroadcastOutPdr`: the PDR for the broadcast packets to N6
* `n6BroadcastOutFar`: its FAR
* `multicastPdr`: a PDR for the multicast packets
* `multicastSignallingUrr`: the URR for the IGMP or MLD signalling
* `terminationNotification`: the notification that a subscription has ended
* `suggestion`: the Reporting suggestion information of a subscription
* `reportTiming`: the time of an event report that can be delayed
* `monitoringRule`: the Session Reporting Rule for the QoS monitoring of a QoS flow
* `exposureNotification`: a QoS monitoring report of the UPF to the NF of the Target of reporting
* `bridgeParameters`: what the UPF gives the SMF for an N4 session of bridge or router management
* `sessionContext`: the N4 session context that the SMF or the UPF keeps
* `forwardingAttributes`: the attributes of a FAR
* `headerActionParameters`: the parameters of a header handling action
* `tracing`: the N4 message that activates a trace session
* `n6MeasurementRule`: the Session Reporting Rule for the measurement of N6 traffic parameters
* `tscInformation`: the TSC Management Information
* `tscNotification`: the direct report of TSC management information
* `sessionReport`: the session report of the UPF for a Session Reporting Rule
* `n6DelayRequest`: the request of the SMF for the N6 delay measurement
* `n6DelayReport`: the report of a candidate UPF on the N6 delay
From: 23.501 5.8 -/
inductive PlaneMessage where
  | typeRequest
  | typeChoice
  | createRequestToHome
  | acceptToUe
  | addressAllocation
  | allocationChoice
  | routerAdvertisement
  | fullAddress
  | identifierForUe
  | linkLocalAddress
  | prefixRecord
  | delegatedSpace
  | dhcpv6Reply
  | detectionRule
  | forwardingRule
  | macEntry
  | forwardedFrame
  | pathSwitchRequest
  | newPath
  | endMarkerSet
  | keyRecord
  | usageRule
  | markingBasis
  | flowRules
  | outgoingPacket
  | predefinedRuleParts
  | dynamicRuleParts
  | redirectionRule
  | pfdSet
  | uplinkFarOfRule
  | downlinkFarOfRule
  | headerRule
  | groupSessions
  | internalPdr
  | internalFar
  | memberUplinkPdr
  | memberUplinkFar
  | memberDownlinkPdr
  | memberDownlinkFar
  | n19InPdr
  | n19InFar
  | n19OutPdr
  | n19OutFar
  | n6InPdr
  | n6InFar
  | n6OutPdr
  | n6OutFar
  | unknownPdr
  | deletedPdrs
  | movedPdrs
  | replicatedMulticast
  | memberBroadcastPdr
  | memberBroadcastFar
  | n19BroadcastInPdr
  | n19BroadcastInFar
  | n19BroadcastOutPdr
  | n19BroadcastOutFar
  | n6BroadcastInPdr
  | n6BroadcastInFar
  | n6BroadcastOutPdr
  | n6BroadcastOutFar
  | multicastPdr
  | multicastSignallingUrr
  | terminationNotification
  | suggestion
  | reportTiming
  | monitoringRule
  | exposureNotification
  | bridgeParameters
  | sessionContext
  | forwardingAttributes
  | headerActionParameters
  | tracing
  | n6MeasurementRule
  | tscInformation
  | tscNotification
  | sessionReport
  | n6DelayRequest
  | n6DelayReport
deriving DecidableEq

def PlaneMessage.all : List PlaneMessage := [.typeRequest, .typeChoice, .createRequestToHome, .acceptToUe, .addressAllocation, .allocationChoice, .routerAdvertisement, .fullAddress, .identifierForUe, .linkLocalAddress, .prefixRecord, .delegatedSpace, .dhcpv6Reply, .detectionRule, .forwardingRule, .macEntry, .forwardedFrame, .pathSwitchRequest, .newPath, .endMarkerSet, .keyRecord, .usageRule, .markingBasis, .flowRules, .outgoingPacket, .predefinedRuleParts, .dynamicRuleParts, .redirectionRule, .pfdSet, .uplinkFarOfRule, .downlinkFarOfRule, .headerRule, .groupSessions, .internalPdr, .internalFar, .memberUplinkPdr, .memberUplinkFar, .memberDownlinkPdr, .memberDownlinkFar, .n19InPdr, .n19InFar, .n19OutPdr, .n19OutFar, .n6InPdr, .n6InFar, .n6OutPdr, .n6OutFar, .unknownPdr, .deletedPdrs, .movedPdrs, .replicatedMulticast, .memberBroadcastPdr, .memberBroadcastFar, .n19BroadcastInPdr, .n19BroadcastInFar, .n19BroadcastOutPdr, .n19BroadcastOutFar, .n6BroadcastInPdr, .n6BroadcastInFar, .n6BroadcastOutPdr, .n6BroadcastOutFar, .multicastPdr, .multicastSignallingUrr, .terminationNotification, .suggestion, .reportTiming, .monitoringRule, .exposureNotification, .bridgeParameters, .sessionContext, .forwardingAttributes, .headerActionParameters, .tracing, .n6MeasurementRule, .tscInformation, .tscNotification, .sessionReport, .n6DelayRequest, .n6DelayReport]
instance : Packs PlaneMessage := packsInTwo PlaneMessage.all .typeRequest

/-- A value that a node writes, or that it had to go by, in the user plane management (23.501 5.8). One that ends in `Mark` is only there or not.
* `sessionType`: the PDU session type: 1 IPv4, 2 IPv6, 3 IPv4v6
* `typeOfRule`: the PDU session type in the URSP rule or UE local configuration that applies
* `typeOfUe`: the PDU session type that the UE requested
* `typeOfHome`: the PDU session type that the H-SMF selected
* `ipv4Address`: the IPv4 address
* `allocatedIpv4`: the IPv4 address allocated
* `address`: the address or prefix
* `staticAddress`: the static address or prefix in the UDM
* `serverAddress`: the static address or prefix of the DHCP or DN-AAA server
* `ipIndex`: the Subscriber's IP Index that is applied
* `pcfIndex`: the Subscriber's IP Index received from the PCF
* `ipv6Prefix`: the IPv6 prefix
* `allocatedPrefix`: the prefix allocated to the PDU session
* `otherPrefixes`: the prefixes that other UEs have
* `advertisedPrefix`: the prefix in the Router Advertisement
* `interfaceId`: the interface identifier
* `givenInterfaceId`: the interface identifier that the SMF gave
* `networkInterfaceIds`: the interface identifiers of the link-local addresses of the UPF and the SMF
* `supi`: the SUPI
* `supiOfUe`: the SUPI of the UE
* `delegatedPrefixes`: the prefixes delegated
* `iaPdAnswered`: the IA_PD options of the Solicit for which the Reply has at least one prefix
* `iaPdSent`: the IA_PD options in the Solicit
* `detectionInformation`: the information to detect the traffic
* `operation`: the information on the forwarding operation
* `target`: the information on the forwarding target
* `macAddress`: the MAC address
* `sourceMac`: the source MAC address of the frame
* `port`: the PDU session or N6 interface
* `incomingPort`: the PDU session or N6 interface on which the frame came
* `learntPort`: the PDU session or N6 interface where the destination MAC address was learnt
* `sessionId`: the N4 session ID
* `sessionIdOfUe`: the N4 session ID of the PDU session handed over
* `remoteTunnel`: the tunnel info of the peer
* `newAnTunnel`: the new AN Tunnel Info of the NG-RAN
* `newCnTunnel`: the new CN Tunnel Info of the UPF terminating N3
* `givenTunnel`: the tunnel info given in the request
* `endMarkerMark`: the indication to send end markers on the old path
* `markedTunnels`: the GTP-U tunnels on which an end marker goes
* `oldTunnels`: the GTP-U tunnels of the old path
* `urrId`: the ID of the Usage Reporting Rule
* `urrOfKey`: the ID of the rule made for this key
* `key`: the Monitoring key or Charging key
* `keyOfRule`: the key in the active PCC rule
* `sponsor`: the Sponsor Identity
* `sponsorOfRule`: the Sponsor Identity in the active PCC rule
* `accountedPdrs`: the PDRs associated with the Usage Reporting Rule
* `pdrsToAccount`: the PDRs whose traffic is to be accounted under it
* `fiveQi`: the 5QI
* `fiveQiOfFlow`: the 5QI of the QoS flow
* `priorityLevel`: the Priority Level
* `signalledPriority`: the Priority Level signalled explicitly
* `marking`: the transport level packet marking value
* `determinedMarking`: the marking value that the SMF determined
* `importanceMarkings`: the list of marking values by PDU Set Importance
* `listedMarking`: the value that the list gives for the PDU Set Importance of the packet
* `sessionAmbr`: the Session-AMBR values
* `sessionAmbrOfSession`: the Session-AMBR values of the PDU session
* `gfbr`: the GFBR
* `gfbrOfFlow`: the GFBR of the QoS flow
* `mfbr`: the MFBR
* `mfbrOfFlow`: the MFBR of the QoS flow
* `appId`: the application identifier
* `appIdOfRule`: the application identifier in the PCC rule
* `steeringIds`: the traffic steering policy identifiers
* `steeringIdsOfRule`: the traffic steering policy identifiers in the PCC rule
* `sdfFilters`: the service data flow filters
* `sdfFiltersOfRule`: the service data flow filters in the PCC rule
* `filterInSmf`: the application detection filter configured in the SMF
* `handling`: the parameters for traffic handling
* `handlingOfRule`: the parameters for traffic handling in the PCC rule
* `redirectDestination`: the redirect destination
* `knownDestination`: the redirect destination from the dynamic PCC rule or the configuration of the SMF
* `pfds`: the PFDs
* `nefPfds`: the PFDs retrieved from the NEF (PFDF)
* `preconfiguredPfds`: the PFDs pre-configured in the SMF
* `headerControl`: the Header Handling Control information
* `uplinkHeaderControl`: the part of that in the PCC rule that is for the uplink
* `downlinkHeaderControl`: the part that is for the downlink
* `headerValue`: the Header Value
* `sessionInformation`: the information of the PDU session to which the Header Value refers
* `endpoints`: the Notification Target Addresses of the Header Handling Reporting Endpoints
* `smfAddress`: the Notification Target Address of the SMF
* `endpointCorrelation`: the Notification Correlation ID of the SMF among the endpoints
* `upfs`: the UPFs
* `involvedUpfs`: the UPFs involved in the group
* `involvedButSource`: the UPFs involved in the group except the source PSA UPF
* `involvedButTarget`: the UPFs involved in the group except the target PSA UPF
* `networkInstance`: the Network Instance
* `groupInstance`: the Network Instance value that represents the 5G VN group
* `sourceInterface`: the Source Interface: 0 access side, 1 core side, 4 5G VN internal
* `destinationInterface`: the Destination Interface: 0 access side, 1 core side, 5 5G VN internal
* `cnTunnelInfo`: the CN Tunnel Info
* `sessionFteid`: the N3 or N9 F-TEID of the PDU session at the UPF
* `n19Fteid`: the N19 F-TEID at the UPF
* `headerCreation`: the tunnel in the Outer Header Creation
* `sessionPeerTunnel`: the N3 or N9 tunnel information of the PDU session
* `n19PeerTunnel`: the N19 tunnel information of the peer UPF
* `targetN19Tunnel`: the N19 tunnel information of the target PSA UPF
* `destinationAddress`: the destination addresses to detect
* `sourceAddress`: the source addresses to detect
* `memberAddresses`: the IP or MAC addresses of the member
* `peerAddresses`: the addresses of the UEs anchored at the peer UPF
* `reachedAddresses`: the addresses of the member or device reached through N6
* `broadcastAddress`: the broadcast address
* `multicastAddress`: the multicast address
* `precedence`: the rank that the Precedence gives a PDR; the smaller, the later the PDR comes
* `otherPrecedences`: the ranks of the other PDRs
* `matchAllMark`: a packet filter that matches everything
* `copiesTo`: the PDU sessions and N6 interface to which the copies go
* `subscribedTo`: the other PDU sessions and N6 interface that subscribed to the multicast group
* `skipInformation`: the packet replication skip information
* `n19Indication`: the N19 indication
* `n6Indication`: the N6 indication
* `carryOnMark`: the indication to carry on the matching
* `headerIndication`: the N19 or N6 indication in the Outer Header Creation
* `duplicationMark`: the instruction to duplicate
* `multicastTriggerMark`: the reporting trigger IGMP reporting, or MLD reporting for MLD
* `terminationMark`: the subscription termination indication
* `reportingWindow`: the Reporting window
* `sentAt`: when the report is sent
* `lastValidTime`: the last valid time of the Reporting window
* `reportingSuggestion`: the Reporting suggestion information
* `receivedSuggestion`: the Reporting suggestion information in the subscription
* `remainingIndication`: the Remaining data reporting indication
* `receivedRemaining`: the Remaining data reporting indication in the subscription
* `monitoredParameters`: the QoS monitoring parameters
* `reportingPeriod`: the Reporting period
* `reportingFrequency`: the Reporting frequency
* `reportingThreshold`: a Reporting threshold for each parameter
* `waitingTime`: the Minimum waiting time
* `notificationTarget`: the Notification Target Address
* `givenTarget`: the Notification Target Address given for the consumer
* `correlationId`: the Notification Correlation ID
* `givenCorrelation`: the Notification Correlation ID given for the consumer
* `portNumber`: the port number
* `portsInUse`: the port numbers that the UPF allocated to other PDU sessions
* `userPlaneNodeId`: the user-plane node ID
* `ownNodeId`: the user-plane node ID of the bridge or router of the UPF
* `keptRules`: the rules in the context
* `givenRules`: the PDRs, URRs, QERs, BARs, FARs and MARs given for the N4 session
* `instanceOfFar`: the Network instance attribute
* `endMarkerAttribute`: the attribute on the sending of end markers
* `enrichmentContainer`: the container for header enrichment
* `interfaceOfFar`: the Destination interface attribute
* `headerCreationOfFar`: the Outer header creation attribute
* `markingOfFar`: the Transport level marking attribute
* `policyOfFar`: the Forwarding policy attribute
* `handlingAction`: the Header Handling Action
* `headerInformation`: the Header Information
* `handlingCondition`: the Header Handling Condition
* `handlingReporting`: the Header Handling Reporting
* `traceRequirements`: the Trace Requirements
* `qfi`: the QFI in the tunnel header
* `qfiOfQer`: the QFI of the QER
* `ppi`: the Paging Policy Indicator in the outer header
* `ppiOfQer`: the Paging Policy Indicator of the QER
* `setImportance`: the PDU Set Importance
* `givenImportance`: the PDU Set Importance that the QER gives for N6-unmarked PDUs
* `dlPeriodicity`: the DL Periodicity
* `pcfPeriodicity`: the DL Periodicity received from the PCF
* `nwttPort`: the NW-TT port number
* `tscTarget`: the notification target address of the report
* `tscTargetOfPcf`: the notification target address given for the PMIC and UMIC events
* `srrId`: the Rule ID of the Session Reporting Rule
* `triggeringSrr`: the Rule ID of the Session Reporting Rule whose event was detected
* `endpointAddress`: the address of the measurement endpoint
* `n6Instance`: the Network Instance for N6
* `measurementProtocol`: the measurement protocol
* `protocolParameters`: the configuration parameters of this protocol
* `n6Delay`: the N6 delay
* `measuredDelay`: the N6 delay measured
* `askedEndpoint`: the address of the endpoint of this measurement
From: 23.501 5.8 -/
inductive PlaneItem where
  | sessionType
  | typeOfRule
  | typeOfUe
  | typeOfHome
  | ipv4Address
  | allocatedIpv4
  | address
  | staticAddress
  | serverAddress
  | ipIndex
  | pcfIndex
  | ipv6Prefix
  | allocatedPrefix
  | otherPrefixes
  | advertisedPrefix
  | interfaceId
  | givenInterfaceId
  | networkInterfaceIds
  | supi
  | supiOfUe
  | delegatedPrefixes
  | iaPdAnswered
  | iaPdSent
  | detectionInformation
  | operation
  | target
  | macAddress
  | sourceMac
  | port
  | incomingPort
  | learntPort
  | sessionId
  | sessionIdOfUe
  | remoteTunnel
  | newAnTunnel
  | newCnTunnel
  | givenTunnel
  | endMarkerMark
  | markedTunnels
  | oldTunnels
  | urrId
  | urrOfKey
  | key
  | keyOfRule
  | sponsor
  | sponsorOfRule
  | accountedPdrs
  | pdrsToAccount
  | fiveQi
  | fiveQiOfFlow
  | priorityLevel
  | signalledPriority
  | marking
  | determinedMarking
  | importanceMarkings
  | listedMarking
  | sessionAmbr
  | sessionAmbrOfSession
  | gfbr
  | gfbrOfFlow
  | mfbr
  | mfbrOfFlow
  | appId
  | appIdOfRule
  | steeringIds
  | steeringIdsOfRule
  | sdfFilters
  | sdfFiltersOfRule
  | filterInSmf
  | handling
  | handlingOfRule
  | redirectDestination
  | knownDestination
  | pfds
  | nefPfds
  | preconfiguredPfds
  | headerControl
  | uplinkHeaderControl
  | downlinkHeaderControl
  | headerValue
  | sessionInformation
  | endpoints
  | smfAddress
  | endpointCorrelation
  | upfs
  | involvedUpfs
  | involvedButSource
  | involvedButTarget
  | networkInstance
  | groupInstance
  | sourceInterface
  | destinationInterface
  | cnTunnelInfo
  | sessionFteid
  | n19Fteid
  | headerCreation
  | sessionPeerTunnel
  | n19PeerTunnel
  | targetN19Tunnel
  | destinationAddress
  | sourceAddress
  | memberAddresses
  | peerAddresses
  | reachedAddresses
  | broadcastAddress
  | multicastAddress
  | precedence
  | otherPrecedences
  | matchAllMark
  | copiesTo
  | subscribedTo
  | skipInformation
  | n19Indication
  | n6Indication
  | carryOnMark
  | headerIndication
  | duplicationMark
  | multicastTriggerMark
  | terminationMark
  | reportingWindow
  | sentAt
  | lastValidTime
  | reportingSuggestion
  | receivedSuggestion
  | remainingIndication
  | receivedRemaining
  | monitoredParameters
  | reportingPeriod
  | reportingFrequency
  | reportingThreshold
  | waitingTime
  | notificationTarget
  | givenTarget
  | correlationId
  | givenCorrelation
  | portNumber
  | portsInUse
  | userPlaneNodeId
  | ownNodeId
  | keptRules
  | givenRules
  | instanceOfFar
  | endMarkerAttribute
  | enrichmentContainer
  | interfaceOfFar
  | headerCreationOfFar
  | markingOfFar
  | policyOfFar
  | handlingAction
  | headerInformation
  | handlingCondition
  | handlingReporting
  | traceRequirements
  | qfi
  | qfiOfQer
  | ppi
  | ppiOfQer
  | setImportance
  | givenImportance
  | dlPeriodicity
  | pcfPeriodicity
  | nwttPort
  | tscTarget
  | tscTargetOfPcf
  | srrId
  | triggeringSrr
  | endpointAddress
  | n6Instance
  | measurementProtocol
  | protocolParameters
  | n6Delay
  | measuredDelay
  | askedEndpoint
deriving DecidableEq

def PlaneItem.all : List PlaneItem := [.sessionType, .typeOfRule, .typeOfUe, .typeOfHome, .ipv4Address, .allocatedIpv4, .address, .staticAddress, .serverAddress, .ipIndex, .pcfIndex, .ipv6Prefix, .allocatedPrefix, .otherPrefixes, .advertisedPrefix, .interfaceId, .givenInterfaceId, .networkInterfaceIds, .supi, .supiOfUe, .delegatedPrefixes, .iaPdAnswered, .iaPdSent, .detectionInformation, .operation, .target, .macAddress, .sourceMac, .port, .incomingPort, .learntPort, .sessionId, .sessionIdOfUe, .remoteTunnel, .newAnTunnel, .newCnTunnel, .givenTunnel, .endMarkerMark, .markedTunnels, .oldTunnels, .urrId, .urrOfKey, .key, .keyOfRule, .sponsor, .sponsorOfRule, .accountedPdrs, .pdrsToAccount, .fiveQi, .fiveQiOfFlow, .priorityLevel, .signalledPriority, .marking, .determinedMarking, .importanceMarkings, .listedMarking, .sessionAmbr, .sessionAmbrOfSession, .gfbr, .gfbrOfFlow, .mfbr, .mfbrOfFlow, .appId, .appIdOfRule, .steeringIds, .steeringIdsOfRule, .sdfFilters, .sdfFiltersOfRule, .filterInSmf, .handling, .handlingOfRule, .redirectDestination, .knownDestination, .pfds, .nefPfds, .preconfiguredPfds, .headerControl, .uplinkHeaderControl, .downlinkHeaderControl, .headerValue, .sessionInformation, .endpoints, .smfAddress, .endpointCorrelation, .upfs, .involvedUpfs, .involvedButSource, .involvedButTarget, .networkInstance, .groupInstance, .sourceInterface, .destinationInterface, .cnTunnelInfo, .sessionFteid, .n19Fteid, .headerCreation, .sessionPeerTunnel, .n19PeerTunnel, .targetN19Tunnel, .destinationAddress, .sourceAddress, .memberAddresses, .peerAddresses, .reachedAddresses, .broadcastAddress, .multicastAddress, .precedence, .otherPrecedences, .matchAllMark, .copiesTo, .subscribedTo, .skipInformation, .n19Indication, .n6Indication, .carryOnMark, .headerIndication, .duplicationMark, .multicastTriggerMark, .terminationMark, .reportingWindow, .sentAt, .lastValidTime, .reportingSuggestion, .receivedSuggestion, .remainingIndication, .receivedRemaining, .monitoredParameters, .reportingPeriod, .reportingFrequency, .reportingThreshold, .waitingTime, .notificationTarget, .givenTarget, .correlationId, .givenCorrelation, .portNumber, .portsInUse, .userPlaneNodeId, .ownNodeId, .keptRules, .givenRules, .instanceOfFar, .endMarkerAttribute, .enrichmentContainer, .interfaceOfFar, .headerCreationOfFar, .markingOfFar, .policyOfFar, .handlingAction, .headerInformation, .handlingCondition, .handlingReporting, .traceRequirements, .qfi, .qfiOfQer, .ppi, .ppiOfQer, .setImportance, .givenImportance, .dlPeriodicity, .pcfPeriodicity, .nwttPort, .tscTarget, .tscTargetOfPcf, .srrId, .triggeringSrr, .endpointAddress, .n6Instance, .measurementProtocol, .protocolParameters, .n6Delay, .measuredDelay, .askedEndpoint]
instance : Packs PlaneItem := packsInTwo PlaneItem.all .sessionType

/-- The words under which the values that a node writes are told. -/
def planePapers : String := "5G user plane management: values"
/-- The event in which `node` writes `m` while the circumstances `k` hold, with the values that it had to go by and those that it wrote. -/
def planeWrites (n : Nat) (node : String) (m : PlaneMessage) (k : List PlaneCase) (g h : List (PlaneItem × List Nat)) (b : Bool) : Event := written planePapers n node m k g h b
/-- The writings of this vocabulary of one of `kinds`. -/
def planeWritings (kinds : List PlaneMessage) (es : List Event) : List (Nat × Writing PlaneMessage PlaneItem PlaneCase kinds) := writings planePapers kinds es

/-- The words of the acts of this vocabulary. -/
def planeWords : String := "5G user plane management"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def planeSays (n : Nat) (node : String) (d : PlaneDeed) (k : List PlaneCase) (b : Bool) : Event := told planeWords n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def planeConducts (deeds : List PlaneDeed) (es : List Event) : List (Nat × Conduct PlaneDeed PlaneCase deeds) := conducts planeWords deeds es

end FiveG.UserPlane
