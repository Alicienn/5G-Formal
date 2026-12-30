import FiveG.UserPlane.Conduct

/-! What the SMF, the UPF, the UE and the functions around them decide and do in the user plane management of 23.501 5.8: the deeds that its rules judge, and the circumstances that decide them.

Every act of this vocabulary is told with `planeSays`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What a node decides or does in the user plane management (23.501 5.8).
* `answersResolutionItself`: the UPF itself answers an ARP request or an IPv6 Neighbour Solicitation, instead of passing it on
* `steersByDetection`: the SMF uses the detection of traffic by the UPF to steer a feature of the UPF
* `allocatesAnotherAddress`: the SMF gives the PDU session one more IPv4 address or IPv6 prefix than the one it has
* `requestsTheRuleType`: the UE asks for the PDU session type that the matching URSP rule or UE local configuration gives
* `requestsTheMatchAllType`: the UE asks for the PDU session type of the URSP rule whose traffic descriptor matches everything
* `requestsIpv4v6`: the UE asks for the PDU session type IPv4v6
* `requestsIpv4`: the UE asks for the PDU session type IPv4
* `requestsIpv6`: the UE asks for the PDU session type IPv6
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
* `appliesThePcfIndex`: the SMF applies the Subscriber's IP Index that came from the PCF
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
* `putsThePrefixInAdvertisements`: the Router Advertisement messages carry the IPv6 prefix
* `givesAnInterfaceIdentifier`: the SMF gives the UE an interface identifier
* `usesTheGivenIdentifier`: the UE configures its link-local address with the interface identifier given by the SMF
* `baseIdentifierOnUeIds`: the UE builds its interface identifier from identifiers defined in 23.003
* `changesTheIdentifier`: the UE changes, for privacy and without the network, the interface identifier with which it builds full IPv6 addresses
* `recordsSupiAndPrefix`: the SMF records which SUPI the allocated IPv6 prefix belongs to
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
* `switchesN3WithMarkers`: the SMF sends an N4 Session Modification Request with the new AN Tunnel Info and asks for end markers on the old N3 path
* `switchesN9WithMarkers`: the SMF sends the UPF with the N9 towards the UPF terminating N3 an N4 Session Modification Request with the new CN Tunnel Info, and asks for end markers on the old path
* `sendsEndMarkersAfterLastPdu`: the UPF builds end markers and sends one on each GTP-U tunnel of the old path after the last PDU on it
* `relaysEndMarkers`: the source UPF passes the end markers on, one on each N3 GTP-U tunnel towards the source NG-RAN
* `switchesN3Path`: the SMF sends an N4 Session Modification Request with the new AN Tunnel Info
* `switchesN9Path`: the SMF sends the PSA UPF an N4 Session Modification Request with the new CN Tunnel Info of the UPF
* `replacesTunnelAfterLastPdu`: the UPF puts the new tunnel info in the place of the old one after sending the last PDU on the old path, and answers with an N4 Session Modification Response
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
* `makesUrrPerMonitoringKey`: the SMF makes one Usage Reporting Rule for each Monitoring-key of the active PCC rules, and keeps the mapping between them
* `asksChargingReports`: the SMF asks for the reports of usage for offline and online charging, by Charging keys and triggers of 32.255
* `makesUrrPerChargingKey`: the SMF makes one Usage Reporting Rule for each Charging key, with the Sponsor Identity if any, of the active PCC rules, and keeps the mapping between them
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
* `givesTransportMarking`: the SMF determines the transport level packet marking value from the 5QI, the Priority Level if signalled and possibly the ARP priority level, and gives it to the UPF
* `weighsPduSetImportance`: the SMF also takes the PDU Set Importance into account for the transport level packet marking values
* `marksByImportanceList`: the UPF marks the packet with the value that the list gives for its PDU Set Importance
* `asksToCopyMarking`: the I-SMF asks the I-UPF to derive the marking of the outgoing N3 downlink packet from that of the incoming N9 downlink packet
* `givesSessionAmbr`: the SMF gives the UPF the Session-AMBR values of the PDU session
* `givesGfbrAndMfbr`: the SMF gives the UPF the GFBR and MFBR of the QoS flow
* `givesAveragingWindow`: the SMF gives the UPF the Averaging window
* `activatesL4sMarking`: the SMF activates ECN marking for L4S by the PSA UPF for the QoS flow
* `sendsL4sIndicator`: the SMF sends the PSA UPF an ECN marking for L4S indicator
* `givesApplicationId`: the SMF gives the UPF the application identifier
* `givesSteeringPolicyIds`: the SMF gives the UPF the traffic steering policy identifiers
* `givesSdfFilters`: the SMF gives the UPF the service data flow filters
* `activatesHandlingPolicies`: the SMF activates the traffic handling policies configured in the UPF through their rule IDs
* `decidesWhatToGive`: the SMF decides what to give the UPF from where filters, steering policies, handling policies or redirection are configured and enforced
* `keepsPccToPdrMapping`: the SMF keeps the mapping between the PCC rule and the PDRs of the flow on N4
* `givesFilterAndParameters`: the SMF gives the UPF the filter as a service data flow filter, with the parameters for traffic handling of the rule
* `givesAppIdAndParameters`: the SMF gives the UPF the application identifier and the parameters for traffic handling that the rule needs
* `enforcesRedirection`: the redirection of the uplink traffic of an application is enforced in this function
* `givesRedirectDestination`: the SMF gives the UPF the redirect destination
* `forwardsTrafficToSmf`: the SMF tells the UPF to forward the traffic concerned to the SMF
* `givesPfdsToSmf`: the NEF (PFDF) gives the SMF the PFDs
* `usesPfdAnalytics`: the NEF (PFDF) subscribes to the NWDAF, or asks it, for PFD determination analytics
* `changesPfdsByAnalytics`: the NEF (PFDF) decides to create, update or delete PFDs from the analytics
* `givesPfdsToUpf`: the SMF gives the UPF the PFDs of the application identifier
* `givesUpdatedPfds`: the SMF gives the UPF the updated PFD set of the application identifier with the PFD management message
* `overwritesStoredPfds`: the UPF puts the PFDs received last in the place of those that it stored for the application identifier
* `givesNefOrPreconfiguredPfds`: the SMF gives the UPF either the PFDs retrieved from the NEF (PFDF) or the preconfigured ones
* `retrievesPfds`: the SMF retrieves PFDs from the NEF (PFDF)
* `fillsHeaderValue`: the SMF puts in the Header Value the information of the PDU session to which it refers
* `addsItselfAsEndpoint`: the SMF adds its Notification Target Address and a Notification Correlation ID to the Header Handling Reporting Endpoints
* `notifiesHeaderEvents`: the UPF sends notifications of the Handling of Payload Headers to the SMF, the NEF or the AF
* `mixesForwardingMethods`: the SMF has the UPFs forward traffic of one 5G VN group in different ways, locally, over N19 or to N6
* `connectsAcrossSmfSets`: some UPFs of an SMF set are configured with N6 or N19 connectivity for 5G VN communication across SMF sets
* `marksInternalRulesWithGroup`: a FAR whose Destination Interface is 5G VN internal, and a PDR whose Source Interface is 5G VN internal, also carry the Network Instance of the 5G VN group
* `setsEthernetInfoOnInternalPdr`: the SMF sets the Ethernet PDU Session Information in the downlink PDR of the 5G VN internal interface of the group
* `givesMemberUplinkRules`: the SMF gives the N4 session of the member a PDR with Source Interface access side and the GTP-U F-TEID of the session as CN tunnel info, with a FAR whose Destination Interface is 5G VN internal
* `givesMemberDownlinkRules`: the SMF gives the N4 session of the member a PDR with Source Interface 5G VN internal and the member's IP or MAC addresses as destination, with a FAR that creates the N3 or N9 outer header towards access side
* `givesN19IngressRules`: the SMF gives the group-level N4 session, for each N19 tunnel, a PDR with Source Interface core side and the N19 F-TEID as CN tunnel info, with a FAR towards 5G VN internal
* `givesN19EgressRules`: the SMF gives the group-level N4 session, for each N19 tunnel, a PDR with Source Interface 5G VN internal and the addresses of the UEs of the peer UPF as destination, with a FAR that creates the N19 outer header towards core side
* `givesN6IngressRules`: the SMF gives the group-level N4 session a PDR with Source Interface core side and the member's addresses as source, with a FAR towards 5G VN internal
* `givesN6EgressRules`: the SMF gives the group-level N4 session a PDR with Source Interface 5G VN internal and the addresses of the member or device as destination, with a FAR towards core side
* `updatesGroupRulesForMovedUe`: the SMF changes the rules of the group-level N4 session so that packets reach a UE whose PSA UPF changed while its address stayed
* `givesUnknownDestinationRules`: the SMF gives the group-level N4 session a PDR with Source Interface 5G VN internal, a filter that matches all and the lowest precedence
* `sendsUnknownToN6`: the FAR of that PDR has the Destination Interface core side, towards N6
* `dropsUnknown`: the FAR of that PDR drops the traffic
* `spreadsBroadcastToLocalMembers`: the UPF gives the broadcast packet to all the members of the group connected to it
* `spreadsBroadcastFromUe`: the UPF gives the broadcast packet to the other members connected to it, to the members on other UPFs over N19 or N6, and to the devices on the DN over N6
* `returnsBroadcastToSource`: the UPF gives a copy of the broadcast packet back to the UE that sent it
* `processesACopy`: the UPF copies the packet and applies the FAR, QER and URR of the PDR to the copy
* `tagsBroadcastWithIngress`: the UPF hands the broadcast packet to the internal interface with the N19 or N6 indication
* `givesBroadcastRules`: the SMF gives the group-level N4 session and the session of each member the PDR that detects the broadcast packets on the internal interface
* `givesMemberBroadcastRules`: the SMF gives the session of each member a PDR with Source Interface 5G VN internal, the broadcast address as destination, the member's addresses as replication skip information and the carry on indication, with a FAR that creates the tunnel header of the session towards access side
* `givesN19BroadcastIngressRules`: the SMF gives the group-level session, for each N19 tunnel, a PDR with Source Interface core side, the broadcast address and the N19 TEID, with a FAR towards 5G VN internal with the N19 indication
* `givesN19BroadcastEgressRules`: the SMF gives the group-level session a PDR with Source Interface 5G VN internal, the broadcast address, the N19 indication as skip information and the carry on indication, with a duplicating FAR that creates the N19 header towards core side
* `givesN6BroadcastIngressRules`: the SMF gives the group-level session a PDR with Source Interface core side and the broadcast address, with a FAR towards 5G VN internal with the N6 indication
* `givesN6BroadcastEgressRules`: the SMF gives the group-level session a PDR with Source Interface 5G VN internal, the broadcast address and the N6 indication as skip information, with a FAR towards core side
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
* `givesForwardOnlyAttributes`: the FAR has a Network instance, the parameter for end markers or a container for header enrichment
* `givesForwardOrDuplicateAttributes`: the FAR has a Destination interface, an Outer header creation, a Transport level marking or a Forwarding policy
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
From: 23.501 5.8 -/
inductive PlaneDeed where
  | answersResolutionItself
  | steersByDetection
  | allocatesAnotherAddress
  | requestsTheRuleType
  | requestsTheMatchAllType
  | requestsIpv4v6
  | requestsIpv4
  | requestsIpv6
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
  | appliesThePcfIndex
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
  | putsThePrefixInAdvertisements
  | givesAnInterfaceIdentifier
  | usesTheGivenIdentifier
  | baseIdentifierOnUeIds
  | changesTheIdentifier
  | recordsSupiAndPrefix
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
  | switchesN3WithMarkers
  | switchesN9WithMarkers
  | sendsEndMarkersAfterLastPdu
  | relaysEndMarkers
  | switchesN3Path
  | switchesN9Path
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
  | givesTransportMarking
  | weighsPduSetImportance
  | marksByImportanceList
  | asksToCopyMarking
  | givesSessionAmbr
  | givesGfbrAndMfbr
  | givesAveragingWindow
  | activatesL4sMarking
  | sendsL4sIndicator
  | givesApplicationId
  | givesSteeringPolicyIds
  | givesSdfFilters
  | activatesHandlingPolicies
  | decidesWhatToGive
  | keepsPccToPdrMapping
  | givesFilterAndParameters
  | givesAppIdAndParameters
  | enforcesRedirection
  | givesRedirectDestination
  | forwardsTrafficToSmf
  | givesPfdsToSmf
  | usesPfdAnalytics
  | changesPfdsByAnalytics
  | givesPfdsToUpf
  | givesUpdatedPfds
  | overwritesStoredPfds
  | givesNefOrPreconfiguredPfds
  | retrievesPfds
  | fillsHeaderValue
  | addsItselfAsEndpoint
  | notifiesHeaderEvents
  | mixesForwardingMethods
  | connectsAcrossSmfSets
  | marksInternalRulesWithGroup
  | setsEthernetInfoOnInternalPdr
  | givesMemberUplinkRules
  | givesMemberDownlinkRules
  | givesN19IngressRules
  | givesN19EgressRules
  | givesN6IngressRules
  | givesN6EgressRules
  | updatesGroupRulesForMovedUe
  | givesUnknownDestinationRules
  | sendsUnknownToN6
  | dropsUnknown
  | spreadsBroadcastToLocalMembers
  | spreadsBroadcastFromUe
  | returnsBroadcastToSource
  | processesACopy
  | tagsBroadcastWithIngress
  | givesBroadcastRules
  | givesMemberBroadcastRules
  | givesN19BroadcastIngressRules
  | givesN19BroadcastEgressRules
  | givesN6BroadcastIngressRules
  | givesN6BroadcastEgressRules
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
  | givesForwardOnlyAttributes
  | givesForwardOrDuplicateAttributes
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
deriving DecidableEq

def PlaneDeed.all : List PlaneDeed := [.answersResolutionItself, .steersByDetection, .allocatesAnotherAddress, .requestsTheRuleType, .requestsTheMatchAllType, .requestsIpv4v6, .requestsIpv4, .requestsIpv6, .listsRefusedTypes, .requestsARefusedType, .requestsTheOtherVersion, .managesAddressesByTheType, .allocatesAnIpv4Address, .allocatesAnIpv6Prefix, .handlesAddressMessages, .allocatesPrefixByAutoconfiguration, .configuresByStatelessDhcpv6, .delegatesByDhcpv6, .asksIpv4InEstablishment, .asksIpv4ByDhcpv4, .givesTheNullIpv4, .acceptsTheGivenIpv4, .tellsThePcfTheIpv4, .tellsThePcfTheIpv4Release, .servesDhcpToTheUe, .actsAsDhcpClient, .allocatesStaticAddress, .provisionsStaticThroughNef, .releasesForReestablishment, .givesTheIpIndex, .appliesThePcfIndex, .choosesAllocationByIndex, .allocatesFromAnchorPool, .takesAddressFromUpf, .takesAddressFromDn, .asksTheUpfOverN4, .sendsAddressRequestsToDn, .givesAPoolId, .selectsUpfByAllocation, .allocatesItselfInstead, .givesDnsServerInformation, .translatesAddresses, .solicitsAdvertisement, .putsThePrefixInAdvertisements, .givesAnInterfaceIdentifier, .usesTheGivenIdentifier, .baseIdentifierOnUeIds, .changesTheIdentifier, .recordsSupiAndPrefix, .checksReachability, .answersNeighborSolicitation, .assignsAShorterPrefix, .takesDelegationSpace, .keepsSpaceAggregatable, .excludesTheSessionPrefix, .asksPrefixExclusion, .followsRfc6603, .asksRapidCommit, .asksTunnelAllocation, .asksTunnelRelease, .managesTunnelSpace, .treatsByThePdr, .asksMacForwarding, .floodsToSessionsOfInstance, .floodsToN6AndOtherSessions, .floodsUnknownDestination, .repeatsOnTheIncomingPort, .crossesVlans, .dropsTheFrame, .followsTheResolutionRequest, .asksMacReports, .setsEthernetSessionInformation, .givesMacForwardingRules, .switchesN3WithMarkers, .switchesN9WithMarkers, .sendsEndMarkersAfterLastPdu, .relaysEndMarkers, .switchesN3Path, .switchesN9Path, .replacesTunnelAfterLastPdu, .tunnelsPerSession, .releasesTheN3Upf, .keepsTheIntermediateUpf, .removesInterUpfTunnel, .reallocatesInterUpfTunnel, .asksToBuffer, .asksArrivalReport, .asksDataSize, .reportsFirstArrival, .checksFirstForTheFlow, .appliesDownlinkNotification, .reportsFirstDiscard, .stopsBuffering, .controlsUplinkBuffering, .flushesUplinkFirst, .asksDownlinkToSmf, .sendsBufferedToUpf, .supportsChfAndPcf, .asksUpfBeyondUsage, .givesUrrs, .asksMonitoringReports, .makesUrrPerMonitoringKey, .asksChargingReports, .makesUrrPerChargingKey, .linksSeveralUrrs, .givesReportingTriggers, .supportsBothTriggerLevels, .givesVolumeTimeOrEvent, .basesThresholds, .asksReportWithDefaultThreshold, .supportsTrigger, .keepsAggregationLevels, .combinesForMonitoring, .combinesForCharging, .collectsAndReportsUsage, .givesTransportMarking, .weighsPduSetImportance, .marksByImportanceList, .asksToCopyMarking, .givesSessionAmbr, .givesGfbrAndMfbr, .givesAveragingWindow, .activatesL4sMarking, .sendsL4sIndicator, .givesApplicationId, .givesSteeringPolicyIds, .givesSdfFilters, .activatesHandlingPolicies, .decidesWhatToGive, .keepsPccToPdrMapping, .givesFilterAndParameters, .givesAppIdAndParameters, .enforcesRedirection, .givesRedirectDestination, .forwardsTrafficToSmf, .givesPfdsToSmf, .usesPfdAnalytics, .changesPfdsByAnalytics, .givesPfdsToUpf, .givesUpdatedPfds, .overwritesStoredPfds, .givesNefOrPreconfiguredPfds, .retrievesPfds, .fillsHeaderValue, .addsItselfAsEndpoint, .notifiesHeaderEvents, .mixesForwardingMethods, .connectsAcrossSmfSets, .marksInternalRulesWithGroup, .setsEthernetInfoOnInternalPdr, .givesMemberUplinkRules, .givesMemberDownlinkRules, .givesN19IngressRules, .givesN19EgressRules, .givesN6IngressRules, .givesN6EgressRules, .updatesGroupRulesForMovedUe, .givesUnknownDestinationRules, .sendsUnknownToN6, .dropsUnknown, .spreadsBroadcastToLocalMembers, .spreadsBroadcastFromUe, .returnsBroadcastToSource, .processesACopy, .tagsBroadcastWithIngress, .givesBroadcastRules, .givesMemberBroadcastRules, .givesN19BroadcastIngressRules, .givesN19BroadcastEgressRules, .givesN6BroadcastIngressRules, .givesN6BroadcastEgressRules, .installsMulticastRules, .installsIgmpDetection, .adjustsMulticastPdrs, .exposesEvents, .registersExposure, .subscribesDirectly, .subscribesThroughSmf, .notifiesTermination, .sendsRemainingData, .reportsBeforeWindowEnds, .givesReportingSuggestion, .exposesPrivateAddress, .givesPrivateAddress, .givesPublicAddress, .configuresQosMonitoring, .reportsMeasurementFailure, .reportsEachPeriod, .reportsReachedThreshold, .sendsSubsequentReport, .reportsToTarget, .reportsToSmf, .forwardsDefaultFlowIndication, .usesQosMonitoringReports, .usesExposureNotify, .activatesTrace, .deactivatesTrace, .startsSecondTrace, .addsAccessTunnel, .asksAccessAvailability, .exchangesContainers, .givesFarAndMar, .asksUpfForAddress, .givesPrefixLength, .givesProtocolDescription, .matchesByProtocolDescription, .givesExpeditedIndication, .matchesFqdnOnCiphered, .storesExtensionHeaders, .addsStoredExtensionHeaders, .storesIncomingMarking, .givesEpcOnlyQerFields, .insertsPpiUplink, .stopsTimeMeasurement, .addsTimestamps, .pairsEndMarkersWithNewTunnel, .proxiesAddressResolution, .enrichesDownlink, .givesForwardOnlyAttributes, .givesForwardOrDuplicateAttributes, .givesBufferingActionRule, .appliesPolicyBeforeHeader, .givesSecondImportanceList, .sendsImportanceListToIsmf, .givesHeaderValue, .givesTransportMode, .givesThresholds, .givesRttAndLoss, .givesIndicatorAndThresholds, .pairsLowLayerWithRedundant, .weightsSumToHundred, .reportsSessionEvent, .givesTargetInSrr, .givesDlPeriodicity, .forwardsN9Packet, .supportsTunnelHandling, .supportsSmfForwarding, .supportsDnRequestContainer, .supportsLocalSteering, .supportsVnGroupForwarding, .supportsEasdfForwarding, .namesPdrInUsageReport, .namesUrrInUsageReport, .givesStartEndTimes]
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
* `sendsAdvertisement`: a Router Advertisement is sent to the UE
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
* `actionNotForward`: the action of the FAR is not forwarding
* `actionNeitherForwardNorDuplicate`: the action of the FAR is neither forwarding nor duplicating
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
* `packetOfNoActiveSession`: the packet belongs to no active PDU session
* `packetMalformed`: the packet is malformed
* `startStopTrigger`: the reporting trigger of the Usage Report is the start or stop of traffic detection
* `otherUsageTrigger`: the reporting trigger of the Usage Report is another one than the start or stop of traffic detection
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
  | sendsAdvertisement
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
  | actionNotForward
  | actionNeitherForwardNorDuplicate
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
  | packetOfNoActiveSession
  | packetMalformed
  | startStopTrigger
  | otherUsageTrigger
deriving DecidableEq

def PlaneCase.all : List PlaneCase := [.proxyAskedForEthernetDnn, .resolutionRequestArrives, .detectionFeature, .reportingFeature, .qosFeature, .routingFeature, .singleAddressSession, .severalAnchorsByUlCl, .matchingRuleWithIpType, .noSpecificRuleMatches, .matchAllRuleExists, .noMatchAllRule, .typeInIpStack, .stackBothVersions, .stackOnlyIpv4, .stackOnlyIpv6, .stackUnknown, .answeringTheUe, .typeNamedNotAllowed, .needsOtherSingleVersion, .typeSelected, .ipv4Selected, .ipv6Selected, .ipv4v6Selected, .addressMessageFromUe, .ipv6Supported, .sessionEstablishing, .ueAskedDhcpv4, .dhcpv4Allowed, .ipv4GivenInEstablishment, .dynamicPolicy, .pcfNotToldAtEstablishment, .ipv4Allocated, .ipv4Released, .dhcpConfiguration, .externalDhcp, .staticInSubscription, .staticConfigured, .staticAddressChanged, .ipSessionEstablishing, .pcfAddressNotYetKnown, .pcfAddressKnown, .fromThePcf, .indexFromBoth, .severalAllocationWays, .noStaticAddress, .addressFromUpf, .addressFromDn, .configuredForUpfAddresses, .noFittingUpfAllocates, .configuredToAllocate, .notConfiguredToAllocate, .allocatingAddress, .dnsInformationConfigured, .noDnsInformationConfigured, .statelessAutoconfiguration, .afterEstablishment, .sendsAdvertisement, .firstPrefixOfSession, .prefixForNewAnchor, .identifierGiven, .buildsInterfaceIdentifier, .prefixAllocated, .solicitationFromUe, .delegationSpaceGiven, .ueSupportsExclusion, .delegatedHoldsSessionPrefix, .solicitsPrefixes, .exclusionUsed, .tunnelInfoNeeded, .sessionReleased, .upfLeavesThePath, .servesSessions, .packetMatchesPdr, .ethernetAnchor, .macForwardingAsked, .groupDestinationFromN6, .groupDestinationFromSession, .unknownUnicastDestination, .floodsAFrame, .taggedWithVlan, .vlanNotRemoved, .destinationIsIncomingPort, .resolutionTraffic, .smfAskedCacheOrRedirect, .forEachSessionOfInstance, .unicastTraffic, .macsReported, .handoverWithoutUpfChange, .handoverWithN3UpfChange, .upfBuildsMarkers, .smfBuildsMarkers, .endMarkersAsked, .oldN3Path, .oldN9Path, .endMarkersOnN9, .pathSwitchAsked, .upConnectionDeactivated, .ueLeftIntermediateArea, .bufferingInUpfDecided, .sdfBufferedWithDiscardReport, .arrivalReported, .bufferingStarted, .firstDownlinkArrives, .arrivalReportAsked, .noArrivalReportAsked, .sdfReportReceived, .firstReportForFlow, .firstDiscardInPeriod, .discardReportAsked, .noDiscardReportAsked, .longDeactivation, .applicationOfPccRule, .uplinkBufferingStopped, .bufferingInSmfDecided, .upConnectionActivated, .bufferedStillValid, .bufferedExpired, .pccOrQuotaTrigger, .usageMonitoring, .monitoringKeyInActiveRule, .chargingNeeded, .chargingKeyInActiveRule, .urrGiven, .settingThreshold, .nonBlockingAwaitingQuota, .periodicTrigger, .thresholdTrigger, .onDemandTrigger, .settingReportingKeys, .monitoringReported, .chargingReported, .forChargingOrPolicy, .qosFlowSetUp, .pduSetHandling, .noPduSetHandling, .configuredForImportance, .notConfiguredForImportance, .importanceListGiven, .pduWithImportance, .intermediateSmfInserted, .markingIndicationReceived, .noMarkingIndication, .pduSessionSetUp, .gbrFlow, .windowNotConfigured, .windowDiffersFromDefault, .windowSameAsDefault, .threeGppAccess, .nonThreeGppAccess, .l4sActivated, .predefinedRuleChanges, .appFiltersInUpf, .appFiltersInSmf, .ruleHasSteeringIds, .ruleHasSdfFilters, .handlingPoliciesInUpf, .dynamicRuleWithAppOrHandling, .pccRuleReceived, .redirectInformation, .redirectInSmf, .redirectInUpf, .destinationFromRuleOrSmf, .smfPullsPfds, .pushManagement, .analyticsReceived, .activePdrWithAppId, .pdrForNewAppId, .pfdUpdateFromNef, .pfdsReceived, .pfdsToProvide, .pfdsByLocalOam, .headerValueRefersToSmf, .wantsHeaderNotifications, .headerReportingGiven, .noHeaderReporting, .vnGroup, .acrossSmfSets, .severalVnGroups, .groupOnOnePsaOrNoN19, .vnMember, .n19Forwarding, .memberViaN6, .memberOrDeviceViaN6, .psaChangedSameAddress, .unknownDestinationRuleGiven, .n6ForwardingNotApplied, .replicationByPdrs, .broadcastFromN19OrN6, .broadcastFromUe, .broadcastPdrMatches, .skipNotMatched, .skipMatched, .multicastByPdrs, .joinOrLeaveReported, .supportsExposure, .anyUeTarget, .ipTargetWithoutArea, .ipTargetWithArea, .otherTarget, .n4SessionReleased, .terminationIndicationReceived, .remainingDataIndication, .remainingDataByConfiguration, .delayTolerant, .naptDeployed, .nefAsksPrivateAddress, .natDeployed, .subscribeAsksPublicAddress, .noResultInPeriod, .failureApplies, .failureNotApplicable, .periodicReporting, .periodOver, .eventTriggered, .resultReachesThreshold, .firstCrossing, .withinWaitingTime, .waitingTimeOver, .targetGiven, .duplicateAsked, .noDuplicateAsked, .noTargetGiven, .defaultFlowIndicated, .notifyingReport, .reportToSmf, .reportToOtherNf, .upfSupportsTrace, .upfWithoutTrace, .traceActive, .maSession, .bridgeSessionEstablished, .pdrGiven, .asksIpv6Prefix, .unencryptedWithMarking, .encryptedTraffic, .matchingPackets, .sourceNotCore, .fqdnFilterGiven, .notPlainDnsQuery, .removesOuterHeader, .createsOuterHeader, .extensionKept, .deriveMarkingAsked, .noEpcInterworking, .uplinkPacket, .downlinkPacket, .noPacketsForInactivityTime, .delayMonitoringEnabled, .endMarkersAskedInFar, .proxyingRequested, .actionNotForward, .actionNeitherForwardNorDuplicate, .actionBuffer, .policyAndOuterHeader, .importanceListInFar, .farToIsmf, .replaceAction, .mpquicSteering, .priorityBased, .fixedLoadBalancing, .redundantMode, .marGiven, .loadBalancing, .srrQosMonitoring, .srrAccessAvailability, .srrN6Measurement, .packetOfNoActiveSession, .packetMalformed, .startStopTrigger, .otherUsageTrigger]
instance : Packs PlaneCase := packsInTwo PlaneCase.all .proxyAskedForEthernetDnn

/-- The words of the acts of this vocabulary. -/
def planeWords : String := "5G user plane management"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def planeSays (n : Nat) (node : String) (d : PlaneDeed) (k : List PlaneCase) (b : Bool) : Event := told planeWords n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def planeConducts (deeds : List PlaneDeed) (es : List Event) : List (Nat × Conduct PlaneDeed PlaneCase deeds) := conducts planeWords deeds es

end FiveG.UserPlane
