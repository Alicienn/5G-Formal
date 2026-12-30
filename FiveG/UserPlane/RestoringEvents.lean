import FiveG.UserPlane.Writing

/-! What the nodes of the 5G system do after a failure or a restart, 23.527: over N4, in the user plane, between network functions, for the warning system, for MBS and for the monitoring of time synchronization.

Every act of this vocabulary is told with `restoringSays`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). The values that a node writes are told with `restoringWrites` (`Writing.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What a node does to detect a failure or a restart, or to restore what it took away (23.527).
* `probesByHeartbeat`: the node uses the PFCP Heartbeat Request and Response to find out that the PFCP entity of its peer failed or restarted
* `forgetsAffectedContexts`: the PFCP associations and the session contexts that the failure of the node affects are deleted
* `reassignsOldFteid`: soon after its own restart, the node gives an F-TEID that it used before to something else than the session that had it
* `reassignsOldUeAddress`: soon after its own restart, the UPF gives a UE IP address that it used before to something else than the session that had it
* `sendsErrorIndicationForNoPdr`: the UPF answers with a GTP-U Error Indication to the node from which the packet came
* `discardsPduWithoutPdr`: the UPF discards the packet
* `givesStartTimeInHeartbeats`: the node puts its own Recovery Time Stamp in every Heartbeat Request and Response that it sends
* `changesItsStartTime`: the SMF gives another Recovery Time Stamp than before in its Heartbeat messages
* `startsRestoringSessions`: the SMF begins to restore PFCP sessions in the UPF right away
* `restoresProactively`: the SMF establishes the PFCP sessions again without waiting for their traffic
* `ordersSessionsByPolicy`: the SMF restores the PFCP sessions in the order of priority that the policy of the operator gives
* `limitsRestorationLoad`: the SMF keeps under control the load that its restoration puts on the UPF
* `indicatesRestoration`: the SMF puts the restoration indication in the PFCP Session Establishment Request
* `acceptsTheOldResource`: the UPF, or MB-UPF, accepts the address or F-TEID that the SMF, or MB-SMF, asks for in the restoration
* `refusesWithRestorationCause`: the UPF, or MB-UPF, rejects the PFCP Session Establishment Request with the cause that says that the resource asked for in the restoration is not available
* `reestablishesAssociation`: the PFCP association between the SMF and the Intermediate UPF is set up again
* `provisionsWildcardPdr`: the SMF establishes a PFCP session with a wildcarded PDR, so that G-PDUs that match no other PDR come to an F-TEID that it uses for this tunnel alone
* `looksForItsSession`: the SMF checks whether it has an active session for the G-PDU
* `reestablishesTheSessionFound`: the SMF establishes again, in the Intermediate UPF, the PFCP sessions that correspond to the G-PDU
* `answersForMissingSession`: the SMF makes a GTP-U Error Indication addressed to the source of the G-PDU and sends it to the Intermediate UPF
* `deletesTheGpdu`: the SMF deletes the G-PDU
* `forwardsErrorIndicationUnchanged`: the Intermediate UPF forwards the GTP-U Error Indication without a change
* `deletesSessionsOfRestartedSmf`: the UPF deletes the session contexts that the restart of the PFCP entity in the SMF affects
* `asksToRetainSessions`: the SMF puts the PFCP Session Retention Information in its request, so that the UPF keeps all its PFCP sessions
* `retainsTheSession`: the UPF keeps the PFCP session, which was established with the existing association
* `deletesSessionsOfLostSmf`: the UPF deletes the session contexts that the failure of the PFCP entity in the SMF affects
* `movesTheSession`: the UPF moves the PFCP session to another PFCP entity of the same SMF or of another SMF
* `deletesTheExcludedSession`: the UPF deletes the PFCP session locally
* `deletesSessionsOfTheSet`: the UPF deletes all the session contexts that the SMFs of the set established
* `excludesFromRestoration`: the SMF tells the UPF that the PFCP session does not take part in the restoration
* `givesAlternativeSmfAddresses`: the SMF gives Alternative SMF IP Addresses when it sets up the PFCP association
* `identifiesTheSessionGroup`: the SMF gives the PFCP session an FQ-CSID, a Group Id or both when it establishes it
* `asksToMoveGroups`: the SMF asks the UPF to move groups of PFCP sessions, named by FQ-CSID, Group Id or IP address of the CP function, to other SMFs of the set
* `redirectsTheReport`: the SMF turns the UPF to another SMF of the set, or another PFCP entity: it rejects the PFCP Session Report Request with the cause Redirection Requested and the new address, or passes the request on
* `reportsOnlyToMove`: the UPF sends a PFCP Session Report Request to an alternative SMF without having anything to report
* `reportsWhenItHasAReport`: the UPF waits until it has a report for the session before it turns to an alternative SMF
* `reportsForPendingPayload`: the UPF sends a PFCP Session Report Request to an alternative SMF because of payload that was to go to the old SMF
* `setsUisr`: the UPF sets the Report Type of the request to UISR
* `givesReasonOfTheMove`: the UPF gives the reason for which it sends the request
* `saysPayloadIsPending`: the UPF says in the request that payload packets wait to go to the new SMF over a new N4-u tunnel
* `usesTheNewN4uTunnel`: the UPF sends the data for the new PFCP entity to the N4-u F-TEID received
* `treatsAsUpfFailure`: the SMF behaves as for a UPF that failed without restart
* `treatsAsSmfFailure`: the UPF behaves as for an SMF that failed without restart
* `supportsPartialFailure`: the node supports the handling of partial failures over N4
* `namesSessionsByCsid`: a CSID stands for a set of PFCP sessions in the node that assigned it
* `mapsCsidToResources`: the node keeps a local mapping from each CSID to its internal resources
* `signalsFailedCsids`: the node signals to its peers the FQ-CSIDs that correspond to the resources that failed
* `assignsFqCsid`: the node gives its FQ-CSID in the PFCP Session Establishment Request, for the SMF, or Response, for the UPF
* `updatesFqCsid`: the node gives another FQ-CSID in the PFCP Session Modification Request, for the SMF, or Response, for the UPF
* `assignsSeveralFqCsids`: the node assigns more than one FQ-CSID to the same PFCP session
* `givesOtherThanOneCsid`: the FQ-CSID has no CSID or more than one
* `storesPeerFqCsid`: the node stores the FQ-CSID received with the PFCP session
* `sendsSetDeletion`: the node sends its peer a PFCP Session Set Deletion Request with all its CSIDs of the components that failed
* `findsSessionsOfCsids`: the node finds the PFCP sessions that match the FQ-CSIDs received
* `restoresAsAfterFailure`: the node goes on for these sessions as after a failure of the peer
* `supportsMovingSessionSets`: the node supports moving together the PFCP sessions of an FQ-CSID, a Group Id or an SMF IP address
* `allocatesGroupId`: the SMF gives a globally unique Group Id in the PFCP Session Establishment Request
* `updatesGroupId`: the SMF gives another Group Id in a PFCP Session Modification Request
* `startsRestorationOfTheGroup`: the SMF starts the restoration of the PFCP sessions that share the FQ-CSID or the Group Id
* `probesPathByEcho`: the node detects the failure of a user plane path with GTP-U Echo Request and Response
* `findsSessionOfError`: the UPF identifies the PFCP session to which the Error Indication belongs
* `sendsErrorReport`: the UPF sends the SMF an Error Indication Report
* `asksToBufferDownlink`: the SMF modifies the PFCP session so that the UPF buffers the downlink packets
* `buffersOnlyTheFailedLeg`: the SMF asks for this only in the FAR that has the F-TEID of the 5G-AN reported
* `asksAnToRelease`: because of the Error Indication, the SMF asks the 5G-AN through the AMF, with Namf_Communication_N1N2MessageTransfer, to release the resources of the PDU session
* `asksAnToReleaseOrModify`: because of the Error Indication, the SMF sends the 5G-AN through the AMF, with Namf_Communication_N1N2MessageTransfer, either the request to release the resources of the PDU session or a modify request with a User Plane Failure Indication
* `asksAnToModify`: because of the Error Indication, the SMF sends the 5G-AN through the AMF, instead of a release, a modify request with a User Plane Failure Indication
* `saysWhichTunnelFailed`: the User Plane Failure Indication of the modify request has the N3 DL F-TEID and says that the UPF received an Error Indication for it
* `forwardsTheRelease`: the AMF goes on with the request to release the resources in the 5G-AN
* `rejectsForIdleUe`: the AMF rejects the request with an error that says that the UE is in CM-IDLE for the access of the PDU session
* `sendsModifyToAn`: the AMF sends a PDU Session Resource Modify Request to the 5G-AN
* `allocatesNewDownlinkTunnel`: the 5G-AN allocates a new N3 DL F-TEID, and says so in the User Plane Failure Indication Report
* `movesFlowsToOtherTunnel`: the 5G-AN decides to move the QoS flows of the failed tunnel to the other one, and says so in the User Plane Failure Indication Report
* `releasesTunnelAndFlows`: the 5G-AN decides to release the tunnel and its QoS flows, and says so in the User Plane Failure Indication Report
* `releasesFlowsInSmf`: the SMF releases the QoS flows that belonged to the tunnel
* `notifiesResourceRelease`: the 5G-AN starts a PDU Session Resource Notify procedure
* `releasesResourcesAtOnce`: the 5G-AN releases immediately the resources of the PDU session
* `saysReleaseIsForTheError`: the 5G-AN tells the SMF that the release is due to the Error Indication from the NG-U tunnel
* `restoresPfcpSessionAfterAnError`: the SMF establishes the PFCP session of the PDU session again, as after a restart of the UPF
* `ignoresErrorIndication`: the 5G-AN ignores the Error Indication
* `deletesForwardingContext`: the 5G-AN deletes locally the context of the forwarding tunnel
* `deletesSessionForForwardingTunnel`: because of the Error Indication, the 5G-AN deletes the PDU session and its bearers
* `findsPduSessionByFteid`: the SMF identifies the PDU session by the remote F-TEID of the report
* `deletesBothSessions`: the SMF deletes the PFCP session and the PDU session
* `tellsOam`: the UPF also notifies the Operation and Maintenance system of the change of the path
* `deletesContextsOfThePath`: the SMF deletes the PDU session contexts of the path that failed
* `keepsContextsForAWhile`: the SMF keeps the PDU session contexts of the path for at most the duration that the operator configured
* `keepsContextsTowardsAn`: the SMF keeps the PDU session contexts of the path without this limit of time
* `switchesToBufferAndNotify`: the SMF sends for each PFCP session affected a PFCP Session Modification Request that changes the Apply Action from FORW to BUFF and NOCP
* `reestablishesAnResourcesEarly`: the SMF tries to establish the resources in the NG-RAN again before a downlink data notification or a service request
* `tellsMasterOfThePath`: the SMF tells the master 5G-AN node that the path towards one 5G-AN failed, with the procedure for Error Indications
* `saysPathAndTunnel`: the modify request transfer has a User Plane Failure Indication that says that the path failed, and the N3 DL F-TEID with the address of the 5G-AN that is not reached
* `modifiesOrDeletesPfcpSessions`: the SMF modifies or deletes in the UPF the PFCP sessions affected
* `supportsRestartReporting`: the node supports the report of the restart of a peer GTP-U entity
* `detectsRestartOfPeer`: the GTP-U entity detects the restart of its peer as TS 23.007 says
* `reportsRestartOfPeer`: the UPF sends a PFCP Node Report Request that says that the GTP-U entity named by the Remote GTP-U Peer IE restarted
* `saysSessionsAreModified`: this report says that the UPF has modified the PFCP sessions of that peer
* `dropsTunnelsOfPeer`: the UPF takes the F-TEIDs that the peer had allocated out of the FARs, and changes the Apply Action of these FARs to BUFF and NOCP
* `acknowledgesRestartReport`: the SMF answers with a PFCP Node Report Response
* `behavesAsForErrorReports`: the SMF behaves for the PFCP sessions affected as if it had received an Error Indication Report
* `detectsPeerByNrf`: the NF detects with the NRF that a peer NF or NF service failed or restarted
* `detectsPeerByStamp`: the NF detects the restart of a peer by the recovery time information in the messages exchanged with it
* `givesStampOfBinding`: the NF gives, in HTTP signalling between NFs or, for a producer, through the NRF, a recovery timestamp for the binding entity of the highest resiliency level that it supports for the context
* `ordersContextsByPolicy`: the NF restores the contexts in the order that the policy of the operator gives
* `limitsLoadOnPeer`: the NF controls the load that its restoration puts on the peer
* `supportsNrfDetection`: the NF supports the detection of failures and restarts with the NRF
* `supportsProducerDetection`: the NF supports the detection of the restart of a producer in the signalling between NFs
* `supportsConsumerDetection`: the NF supports the detection of the restart of a consumer in the signalling between NFs
* `cleansUpAfterFailure`: the NF starts its restoration or clean-up actions for the NF, or NF service, that the NRF reported as suspended
* `registersRecoveryTime`: the NF registers in its profile the recoveryTime of itself, or of its NF service
* `registersEntityRecoveryTime`: the NF registers in its profile the recoveryTime of the NF service set, NF instance or NF set to which its contexts are bound
* `updatesEntityRecoveryTime`: the NF, or the OAM for it, updates in its profile the recoveryTime of the NF service set, NF instance or NF set that restarted
* `takesResourcesAsLost`: the NF considers as lost the resources that were created in the peer, or in the entity to which the recovery time belongs, before this time
* `givesServiceInstanceId`: the producer gives the ID of its NF service instance in the response
* `bindsToServiceInstance`: the consumer associates the resource created with the NF service instance of the producer
* `putsStampInBinding`: the producer puts the recovery timestamp in the Binding Indication of its response
* `bindsToEntityAndStamp`: the consumer associates the resource created with the binding entity and the recovery timestamp received
* `givesLastStamp`: the producer gives its last recovery timestamp in its responses
* `startsCleanUpByStamp`: the consumer starts its restoration or clean-up actions
* `givesConsumerIdAndStamp`: the consumer puts its Consumer Id and its last recovery timestamp in the request
* `changesConsumerId`: the consumer gives another Consumer Id than in its other requests for the same service
* `putsStampInCallbackBinding`: the consumer puts in its Binding Indication for callbacks the recovery timestamp of the highest binding entity that this names
* `storesConsumerIdAndStamp`: the producer stores the Consumer Id and the recovery timestamp received, and associates the resource created with them
* `bindsCallbackToEntity`: the producer associates the callback resource and the recovery timestamp with the highest binding entity that the Binding Indication names
* `usesOtherServiceBinding`: the producer uses the binding information for other services, and its timestamp, to find out whether resources that it created in the consumer were lost
* `comparesStamps`: the producer detects the restart of the consumer by a recovery timestamp newer than the one that it stored
* `updatesConsumerOfResource`: the Consumer Id or the Binding Indication for callbacks of the resource is updated
* `takesConsumerAsChanged`: the producer considers that another consumer handles the resource, and associates it with the new Consumer Id, or as the new Binding Indication says, and with the timestamp that belongs to it
* `takesConsumerContextsAsLost`: the producer considers as lost the contexts in the consumer that belong to the resources associated with the Consumer Id, or bound to the entity, and the timestamp of before
* `exposesSeveralInstances`: the NF instance exposes several instances of the same NF service
* `consumerDiscoversInstances`: the consumer discovers with the NRF all the available instances of the NF service, and selects one
* `scpDiscoversInstances`: the SCP is able to discover with the NRF all the available instances of the NF service, and to select one
* `producerDiscoversConsumers`: the producer discovers with the NRF all the instances of the set of the consumer that can receive the notifications or callbacks, and selects one
* `scpDiscoversConsumers`: the SCP is able to discover with the NRF all the instances of the set of the consumer that can receive the notifications or callbacks, and to select one
* `targetScpReselects`: it is an SCP of the target PLMN that reselects the producer, or the consumer of a notification
* `givesTargetScpAddress`: the SCP of the source PLMN gives the address of the SCP of the target PLMN in the request that it forwards there
* `selectsByBinding`: the node supports the selection and reselection of the instance by the Binding Indication as 29.500 6.12 says
* `consumerTakesAnother`: the consumer selects another instance of the same NF service in the NF instance, or in the set, and invokes the service there with the addressing parameters of this instance
* `scpTakesAnother`: the SCP is able to select another instance of the same NF service in the NF instance, or in the set, and to invoke the service there with the addressing parameters of this instance
* `takesAnotherInTheNf`: the consumer or the SCP takes the other service instance of the same NF instance as one that has the same resources
* `givesTheSameResult`: the new service instance gives the result that the former one would have given
* `namesTheTarget`: the consumer puts in the request at least one of the discovery headers for the target NF instance, NF set, NF service set, AMF region and AMF set
* `describesTheTarget`: the consumer gives in discovery headers the target NF type, the service name and the S-NSSAI requested
* `scpReselectsProducer`: the SCP uses what the consumer gave to discover and reselect an instance of the producer
* `takesAnyExposedInstance`: the consumer or the SCP reselects any of the service instances exposed
* `assumesResourcesRemain`: the consumer or the SCP assumes that the resources created in the former service instance are still valid
* `producerTakesAnotherConsumer`: the producer selects another endpoint of the consumer NF instance, or another instance in its set or the backup consumer, and sends the notification or callback there with the addressing parameters of this one
* `scpTakesAnotherConsumer`: the SCP is able to select another endpoint of the consumer NF instance, or another instance in its set or the backup consumer, and to send the notification or callback there with the addressing parameters of this one
* `removesOldCallbackPrefix`: the prefix of the old callback URI is taken out of the notification URI
* `addsNewCallbackPrefix`: the callback URI prefix of the new instance is put in the notification URI
* `givesConsumerType`: the producer gives the NF type of the consumer in the discovery header for the target NF type
* `givesMoreConsumerFactors`: the producer puts other discovery headers in the notification or callback request
* `givesPrefixInRequestInfo`: the producer gives the callback URI prefix in 3gpp-Sbi-Request-Info
* `supportsDataRestoration`: the node supports the restoration of the profiles related to the UDR
* `notifiesAfterRestart`: the UDR notifies its consumers when it restarts
* `usesRestorationForMigration`: the restoration of profiles is used to migrate the temporary data of subscribers to another UDR
* `namesAffectedData`: the notification has one or more identifiers of the data to restore: Reset-IDs; ranges of SUPIs or GPSIs; DNNs and S-NSSAIs; UDR or UDM Group ID; PLMN ID of the UDR; the kind of data; that it is group data for any UE
* `narrowsTheNotification`: the notification has some identifier that narrows the set of profiles affected as much as possible
* `givesSomeIdentifier`: the notification has at least one of the identifiers of the data to restore
* `supportsEveryIdentifier`: the receiver of the notification supports all the identifiers
* `intersectsIdentifiers`: the profiles affected are those that fit all the identifiers of the notification together
* `givesReplicationTime`: the notification has the lastReplicationTime
* `givesRecoveryTime`: the notification has the recoveryTime
* `givesTimeLimit`: the notification has a time-based indication, the time before which the restoration is to be done
* `givesTimesInUtc`: the lastReplicationTime, recoveryTime and lastSynchronizationTime are in UTC
* `spreadsTheRestoration`: the node chooses the moments of its restoration requests so that they cause no high load
* `finishesInTime`: the restoration is done before the time that the indication gives
* `tellsItsIdentityToUdr`: the UDR consumer gives its identity to the UDR
* `givesCallbackToUdm`: the UDM consumer gives its dataRestorationCallbackUri to the UDM when it registers there
* `givesProfileCallbackUri`: the dataRestorationCallbackUri given is the one in the NF profile that the consumer registered in the NRF
* `givesCallbackPerUe`: the UDM consumer gives another dataRestorationCallbackUri for another UE
* `notifiesConsumersOfPlmn`: the UDM notifies the UDM consumers of its PLMN at the dataRestorationCallbackUri of their NF profile
* `notifiesRegisteredCallbacks`: the UDM notifies the UDM consumers at the dataRestorationCallbackUri that they gave when they registered
* `restoresTemporaryData`: the consumer restores in the UDR the temporary data that the notification concerns
* `givesResetId`: the UDR gives the consumer the Reset-ID that it assigned to the temporary data
* `restoresInSteps`: the UDM asks first for the AMF data and, when the AMF has registered a UE again, asks the NEF for the Event Exposure data of this UE
* `flagsResynchronization`: the request of the UDM consumer has udrRestartInd
* `givesSynchronizationTime`: the request has the lastSynchronizationTime that the UDM consumer stored
* `comparesSynchronizationTime`: the UDM compares this time with the data in the UDR, to keep the registration of the most recent consumer
* `givesOldSubscriptionId`: the NEF gives the ID of its stored Event Exposure subscription in the Nudm_EE_Subscription request
* `restoresOneUeAtOnce`: the consumer starts the procedure immediately
* `usesAnotherUdm`: the UDM consumer sends its resynchronization requests to another UDM instance than the one that notified it
* `overwritesNewerRegistration`: the UDM overwrites the profile in the UDR with that of the request
* `routesToTheTargetUdr`: the traffic of the subscribers goes to the target UDR, and to the target UDM if the UDM changes too
* `switchesTraffic`: the consumer sends the traffic of the subscribers to UDR or UDM instances of the new group
* `asksForSwitchAlone`: the consumers are asked to switch the traffic with a rediscovery, without a resynchronization
* `switchesBeforeResynchronizing`: the consumer switches the traffic before it starts to resynchronize the resources
* `givesMigrationIndications`: the notification has indications for a migration: SUPI or GPSI ranges and the PLMN ID of the UDR; group data for any UE; rediscovery of the UDM or of the UDR; no resynchronization; the time limit; the data to resynchronize
* `findsGroupByUser`: the consumer discovers and selects the UDM or UDR instances of the new group by the identity of the user
* `forgetsOldGroup`: the consumer discards the UDM or UDR Group ID that it had in the UE context
* `tellsGroupToOthers`: the AMF updates the UDM Group ID in other NFs
* `tellsAmfOfNewAusf`: the AMF is informed that it has to turn to the newly allocated AUSF for a primary authentication of the UE
* `discoversNewAusf`: the AMF first discovers the newly assigned AUSF of the UE
* `tellsAmfPerUe`: the UDM informs the AMF UE by UE, with an AUSF rediscovery indication in Nudm_UECM_Re-AuthenticationNotification
* `tellsSmfOfResynchronization`: the AMF tells the SMFs with PDU sessions of the UE that it started the resynchronization for this UE
* `resynchronizesTheUe`: the SMF resynchronizes the UE at that moment
* `setsPsetr`: the SMF sets the PSETR feature bit in its SupportedFeatures
* `setsDlset`: the SMF sets the DLSET feature bit in its SupportedFeatures
* `setsDlsetTowardsAmf`: the V-SMF or I-SMF sets the DLSET feature bit in its request or response to the AMF
* `tellsAnchorSupport`: the V-SMF or I-SMF sets anchorSmfPsetrSupportInd to true in the Update SM Context Response
* `findsSessionsOfFailedSmf`: the node retrieves all the PDU sessions associated with the SMF that failed
* `hSmfKeepsSession`: the H-SMF keeps the PDU session
* `hSmfReselects`: the H-SMF reselects another V-SMF service instance, for example when it has a request to send
* `hSmfDeletesSession`: the H-SMF deletes the PDU session, locally if it supports PSETR
* `amfKeepsSession`: the AMF keeps the PDU session
* `amfReselects`: the AMF reselects another V-SMF service instance, for example when it has a request to send
* `amfReselectsToDelete`: the AMF reselects another V-SMF service instance to have it delete the PDU session towards the UE and the UPF
* `amfReleasesSession`: the AMF releases the PDU session locally, tells the UE of its release, or both
* `vSmfKeepsSession`: the V-SMF keeps the PDU session
* `vSmfReselects`: the V-SMF reselects another H-SMF service instance, for example when it has a request to send
* `vSmfReleasesSession`: the V-SMF releases the PDU session towards the AMF and the UE
* `asksUeToReactivate`: the V-SMF asks the UE to reactivate the PDU session
* `sendsPwsFailure`: the NG-RAN sends a PWS Failure Indication for these cells
* `deletesWarnings`: the NG-RAN deletes all its warning message data
* `sendsPwsRestart`: the NG-RAN sends a PWS Restart Indication with its identity, the identities of the cells, and the TAIs and Emergency Area IDs with which these are configured
* `sendsRestartByTwoAmfs`: the NG-RAN sends the PWS Restart Indication by two AMFs of the AMF Region
* `forwardsToAllCbcs`: the AMF forwards the PWS Restart Indication to all its CBCs
* `takesServiceAsRestarted`: the CBC considers the warning message service in the cells as operational, with no warning message broadcast
* `resendsWarnings`: the CBC sends the warning message data for these cells to the NG-RAN again, with the same message identifier and serial number
* `namesRanInWarning`: the CBC gives the identity of the NG-RAN that it received, in the Write-Replace-Warning-Request over SBc or in the globalRanNodeList of the NonUeN2MessageTransfer over N50
* `limitsAreaToReload`: the CBC sets the warning area list to the cells to reload that matter for the warning message
* `changesNumberOfBroadcasts`: the CBC updates the number of broadcasts requested
* `actsOnRestartIndication`: the CBC acts on the PWS Restart Indication for the cell
* `detectsPartnerFailure`: the node detects the failure of the AMF or TSCTSF instance, with or without restart, by the procedures of 6.2 and 6.3
* `deletesTssSubscriptions`: the NG-RAN deletes the subscriptions for TSS reporting that the AMF had created before its failure
* `subscribesThroughAnAmf`: the TSCTSF subscribes to the TSS reporting again, with Namf_NonUeN2InfoSubscribe and Namf_NonUeN2MessageTransfer, by the AMF that restarted or another AMF that serves the area
* `tellsRanFailureToTsctsf`: the AMF sends the TSCTSFs that subscribed to the TSS reporting an Namf_NonUeN2InfoNotify whose tssInfo has the NG-RAN node ID and, in ngranFailureInfo, whether the NG-RAN failed with or without restart
* `logsRanFailure`: the TSCTSF logs the failure of the NG-RAN
* `expectsNoMoreTss`: the TSCTSF considers that no more TSS information comes from the NG-RAN
* `subscribesAtTheRan`: the TSCTSF subscribes to the TSS reporting of the NG-RAN again with Namf_NonUeN2MessageTransfer
* `subscribesAtTheAmf`: the TSCTSF sends for this an Namf_NonUeN2InfoSubscribe
* `supportsTsctsfRestoration`: the AMF supports the restoration after a failure of a TSCTSF
* `dropsTsctsfSubscription`: the AMF deletes locally the subscription of the TSCTSF for non-UE specific N2 information, and forwards no more reports to it
* `stopsTssReporting`: the AMF sends the NG-RAN from which it gets a report for the TSCTSF an NGAP Timing Synchronization Status Request with the Routing ID of the TSCTSF, to stop the reporting
* `supportsMbUpfRestoration`: the node supports the restoration of MBS sessions after a failure of the MB-UPF
* `reusesOldMulticastAddress`: soon after its restart, the MB-UPF gives an N3mb or N19mb LL SSM address that it used before to something else than the MBS session that had it
* `reusesOldIngressAddress`: soon after its restart, the MB-UPF gives an N6mb or Nmb9 ingress tunnel address that it used before to something else than the MBS session that had it
* `startsRestoringMbs`: the MB-SMF begins to restore the PFCP sessions of the MBS sessions affected right away
* `givesMbsRestorationIndication`: the PFCP Session Establishment Request has the MBS Restoration Indication
* `givesOldMulticastAddress`: the request has the N3mb or N19mb LL SSM address and the C-TEID that the MBS session used before
* `givesOldIngressAddress`: the request has, in the Local Ingress Tunnel IE for the downlink PDRs, the N6mb or Nmb9 ingress tunnel address that the MBS session used before
* `asksNewMulticastByFlag`: the request has the PLLSSM flag set
* `asksNewIngressByChoose`: the Local Ingress Tunnel IE of the request has the CHOOSE bit set
* `goesOnAsWithoutRestart`: the MB-SMF goes on as for a failure of the MB-UPF without restart, with the same MB-UPF or another one
* `restoresAtAnotherMbUpf`: the MB-SMF selects another MB-UPF and restores there the PFCP sessions of the MBS sessions
* `asksToJoinTheSource`: the MB-SMF asks the new MB-UPF to join the multicast tree towards the SSM address that the AF, AS or MBSTF had given
* `asksNewIngressAddress`: the MB-SMF asks the new MB-UPF to allocate an N6mb or Nmb9 ingress tunnel address
* `asksNewMulticastAddress`: the MB-SMF asks the new MB-UPF to allocate an N3mb or N19mb LL SSM address and C-TEID
* `asksToSendToEndpoints`: the MB-SMF asks the new MB-UPF to send the data to the DL F-TEID of each N3mb or N19mb endpoint that expects them
* `tellsAmfsMulticastSession`: the MB-SMF sends the AMFs that handle the session an Namf_MBSCommunication_N2MessageTransfer with a Multicast Session Update Request that has the new N3mb LL SSM address and C-TEID
* `tellsAmfsBroadcastSession`: the MB-SMF sends the AMFs that handle the session an Namf_MBSBroadcast_ContextUpdate with a Broadcast Session Modification Request that has the new N3mb LL SSM address and C-TEID
* `passesAddressToRan`: the AMF forwards the new address and C-TEID to the NG-RAN nodes that handle the MBS session
* `ranChangesMulticastGroup`: the NG-RAN joins the new multicast transport address and leaves the previous one
* `tellsSmfNewAddress`: the MB-SMF sends the SMF that handles the session an Nmbsmf_MBSSession_ContextStatusNotify with the event MULT_TRANS_ADD_CHANGE and the new N19mb LL SSM address and C-TEID
* `tellsUpfNewAddress`: the SMF gives the UPF that ends the N19mb tunnel the new LL SSM address and C-TEID
* `upfChangesMulticastGroup`: the UPF joins the new multicast transport address and leaves the previous one
* `tellsSourceNewIngress`: the MB-SMF sends the AF, NEF or MBSF an Nmbsmf_MBSSession_StatusNotify with the event Ingress Tunnel Address Change and the new N6mb or Nmb9 ingress tunnel address
* `sendsToNewIngress`: the AF or MBSF starts to send the MBS data to the new ingress tunnel address
* `supportsRanRestoration`: the node supports the restoration of MBS sessions after a failure of the NG-RAN
* `restoresBroadcastByAmf`: the AMF restores the broadcast MBS session in the NG-RAN with the last N2 container stored
* `restoresBroadcastByMbSmf`: the MB-SMF restores the broadcast MBS session in the NG-RAN
* `givesSharedTunnel`: the NG-RAN gives in its response a DL F-TEID that other NG-RAN nodes signalled before
* `switchesDistribution`: after the response of the restarted NG-RAN, the MB-SMF modifies the PFCP session in the MB-UPF to send to the DL F-TEID received and no longer to the earlier one
* `tellsRanEventToMbSmf`: the AMF sends the MB-SMF, for each MBS session affected, an Namf_MBSBroadcast_ContextStatusNotify with the MBS Session ID, the NG-RAN ID and the event
* `removesRanTunnel`: the MB-SMF modifies the PFCP sessions affected to remove the DL F-TEID of the NG-RAN
* `restartsBroadcastInRan`: the MB-SMF sends the AMF an Namf_MBSBroadcast_ContextUpdate with the MBS Session Setup or Modification Request Transfer and the NG-RAN ID, to start the MBS session in the NG-RAN
* `provisionsNewRanTunnel`: the MB-SMF modifies the PFCP session to provision the new DL F-TEID of the NG-RAN
* `namesSeveralRans`: this request has the IDs of several NG-RAN nodes
* `anotherAmfTakesOver`: another AMF of the set is selected, by its implementation, and tells the MB-SMF with Namf_MBSBroadcast_ContextStatusNotify that it now serves the broadcast MBS session, with or without a new binding indication
* `mbSmfReselectsAmf`: the MB-SMF selects another AMF of the set and sends it an Namf_MBSBroadcast_ContextUpdate that says that no NGAP message is needed, only the storage of the container
* `skipsNgapSignalling`: the AMF sends no NGAP message to the NG-RANs of the service area
* `skipsTunnelRemoval`: the MB-SMF leaves the DL F-TEID of the failed NG-RAN in the PFCP sessions
* `reportsRanFailureToSmf`: the UPF reports to the SMF that the NG-RAN failed
* `reportsRanFailureToMbSmf`: the MB-UPF reports to the MB-SMF that the NG-RAN failed
* `waitsForServiceRequests`: the SMF waits until the UEs that joined the MBS sessions request the service, and then restores the MBS session in the NG-RAN
* `findsAffectedUes`: the SMF works out which UEs joined the MBS sessions affected, to restore the service for them
* `replacesRanTunnel`: the MB-SMF replaces in the MB-UPF the DL F-TEID that the NG-RAN had for the MBS session with the one of the Distribution Setup Request
* `sendsRequestWithRanList`: the MB-SMF sends the AMFs its requests to activate, deactivate or update the multicast MBS session, with the list of the NG-RAN node IDs that established the shared delivery
* `addsRansOfFailedAmf`: the MB-SMF puts at once in its request to an AMF the NG-RAN nodes that had established shared delivery by the AMF that failed
* `forgetsFailedRan`: the MB-SMF removes the NG-RAN node from its MBS session context
* `givesNotificationUri`: the request of the MB-SMF has a notification URI
* `notifiesDeliveryFailure`: the AMF sends an Namf_MBSCommunication_Notify about the failure to the notification URI received
* `supportsPathRestoration`: the node supports the restoration of MBS sessions after a failure of the N3mb path
* `modifiesBroadcastForPath`: the MB-SMF starts the Broadcast Session Modification towards the NG-RAN affected, with an N3mb path failure indication
* `updatesMulticastForPath`: the MB-SMF starts the Multicast Session Update towards the NG-RAN affected, with an N3mb path failure indication
* `takesDataOfOther5gc`: the NG-RAN switches to the N3mb data of another 5GC
* `givesNewRanTunnel`: the NG-RAN allocates a new DL F-TEID for the N3mb data of the MB-UPF and gives it
* `startsServiceRequest`: the SMF starts the Network Triggered Service Request procedure to activate the user plane connection of the PDU session again
* `sendsModifyIndication`: the 5G-AN sends the AMF a PDU Session Resource Modify Indication
* `notifiesTunnelRelease`: the 5G-AN sends the AMF a PDU Session Resource Notify
* `passesAnMessageOn`: the AMF forwards the message of the 5G-AN to the SMF
* `confirmsModification`: the SMF sends the 5G-AN, through the AMF, a PDU Session Resource Modify Confirm
* `reestablishesAnResources`: the SMF tries to establish the resources of the PDU session in the NG-RAN again
* `startsRestorationForLoss`: the NF starts the restoration or clean-up for what it considers lost
* `notifiesOfInconsistency`: the UDR notifies its consumers of the temporary data that may be inconsistent
* `splitsTheNotification`: the node sends one consumer several notifications for one event, each for a part of its data or of its services
* `discoversSuitableConsumer`: the UDR discovers with the NRF the dataRestorationCallbackUri of one suitable consumer instance, and notifies this one
* `subscribesConsumerToNotices`: the UDR, or the UDM, creates for the consumer a subscription to the notifications of inconsistent data
* `forwardsNoticeToConsumers`: the UDM forwards the notification to its own consumers
* `registersAgainInUdm`: the consumer sends an Nudm_UECM_Registration request for each UE affected
* `subscribesAgainToData`: the consumer sends an Nudm_SDM_Subscribe request for each UE and subscription affected
* `confirmsAuthenticationAgain`: the AUSF sends an Nudm_UEAuthentication_ResultConfirmation request for each UE affected
* `subscribesAgainToEvents`: the NEF sends an Nudm_EE_Subscription request for each UE and event affected
* `writesAgainInUdr`: the consumer restores the resources affected with the operations of Nudr_DataRepository
* `restoresAmfSmfExposure`: the UDM restores in the UDR what it had of the Event Exposure of the AMF and SMF, such as their instance and subscription IDs
* `writesProfileInUdr`: the UDM overwrites the profile in the UDR with that of the request, or creates it if there is none
* `passesResynchronizationToUdr`: the UDM sends the UDR the request that corresponds to the one received
* `overwritesOrCreatesProfile`: the UDR overwrites the profile, or creates it if there is none
* `joinsBroadcastDelivery`: the NG-RAN joins the delivery of the broadcast MBS session
* `answersAmfNotice`: the MB-SMF answers the notification of the AMF
* `answersMbSmfRequest`: the AMF answers the request of the MB-SMF
* `answersMbsRequest`: the NG-RAN returns the response to the setup, modification or update of the MBS session
* `answersDistributionMessage`: the MB-SMF answers with a Distribution Release Response or a Distribution Setup Response
* `passesDistributionAnswer`: the AMF sends the NG-RAN the Distribution Release Response or the Distribution Setup Response
* `startsDistributionRelease`: the NG-RAN starts the Distribution Release Request procedure
* `continuesActivation`: the SMF goes on with the activation of the MBS session, as 23.247 7.2.5.2 says from its step 3, for the UEs affected
From: 23.527 4, 23.527 5, 23.527 6, 23.527 7, 23.527 8, 23.527 9 -/
inductive RestoringDeed where
  | probesByHeartbeat
  | forgetsAffectedContexts
  | reassignsOldFteid
  | reassignsOldUeAddress
  | sendsErrorIndicationForNoPdr
  | discardsPduWithoutPdr
  | givesStartTimeInHeartbeats
  | changesItsStartTime
  | startsRestoringSessions
  | restoresProactively
  | ordersSessionsByPolicy
  | limitsRestorationLoad
  | indicatesRestoration
  | acceptsTheOldResource
  | refusesWithRestorationCause
  | reestablishesAssociation
  | provisionsWildcardPdr
  | looksForItsSession
  | reestablishesTheSessionFound
  | answersForMissingSession
  | deletesTheGpdu
  | forwardsErrorIndicationUnchanged
  | deletesSessionsOfRestartedSmf
  | asksToRetainSessions
  | retainsTheSession
  | deletesSessionsOfLostSmf
  | movesTheSession
  | deletesTheExcludedSession
  | deletesSessionsOfTheSet
  | excludesFromRestoration
  | givesAlternativeSmfAddresses
  | identifiesTheSessionGroup
  | asksToMoveGroups
  | redirectsTheReport
  | reportsOnlyToMove
  | reportsWhenItHasAReport
  | reportsForPendingPayload
  | setsUisr
  | givesReasonOfTheMove
  | saysPayloadIsPending
  | usesTheNewN4uTunnel
  | treatsAsUpfFailure
  | treatsAsSmfFailure
  | supportsPartialFailure
  | namesSessionsByCsid
  | mapsCsidToResources
  | signalsFailedCsids
  | assignsFqCsid
  | updatesFqCsid
  | assignsSeveralFqCsids
  | givesOtherThanOneCsid
  | storesPeerFqCsid
  | sendsSetDeletion
  | findsSessionsOfCsids
  | restoresAsAfterFailure
  | supportsMovingSessionSets
  | allocatesGroupId
  | updatesGroupId
  | startsRestorationOfTheGroup
  | probesPathByEcho
  | findsSessionOfError
  | sendsErrorReport
  | asksToBufferDownlink
  | buffersOnlyTheFailedLeg
  | asksAnToRelease
  | asksAnToReleaseOrModify
  | asksAnToModify
  | saysWhichTunnelFailed
  | forwardsTheRelease
  | rejectsForIdleUe
  | sendsModifyToAn
  | allocatesNewDownlinkTunnel
  | movesFlowsToOtherTunnel
  | releasesTunnelAndFlows
  | releasesFlowsInSmf
  | notifiesResourceRelease
  | releasesResourcesAtOnce
  | saysReleaseIsForTheError
  | restoresPfcpSessionAfterAnError
  | ignoresErrorIndication
  | deletesForwardingContext
  | deletesSessionForForwardingTunnel
  | findsPduSessionByFteid
  | deletesBothSessions
  | tellsOam
  | deletesContextsOfThePath
  | keepsContextsForAWhile
  | keepsContextsTowardsAn
  | switchesToBufferAndNotify
  | reestablishesAnResourcesEarly
  | tellsMasterOfThePath
  | saysPathAndTunnel
  | modifiesOrDeletesPfcpSessions
  | supportsRestartReporting
  | detectsRestartOfPeer
  | reportsRestartOfPeer
  | saysSessionsAreModified
  | dropsTunnelsOfPeer
  | acknowledgesRestartReport
  | behavesAsForErrorReports
  | detectsPeerByNrf
  | detectsPeerByStamp
  | givesStampOfBinding
  | ordersContextsByPolicy
  | limitsLoadOnPeer
  | supportsNrfDetection
  | supportsProducerDetection
  | supportsConsumerDetection
  | cleansUpAfterFailure
  | registersRecoveryTime
  | registersEntityRecoveryTime
  | updatesEntityRecoveryTime
  | takesResourcesAsLost
  | givesServiceInstanceId
  | bindsToServiceInstance
  | putsStampInBinding
  | bindsToEntityAndStamp
  | givesLastStamp
  | startsCleanUpByStamp
  | givesConsumerIdAndStamp
  | changesConsumerId
  | putsStampInCallbackBinding
  | storesConsumerIdAndStamp
  | bindsCallbackToEntity
  | usesOtherServiceBinding
  | comparesStamps
  | updatesConsumerOfResource
  | takesConsumerAsChanged
  | takesConsumerContextsAsLost
  | exposesSeveralInstances
  | consumerDiscoversInstances
  | scpDiscoversInstances
  | producerDiscoversConsumers
  | scpDiscoversConsumers
  | targetScpReselects
  | givesTargetScpAddress
  | selectsByBinding
  | consumerTakesAnother
  | scpTakesAnother
  | takesAnotherInTheNf
  | givesTheSameResult
  | namesTheTarget
  | describesTheTarget
  | scpReselectsProducer
  | takesAnyExposedInstance
  | assumesResourcesRemain
  | producerTakesAnotherConsumer
  | scpTakesAnotherConsumer
  | removesOldCallbackPrefix
  | addsNewCallbackPrefix
  | givesConsumerType
  | givesMoreConsumerFactors
  | givesPrefixInRequestInfo
  | supportsDataRestoration
  | notifiesAfterRestart
  | usesRestorationForMigration
  | namesAffectedData
  | narrowsTheNotification
  | givesSomeIdentifier
  | supportsEveryIdentifier
  | intersectsIdentifiers
  | givesReplicationTime
  | givesRecoveryTime
  | givesTimeLimit
  | givesTimesInUtc
  | spreadsTheRestoration
  | finishesInTime
  | tellsItsIdentityToUdr
  | givesCallbackToUdm
  | givesProfileCallbackUri
  | givesCallbackPerUe
  | notifiesConsumersOfPlmn
  | notifiesRegisteredCallbacks
  | restoresTemporaryData
  | givesResetId
  | restoresInSteps
  | flagsResynchronization
  | givesSynchronizationTime
  | comparesSynchronizationTime
  | givesOldSubscriptionId
  | restoresOneUeAtOnce
  | usesAnotherUdm
  | overwritesNewerRegistration
  | routesToTheTargetUdr
  | switchesTraffic
  | asksForSwitchAlone
  | switchesBeforeResynchronizing
  | givesMigrationIndications
  | findsGroupByUser
  | forgetsOldGroup
  | tellsGroupToOthers
  | tellsAmfOfNewAusf
  | discoversNewAusf
  | tellsAmfPerUe
  | tellsSmfOfResynchronization
  | resynchronizesTheUe
  | setsPsetr
  | setsDlset
  | setsDlsetTowardsAmf
  | tellsAnchorSupport
  | findsSessionsOfFailedSmf
  | hSmfKeepsSession
  | hSmfReselects
  | hSmfDeletesSession
  | amfKeepsSession
  | amfReselects
  | amfReselectsToDelete
  | amfReleasesSession
  | vSmfKeepsSession
  | vSmfReselects
  | vSmfReleasesSession
  | asksUeToReactivate
  | sendsPwsFailure
  | deletesWarnings
  | sendsPwsRestart
  | sendsRestartByTwoAmfs
  | forwardsToAllCbcs
  | takesServiceAsRestarted
  | resendsWarnings
  | namesRanInWarning
  | limitsAreaToReload
  | changesNumberOfBroadcasts
  | actsOnRestartIndication
  | detectsPartnerFailure
  | deletesTssSubscriptions
  | subscribesThroughAnAmf
  | tellsRanFailureToTsctsf
  | logsRanFailure
  | expectsNoMoreTss
  | subscribesAtTheRan
  | subscribesAtTheAmf
  | supportsTsctsfRestoration
  | dropsTsctsfSubscription
  | stopsTssReporting
  | supportsMbUpfRestoration
  | reusesOldMulticastAddress
  | reusesOldIngressAddress
  | startsRestoringMbs
  | givesMbsRestorationIndication
  | givesOldMulticastAddress
  | givesOldIngressAddress
  | asksNewMulticastByFlag
  | asksNewIngressByChoose
  | goesOnAsWithoutRestart
  | restoresAtAnotherMbUpf
  | asksToJoinTheSource
  | asksNewIngressAddress
  | asksNewMulticastAddress
  | asksToSendToEndpoints
  | tellsAmfsMulticastSession
  | tellsAmfsBroadcastSession
  | passesAddressToRan
  | ranChangesMulticastGroup
  | tellsSmfNewAddress
  | tellsUpfNewAddress
  | upfChangesMulticastGroup
  | tellsSourceNewIngress
  | sendsToNewIngress
  | supportsRanRestoration
  | restoresBroadcastByAmf
  | restoresBroadcastByMbSmf
  | givesSharedTunnel
  | switchesDistribution
  | tellsRanEventToMbSmf
  | removesRanTunnel
  | restartsBroadcastInRan
  | provisionsNewRanTunnel
  | namesSeveralRans
  | anotherAmfTakesOver
  | mbSmfReselectsAmf
  | skipsNgapSignalling
  | skipsTunnelRemoval
  | reportsRanFailureToSmf
  | reportsRanFailureToMbSmf
  | waitsForServiceRequests
  | findsAffectedUes
  | replacesRanTunnel
  | sendsRequestWithRanList
  | addsRansOfFailedAmf
  | forgetsFailedRan
  | givesNotificationUri
  | notifiesDeliveryFailure
  | supportsPathRestoration
  | modifiesBroadcastForPath
  | updatesMulticastForPath
  | takesDataOfOther5gc
  | givesNewRanTunnel
  | startsServiceRequest
  | sendsModifyIndication
  | notifiesTunnelRelease
  | passesAnMessageOn
  | confirmsModification
  | reestablishesAnResources
  | startsRestorationForLoss
  | notifiesOfInconsistency
  | splitsTheNotification
  | discoversSuitableConsumer
  | subscribesConsumerToNotices
  | forwardsNoticeToConsumers
  | registersAgainInUdm
  | subscribesAgainToData
  | confirmsAuthenticationAgain
  | subscribesAgainToEvents
  | writesAgainInUdr
  | restoresAmfSmfExposure
  | writesProfileInUdr
  | passesResynchronizationToUdr
  | overwritesOrCreatesProfile
  | joinsBroadcastDelivery
  | answersAmfNotice
  | answersMbSmfRequest
  | answersMbsRequest
  | answersDistributionMessage
  | passesDistributionAnswer
  | startsDistributionRelease
  | continuesActivation
deriving DecidableEq

def RestoringDeed.all : List RestoringDeed := [.probesByHeartbeat, .forgetsAffectedContexts, .reassignsOldFteid, .reassignsOldUeAddress, .sendsErrorIndicationForNoPdr, .discardsPduWithoutPdr, .givesStartTimeInHeartbeats, .changesItsStartTime, .startsRestoringSessions, .restoresProactively, .ordersSessionsByPolicy, .limitsRestorationLoad, .indicatesRestoration, .acceptsTheOldResource, .refusesWithRestorationCause, .reestablishesAssociation, .provisionsWildcardPdr, .looksForItsSession, .reestablishesTheSessionFound, .answersForMissingSession, .deletesTheGpdu, .forwardsErrorIndicationUnchanged, .deletesSessionsOfRestartedSmf, .asksToRetainSessions, .retainsTheSession, .deletesSessionsOfLostSmf, .movesTheSession, .deletesTheExcludedSession, .deletesSessionsOfTheSet, .excludesFromRestoration, .givesAlternativeSmfAddresses, .identifiesTheSessionGroup, .asksToMoveGroups, .redirectsTheReport, .reportsOnlyToMove, .reportsWhenItHasAReport, .reportsForPendingPayload, .setsUisr, .givesReasonOfTheMove, .saysPayloadIsPending, .usesTheNewN4uTunnel, .treatsAsUpfFailure, .treatsAsSmfFailure, .supportsPartialFailure, .namesSessionsByCsid, .mapsCsidToResources, .signalsFailedCsids, .assignsFqCsid, .updatesFqCsid, .assignsSeveralFqCsids, .givesOtherThanOneCsid, .storesPeerFqCsid, .sendsSetDeletion, .findsSessionsOfCsids, .restoresAsAfterFailure, .supportsMovingSessionSets, .allocatesGroupId, .updatesGroupId, .startsRestorationOfTheGroup, .probesPathByEcho, .findsSessionOfError, .sendsErrorReport, .asksToBufferDownlink, .buffersOnlyTheFailedLeg, .asksAnToRelease, .asksAnToReleaseOrModify, .asksAnToModify, .saysWhichTunnelFailed, .forwardsTheRelease, .rejectsForIdleUe, .sendsModifyToAn, .allocatesNewDownlinkTunnel, .movesFlowsToOtherTunnel, .releasesTunnelAndFlows, .releasesFlowsInSmf, .notifiesResourceRelease, .releasesResourcesAtOnce, .saysReleaseIsForTheError, .restoresPfcpSessionAfterAnError, .ignoresErrorIndication, .deletesForwardingContext, .deletesSessionForForwardingTunnel, .findsPduSessionByFteid, .deletesBothSessions, .tellsOam, .deletesContextsOfThePath, .keepsContextsForAWhile, .keepsContextsTowardsAn, .switchesToBufferAndNotify, .reestablishesAnResourcesEarly, .tellsMasterOfThePath, .saysPathAndTunnel, .modifiesOrDeletesPfcpSessions, .supportsRestartReporting, .detectsRestartOfPeer, .reportsRestartOfPeer, .saysSessionsAreModified, .dropsTunnelsOfPeer, .acknowledgesRestartReport, .behavesAsForErrorReports, .detectsPeerByNrf, .detectsPeerByStamp, .givesStampOfBinding, .ordersContextsByPolicy, .limitsLoadOnPeer, .supportsNrfDetection, .supportsProducerDetection, .supportsConsumerDetection, .cleansUpAfterFailure, .registersRecoveryTime, .registersEntityRecoveryTime, .updatesEntityRecoveryTime, .takesResourcesAsLost, .givesServiceInstanceId, .bindsToServiceInstance, .putsStampInBinding, .bindsToEntityAndStamp, .givesLastStamp, .startsCleanUpByStamp, .givesConsumerIdAndStamp, .changesConsumerId, .putsStampInCallbackBinding, .storesConsumerIdAndStamp, .bindsCallbackToEntity, .usesOtherServiceBinding, .comparesStamps, .updatesConsumerOfResource, .takesConsumerAsChanged, .takesConsumerContextsAsLost, .exposesSeveralInstances, .consumerDiscoversInstances, .scpDiscoversInstances, .producerDiscoversConsumers, .scpDiscoversConsumers, .targetScpReselects, .givesTargetScpAddress, .selectsByBinding, .consumerTakesAnother, .scpTakesAnother, .takesAnotherInTheNf, .givesTheSameResult, .namesTheTarget, .describesTheTarget, .scpReselectsProducer, .takesAnyExposedInstance, .assumesResourcesRemain, .producerTakesAnotherConsumer, .scpTakesAnotherConsumer, .removesOldCallbackPrefix, .addsNewCallbackPrefix, .givesConsumerType, .givesMoreConsumerFactors, .givesPrefixInRequestInfo, .supportsDataRestoration, .notifiesAfterRestart, .usesRestorationForMigration, .namesAffectedData, .narrowsTheNotification, .givesSomeIdentifier, .supportsEveryIdentifier, .intersectsIdentifiers, .givesReplicationTime, .givesRecoveryTime, .givesTimeLimit, .givesTimesInUtc, .spreadsTheRestoration, .finishesInTime, .tellsItsIdentityToUdr, .givesCallbackToUdm, .givesProfileCallbackUri, .givesCallbackPerUe, .notifiesConsumersOfPlmn, .notifiesRegisteredCallbacks, .restoresTemporaryData, .givesResetId, .restoresInSteps, .flagsResynchronization, .givesSynchronizationTime, .comparesSynchronizationTime, .givesOldSubscriptionId, .restoresOneUeAtOnce, .usesAnotherUdm, .overwritesNewerRegistration, .routesToTheTargetUdr, .switchesTraffic, .asksForSwitchAlone, .switchesBeforeResynchronizing, .givesMigrationIndications, .findsGroupByUser, .forgetsOldGroup, .tellsGroupToOthers, .tellsAmfOfNewAusf, .discoversNewAusf, .tellsAmfPerUe, .tellsSmfOfResynchronization, .resynchronizesTheUe, .setsPsetr, .setsDlset, .setsDlsetTowardsAmf, .tellsAnchorSupport, .findsSessionsOfFailedSmf, .hSmfKeepsSession, .hSmfReselects, .hSmfDeletesSession, .amfKeepsSession, .amfReselects, .amfReselectsToDelete, .amfReleasesSession, .vSmfKeepsSession, .vSmfReselects, .vSmfReleasesSession, .asksUeToReactivate, .sendsPwsFailure, .deletesWarnings, .sendsPwsRestart, .sendsRestartByTwoAmfs, .forwardsToAllCbcs, .takesServiceAsRestarted, .resendsWarnings, .namesRanInWarning, .limitsAreaToReload, .changesNumberOfBroadcasts, .actsOnRestartIndication, .detectsPartnerFailure, .deletesTssSubscriptions, .subscribesThroughAnAmf, .tellsRanFailureToTsctsf, .logsRanFailure, .expectsNoMoreTss, .subscribesAtTheRan, .subscribesAtTheAmf, .supportsTsctsfRestoration, .dropsTsctsfSubscription, .stopsTssReporting, .supportsMbUpfRestoration, .reusesOldMulticastAddress, .reusesOldIngressAddress, .startsRestoringMbs, .givesMbsRestorationIndication, .givesOldMulticastAddress, .givesOldIngressAddress, .asksNewMulticastByFlag, .asksNewIngressByChoose, .goesOnAsWithoutRestart, .restoresAtAnotherMbUpf, .asksToJoinTheSource, .asksNewIngressAddress, .asksNewMulticastAddress, .asksToSendToEndpoints, .tellsAmfsMulticastSession, .tellsAmfsBroadcastSession, .passesAddressToRan, .ranChangesMulticastGroup, .tellsSmfNewAddress, .tellsUpfNewAddress, .upfChangesMulticastGroup, .tellsSourceNewIngress, .sendsToNewIngress, .supportsRanRestoration, .restoresBroadcastByAmf, .restoresBroadcastByMbSmf, .givesSharedTunnel, .switchesDistribution, .tellsRanEventToMbSmf, .removesRanTunnel, .restartsBroadcastInRan, .provisionsNewRanTunnel, .namesSeveralRans, .anotherAmfTakesOver, .mbSmfReselectsAmf, .skipsNgapSignalling, .skipsTunnelRemoval, .reportsRanFailureToSmf, .reportsRanFailureToMbSmf, .waitsForServiceRequests, .findsAffectedUes, .replacesRanTunnel, .sendsRequestWithRanList, .addsRansOfFailedAmf, .forgetsFailedRan, .givesNotificationUri, .notifiesDeliveryFailure, .supportsPathRestoration, .modifiesBroadcastForPath, .updatesMulticastForPath, .takesDataOfOther5gc, .givesNewRanTunnel, .startsServiceRequest, .sendsModifyIndication, .notifiesTunnelRelease, .passesAnMessageOn, .confirmsModification, .reestablishesAnResources, .startsRestorationForLoss, .notifiesOfInconsistency, .splitsTheNotification, .discoversSuitableConsumer, .subscribesConsumerToNotices, .forwardsNoticeToConsumers, .registersAgainInUdm, .subscribesAgainToData, .confirmsAuthenticationAgain, .subscribesAgainToEvents, .writesAgainInUdr, .restoresAmfSmfExposure, .writesProfileInUdr, .passesResynchronizationToUdr, .overwritesOrCreatesProfile, .joinsBroadcastDelivery, .answersAmfNotice, .answersMbSmfRequest, .answersMbsRequest, .answersDistributionMessage, .passesDistributionAnswer, .startsDistributionRelease, .continuesActivation]
instance : Packs RestoringDeed := packsInTwo RestoringDeed.all .probesByHeartbeat

/-- What holds when a node acts, after a failure or a restart (23.527).
* `peerOverPfcp`: the node has a peer over a PFCP based interface, N4 or N4mb
* `ownFailure`: the node failed
* `justRestarted`: the node is restarting or has just restarted
* `fteidsAllocatedByUpf`: the UPF allocates the F-TEIDs
* `ueAddressesAllocatedByUpf`: the PSA UPF allocates the UE IP addresses
* `fteidsAllocatedBySmf`: the SMF allocates the F-TEIDs
* `pduMatchesNoPdr`: a GTP-U packet arrives that matches no PDR
* `silentPeriodAfterRestart`: the UPF restarted, and the configurable period after it has not ended
* `associationIsBack`: the PFCP association with the UPF that restarted has just been set up again
* `proactiveSupported`: the SMF supports the proactive restoration
* `reactiveSupported`: the SMF supports the reactive restoration
* `restoringPfcpSessions`: the SMF restores PFCP sessions
* `reestablishingASession`: the SMF establishes a PFCP session again after the restart of the UPF
* `restorationAsked`: the request restores a PFCP session with an address or F-TEID used before
* `oldResourceAvailable`: the node still has this address
* `oldResourceGone`: this address is no longer available at the node
* `intermediateUpfRestarted`: the Intermediate UPF restarted
* `gpduOfWildcardTunnel`: the SMF received the G-PDU by the wildcarded PDR
* `activeSessionFound`: the SMF has an active session for it
* `noActiveSession`: the SMF has no active session for it
* `sessionCheckDone`: the SMF has checked whether it has an active session for the G-PDU
* `errorIndicationFromTheSmf`: the SMF gave the GTP-U Error Indication to forward
* `smfEntityRestarted`: the UPF detects that the PFCP entity of the SMF restarted
* `smfOfSetRestarted`: the SMF, which belongs to an SMF set, is restarting or has just restarted
* `setProceduresUsed`: the MPAS or SSET procedure for SMF sets is used
* `setProceduresNotUsed`: neither MPAS nor SSET is used
* `reestablishingAssociation`: the SMF sets up its PFCP association with the UPF again
* `associationExistedForNodeId`: the UPF already had an association for the same Node ID
* `retentionAsked`: the request to set up the association has the PFCP Session Retention Information
* `sessionMovedElsewhere`: the PFCP session was moved to another SMF of the set
* `smfSilentForTheTime`: the PFCP entity of the SMF has not responded for the time configured
* `toldToMoveSessions`: an SMF of the set told the UPF to move the PFCP session
* `sessionIsExcluded`: the PFCP session was excluded from the restoration
* `sessionTakesPart`: the PFCP session was not excluded from the restoration
* `noSmfOfTheSetResponds`: no SMF of the set has responded for the time configured
* `establishingPfcpSession`: the SMF establishes a PFCP session
* `modifyingPfcpSession`: the SMF modifies a PFCP session
* `belongsToSmfSet`: the SMF belongs to an SMF set
* `smfOfTheSetFailed`: an SMF of the set failed
* `reportRequestReceived`: the SMF received a PFCP Session Report Request for a session of the set
* `movingSessionToAlternative`: the UPF turns to an alternative SMF for the PFCP session
* `nothingToReport`: the UPF has no report of any kind for the session
* `payloadForTheOldSmf`: payload packets came that an UL PDR and FAR send to the old SMF over N4-u
* `n4uTunnelReceived`: the response of the SMF has an N4-u F-TEID
* `pathToUpfDown`: the N4 path to the UPF is down
* `pathToSmfDown`: the N4 path to the SMF is down
* `partialFailureSupported`: the node supports the handling of partial failures
* `resourcesFailed`: internal resources of the node failed
* `givingFqCsid`: the node gives an FQ-CSID
* `fqCsidReceived`: the peer gave an FQ-CSID for the PFCP session
* `partialFailureFound`: the node finds that a part of it failed
* `peerKnownToSupport`: the peer is known to support the handling of partial failures
* `peerNotKnownToSupport`: the peer is not known to support it
* `setDeletionReceived`: a PFCP Session Set Deletion Request reports a partial failure for FQ-CSIDs
* `groupFailure`: a partial or complete failure affects all the PFCP sessions of an FQ-CSID or of a Group Id
* `userPlaneTunnels`: the node has a user plane path with another GTP-U entity
* `unicastOverN3mb`: N3mb uses unicast transport
* `noUnicastOverN3mb`: N3mb does not use unicast transport
* `errorIndicationReceived`: the UPF received a GTP-U Error Indication, from a 5G-AN or another UPF
* `errorOf5gAn`: the Error Indication came to the UPF from a 5G-AN
* `connectionSeenActive`: the SMF sees the user plane connection of the PDU session as activated
* `connectionSeenInactive`: the SMF does not see it as activated
* `splitSession`: the PDU session is split between two 5G-AN nodes
* `sessionNotSplit`: the PDU session is not split
* `modifyForFailedTunnel`: the SMF sends the modify request with a User Plane Failure Indication for an Error Indication
* `releaseCommandToTransfer`: the AMF received a request to transfer a PDU Session Resource Release Command
* `modifyRequestToTransfer`: the AMF received a request to transfer a PDU Session Resource Modify Request
* `ueConnected`: the UE is in CM-CONNECTED for the access of the PDU session
* `ueIdle`: the UE is not in CM-CONNECTED for the access of the PDU session
* `modifyWithFailureReceived`: the 5G-AN received a modify request with a User Plane Failure Indication
* `anReleasedTheTunnel`: the 5G-AN released the tunnel and its QoS flows
* `errorAtAnFromUpf`: the 5G-AN received an Error Indication from a UPF over a NG-U tunnel that is not for indirect forwarding
* `errorAtAnDirectForwarding`: the 5G-AN received an Error Indication from another 5G-AN over an Xn-U tunnel for direct forwarding
* `errorAtAnIndirectForwarding`: the 5G-AN received an Error Indication from a UPF over a NG-U tunnel for indirect forwarding
* `anToldOfTheError`: the 5G-AN told the SMF that it released the resources because of an Error Indication
* `relatedUpfIsPsa`: the UPF concerned is a PSA UPF
* `relatedUpfIsOwnIntermediate`: the UPF concerned is an I-UPF that the same SMF controls
* `relatedUpfIsForeign`: the UPF concerned is neither a PSA UPF nor an I-UPF of the same SMF
* `errorReportOfUpf`: the SMF received an Error Indication Report about an Error Indication from another UPF
* `sourceUpfOfAnotherSmf`: the UPF that sent the Error Indication is not controlled by the same SMF
* `connectivityCannotBeRestored`: the SMF cannot restore the user plane connectivity of the PDU session
* `pathFailed`: the UPF detected that a user plane path failed
* `pathRecovered`: the UPF detected that a failed user plane path recovered
* `pathFailureReported`: the SMF received a PFCP Node Report Request with a User Plane Path Failure Report
* `pathTowardsAn`: the path that failed leads to a 5G-AN
* `pathNotTowardsAn`: the path that failed does not lead to a 5G-AN
* `keptForAWhile`: the SMF chose to keep the contexts for the duration configured
* `durationIsOver`: this duration has expired
* `pathStillDown`: the path is still down
* `keptTowardsAn`: the SMF decided to keep the contexts because the path leads to a 5G-AN
* `tellingTheMaster`: the SMF tells the master 5G-AN node of the path failure
* `decidedToDeleteContexts`: the SMF decided to delete the PDU session contexts of the path
* `restartOfPeerSeen`: Error Indications, or Echo messages with a larger Recovery Time Stamp, show the UPF that its peer restarted
* `cpSupportsRestartReporting`: the CP function supports the report of the restart of a GTP-U entity
* `cpWithoutRestartReporting`: the CP function does not support this report
* `peerIs5gAn`: the peer that restarted is a 5G-AN
* `restartReportReceived`: the SMF received the report of the restart of a peer GTP-U entity
* `restoringContexts`: the NF restores contexts in a peer
* `peerReportedSuspended`: the NRF notified the NF that a peer NF is suspended
* `cannotReachPeer`: the NF cannot communicate with this peer
* `canReachPeer`: the NF can still communicate with this peer
* `restartLosesContexts`: a restart of the NF or NF service loses its contexts
* `contextsBoundToEntity`: the contexts are bound to an NF service set, an NF instance or an NF set
* `entityRestarted`: the whole NF service set, NF instance or NF set restarted
* `entityTimeRegistered`: the NF had registered the recoveryTime of this entity
* `newerRecoveryTimeKnown`: the NRF notified, or the peer gave, a recovery time later than before
* `producerDetectionUsed`: the NF implements the detection of the restart of a producer in the signalling between NFs
* `consumerDetectionUsed`: the NF implements the detection of the restart of a consumer in the signalling between NFs
* `creationAccepted`: the request to create a resource is accepted
* `noBindingReceived`: the response has no Binding Indication
* `stampReceivedWithBinding`: the response has a recovery timestamp in its Binding Indication
* `contextsWereLost`: the restart of the NF service lost contexts
* `creatingAResource`: the consumer asks a producer to create a resource
* `callbackBindingGiven`: the consumer puts a Binding Indication for callbacks in the request
* `consumerIdReceived`: the request has a Consumer Id and a recovery timestamp
* `callbackBindingReceived`: the request has a Binding Indication for callbacks
* `otherServiceBindingReceived`: the request has a Binding Indication for other services
* `consumerRestarted`: the consumer restarted before this request
* `storedStampOlder`: the recovery timestamp received is newer than the one stored
* `otherConsumerTookOver`: another consumer took over the use of the resource
* `newConsumerSeen`: a request for the resource has a new Consumer Id or a new Binding Indication for callbacks
* `consumerInASet`: the consumer belongs to an NF set or NF service set that shares its callback contexts
* `indirectBetweenPlmns`: the communication is indirect between two PLMNs, and the target PLMN may select the NF
* `reselectionDelegated`: the consumer, or the producer for a notification, leaves the reselection to the SCP
* `reselectionNeeded`: a reselection is necessary
* `targetScpKnown`: the source PLMN has the address of an SCP of the target PLMN for the target NF type
* `bindingAvailable`: a Binding Indication or a Routing Binding Indication is available for the target
* `noBindingAvailable`: no Binding Indication or Routing Binding Indication is available for the target
* `instanceUnavailable`: the service instance selected before is no longer available
* `storageSharedInNf`: the profile of the NF instance says that its resources persist in storage shared by the instances of the NF service
* `noSharedStorage`: the profile of the NF instance does not say this
* `sameMajorVersion`: the new instance offers the same major version of the service
* `otherMajorVersion`: the new instance does not offer the same major version of the service
* `inASet`: the profile says that the instance belongs to an NF set or an NF service set
* `notInASet`: the profile names no NF set and no NF service set
* `tookOverTheRequest`: the service instance receives a request that went to it in the place of a former one
* `indirectCommunication`: the communication is indirect
* `targetNotReachable`: the target that the request names is not reachable
* `anotherTargetExists`: another instance fits what the request gives
* `consumerUnavailable`: the consumer that is the target of the notification or callback is not available
* `otherEndpointConfigured`: another endpoint address is configured for the consumer NF instance, or for its service with resources that persist in shared storage
* `consumerSetOrBackup`: the consumer has an NF set, an NF service set or a backup
* `sendingToNewConsumer`: the notification or callback goes to another consumer service instance than the callback URI says
* `oldPrefixInUri`: the callback URI included a prefix
* `newInstanceHasPrefix`: the new consumer service instance has a callback URI prefix
* `udrRestarted`: the UDR restarted
* `notificationPolicy`: the deployment policy asks for such notifications
* `migratingSubscribers`: the data of subscribers move to another UDR
* `sendingNotification`: the node sends a notification to restore data
* `toAnotherPlmn`: the notification goes to UDM consumers in another PLMN than that of the UDM
* `restorationNotified`: the node received a notification to restore data
* `severalIdentifiers`: the notification has several identifiers
* `timeInNotification`: the node gives or records one of these times
* `timeLimitGiven`: the notification has a time-based indication
* `resynchronizing`: the node restores data in the UDR after the notification
* `registeringInUdm`: the consumer registers in the UDM
* `callbackGiven`: the UDM consumer gives a dataRestorationCallbackUri when it registers
* `callbackRegistered`: a UDM consumer gave its dataRestorationCallbackUri when it registered, and the configuration lets the UDM use it
* `synchronizedInTheWindow`: the last synchronization of the data was between the lastReplicationTime and the recoveryTime of the notification
* `synchronizedOutsideTheWindow`: the last synchronization of the data was not between these two times
* `storingTemporaryData`: the consumer stores temporary data in the UDR
* `amfAndExposureDataAffected`: AMF data and Event Exposure data of the same UE have to be restored
* `ownDataNotSurelyNewest`: the consumer does not ensure that its resynchronization is the most recent and correct
* `ownDataSurelyNewest`: the consumer ensures that its resynchronization is the most recent, accurate and correct
* `synchronizationTimeReceived`: the registration request has udrRestartInd and a lastSynchronizationTime
* `restoringExposure`: the NEF subscribes again to exposure events
* `restorationForOneUe`: the restoration was asked for an individual UE
* `receivedTimeIsOlder`: the time received is older than the registration time stored in the UDR before
* `newGroupForSubscribers`: the subscribers have moved to a new UDM or UDR group
* `dataAlreadyRecovered`: their temporary data were recovered from the original UDR
* `switchAndResynchronization`: both the switch of the traffic and the resynchronization are required
* `rediscoveryIndicated`: the consumer received a UDM or UDR rediscovery indication
* `udmGroupChanged`: the UDM Group ID in the UE context changed by the new selection of the UDM
* `ausfReallocated`: the UE was moved to another AUSF
* `ausfRediscoveryIndicated`: the AMF received an AUSF rediscovery indication for the UE
* `primaryAuthenticationNeeded`: a primary authentication of the UE is required
* `fewUesMoved`: only one or a few UEs were moved to another AUSF
* `amfResynchronizesUe`: the AMF has started the resynchronization for the UE
* `amfSaidItResynchronizes`: the AMF told the SMF that it started the resynchronization for the UE
* `resynchronizationExpected`: the UDM had asked the SMF by a notification to resynchronize this UE
* `establishingOrUpdating`: a PDU session is established or updated between the V-SMF or I-SMF and the H-SMF or SMF
* `peerReselectionSupported`: the SMF can select another peer SMF by the binding indication of the contexts or by the NF profile of the peer
* `peerReselectionNotSupported`: the SMF cannot select another peer SMF in this way
* `otherInstanceCanTakeOver`: another SMF service instance can take over the PDU session if the one that serves it fails
* `noInstanceCanTakeOver`: the PDU session is bound to this SMF service instance alone
* `messageToAmf`: the V-SMF or I-SMF sends a service request or response to the AMF
* `contextUpdateToNewAmf`: the V-SMF or I-SMF sends an Update SM Context Response to the new AMF
* `vSmfFailed`: the V-SMF failed, as the node detected
* `hSmfFailed`: the H-SMF failed, as the V-SMF detected
* `hSmfHasPsetr`: the H-SMF supports PSETR
* `hSmfLacksPsetr`: the H-SMF does not support PSETR
* `vSmfHasDlset`: the V-SMF supports DLSET
* `vSmfLacksDlset`: the V-SMF does not support DLSET
* `vSmfHasPsetr`: the V-SMF supports PSETR
* `vSmfLacksPsetr`: the V-SMF does not support PSETR
* `hSmfHasDlset`: the H-SMF supports DLSET
* `hSmfLacksDlset`: the H-SMF does not support DLSET
* `askedToDelete`: the AMF asked the V-SMF to delete the PDU session after the failure of another V-SMF
* `pwsOperationFailed`: an ongoing PWS operation failed in one or more cells of the NG-RAN
* `ranRestarted`: the NG-RAN restarted
* `warningServiceOperational`: the warning message service is operational in one or more of its cells
* `ranMustReload`: the NG-RAN needs to reload its warning message data for another reason, such as the restart of one cell
* `twoAmfsReachable`: the NG-RAN can use two AMFs of the AMF Region
* `severalCbcs`: the AMF has interfaces with several CBCs
* `restartIndicationToForward`: the AMF received a PWS Restart Indication
* `restartIndicationAtCbc`: the CBC received a PWS Restart Indication
* `firstIndication`: it is not a duplicate of one received shortly before for the same cell
* `duplicateIndication`: it came shortly after another one for the same cell
* `warningsForTheCells`: the CBC has warning messages for these cells
* `resendingWarnings`: the CBC sends warning message data again after a PWS Restart Indication
* `updateNeeded`: this is necessary
* `ngSetupToRestartedAmf`: the NG-RAN sends an NG SETUP REQUEST to an AMF that restarted
* `amfOfTssFailed`: the TSCTSF detected that the AMF instance by which it had subscribed failed, with or without restart
* `ranOfTssFailed`: the AMF detected that an NG-RAN node failed, with or without restart
* `toldRanFailedForGood`: the AMF told the TSCTSF that the NG-RAN failed without restart
* `toldRanRestarted`: the AMF told the TSCTSF that the NG-RAN failed with restart
* `tsctsfFailed`: a TSCTSF instance that had subscribed to TSS reports at the AMF failed, with or without restart
* `noOtherTsctsf`: no other TSCTSF instance can be selected
* `otherTsctsf`: another TSCTSF instance can be selected
* `tsctsfDoesNotAnswer`: the TSCTSF does not answer the TSS reports forwarded, or answers RESOURCE_CONTEXT_NOT_FOUND or SUBSCRIPTION_NOT_FOUND
* `mbsRestoredAfterRestart`: the MB-SMF restores the PFCP session of an MBS session in an MB-UPF that restarted
* `mbAssociationIsBack`: the PFCP association with the MB-UPF that restarted has just been set up again
* `mbsMulticastTransport`: N3mb or N19mb uses multicast transport
* `mbsUnicastTransport`: N3mb or N19mb uses unicast transport
* `ingressMulticast`: N6mb or Nmb9 uses multicast transport
* `ingressUnicast`: N6mb or Nmb9 uses unicast transport
* `multicastOverN3mb`: N3mb uses multicast transport
* `multicastOverN19mb`: N19mb uses multicast transport
* `multicastSession`: the MBS session is a multicast session
* `broadcastSession`: the MBS session is a broadcast session
* `restorationRefused`: the MB-UPF rejected the restoration because the address is not available
* `mbUpfFailedForGood`: the MB-UPF failed without restart
* `restoringAtAnotherMbUpf`: the MB-SMF establishes the PFCP session of the MBS session in another MB-UPF
* `newMbUpfInUse`: another MB-UPF now serves the MBS session
* `newAddressAtAmf`: the AMF received the new N3mb address from the MB-SMF
* `newAddressAtRan`: the NG-RAN received the new N3mb address
* `newAddressAtSmf`: the SMF received the new N19mb address from the MB-SMF
* `newAddressAtUpf`: the UPF received the new N19mb address
* `newIngressAtSource`: the AF or MBSF received the new ingress tunnel address
* `broadcastInFailedRan`: the failure of the NG-RAN affects a broadcast MBS session
* `ranJoinsService`: a new NG-RAN is deployed for a TAI of the service area of the MBS session
* `ranFailedForGood`: the NG-RAN failed without restart
* `sharedUserPlane`: several NG-RAN nodes share one user plane entity
* `mbSmfHandlesSharedTunnels`: the MB-SMF supports the handling of shared NG-U terminations
* `tunnelOfOtherRans`: the DL F-TEID belongs to other NG-RAN nodes as well
* `tunnelOfThisRanOnly`: the DL F-TEID belongs to no other NG-RAN node
* `ranEventNotified`: the MB-SMF learned that the NG-RAN restarted, or that a new one is there
* `mbSmfRestoresBroadcast`: the MB-SMF restores broadcast MBS sessions by the procedure of 8.3.2.3
* `newRanTunnelReceived`: the response has a new DL F-TEID of the NG-RAN
* `toldByMbUpf`: the MB-SMF learned it from a report of the MB-UPF
* `amfOfBroadcastFailed`: the AMF that handled the broadcast MBS session failed without restart
* `noAmfCameForward`: no AMF of the set has told the MB-SMF that it took the session over
* `anAmfCameForward`: an AMF of the set has told the MB-SMF that it took the session over
* `noNgapAsked`: the MB-SMF said that no NGAP signalling is needed
* `toldByAmf`: the MB-SMF learned of the failure from the AMF
* `ranFailureSeenByEcho`: Echo messages to the address of the DL F-TEID of the NG-RAN show that the NG-RAN failed, with or without restart
* `activeInFailedRan`: a multicast MBS session was active in the NG-RAN that failed
* `newDistributionSetup`: the MB-SMF receives a Distribution Setup Request from an NG-RAN that restarted
* `oldTunnelStillThere`: the earlier N3mb DL F-TEID of this NG-RAN is still in the MB-UPF
* `sessionToActivateOrUpdate`: the MB-SMF has a multicast MBS session to activate, deactivate or update
* `amfOfSetFailed`: the MB-SMF already knows that an AMF by which NG-RAN nodes had established shared delivery failed
* `ranFoundFailed`: the MB-SMF found that an NG-RAN node failed or restarted
* `sendingMbsTransfer`: the MB-SMF sends an Namf_MBSCommunication_N2MessageTransfer Request
* `ranReturnedFailure`: an NG-RAN node returned a failure for the request
* `ranNotReachableByAmf`: the AMF cannot send an N2 message to an NG-RAN node that the request names
* `n3mbPathFailureReported`: the MB-UPF reported to the MB-SMF the failure of an N3mb path
* `pathRestorationSupported`: the restoration after a failure of the N3mb path is supported
* `pathFailureIndicated`: the NG-RAN received a session modification or update with the N3mb path failure indication
* `mocnSharing`: MBS MOCN RAN sharing is supported
* `allocatingGroupId`: the SMF allocates a Group Id to a PFCP session
* `newPfcpSession`: the PFCP session to establish did not exist before
* `newMbsSession`: the MBS session of the PFCP session to establish did not exist before
* `takesTheSessionOver`: the SMF takes over the control of the PFCP session from another SMF of the set
* `anReleasedTheSession`: the 5G-AN released the resources of the PDU session because of the Error Indication
* `anMovedTheFlows`: the 5G-AN decided to move the QoS flows of the failed tunnel to the other tunnel
* `anAllocatedATunnel`: the 5G-AN allocated a new N3 DL F-TEID
* `anMessageAtAmf`: the AMF received a Modify Indication or a Notify of the 5G-AN for the PDU session
* `modifyIndicationSent`: the 5G-AN sent a PDU Session Resource Modify Indication
* `downlinkDataNotified`: the UPF notified downlink data for the PDU session
* `ueRequestsService`: the UE requests the service
* `newAnTunnelReported`: the 5G-AN reported a new N3 DL F-TEID
* `flowsMovedReported`: the 5G-AN reported that it moved the QoS flows to the other tunnel
* `peerServiceReportedSuspended`: the NRF notified the NF that a service of a peer NF, which itself still works, is suspended
* `ownServiceFailed`: a service of the NF failed, and the NF itself still works
* `restartLostContexts`: contexts were lost in a restart of the NF or of one of its services
* `subscribedPeerSuspended`: an NF or NF service whose profile has subscribers was set to SUSPENDED
* `subscribedTimeUpdated`: a recoveryTime was updated in a profile that has subscribers
* `takenAsLost`: the NF considers that its contexts in the peer that restarted were lost
* `anotherInstanceTaken`: the node selected another instance in the place of the one that is not available
* `newInstanceLacksPrefix`: the new consumer service instance has no callback URI prefix
* `inconsistencyFound`: the UDR detected that temporary data may be lost, corrupted or inconsistent
* `identityGivenToUdr`: a UDR consumer gave its identity when it stored data in the UDR
* `noAffectedConsumerKnown`: no consumer affected had given its identity to the UDR
* `registersInUdmType`: the consumer is of a kind that registers in the UDM
* `subscribesDataType`: the consumer had subscribed in the UDM to changes of subscription data
* `isAusf`: the consumer is an AUSF
* `exposureSubscriber`: the consumer is an NEF that had subscribed to exposure events in the UDM
* `usesUdrDirectly`: the consumer uses the UDR directly, and is not the UDM
* `affectedProfileFound`: the data stored for a profile are affected, and their last synchronization is in the period of the notification
* `resetIdFromUdr`: the UDM received a Reset-ID from the UDR for data that it stored for a consumer
* `resetIdAtConsumer`: the NF received a Reset-ID, from the UDR or through the UDM
* `writesDataInUdr`: the NF creates or updates a resource in the UDR, directly or through the UDM
* `newSubscriptionIdReceived`: the NEF received a new subscription ID in the answer to its subscription
* `exposureToRestore`: the notification asked to restore Event Exposure subscriptions
* `exposureRestored`: Event Exposure subscriptions were restored by the NEF
* `eventsForAmfOrSmf`: some of the events are for the AMF or the SMF
* `exposureInfoMissing`: the UDR has nothing stored about them for this AMF or SMF
* `flaggedRegistration`: the UDM received a registration with udrRestartInd
* `timeNotReceived`: the request has no lastSynchronizationTime
* `receivedTimeIsNotOlder`: the time received is not older than the registration time stored in the UDR before
* `registrationWritten`: the UDM replaces or creates the profile in the UDR
* `flaggedOtherRequest`: the UDM received an Nudm_SDM_Subscribe, Nudm_UEAuthentication_ResultConfirmation or Nudm_EE_ModifySubscription request with udrRestartInd
* `flaggedRequestAtUdr`: the UDR received from the UDM the request that corresponds to such a one
* `restorationSupported`: the consumer supports the restoration of profiles
* `broadcastSetupAsked`: the NG-RAN received the request to set the broadcast MBS session up, after a restart or as a new NG-RAN
* `amfNoticeReceived`: the MB-SMF received a notification of the AMF about an NG-RAN or about the AMF that serves the broadcast MBS session
* `mbSmfRequestAtAmf`: the AMF received a request of the MB-SMF for the MBS session
* `distributionMessageReceived`: the MB-SMF received a Distribution Release Request or Distribution Setup Request after the failure of the N3mb path
* `distributionAnswerAtAmf`: the AMF received the answer of the MB-SMF to it
* `ranUserPlaneFailed`: the NG-RAN finds that its user plane failed
* `noTunnelToGive`: the NG-RAN cannot allocate a new DL F-TEID
* `ranAllocatedTunnel`: the NG-RAN allocated a new DL F-TEID
* `affectedUesDerived`: the SMF worked out which UEs joined the MBS sessions affected
* `ranErrorIndicationReceived`: a GTP-U Error Indication came from the NG-RAN for its DL F-TEID
* `ranFailureReported`: the UPF, or the MB-UPF, reported the failure of the NG-RAN of a multicast MBS session
* `tunnelAlreadyRemoved`: the NG-RAN restarted, and the UPF or MB-UPF has already removed the DL F-TEID by itself as 5.5 says
* `amfRestoresBroadcast`: the broadcast MBS session is restored by the AMF, with the procedure of 8.3.2.2
* `broadcastContainerReceived`: the AMF received an N2 MBS SM container when the broadcast MBS session was established or updated
* `ranTunnelReceived`: the MB-SMF received a DL F-TEID of an NG-RAN for the broadcast MBS session
* `broadcastCreated`: the broadcast MBS session was created in the NG-RAN
* `containerFromRan`: the AMF received an N2 MBS SM container of the NG-RAN
* `requestForRans`: the AMF received an N2 container of the MB-SMF for NG-RAN nodes
* `repairsPath`: the N3mb path that failed is repaired with the procedure of 8.5 or of 8.6
* `ransNamed`: the request for a multicast MBS session has a list of NG-RAN nodes
* `noRansNamed`: the request for a multicast MBS session has no such list, and the AMF stored some of these nodes
* `multicastRequestAtAmf`: the AMF received a request to activate, deactivate or update a multicast MBS session
* `alternativeAmfChosen`: the MB-SMF selected another AMF for the broadcast MBS session
* `servingAmfChanged`: another AMF of the set serves the broadcast MBS session now
* `locationDependent`: the MBS session depends on the location
* `sharedDeliverySetUp`: NG-RAN nodes established the shared delivery of the multicast MBS session by an AMF
* `listIsGiven`: the MB-SMF gives a list of NG-RAN nodes in its request
* `requestMetFailedAmf`: the MB-SMF sent its request to an AMF and found that this one is no longer available
* `releaseOfDistribution`: the MB-SMF received a Distribution Release Request after the failure of the N3mb path
From: 23.527 4, 23.527 5, 23.527 6, 23.527 7, 23.527 8, 23.527 9 -/
inductive RestoringCase where
  | peerOverPfcp
  | ownFailure
  | justRestarted
  | fteidsAllocatedByUpf
  | ueAddressesAllocatedByUpf
  | fteidsAllocatedBySmf
  | pduMatchesNoPdr
  | silentPeriodAfterRestart
  | associationIsBack
  | proactiveSupported
  | reactiveSupported
  | restoringPfcpSessions
  | reestablishingASession
  | restorationAsked
  | oldResourceAvailable
  | oldResourceGone
  | intermediateUpfRestarted
  | gpduOfWildcardTunnel
  | activeSessionFound
  | noActiveSession
  | sessionCheckDone
  | errorIndicationFromTheSmf
  | smfEntityRestarted
  | smfOfSetRestarted
  | setProceduresUsed
  | setProceduresNotUsed
  | reestablishingAssociation
  | associationExistedForNodeId
  | retentionAsked
  | sessionMovedElsewhere
  | smfSilentForTheTime
  | toldToMoveSessions
  | sessionIsExcluded
  | sessionTakesPart
  | noSmfOfTheSetResponds
  | establishingPfcpSession
  | modifyingPfcpSession
  | belongsToSmfSet
  | smfOfTheSetFailed
  | reportRequestReceived
  | movingSessionToAlternative
  | nothingToReport
  | payloadForTheOldSmf
  | n4uTunnelReceived
  | pathToUpfDown
  | pathToSmfDown
  | partialFailureSupported
  | resourcesFailed
  | givingFqCsid
  | fqCsidReceived
  | partialFailureFound
  | peerKnownToSupport
  | peerNotKnownToSupport
  | setDeletionReceived
  | groupFailure
  | userPlaneTunnels
  | unicastOverN3mb
  | noUnicastOverN3mb
  | errorIndicationReceived
  | errorOf5gAn
  | connectionSeenActive
  | connectionSeenInactive
  | splitSession
  | sessionNotSplit
  | modifyForFailedTunnel
  | releaseCommandToTransfer
  | modifyRequestToTransfer
  | ueConnected
  | ueIdle
  | modifyWithFailureReceived
  | anReleasedTheTunnel
  | errorAtAnFromUpf
  | errorAtAnDirectForwarding
  | errorAtAnIndirectForwarding
  | anToldOfTheError
  | relatedUpfIsPsa
  | relatedUpfIsOwnIntermediate
  | relatedUpfIsForeign
  | errorReportOfUpf
  | sourceUpfOfAnotherSmf
  | connectivityCannotBeRestored
  | pathFailed
  | pathRecovered
  | pathFailureReported
  | pathTowardsAn
  | pathNotTowardsAn
  | keptForAWhile
  | durationIsOver
  | pathStillDown
  | keptTowardsAn
  | tellingTheMaster
  | decidedToDeleteContexts
  | restartOfPeerSeen
  | cpSupportsRestartReporting
  | cpWithoutRestartReporting
  | peerIs5gAn
  | restartReportReceived
  | restoringContexts
  | peerReportedSuspended
  | cannotReachPeer
  | canReachPeer
  | restartLosesContexts
  | contextsBoundToEntity
  | entityRestarted
  | entityTimeRegistered
  | newerRecoveryTimeKnown
  | producerDetectionUsed
  | consumerDetectionUsed
  | creationAccepted
  | noBindingReceived
  | stampReceivedWithBinding
  | contextsWereLost
  | creatingAResource
  | callbackBindingGiven
  | consumerIdReceived
  | callbackBindingReceived
  | otherServiceBindingReceived
  | consumerRestarted
  | storedStampOlder
  | otherConsumerTookOver
  | newConsumerSeen
  | consumerInASet
  | indirectBetweenPlmns
  | reselectionDelegated
  | reselectionNeeded
  | targetScpKnown
  | bindingAvailable
  | noBindingAvailable
  | instanceUnavailable
  | storageSharedInNf
  | noSharedStorage
  | sameMajorVersion
  | otherMajorVersion
  | inASet
  | notInASet
  | tookOverTheRequest
  | indirectCommunication
  | targetNotReachable
  | anotherTargetExists
  | consumerUnavailable
  | otherEndpointConfigured
  | consumerSetOrBackup
  | sendingToNewConsumer
  | oldPrefixInUri
  | newInstanceHasPrefix
  | udrRestarted
  | notificationPolicy
  | migratingSubscribers
  | sendingNotification
  | toAnotherPlmn
  | restorationNotified
  | severalIdentifiers
  | timeInNotification
  | timeLimitGiven
  | resynchronizing
  | registeringInUdm
  | callbackGiven
  | callbackRegistered
  | synchronizedInTheWindow
  | synchronizedOutsideTheWindow
  | storingTemporaryData
  | amfAndExposureDataAffected
  | ownDataNotSurelyNewest
  | ownDataSurelyNewest
  | synchronizationTimeReceived
  | restoringExposure
  | restorationForOneUe
  | receivedTimeIsOlder
  | newGroupForSubscribers
  | dataAlreadyRecovered
  | switchAndResynchronization
  | rediscoveryIndicated
  | udmGroupChanged
  | ausfReallocated
  | ausfRediscoveryIndicated
  | primaryAuthenticationNeeded
  | fewUesMoved
  | amfResynchronizesUe
  | amfSaidItResynchronizes
  | resynchronizationExpected
  | establishingOrUpdating
  | peerReselectionSupported
  | peerReselectionNotSupported
  | otherInstanceCanTakeOver
  | noInstanceCanTakeOver
  | messageToAmf
  | contextUpdateToNewAmf
  | vSmfFailed
  | hSmfFailed
  | hSmfHasPsetr
  | hSmfLacksPsetr
  | vSmfHasDlset
  | vSmfLacksDlset
  | vSmfHasPsetr
  | vSmfLacksPsetr
  | hSmfHasDlset
  | hSmfLacksDlset
  | askedToDelete
  | pwsOperationFailed
  | ranRestarted
  | warningServiceOperational
  | ranMustReload
  | twoAmfsReachable
  | severalCbcs
  | restartIndicationToForward
  | restartIndicationAtCbc
  | firstIndication
  | duplicateIndication
  | warningsForTheCells
  | resendingWarnings
  | updateNeeded
  | ngSetupToRestartedAmf
  | amfOfTssFailed
  | ranOfTssFailed
  | toldRanFailedForGood
  | toldRanRestarted
  | tsctsfFailed
  | noOtherTsctsf
  | otherTsctsf
  | tsctsfDoesNotAnswer
  | mbsRestoredAfterRestart
  | mbAssociationIsBack
  | mbsMulticastTransport
  | mbsUnicastTransport
  | ingressMulticast
  | ingressUnicast
  | multicastOverN3mb
  | multicastOverN19mb
  | multicastSession
  | broadcastSession
  | restorationRefused
  | mbUpfFailedForGood
  | restoringAtAnotherMbUpf
  | newMbUpfInUse
  | newAddressAtAmf
  | newAddressAtRan
  | newAddressAtSmf
  | newAddressAtUpf
  | newIngressAtSource
  | broadcastInFailedRan
  | ranJoinsService
  | ranFailedForGood
  | sharedUserPlane
  | mbSmfHandlesSharedTunnels
  | tunnelOfOtherRans
  | tunnelOfThisRanOnly
  | ranEventNotified
  | mbSmfRestoresBroadcast
  | newRanTunnelReceived
  | toldByMbUpf
  | amfOfBroadcastFailed
  | noAmfCameForward
  | anAmfCameForward
  | noNgapAsked
  | toldByAmf
  | ranFailureSeenByEcho
  | activeInFailedRan
  | newDistributionSetup
  | oldTunnelStillThere
  | sessionToActivateOrUpdate
  | amfOfSetFailed
  | ranFoundFailed
  | sendingMbsTransfer
  | ranReturnedFailure
  | ranNotReachableByAmf
  | n3mbPathFailureReported
  | pathRestorationSupported
  | pathFailureIndicated
  | mocnSharing
  | allocatingGroupId
  | newPfcpSession
  | newMbsSession
  | takesTheSessionOver
  | anReleasedTheSession
  | anMovedTheFlows
  | anAllocatedATunnel
  | anMessageAtAmf
  | modifyIndicationSent
  | downlinkDataNotified
  | ueRequestsService
  | newAnTunnelReported
  | flowsMovedReported
  | peerServiceReportedSuspended
  | ownServiceFailed
  | restartLostContexts
  | subscribedPeerSuspended
  | subscribedTimeUpdated
  | takenAsLost
  | anotherInstanceTaken
  | newInstanceLacksPrefix
  | inconsistencyFound
  | identityGivenToUdr
  | noAffectedConsumerKnown
  | registersInUdmType
  | subscribesDataType
  | isAusf
  | exposureSubscriber
  | usesUdrDirectly
  | affectedProfileFound
  | resetIdFromUdr
  | resetIdAtConsumer
  | writesDataInUdr
  | newSubscriptionIdReceived
  | exposureToRestore
  | exposureRestored
  | eventsForAmfOrSmf
  | exposureInfoMissing
  | flaggedRegistration
  | timeNotReceived
  | receivedTimeIsNotOlder
  | registrationWritten
  | flaggedOtherRequest
  | flaggedRequestAtUdr
  | restorationSupported
  | broadcastSetupAsked
  | amfNoticeReceived
  | mbSmfRequestAtAmf
  | distributionMessageReceived
  | distributionAnswerAtAmf
  | ranUserPlaneFailed
  | noTunnelToGive
  | ranAllocatedTunnel
  | affectedUesDerived
  | ranErrorIndicationReceived
  | ranFailureReported
  | tunnelAlreadyRemoved
  | amfRestoresBroadcast
  | broadcastContainerReceived
  | ranTunnelReceived
  | broadcastCreated
  | containerFromRan
  | requestForRans
  | repairsPath
  | ransNamed
  | noRansNamed
  | multicastRequestAtAmf
  | alternativeAmfChosen
  | servingAmfChanged
  | locationDependent
  | sharedDeliverySetUp
  | listIsGiven
  | requestMetFailedAmf
  | releaseOfDistribution
deriving DecidableEq

def RestoringCase.all : List RestoringCase := [.peerOverPfcp, .ownFailure, .justRestarted, .fteidsAllocatedByUpf, .ueAddressesAllocatedByUpf, .fteidsAllocatedBySmf, .pduMatchesNoPdr, .silentPeriodAfterRestart, .associationIsBack, .proactiveSupported, .reactiveSupported, .restoringPfcpSessions, .reestablishingASession, .restorationAsked, .oldResourceAvailable, .oldResourceGone, .intermediateUpfRestarted, .gpduOfWildcardTunnel, .activeSessionFound, .noActiveSession, .sessionCheckDone, .errorIndicationFromTheSmf, .smfEntityRestarted, .smfOfSetRestarted, .setProceduresUsed, .setProceduresNotUsed, .reestablishingAssociation, .associationExistedForNodeId, .retentionAsked, .sessionMovedElsewhere, .smfSilentForTheTime, .toldToMoveSessions, .sessionIsExcluded, .sessionTakesPart, .noSmfOfTheSetResponds, .establishingPfcpSession, .modifyingPfcpSession, .belongsToSmfSet, .smfOfTheSetFailed, .reportRequestReceived, .movingSessionToAlternative, .nothingToReport, .payloadForTheOldSmf, .n4uTunnelReceived, .pathToUpfDown, .pathToSmfDown, .partialFailureSupported, .resourcesFailed, .givingFqCsid, .fqCsidReceived, .partialFailureFound, .peerKnownToSupport, .peerNotKnownToSupport, .setDeletionReceived, .groupFailure, .userPlaneTunnels, .unicastOverN3mb, .noUnicastOverN3mb, .errorIndicationReceived, .errorOf5gAn, .connectionSeenActive, .connectionSeenInactive, .splitSession, .sessionNotSplit, .modifyForFailedTunnel, .releaseCommandToTransfer, .modifyRequestToTransfer, .ueConnected, .ueIdle, .modifyWithFailureReceived, .anReleasedTheTunnel, .errorAtAnFromUpf, .errorAtAnDirectForwarding, .errorAtAnIndirectForwarding, .anToldOfTheError, .relatedUpfIsPsa, .relatedUpfIsOwnIntermediate, .relatedUpfIsForeign, .errorReportOfUpf, .sourceUpfOfAnotherSmf, .connectivityCannotBeRestored, .pathFailed, .pathRecovered, .pathFailureReported, .pathTowardsAn, .pathNotTowardsAn, .keptForAWhile, .durationIsOver, .pathStillDown, .keptTowardsAn, .tellingTheMaster, .decidedToDeleteContexts, .restartOfPeerSeen, .cpSupportsRestartReporting, .cpWithoutRestartReporting, .peerIs5gAn, .restartReportReceived, .restoringContexts, .peerReportedSuspended, .cannotReachPeer, .canReachPeer, .restartLosesContexts, .contextsBoundToEntity, .entityRestarted, .entityTimeRegistered, .newerRecoveryTimeKnown, .producerDetectionUsed, .consumerDetectionUsed, .creationAccepted, .noBindingReceived, .stampReceivedWithBinding, .contextsWereLost, .creatingAResource, .callbackBindingGiven, .consumerIdReceived, .callbackBindingReceived, .otherServiceBindingReceived, .consumerRestarted, .storedStampOlder, .otherConsumerTookOver, .newConsumerSeen, .consumerInASet, .indirectBetweenPlmns, .reselectionDelegated, .reselectionNeeded, .targetScpKnown, .bindingAvailable, .noBindingAvailable, .instanceUnavailable, .storageSharedInNf, .noSharedStorage, .sameMajorVersion, .otherMajorVersion, .inASet, .notInASet, .tookOverTheRequest, .indirectCommunication, .targetNotReachable, .anotherTargetExists, .consumerUnavailable, .otherEndpointConfigured, .consumerSetOrBackup, .sendingToNewConsumer, .oldPrefixInUri, .newInstanceHasPrefix, .udrRestarted, .notificationPolicy, .migratingSubscribers, .sendingNotification, .toAnotherPlmn, .restorationNotified, .severalIdentifiers, .timeInNotification, .timeLimitGiven, .resynchronizing, .registeringInUdm, .callbackGiven, .callbackRegistered, .synchronizedInTheWindow, .synchronizedOutsideTheWindow, .storingTemporaryData, .amfAndExposureDataAffected, .ownDataNotSurelyNewest, .ownDataSurelyNewest, .synchronizationTimeReceived, .restoringExposure, .restorationForOneUe, .receivedTimeIsOlder, .newGroupForSubscribers, .dataAlreadyRecovered, .switchAndResynchronization, .rediscoveryIndicated, .udmGroupChanged, .ausfReallocated, .ausfRediscoveryIndicated, .primaryAuthenticationNeeded, .fewUesMoved, .amfResynchronizesUe, .amfSaidItResynchronizes, .resynchronizationExpected, .establishingOrUpdating, .peerReselectionSupported, .peerReselectionNotSupported, .otherInstanceCanTakeOver, .noInstanceCanTakeOver, .messageToAmf, .contextUpdateToNewAmf, .vSmfFailed, .hSmfFailed, .hSmfHasPsetr, .hSmfLacksPsetr, .vSmfHasDlset, .vSmfLacksDlset, .vSmfHasPsetr, .vSmfLacksPsetr, .hSmfHasDlset, .hSmfLacksDlset, .askedToDelete, .pwsOperationFailed, .ranRestarted, .warningServiceOperational, .ranMustReload, .twoAmfsReachable, .severalCbcs, .restartIndicationToForward, .restartIndicationAtCbc, .firstIndication, .duplicateIndication, .warningsForTheCells, .resendingWarnings, .updateNeeded, .ngSetupToRestartedAmf, .amfOfTssFailed, .ranOfTssFailed, .toldRanFailedForGood, .toldRanRestarted, .tsctsfFailed, .noOtherTsctsf, .otherTsctsf, .tsctsfDoesNotAnswer, .mbsRestoredAfterRestart, .mbAssociationIsBack, .mbsMulticastTransport, .mbsUnicastTransport, .ingressMulticast, .ingressUnicast, .multicastOverN3mb, .multicastOverN19mb, .multicastSession, .broadcastSession, .restorationRefused, .mbUpfFailedForGood, .restoringAtAnotherMbUpf, .newMbUpfInUse, .newAddressAtAmf, .newAddressAtRan, .newAddressAtSmf, .newAddressAtUpf, .newIngressAtSource, .broadcastInFailedRan, .ranJoinsService, .ranFailedForGood, .sharedUserPlane, .mbSmfHandlesSharedTunnels, .tunnelOfOtherRans, .tunnelOfThisRanOnly, .ranEventNotified, .mbSmfRestoresBroadcast, .newRanTunnelReceived, .toldByMbUpf, .amfOfBroadcastFailed, .noAmfCameForward, .anAmfCameForward, .noNgapAsked, .toldByAmf, .ranFailureSeenByEcho, .activeInFailedRan, .newDistributionSetup, .oldTunnelStillThere, .sessionToActivateOrUpdate, .amfOfSetFailed, .ranFoundFailed, .sendingMbsTransfer, .ranReturnedFailure, .ranNotReachableByAmf, .n3mbPathFailureReported, .pathRestorationSupported, .pathFailureIndicated, .mocnSharing, .allocatingGroupId, .newPfcpSession, .newMbsSession, .takesTheSessionOver, .anReleasedTheSession, .anMovedTheFlows, .anAllocatedATunnel, .anMessageAtAmf, .modifyIndicationSent, .downlinkDataNotified, .ueRequestsService, .newAnTunnelReported, .flowsMovedReported, .peerServiceReportedSuspended, .ownServiceFailed, .restartLostContexts, .subscribedPeerSuspended, .subscribedTimeUpdated, .takenAsLost, .anotherInstanceTaken, .newInstanceLacksPrefix, .inconsistencyFound, .identityGivenToUdr, .noAffectedConsumerKnown, .registersInUdmType, .subscribesDataType, .isAusf, .exposureSubscriber, .usesUdrDirectly, .affectedProfileFound, .resetIdFromUdr, .resetIdAtConsumer, .writesDataInUdr, .newSubscriptionIdReceived, .exposureToRestore, .exposureRestored, .eventsForAmfOrSmf, .exposureInfoMissing, .flaggedRegistration, .timeNotReceived, .receivedTimeIsNotOlder, .registrationWritten, .flaggedOtherRequest, .flaggedRequestAtUdr, .restorationSupported, .broadcastSetupAsked, .amfNoticeReceived, .mbSmfRequestAtAmf, .distributionMessageReceived, .distributionAnswerAtAmf, .ranUserPlaneFailed, .noTunnelToGive, .ranAllocatedTunnel, .affectedUesDerived, .ranErrorIndicationReceived, .ranFailureReported, .tunnelAlreadyRemoved, .amfRestoresBroadcast, .broadcastContainerReceived, .ranTunnelReceived, .broadcastCreated, .containerFromRan, .requestForRans, .repairsPath, .ransNamed, .noRansNamed, .multicastRequestAtAmf, .alternativeAmfChosen, .servingAmfChanged, .locationDependent, .sharedDeliverySetUp, .listIsGiven, .requestMetFailedAmf, .releaseOfDistribution]
instance : Packs RestoringCase := packsInTwo RestoringCase.all .peerOverPfcp

/-- What a node sends, records or chooses in the restoration after a failure or a restart, when the clause says which values it has (23.527).
* `smfErrorIndication`: the GTP-U Error Indication that the SMF makes for a G-PDU without an active session
* `passedErrorIndication`: the GTP-U Error Indication that the Intermediate UPF forwards for the SMF
* `wildcardRule`: the wildcarded PDR with which the SMF has the Intermediate UPF send it the unmatched G-PDUs
* `restorationAnswer`: the response to a PFCP Session Establishment Request that restores a session
* `takeoverAnswer`: the PFCP Session Report Response of the SMF that takes the PFCP session over
* `heartbeat`: a PFCP Heartbeat Request or Response
* `setDeletion`: the PFCP Session Set Deletion Request after a partial failure
* `fqCsid`: an FQ-CSID that the node assigns
* `groupId`: the Group Id that the SMF allocates
* `anModifyRequest`: the PDU Session Resource Modify Request Transfer with a User Plane Failure Indication
* `anModifyResponse`: the PDU Session Resource Modify Response Transfer that answers it
* `farAfterRepair`: the DL FAR that the SMF gives the UPF after the answer of the 5G-AN
* `farOfKeptSession`: the FAR that the SMF changes for a PFCP session that it keeps while the path to the 5G-AN is down
* `restartReport`: the PFCP Node Report Request about the restart of a peer GTP-U entity
* `farOfRestartedPeer`: a FAR of the UPF that sent to the 5G-AN that restarted
* `suspensionUpdate`: the update of the NF profile in the NRF after the failure of a service
* `recoveryUpdate`: the update of the NF profile in the NRF after a restart
* `statusNotice`: the notification of the NRF about a change of status
* `recoveryNotice`: the notification of the NRF about a new recoveryTime
* `creationAnswer`: the response of the producer that accepts to create a resource
* `producerBinding`: what the consumer records of the producer with the resource created
* `creationRequest`: the request of the consumer to create a resource
* `restartedRequest`: a request of the consumer after its restart
* `consumerBinding`: what the producer records of the consumer with the resource created
* `movedRequest`: a request, notification or callback that goes to another instance than before
* `notificationUri`: the notification URI for another consumer service instance
* `betweenScps`: the request that the SCP of the source PLMN forwards to the target PLMN
* `restorationNotice`: the notification to restore data that goes to a consumer
* `nrfProfile`: the profile that a UDR or UDM consumer registers in the NRF
* `consumerRecord`: what the UDR or the UDM stores of a consumer to notify it later
* `answerWithResetId`: the response of the UDM to the consumer for which it stored data in the UDR
* `synchronizedProfile`: the profile that the NF keeps for the data that it has in the UDR
* `ausfConfirmation`: the Nudm_UEAuthentication_ResultConfirmation request of the resynchronization
* `nefSubscription`: the Event Exposure subscription that the NEF stores
* `exposureRequest`: the Event Exposure subscription request of the UDM to the AMF or SMF in a restoration
* `registrationRecord`: the registration that the UDM writes in the UDR
* `ausfNotice`: the data restoration notification for UEs moved to another AUSF
* `pwsRestart`: the PWS Restart Indication
* `reloadedWarning`: the warning message that the CBC sends again
* `tssNotice`: the Namf_NonUeN2InfoNotify about an NG-RAN that failed
* `tssStop`: the NGAP Timing Synchronization Status Request that stops the reporting for a TSCTSF that failed
* `mbsRestoration`: the PFCP Session Establishment Request that restores the session of an MBS session
* `newMbUpfSession`: the PFCP Session Establishment Request for another MB-UPF
* `newAddressForAmf`: the request that gives the AMF the new N3mb address
* `newAddressForSmf`: the notification that gives the SMF the new N19mb address
* `newAddressForSource`: the notification that gives the AF, NEF or MBSF the new ingress tunnel address
* `newAddressForRan`: the message with which the AMF passes the new N3mb address to the NG-RAN
* `newAddressForUpf`: the message with which the SMF passes the new N19mb address to the UPF
* `amfBroadcastRecord`: what the AMF stores of the broadcast MBS session
* `ranTunnelRecord`: what the MB-SMF stores of an NG-RAN of the broadcast MBS session
* `contextCreated`: the Namf_MBSBroadcast_ContextCreate Response of the AMF
* `n2ToRan`: the N2 message for the MBS session that the AMF sends to NG-RAN nodes
* `ranSetupAnswer`: the response of the NG-RAN to the setup of the broadcast MBS session
* `containerToMbSmf`: the message with which the AMF passes the N2 container of the NG-RAN to the MB-SMF
* `tunnelSwitch`: the modification of the PFCP session in the MB-UPF for a new DL F-TEID in place of another
* `tunnelProvision`: the modification of the PFCP session in the MB-UPF that adds the new DL F-TEID
* `tunnelRemoval`: the modification of the PFCP session in the MB-UPF that takes a DL F-TEID away
* `individualRemoval`: the modification of the PFCP sessions in the UPF after the failure of an NG-RAN with individual delivery
* `ranEventNotice`: the Namf_MBSBroadcast_ContextStatusNotify about an NG-RAN
* `mbSmfRequest`: the request of the MB-SMF to the AMF for an MBS session to restore or repair
* `alternativeAmf`: the choice of another AMF for the broadcast MBS session
* `laterSignalling`: the later messages of the MB-SMF for the broadcast MBS session
* `deliveryRecord`: what the MB-SMF stores for an AMF of the shared delivery
* `multicastRequest`: the Namf_MBSCommunication_N2MessageTransfer Request of the MB-SMF
* `failureNotice`: the Namf_MBSCommunication_Notify of the AMF about a failure
* `distributionSetup`: the Distribution Setup Request of the NG-RAN after the failure of the N3mb path
From: 23.527 4, 23.527 5, 23.527 6, 23.527 7, 23.527 8, 23.527 9 -/
inductive RestoringMessage where
  | smfErrorIndication
  | passedErrorIndication
  | wildcardRule
  | restorationAnswer
  | takeoverAnswer
  | heartbeat
  | setDeletion
  | fqCsid
  | groupId
  | anModifyRequest
  | anModifyResponse
  | farAfterRepair
  | farOfKeptSession
  | restartReport
  | farOfRestartedPeer
  | suspensionUpdate
  | recoveryUpdate
  | statusNotice
  | recoveryNotice
  | creationAnswer
  | producerBinding
  | creationRequest
  | restartedRequest
  | consumerBinding
  | movedRequest
  | notificationUri
  | betweenScps
  | restorationNotice
  | nrfProfile
  | consumerRecord
  | answerWithResetId
  | synchronizedProfile
  | ausfConfirmation
  | nefSubscription
  | exposureRequest
  | registrationRecord
  | ausfNotice
  | pwsRestart
  | reloadedWarning
  | tssNotice
  | tssStop
  | mbsRestoration
  | newMbUpfSession
  | newAddressForAmf
  | newAddressForSmf
  | newAddressForSource
  | newAddressForRan
  | newAddressForUpf
  | amfBroadcastRecord
  | ranTunnelRecord
  | contextCreated
  | n2ToRan
  | ranSetupAnswer
  | containerToMbSmf
  | tunnelSwitch
  | tunnelProvision
  | tunnelRemoval
  | individualRemoval
  | ranEventNotice
  | mbSmfRequest
  | alternativeAmf
  | laterSignalling
  | deliveryRecord
  | multicastRequest
  | failureNotice
  | distributionSetup
deriving DecidableEq

def RestoringMessage.all : List RestoringMessage := [.smfErrorIndication, .passedErrorIndication, .wildcardRule, .restorationAnswer, .takeoverAnswer, .heartbeat, .setDeletion, .fqCsid, .groupId, .anModifyRequest, .anModifyResponse, .farAfterRepair, .farOfKeptSession, .restartReport, .farOfRestartedPeer, .suspensionUpdate, .recoveryUpdate, .statusNotice, .recoveryNotice, .creationAnswer, .producerBinding, .creationRequest, .restartedRequest, .consumerBinding, .movedRequest, .notificationUri, .betweenScps, .restorationNotice, .nrfProfile, .consumerRecord, .answerWithResetId, .synchronizedProfile, .ausfConfirmation, .nefSubscription, .exposureRequest, .registrationRecord, .ausfNotice, .pwsRestart, .reloadedWarning, .tssNotice, .tssStop, .mbsRestoration, .newMbUpfSession, .newAddressForAmf, .newAddressForSmf, .newAddressForSource, .newAddressForRan, .newAddressForUpf, .amfBroadcastRecord, .ranTunnelRecord, .contextCreated, .n2ToRan, .ranSetupAnswer, .containerToMbSmf, .tunnelSwitch, .tunnelProvision, .tunnelRemoval, .individualRemoval, .ranEventNotice, .mbSmfRequest, .alternativeAmf, .laterSignalling, .deliveryRecord, .multicastRequest, .failureNotice, .distributionSetup]
instance : Packs RestoringMessage := packsInTwo RestoringMessage.all .smfErrorIndication

/-- A value that a node writes, or that it had to go by, in the restoration after a failure or a restart (23.527). One that ends in `Mark` is only there or not.
* `recipient`: the node or the address to which the message goes
* `targetAddress`: the destination address of the packet
* `sourceOfGpdu`: the source IP address of the G-PDU received
* `intermediateUpf`: the Intermediate UPF from which the G-PDU came
* `wholeMessage`: the message as a whole
* `messageReceived`: the message as it was received
* `ownEndpoint`: the F-TEID at which the node wants to receive the packets
* `endpointsInUse`: the F-TEIDs that the node uses for something else
* `resourceGiven`: the F-TEID, UE IP address, LL SSM address or ingress tunnel address given to the session
* `resourceAsked`: the one that the request asks for
* `cause`: the value of the PFCP Cause
* `fseidAddress`: the IP address in the CP F-SEID
* `ownAddress`: the IP address of the PFCP entity that answers
* `startTime`: the Recovery Time Stamp
* `ownStartTime`: the Recovery Time Stamp of the node itself
* `startTimeBefore`: the Recovery Time Stamp that the node gave before its restart
* `csids`: the CSIDs in the message
* `failedCsids`: the CSIDs of the node that correspond to the components that failed
* `nodeIdentifier`: the node identifier in the FQ-CSID
* `otherNodeIdentifiers`: the node identifiers of all other nodes, in the EPS and 5GS networks
* `groupIdValue`: the Group Id
* `otherGroupIds`: the Group Ids allocated elsewhere for other groups
* `errorIndicationMark`: the statement that the UPF received a GTP-U Error Indication
* `pathFailureMark`: the statement that a user plane path failed
* `failedTunnel`: the N3 DL F-TEID in the User Plane Failure Indication
* `tunnelOfTheReport`: the F-TEID of the 5G-AN in the Error Indication Report
* `tunnelOfThePath`: the N3 DL F-TEID of the PDU session at the address of the 5G-AN that the path does not reach
* `dlTunnel`: the DL F-TEID in the message
* `tunnelAllocated`: the DL F-TEID that the node allocated
* `flowsMovedMark`: the statement that the QoS flows are moved, in the User Plane Failure Indication Report
* `tunnelReleasedMark`: the statement that the tunnel and its QoS flows are released, in the User Plane Failure Indication Report
* `newTunnelMark`: the statement that there is a new transport address, in the User Plane Failure Indication Report
* `tunnelOfTheFar`: the F-TEID to which the FAR sends
* `newAnTunnel`: the new N3 DL F-TEID that the 5G-AN reported
* `applyAction`: the flags set in the Apply Action, by their bit: 1 DROP, 2 FORW, 3 BUFF, 4 NOCP
* `farOfTheFlows`: the DL FAR with which the QoS flows are associated
* `farOfTheOtherTunnel`: the DL FAR that sends to the other tunnel
* `remotePeer`: the Remote GTP-U Peer
* `restartedPeer`: the GTP-U entity that restarted
* `suspendedOne`: the NF or NF service whose status is SUSPENDED in the message
* `failedOne`: the NF or NF service that failed
* `recoveryTime`: the recoveryTime or recovery timestamp of the NF or NF service
* `restartTime`: the time of the last restart of the NF or NF service
* `entityRecoveryTime`: the recoveryTime of the NF service set, NF instance or NF set
* `entityRestartTime`: the time of the last restart of this set or instance
* `updatedTime`: the recoveryTime that was updated in the profile
* `serviceInstanceId`: the ID of the NF service instance
* `ownInstanceId`: the ID of the service instance of the producer
* `boundTo`: the entity with which the resource is associated
* `bindingEntity`: the binding entity of the highest resiliency level that the message received names
* `timeReceived`: the recovery timestamp received
* `instanceReceived`: the ID of the service instance received
* `consumerId`: the Consumer Id
* `ownConsumerId`: the Consumer Id that the consumer uses for the service
* `otherConsumerIds`: the Consumer Ids of all other consumers
* `consumerIdGiven`: the Consumer Id received
* `newInstanceAddress`: the address of the instance newly selected
* `uriPrefix`: the callback URI prefix in the notification URI
* `newPrefix`: the callback URI prefix of the new instance
* `targetScp`: the address of the SCP of the target PLMN in the request
* `knownTargetScp`: the address of this SCP that the source PLMN has
* `callbackOfConsumer`: the dataRestorationCallbackUri of the consumer
* `callbackUri`: the dataRestorationCallbackUri
* `callbackReceived`: the dataRestorationCallbackUri received from the consumer
* `consumerIdentity`: the identity of the consumer
* `identityReceived`: the identity received from the consumer
* `resetId`: the Reset-ID
* `resetIdReceived`: the Reset-ID received
* `synchronizationTime`: the lastSynchronizationTime
* `timeOfWriting`: the time when the data were created or last updated
* `storedSynchronizationTime`: the time of the last synchronization of the authentication that the AUSF stored
* `subscriptionId`: the ID of the subscription
* `subscriptionIdReceived`: the ID of the subscription received in the answer
* `udrRestartMark`: the flag udrRestartInd
* `registrationTime`: the registration time
* `currentTime`: the current time
* `userRanges`: the SUPI or GPSI ranges
* `movedUsers`: the SUPI or GPSI ranges of the users moved
* `plmnOfNotice`: the PLMN ID in the notification
* `plmnOfAusf`: the PLMN ID of the AUSF
* `ausfRediscoveryMark`: the AUSF rediscovery indication
* `ranIdentity`: the identity of the NG-RAN in the message
* `ownRanIdentity`: the identity of the NG-RAN that sends it
* `cells`: the identities of the cells in the message
* `restartedCells`: the identities of the cells that restarted
* `tais`: the TAIs in the message
* `taisOfTheCells`: the TAIs with which these cells are configured
* `emergencyAreas`: the Emergency Area IDs in the message
* `emergencyAreasOfTheCells`: the Emergency Area IDs with which these cells are configured
* `messageIdentifier`: the message identifier
* `firstMessageIdentifier`: the message identifier that the warning had
* `serialNumber`: the serial number
* `firstSerialNumber`: the serial number that the warning had
* `ranIdentityReceived`: the identity of the NG-RAN in the PWS Restart Indication
* `warningArea`: the cells in the warning area list
* `relevantCells`: the cells to reload that matter for the warning
* `failedRan`: the NG-RAN that failed
* `restartMark`: the statement that the NG-RAN restarted
* `noRestartMark`: the statement that the NG-RAN failed without restart
* `routingId`: the Routing ID
* `failedTsctsf`: the NF ID of the TSCTSF that failed
* `llSsm`: the LL SSM address
* `formerLlSsm`: the LL SSM address that the MBS session used before
* `newLlSsm`: the LL SSM address that the new MB-UPF allocated, or that was received
* `cTeid`: the C-TEID
* `formerCTeid`: the C-TEID that the MBS session used before
* `newCTeid`: the C-TEID that the new MB-UPF allocated, or that was received
* `ingressTunnel`: the N6mb or Nmb9 ingress tunnel address
* `formerIngressTunnel`: the ingress tunnel address that the MBS session used before
* `newIngressTunnel`: the ingress tunnel address that the new MB-UPF allocated
* `sourceToJoin`: the SSM address of the multicast tree to join
* `sourceGiven`: the SSM address that the AF, AS or MBSTF had given
* `endpoints`: the DL F-TEIDs to which the MB-UPF is to send
* `endpointsWaiting`: the DL F-TEIDs of all the N3mb and N19mb endpoints that expect the data
* `transportChangeMark`: the event MULT_TRANS_ADD_CHANGE
* `ingressChangeMark`: the event Ingress Tunnel Address Change
* `container`: the N2 MBS SM container
* `containerReceived`: the last N2 MBS SM container received
* `containerStored`: the last N2 MBS SM container that the AMF stored
* `ransAddressed`: the NG-RAN nodes to which the message goes
* `ranThatRestarted`: the NG-RAN that restarted
* `ransOfTheRequest`: the NG-RAN nodes that the request names
* `ransStored`: the NG-RAN nodes that the AMF stored for the shared delivery
* `ranId`: the NG-RAN IDs in the message or record
* `ranConcerned`: the NG-RAN from which the container or the tunnel came, or that the event or the failed path concerns
* `tunnelAdded`: the DL F-TEID to which the MB-UPF starts to send
* `tunnelReceived`: the DL F-TEID received from the NG-RAN
* `tunnelTakenAway`: the DL F-TEID to which the MB-UPF, or the UPF, stops to send
* `earlierTunnel`: the DL F-TEID that the NG-RAN used before
* `bufferingMark`: the instruction to buffer the data of the MBS session
* `mbsSessionId`: the MBS Session ID
* `mbsSession`: the MBS session concerned
* `newRanMark`: the statement that a new NG-RAN serves a TAI of the service area
* `serviceArea`: the MBS Service Area
* `areaOfTheSession`: the MBS service area of the session
* `noNgapMark`: noNgapSignallingInd set to true
* `areaSessionId`: the Area Session ID
* `areaSession`: the Area Session ID of the part of the MBS session concerned
* `amfSet`: the AMF set of the AMF chosen
* `formerAmfSet`: the AMF set of the AMF that failed
* `servingAmf`: the AMF that serves the broadcast MBS session now
* `ranList`: the list of NG-RAN node IDs
* `ransOfThatAmf`: the NG-RAN nodes that established shared delivery by the AMF concerned
* `notificationUriReceived`: the notification URI received in the request
From: 23.527 4, 23.527 5, 23.527 6, 23.527 7, 23.527 8, 23.527 9 -/
inductive RestoringItem where
  | recipient
  | targetAddress
  | sourceOfGpdu
  | intermediateUpf
  | wholeMessage
  | messageReceived
  | ownEndpoint
  | endpointsInUse
  | resourceGiven
  | resourceAsked
  | cause
  | fseidAddress
  | ownAddress
  | startTime
  | ownStartTime
  | startTimeBefore
  | csids
  | failedCsids
  | nodeIdentifier
  | otherNodeIdentifiers
  | groupIdValue
  | otherGroupIds
  | errorIndicationMark
  | pathFailureMark
  | failedTunnel
  | tunnelOfTheReport
  | tunnelOfThePath
  | dlTunnel
  | tunnelAllocated
  | flowsMovedMark
  | tunnelReleasedMark
  | newTunnelMark
  | tunnelOfTheFar
  | newAnTunnel
  | applyAction
  | farOfTheFlows
  | farOfTheOtherTunnel
  | remotePeer
  | restartedPeer
  | suspendedOne
  | failedOne
  | recoveryTime
  | restartTime
  | entityRecoveryTime
  | entityRestartTime
  | updatedTime
  | serviceInstanceId
  | ownInstanceId
  | boundTo
  | bindingEntity
  | timeReceived
  | instanceReceived
  | consumerId
  | ownConsumerId
  | otherConsumerIds
  | consumerIdGiven
  | newInstanceAddress
  | uriPrefix
  | newPrefix
  | targetScp
  | knownTargetScp
  | callbackOfConsumer
  | callbackUri
  | callbackReceived
  | consumerIdentity
  | identityReceived
  | resetId
  | resetIdReceived
  | synchronizationTime
  | timeOfWriting
  | storedSynchronizationTime
  | subscriptionId
  | subscriptionIdReceived
  | udrRestartMark
  | registrationTime
  | currentTime
  | userRanges
  | movedUsers
  | plmnOfNotice
  | plmnOfAusf
  | ausfRediscoveryMark
  | ranIdentity
  | ownRanIdentity
  | cells
  | restartedCells
  | tais
  | taisOfTheCells
  | emergencyAreas
  | emergencyAreasOfTheCells
  | messageIdentifier
  | firstMessageIdentifier
  | serialNumber
  | firstSerialNumber
  | ranIdentityReceived
  | warningArea
  | relevantCells
  | failedRan
  | restartMark
  | noRestartMark
  | routingId
  | failedTsctsf
  | llSsm
  | formerLlSsm
  | newLlSsm
  | cTeid
  | formerCTeid
  | newCTeid
  | ingressTunnel
  | formerIngressTunnel
  | newIngressTunnel
  | sourceToJoin
  | sourceGiven
  | endpoints
  | endpointsWaiting
  | transportChangeMark
  | ingressChangeMark
  | container
  | containerReceived
  | containerStored
  | ransAddressed
  | ranThatRestarted
  | ransOfTheRequest
  | ransStored
  | ranId
  | ranConcerned
  | tunnelAdded
  | tunnelReceived
  | tunnelTakenAway
  | earlierTunnel
  | bufferingMark
  | mbsSessionId
  | mbsSession
  | newRanMark
  | serviceArea
  | areaOfTheSession
  | noNgapMark
  | areaSessionId
  | areaSession
  | amfSet
  | formerAmfSet
  | servingAmf
  | ranList
  | ransOfThatAmf
  | notificationUriReceived
deriving DecidableEq

def RestoringItem.all : List RestoringItem := [.recipient, .targetAddress, .sourceOfGpdu, .intermediateUpf, .wholeMessage, .messageReceived, .ownEndpoint, .endpointsInUse, .resourceGiven, .resourceAsked, .cause, .fseidAddress, .ownAddress, .startTime, .ownStartTime, .startTimeBefore, .csids, .failedCsids, .nodeIdentifier, .otherNodeIdentifiers, .groupIdValue, .otherGroupIds, .errorIndicationMark, .pathFailureMark, .failedTunnel, .tunnelOfTheReport, .tunnelOfThePath, .dlTunnel, .tunnelAllocated, .flowsMovedMark, .tunnelReleasedMark, .newTunnelMark, .tunnelOfTheFar, .newAnTunnel, .applyAction, .farOfTheFlows, .farOfTheOtherTunnel, .remotePeer, .restartedPeer, .suspendedOne, .failedOne, .recoveryTime, .restartTime, .entityRecoveryTime, .entityRestartTime, .updatedTime, .serviceInstanceId, .ownInstanceId, .boundTo, .bindingEntity, .timeReceived, .instanceReceived, .consumerId, .ownConsumerId, .otherConsumerIds, .consumerIdGiven, .newInstanceAddress, .uriPrefix, .newPrefix, .targetScp, .knownTargetScp, .callbackOfConsumer, .callbackUri, .callbackReceived, .consumerIdentity, .identityReceived, .resetId, .resetIdReceived, .synchronizationTime, .timeOfWriting, .storedSynchronizationTime, .subscriptionId, .subscriptionIdReceived, .udrRestartMark, .registrationTime, .currentTime, .userRanges, .movedUsers, .plmnOfNotice, .plmnOfAusf, .ausfRediscoveryMark, .ranIdentity, .ownRanIdentity, .cells, .restartedCells, .tais, .taisOfTheCells, .emergencyAreas, .emergencyAreasOfTheCells, .messageIdentifier, .firstMessageIdentifier, .serialNumber, .firstSerialNumber, .ranIdentityReceived, .warningArea, .relevantCells, .failedRan, .restartMark, .noRestartMark, .routingId, .failedTsctsf, .llSsm, .formerLlSsm, .newLlSsm, .cTeid, .formerCTeid, .newCTeid, .ingressTunnel, .formerIngressTunnel, .newIngressTunnel, .sourceToJoin, .sourceGiven, .endpoints, .endpointsWaiting, .transportChangeMark, .ingressChangeMark, .container, .containerReceived, .containerStored, .ransAddressed, .ranThatRestarted, .ransOfTheRequest, .ransStored, .ranId, .ranConcerned, .tunnelAdded, .tunnelReceived, .tunnelTakenAway, .earlierTunnel, .bufferingMark, .mbsSessionId, .mbsSession, .newRanMark, .serviceArea, .areaOfTheSession, .noNgapMark, .areaSessionId, .areaSession, .amfSet, .formerAmfSet, .servingAmf, .ranList, .ransOfThatAmf, .notificationUriReceived]
instance : Packs RestoringItem := packsInTwo RestoringItem.all .recipient

/-- The words under which the values that a node writes are told. -/
def restoringPapers : String := "5G restoration procedures: values"
/-- The event in which `node` writes `m` while the circumstances `k` hold, with the values that it had to go by and those that it wrote. -/
def restoringWrites (n : Nat) (node : String) (m : RestoringMessage) (k : List RestoringCase) (g h : List (RestoringItem × List Nat)) (b : Bool) : Event := written restoringPapers n node m k g h b
/-- The writings of this vocabulary of one of `kinds`. -/
def restoringWritings (kinds : List RestoringMessage) (es : List Event) : List (Nat × Writing RestoringMessage RestoringItem RestoringCase kinds) := writings restoringPapers kinds es

/-- The words of the acts of this vocabulary. -/
def restoringWords : String := "5G restoration procedures"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def restoringSays (n : Nat) (node : String) (d : RestoringDeed) (k : List RestoringCase) (b : Bool) : Event := told restoringWords n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def restoringConducts (deeds : List RestoringDeed) (es : List Event) : List (Nat × Conduct RestoringDeed RestoringCase deeds) := conducts restoringWords deeds es

end FiveG.UserPlane
