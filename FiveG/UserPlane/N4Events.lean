import FiveG.UserPlane.Writing

/-! What the SMF and the UPF do in the procedures between them of 23.502 4.4: N4 sessions, reports, associations, PFD management and the pause of charging.

Every act of this vocabulary is told with `n4Says`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). The values that a node writes are told with `n4Writes` (`Writing.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What the SMF, the UPF or the H-SMF does in the N4 procedures (23.502 4.4).
* `reportsTrafficStart`: the UPF reports the start of the traffic to the SMF, with the rule ID of the PDR
* `reportsTrafficStop`: the UPF reports the stop of the traffic to the SMF, with the rule ID of the PDR
* `reportsFirstDownlinkOfFlow`: the UPF reports the first downlink packet to the SMF, with the QoS flow on which it came
* `reportsTheDscp`: the UPF also reports the DSCP of the packet
* `reportsInactivity`: the UPF reports the inactivity of the PDU session to the SMF
* `givesTscInformation`: the UPF gives the SMF the TSC management information
* `reportsDiscardedDownlink`: the UPF reports the discarded downlink traffic to the SMF, with the rule ID of the PDR
* `reportsBufferedDownlink`: the UPF reports the buffered downlink traffic to the SMF, with the rule ID of the PDR
* `reportsN6Parameters`: the UPF reports to the SMF the N6 traffic parameters of the QoS flow: the N6 jitter range of the DL periodicity, and the UL or DL periodicity when it applies
* `exchangesFeatures`: the SMF and the UPF tell each other in the association procedures what they support
* `supportsUpfInitiatedSetup`: the SMF and the UPF support an N4 association that the UPF sets up
* `initiatesSetupFromUpf`: the UPF starts the N4 Association Setup towards an SMF before the first N4 session
* `associatesWithoutFteidAllocation`: the SMF sets up an N4 association with a UPF
* `answersSetup`: the node answers with an N4 Association Setup Response
* `omitsTimeDomain`: the SMF leaves the Time domain number out of the request for the clock drift report
* `reportsDriftForAllDomains`: the UPF reports the clock drift for all the time domains to which it is connected
* `asksN6DelayInSetup`: the SMF asks the UPF in the N4 Association Setup to measure the N6 delay towards an endpoint in the DN
* `modifiesByUpdate`: the node modifies the N4 association with the N4 Association Update procedure
* `initiatesUpdate`: the node starts an N4 Association Update to update the supported features or available resources of the UP function
* `givesN6DelayInUpdate`: the SMF provides or updates in an N4 Association Update the assistance information for measuring the N6 delay
* `terminatesByRelease`: the node ends the N4 association with the N4 Association Release procedure
* `initiatesRelease`: the node starts the N4 Association Release
* `reportsByNodeReport`: the UPF reports the information with the N4 Report procedure
* `reportsN6DelayByNodeReport`: the UPF reports its N6 delay measurements with the N4 Report procedure
* `givesPfdsForNewRule`: the SMF gives the UPF the PFDs of the Application Identifier, retrieving them from the NEF (PFDF) when it has none cached
* `pausesCharging`: the SMF pauses the charging of the PDU session
* `stopsChargingCollection`: the SMF changes the Usage Reporting Rules of the PDU session in the UPF so that the usage collection for charging stops
* `limitsDownlinkRate`: the SMF asks the UPF to limit the rate of the downlink traffic sent to the downstream UPF or the AN
* `enablesPauseForVsmf`: the H-SMF tells the V-SMF, with the PDU Session Charging Pause Enabled indication in the Nsmf_PDUSession_Create Response, that the pause is enabled for the PDU session
* `stopsChargingOnStartPause`: the H-SMF stops all charging and usage monitoring of the PDU session
* `resumesCharging`: the H-SMF resumes the charging of the PDU session
* `triggersDataNotification`: the downlink packets lead to Data Notifications as 4.2.3.3 says
* `unpausesCharging`: the SMF or V-SMF takes the charging of the PDU session as no longer paused
* `establishesN4Session`: the SMF assigns a new N4 Session ID and sends the UPF an N4 session establishment request with the control information
* `modifiesN4Session`: the SMF sends the UPF an N4 session modification request with the update of the control information
* `releasesN4Session`: the SMF sends the UPF an N4 session release request
* `turnsToTheTrigger`: the SMF interacts with the network function that triggered the N4 procedure
* `answersSessionRequest`: the UPF answers with the N4 session response of this procedure, with what it has to tell the SMF
* `updatesN4Context`: the UPF updates the parameters of the N4 session context as the SMF asks
* `removesN4Context`: the UPF removes the whole N4 session context
* `acknowledgesSessionReport`: the SMF applies what is reported to the PDU session and answers with an N4 session report ACK
* `passesQosReports`: the SMF sends the QoS monitoring reports to the target NF of the PCC rules
* `setsAssociationUp`: the SMF starts the N4 Association Setup towards the UPF
* `acknowledgesNodeReport`: the SMF answers with an N4 report ACK
* `removesPfds`: the SMF tells the UPF to remove the PFDs of the Application Identifier
* `passesPfdUpdate`: the SMF sends the UPF the PFDs updated
* `appliesPfds`: the UPF updates its PFDs as asked and answers with a PFD management response
From: 23.502 4.4 -/
inductive N4Deed where
  | reportsTrafficStart
  | reportsTrafficStop
  | reportsFirstDownlinkOfFlow
  | reportsTheDscp
  | reportsInactivity
  | givesTscInformation
  | reportsDiscardedDownlink
  | reportsBufferedDownlink
  | reportsN6Parameters
  | exchangesFeatures
  | supportsUpfInitiatedSetup
  | initiatesSetupFromUpf
  | associatesWithoutFteidAllocation
  | answersSetup
  | omitsTimeDomain
  | reportsDriftForAllDomains
  | asksN6DelayInSetup
  | modifiesByUpdate
  | initiatesUpdate
  | givesN6DelayInUpdate
  | terminatesByRelease
  | initiatesRelease
  | reportsByNodeReport
  | reportsN6DelayByNodeReport
  | givesPfdsForNewRule
  | pausesCharging
  | stopsChargingCollection
  | limitsDownlinkRate
  | enablesPauseForVsmf
  | stopsChargingOnStartPause
  | resumesCharging
  | triggersDataNotification
  | unpausesCharging
  | establishesN4Session
  | modifiesN4Session
  | releasesN4Session
  | turnsToTheTrigger
  | answersSessionRequest
  | updatesN4Context
  | removesN4Context
  | acknowledgesSessionReport
  | passesQosReports
  | setsAssociationUp
  | acknowledgesNodeReport
  | removesPfds
  | passesPfdUpdate
  | appliesPfds
deriving DecidableEq

def N4Deed.all : List N4Deed := [.reportsTrafficStart, .reportsTrafficStop, .reportsFirstDownlinkOfFlow, .reportsTheDscp, .reportsInactivity, .givesTscInformation, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters, .exchangesFeatures, .supportsUpfInitiatedSetup, .initiatesSetupFromUpf, .associatesWithoutFteidAllocation, .answersSetup, .omitsTimeDomain, .reportsDriftForAllDomains, .asksN6DelayInSetup, .modifiesByUpdate, .initiatesUpdate, .givesN6DelayInUpdate, .terminatesByRelease, .initiatesRelease, .reportsByNodeReport, .reportsN6DelayByNodeReport, .givesPfdsForNewRule, .pausesCharging, .stopsChargingCollection, .limitsDownlinkRate, .enablesPauseForVsmf, .stopsChargingOnStartPause, .resumesCharging, .triggersDataNotification, .unpausesCharging, .establishesN4Session, .modifiesN4Session, .releasesN4Session, .turnsToTheTrigger, .answersSessionRequest, .updatesN4Context, .removesN4Context, .acknowledgesSessionReport, .passesQosReports, .setsAssociationUp, .acknowledgesNodeReport, .removesPfds, .passesPfdUpdate, .appliesPfds]
instance : Packs N4Deed := packsInTwo N4Deed.all .reportsTrafficStart

/-- What holds when a node acts, in the N4 procedures (23.502 4.4).
* `upfSupportsExposure`: the UPF supports the Nupf_EventExposure service
* `establishingN4Session`: the SMF establishes an N4 session
* `detectionRequested`: the SMF asked for traffic detection for the PDR
* `trafficStarts`: the start of the traffic of the PDR is detected
* `trafficStops`: the end of the traffic of the PDR is detected
* `eventNotRequested`: the SMF did not ask for the report of this event
* `firstDownlinkOfFlow`: the first downlink packet of a QoS flow comes
* `noDownlinkTunnel`: no N3 or N9 tunnel exists for downlink data
* `upfBuffers`: the UPF buffers
* `ipSession`: the PDU session is of an IP type
* `inactivityTimerGiven`: the SMF gave an Inactivity Timer for the PDU session in an N4 Session Establishment or Modification
* `noTransferDuringTimer`: the PDU session has had no data transfer for the period of the Inactivity Timer
* `noInactivityTimer`: the SMF gave no Inactivity Timer for the PDU session
* `tscInformationAvailable`: TSC management information is available
* `discardDetectionRequested`: the SMF asked for the detection of discarded downlink traffic for the PDR
* `firstDiscardAfterBuffering`: the first downlink packet of the PDR is discarded after it was buffered
* `bufferedDetectionRequested`: the SMF asked for the detection of buffered downlink traffic for the PDR
* `firstBuffered`: the first downlink packet of the PDR is buffered
* `n6MeasurementRequested`: the SMF asked for the N6 traffic parameters measurement report of a QoS flow
* `associationProcedure`: the SMF and the UPF run an association procedure
* `upfWithoutFteidAllocation`: the UPF does not support allocating F-TEIDs
* `beforeFirstSession`: no N4 session has been established on this UPF yet
* `setupRequestReceived`: the node receives an N4 Association Setup Request
* `asksClockDrift`: the SMF asks the UPF to measure and report the clock drift
* `driftAskedWithoutDomain`: the SMF asked for the clock drift report without a Time domain number
* `modifyingAssociation`: an existing N4 association is to be modified
* `featuresOrResourcesChange`: the supported features or available resources of the UP function change
* `endingAssociation`: the N4 association between the SMF and the UPF is to end
* `informationOfNoSession`: the information is not about one N4 session, such as a user plane path failure towards a remote GTP-U peer
* `pccRuleForNewAppId`: a PCC rule is given for an Application Identifier whose PFDs the UPF does not have
* `pauseTriggerMet`: the trigger for the pause of charging is met, under the operator policies
* `pausing`: the SMF pauses the charging
* `usageReportingConfigured`: Usage Reporting is configured in the UPF
* `homeRouted`: the PDU session is home routed
* `startPauseReceived`: the H-SMF receives a Start Pause of Charging indication in an Nsmf_PDUSession_Update request from the V-SMF
* `stopPauseReceived`: the H-SMF receives a Stop Pause of Charging indication in an Nsmf_PDUSession_Update request
* `downlinkPacketsArrive`: downlink user plane packets arrive at the UPF or V-UPF for a PDU session without an N3 tunnel
* `chargingPaused`: the charging of the PDU session was paused
* `updateOrReachability`: the SMF or V-SMF receives an Nsmf_PDUSession_UpdateSMContext request or a Namf_EventExposure_Notify about the reachability of the UE
* `sessionNeeded`: a new PDU session is to be established, or its UPF is to change
* `sessionParametersChange`: parameters of the PDU session have to change in the UPF
* `contextToRemove`: the N4 session context of the PDU session is to be removed
* `n4ProcedureDone`: the UPF answered the N4 session request of the SMF
* `sessionRequestReceived`: the UPF received an N4 session request of the SMF
* `modificationRequestReceived`: the UPF received an N4 session modification request
* `releaseRequestReceived`: the UPF received an N4 session release request
* `sessionReportReceived`: the SMF received an N4 session report
* `qosReportReceived`: the SMF received QoS monitoring reports of the UPF
* `firstSessionOnUpf`: the SMF is about to establish its first N4 session on this UPF
* `nodeReportReceived`: the SMF received an N4 Report
* `cachingTimerExpired`: the caching timer of the PFDs of an Application Identifier expired
* `noActiveRule`: no active PCC rule refers to the Application Identifier
* `pfdUpdateReceived`: the NEF (PFDF) sent an update of the PFDs of an Application Identifier
* `activeRuleInUpf`: the UPF has active PCC rules for the Application Identifier
* `pfdRequestReceived`: the UPF received a PFD management request
* `hrSboSession`: the SMF is a V-SMF that supports HR-SBO for the PDU session
* `nwdafUsed`: the UPF uses an NWDAF for the UE
* `driftDetected`: the UPF found a clock drift between the 5GS time and an external time domain
* `n6DelayDue`: the periodicity or the threshold set for the reports of N6 delay measurements is reached
From: 23.502 4.4 -/
inductive N4Case where
  | upfSupportsExposure
  | establishingN4Session
  | detectionRequested
  | trafficStarts
  | trafficStops
  | eventNotRequested
  | firstDownlinkOfFlow
  | noDownlinkTunnel
  | upfBuffers
  | ipSession
  | inactivityTimerGiven
  | noTransferDuringTimer
  | noInactivityTimer
  | tscInformationAvailable
  | discardDetectionRequested
  | firstDiscardAfterBuffering
  | bufferedDetectionRequested
  | firstBuffered
  | n6MeasurementRequested
  | associationProcedure
  | upfWithoutFteidAllocation
  | beforeFirstSession
  | setupRequestReceived
  | asksClockDrift
  | driftAskedWithoutDomain
  | modifyingAssociation
  | featuresOrResourcesChange
  | endingAssociation
  | informationOfNoSession
  | pccRuleForNewAppId
  | pauseTriggerMet
  | pausing
  | usageReportingConfigured
  | homeRouted
  | startPauseReceived
  | stopPauseReceived
  | downlinkPacketsArrive
  | chargingPaused
  | updateOrReachability
  | sessionNeeded
  | sessionParametersChange
  | contextToRemove
  | n4ProcedureDone
  | sessionRequestReceived
  | modificationRequestReceived
  | releaseRequestReceived
  | sessionReportReceived
  | qosReportReceived
  | firstSessionOnUpf
  | nodeReportReceived
  | cachingTimerExpired
  | noActiveRule
  | pfdUpdateReceived
  | activeRuleInUpf
  | pfdRequestReceived
  | hrSboSession
  | nwdafUsed
  | driftDetected
  | n6DelayDue
deriving DecidableEq

def N4Case.all : List N4Case := [.upfSupportsExposure, .establishingN4Session, .detectionRequested, .trafficStarts, .trafficStops, .eventNotRequested, .firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession, .inactivityTimerGiven, .noTransferDuringTimer, .noInactivityTimer, .tscInformationAvailable, .discardDetectionRequested, .firstDiscardAfterBuffering, .bufferedDetectionRequested, .firstBuffered, .n6MeasurementRequested, .associationProcedure, .upfWithoutFteidAllocation, .beforeFirstSession, .setupRequestReceived, .asksClockDrift, .driftAskedWithoutDomain, .modifyingAssociation, .featuresOrResourcesChange, .endingAssociation, .informationOfNoSession, .pccRuleForNewAppId, .pauseTriggerMet, .pausing, .usageReportingConfigured, .homeRouted, .startPauseReceived, .stopPauseReceived, .downlinkPacketsArrive, .chargingPaused, .updateOrReachability, .sessionNeeded, .sessionParametersChange, .contextToRemove, .n4ProcedureDone, .sessionRequestReceived, .modificationRequestReceived, .releaseRequestReceived, .sessionReportReceived, .qosReportReceived, .firstSessionOnUpf, .nodeReportReceived, .cachingTimerExpired, .noActiveRule, .pfdUpdateReceived, .activeRuleInUpf, .pfdRequestReceived, .hrSboSession, .nwdafUsed, .driftDetected, .n6DelayDue]
instance : Packs N4Case := packsInTwo N4Case.all .upfSupportsExposure

/-- What the SMF or the UPF sends or records in the N4 procedures, when 23.502 4.4 says which values it has.
* `establishmentRequest`: the N4 session establishment request
* `n4SessionRecord`: what the SMF or the UPF stores of the N4 session
* `sessionRelation`: the relation of an N4 session with a PDU session that the SMF stores
* `contextFound`: the N4 session context that the node finds for a message received
* `establishmentResponse`: the N4 session establishment response
* `sessionReport`: the N4 session report
* `nodeReport`: the N4 Report
* `nodeReportAck`: the N4 report ACK
* `driftReport`: the report of the clock drift that was asked without a Time domain number
* `chargingUpdate`: the Nsmf_PDUSession_Update request of the V-SMF about the pause of charging
* `pfdRequest`: the PFD management request
From: 23.502 4.4 -/
inductive N4Message where
  | establishmentRequest
  | n4SessionRecord
  | sessionRelation
  | contextFound
  | establishmentResponse
  | sessionReport
  | nodeReport
  | nodeReportAck
  | driftReport
  | chargingUpdate
  | pfdRequest
deriving DecidableEq

def N4Message.all : List N4Message := [.establishmentRequest, .n4SessionRecord, .sessionRelation, .contextFound, .establishmentResponse, .sessionReport, .nodeReport, .nodeReportAck, .driftReport, .chargingUpdate, .pfdRequest]
instance : Packs N4Message := packsInTwo N4Message.all .establishmentRequest

/-- A value that a node writes, or that it had to go by, in the N4 procedures (23.502 4.4). One that ends in `Mark` is only there or not.
* `n4SessionId`: the N4 Session ID
* `n4SessionIdsInUse`: the N4 Session IDs that the SMF assigned to other sessions
* `assignedSessionId`: the N4 Session ID assigned
* `receivedSessionId`: the N4 Session ID in the message received
* `pduSession`: the PDU session of the UE
* `servedPduSession`: the PDU session for which the N4 session was established
* `supi`: the SUPI
* `supiOfUe`: the SUPI of the UE
* `dnn`: the DNN
* `snssai`: the S-NSSAI
* `hplmnDnn`: the DNN of the HPLMN
* `hplmnSnssai`: the S-NSSAI of the HPLMN
* `hrSboMark`: the statement that the PDU session works in HR-SBO mode
* `nwdafInstance`: the NWDAF instance ID
* `servingNwdaf`: the instance ID of the NWDAF that serves the UE
* `analyticsIds`: the Analytics IDs for this NWDAF
* `usedAnalyticsIds`: the Analytics IDs that the UPF uses there
* `pdrId`: the rule ID of the PDR
* `pdrConcerned`: the rule ID of the PDR whose traffic was detected
* `qosFlow`: the QoS flow
* `qosFlowOfPacket`: the QoS flow on which the packet came
* `dscp`: the DSCP
* `dscpOfPacket`: the DSCP of the packet
* `jitterRange`: the N6 jitter range of the DL periodicity
* `periodicity`: the UL or DL periodicity
* `periodicityFound`: the UL or DL periodicity that the UPF is to report
* `qosFlowAsked`: the QoS flow for which the SMF asked for the measurement
* `upfId`: the UPF ID
* `ownUpfId`: the ID of the UPF that sends the report
* `smfId`: the SMF ID
* `ownSmfId`: the ID of the SMF that answers
* `timeDomain`: the numbers of the external time domains
* `driftingDomain`: the number of the external time domain with the drift
* `timeOffset`: the time offset
* `measuredOffset`: the time offset measured
* `rateRatio`: the cumulative rate ratio
* `measuredRatio`: the cumulative rate ratio measured
* `n6Delay`: the N6 delay measurement
* `measuredN6Delay`: the N6 delay measured
* `endpointAddress`: the address of the endpoint in the DN
* `measuredEndpoint`: the address of the endpoint of this measurement
* `networkInstance`: the Network Instance
* `ownNetworkInstance`: the Network Instance that the UPF has for it
* `ownDnn`: the DNN that the UPF has for it
* `ownSnssai`: the S-NSSAI that the UPF has for it
* `connectedDomains`: the numbers of all the time domains to which the UPF is connected
* `startPauseMark`: the Start Pause of Charging indication
* `appId`: the Application Identifier
* `appIdConcerned`: the Application Identifier concerned
* `pfds`: the PFDs
* `pfdsKnown`: the PFDs that the SMF has cached or received for it
From: 23.502 4.4 -/
inductive N4Item where
  | n4SessionId
  | n4SessionIdsInUse
  | assignedSessionId
  | receivedSessionId
  | pduSession
  | servedPduSession
  | supi
  | supiOfUe
  | dnn
  | snssai
  | hplmnDnn
  | hplmnSnssai
  | hrSboMark
  | nwdafInstance
  | servingNwdaf
  | analyticsIds
  | usedAnalyticsIds
  | pdrId
  | pdrConcerned
  | qosFlow
  | qosFlowOfPacket
  | dscp
  | dscpOfPacket
  | jitterRange
  | periodicity
  | periodicityFound
  | qosFlowAsked
  | upfId
  | ownUpfId
  | smfId
  | ownSmfId
  | timeDomain
  | driftingDomain
  | timeOffset
  | measuredOffset
  | rateRatio
  | measuredRatio
  | n6Delay
  | measuredN6Delay
  | endpointAddress
  | measuredEndpoint
  | networkInstance
  | ownNetworkInstance
  | ownDnn
  | ownSnssai
  | connectedDomains
  | startPauseMark
  | appId
  | appIdConcerned
  | pfds
  | pfdsKnown
deriving DecidableEq

def N4Item.all : List N4Item := [.n4SessionId, .n4SessionIdsInUse, .assignedSessionId, .receivedSessionId, .pduSession, .servedPduSession, .supi, .supiOfUe, .dnn, .snssai, .hplmnDnn, .hplmnSnssai, .hrSboMark, .nwdafInstance, .servingNwdaf, .analyticsIds, .usedAnalyticsIds, .pdrId, .pdrConcerned, .qosFlow, .qosFlowOfPacket, .dscp, .dscpOfPacket, .jitterRange, .periodicity, .periodicityFound, .qosFlowAsked, .upfId, .ownUpfId, .smfId, .ownSmfId, .timeDomain, .driftingDomain, .timeOffset, .measuredOffset, .rateRatio, .measuredRatio, .n6Delay, .measuredN6Delay, .endpointAddress, .measuredEndpoint, .networkInstance, .ownNetworkInstance, .ownDnn, .ownSnssai, .connectedDomains, .startPauseMark, .appId, .appIdConcerned, .pfds, .pfdsKnown]
instance : Packs N4Item := packsInTwo N4Item.all .n4SessionId

/-- The words under which the values that a node writes are told. -/
def n4Papers : String := "5G N4 procedures: values"
/-- The event in which `node` writes `m` while the circumstances `k` hold, with the values that it had to go by and those that it wrote. -/
def n4Writes (n : Nat) (node : String) (m : N4Message) (k : List N4Case) (g h : List (N4Item × List Nat)) (b : Bool) : Event := written n4Papers n node m k g h b
/-- The writings of this vocabulary of one of `kinds`. -/
def n4Writings (kinds : List N4Message) (es : List Event) : List (Nat × Writing N4Message N4Item N4Case kinds) := writings n4Papers kinds es

/-- The words of the acts of this vocabulary. -/
def n4Words : String := "5G N4 procedures"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def n4Says (n : Nat) (node : String) (d : N4Deed) (k : List N4Case) (b : Bool) : Event := told n4Words n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def n4Conducts (deeds : List N4Deed) (es : List Event) : List (Nat × Conduct N4Deed N4Case deeds) := conducts n4Words deeds es

end FiveG.UserPlane
