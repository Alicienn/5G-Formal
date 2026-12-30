import FiveG.UserPlane.Conduct

/-! What the SMF and the UPF do in the procedures between them of 23.502 4.4: N4 sessions, reports, associations, PFD management and the pause of charging.

Every act of this vocabulary is told with `n4Says`; it changes no state, and is judged only on what it says itself (`Conduct.lean`). -/
namespace FiveG.UserPlane
open FiveG.Gtpu (Packs)

/-- What the SMF, the UPF or the H-SMF does in the N4 procedures (23.502 4.4).
* `givesDnnAndSnssai`: the SMF puts the DNN and the S-NSSAI in the N4 Session Establishment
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
From: 23.502 4.4 -/
inductive N4Deed where
  | givesDnnAndSnssai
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
deriving DecidableEq

def N4Deed.all : List N4Deed := [.givesDnnAndSnssai, .reportsTrafficStart, .reportsTrafficStop, .reportsFirstDownlinkOfFlow, .reportsTheDscp, .reportsInactivity, .givesTscInformation, .reportsDiscardedDownlink, .reportsBufferedDownlink, .reportsN6Parameters, .exchangesFeatures, .supportsUpfInitiatedSetup, .initiatesSetupFromUpf, .associatesWithoutFteidAllocation, .answersSetup, .omitsTimeDomain, .reportsDriftForAllDomains, .asksN6DelayInSetup, .modifiesByUpdate, .initiatesUpdate, .givesN6DelayInUpdate, .terminatesByRelease, .initiatesRelease, .reportsByNodeReport, .reportsN6DelayByNodeReport, .givesPfdsForNewRule, .pausesCharging, .stopsChargingCollection, .limitsDownlinkRate, .enablesPauseForVsmf, .stopsChargingOnStartPause, .resumesCharging, .triggersDataNotification, .unpausesCharging]
instance : Packs N4Deed := packsInTwo N4Deed.all .givesDnnAndSnssai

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
deriving DecidableEq

def N4Case.all : List N4Case := [.upfSupportsExposure, .establishingN4Session, .detectionRequested, .trafficStarts, .trafficStops, .eventNotRequested, .firstDownlinkOfFlow, .noDownlinkTunnel, .upfBuffers, .ipSession, .inactivityTimerGiven, .noTransferDuringTimer, .noInactivityTimer, .tscInformationAvailable, .discardDetectionRequested, .firstDiscardAfterBuffering, .bufferedDetectionRequested, .firstBuffered, .n6MeasurementRequested, .associationProcedure, .upfWithoutFteidAllocation, .beforeFirstSession, .setupRequestReceived, .asksClockDrift, .driftAskedWithoutDomain, .modifyingAssociation, .featuresOrResourcesChange, .endingAssociation, .informationOfNoSession, .pccRuleForNewAppId, .pauseTriggerMet, .pausing, .usageReportingConfigured, .homeRouted, .startPauseReceived, .stopPauseReceived, .downlinkPacketsArrive, .chargingPaused, .updateOrReachability]
instance : Packs N4Case := packsInTwo N4Case.all .upfSupportsExposure

/-- The words of the acts of this vocabulary. -/
def n4Words : String := "5G N4 procedures"
/-- The event in which `node` tells that it did, or did not do, `d` while the circumstances `k` held. -/
def n4Says (n : Nat) (node : String) (d : N4Deed) (k : List N4Case) (b : Bool) : Event := told n4Words n node d k b
/-- The acts of this vocabulary about one of `deeds`. -/
def n4Conducts (deeds : List N4Deed) (es : List Event) : List (Nat × Conduct N4Deed N4Case deeds) := conducts n4Words deeds es

end FiveG.UserPlane
