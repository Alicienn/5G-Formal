import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.CommonData.Readings

/-! The features of the session policy control service: how each side tells them, what they need, what they bring, and the types, attributes and values that only exist with them (29.512 5.8). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- The features in the mask of a context or of a decision. -/
def featuresOf {a : String} (x : CommonValue a) : List String := (policyFeatures.filter fun (n, _) => featureIn (x.text "suppFeat") n).map (·.2)
/-- The sender has this feature to tell: an SMF one that it supports, a PCF one that both sides support. -/
def toTell (name : String) : String := "the feature " ++ name ++ " has to be told"

/-- `suppFeat` has the bit of each feature that the sender has to tell, and of no other one, by the numbers of `policyFeatures`. In a SmPolicyContextData these are the features that the SMF supports; in a SmPolicyDecision, those that both sides support. -/
abbrev featureMaskIsTrue : Rule (CommonValue "feature mask is true") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := ["SmPolicyContextData", "SmPolicyDecision"].contains x.type && x.value.has "suppFeat" && x.told.any fun (c, _) => policyFeatures.any fun (_, f) => toTell f == c
  demands x := policyFeatures.all fun (n, f) => !x.told.contains (toTell f, !featureIn (x.text "suppFeat") n)
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"suppFeat\":\"8\"}", told := [(toTell "ADC", true), (toTell "UMC", false)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"suppFeat\":\"8\"}", told := [(toTell "ADC", true), (toTell "UMC", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featureMaskIsTrue.watch : Watch featureMaskIsTrue where read := valuesInMessages policyBook "feature mask is true"

/-- A feature, and another one that has to be supported with it. -/
def featureNeeds : List (String × String) := [
  ("URLLC", "TSC"), ("ADCmultiRedirection", "ADC"), ("ExtPolicyDecisionErrorHandling", "PolicyDecisionErrorHandling"), ("DisableUENotification", "AuthorizationWithRequiredQoS"),
  ("DDNEventPolicyControl2", "DDNEventPolicyControl"), ("TimeSensitiveCommunication", "TimeSensitiveNetworking"), ("AF_latency", "TSC"), ("EnATSSS", "ATSSS"), ("EASIPreplacement", "TSC"),
  ("ExposureToEAS", "QosMonitoring"), ("SimultConnectivity", "TSC"), ("PacketDelayFailureReport", "QosMonitoring"), ("AltQoSProfilesSupportReport", "AuthorizationWithRequiredQoS"),
  ("Ext2PolicyDecisionErrorHandling", "ExtPolicyDecisionErrorHandling"), ("EnTSCAC", "TimeSensitiveCommunication"), ("MTU_Size", "TimeSensitiveCommunication"),
  ("EnSatBackhaulCatChg", "SatBackhaulCategoryChg"), ("EnSatBackhaulCatChg", "SatBackhaulCategoryChg_v2"), ("SFC", "TSC"), ("CommonEASDNAI", "TSC"), ("ExposureToTSC", "TimeSensitiveCommunication"),
  ("EnATSSS_v2", "EnATSSS"), ("VPLMN-5QIPrioLevel", "VPLMN-QoS-Control"), ("EnQoSMon", "QosMonitoring"), ("TraffRouteReqOutcome", "TSC"), ("EnATSSS_v3", "EnATSSS_v2"), ("EnEpsUrsp", "EpsUrsp"),
  ("ExtQoSR19", "AuthorizationWithRequiredQoS"), ("SimConnFailure", "SimultConnectivity"), ("EnQoSMon_v2", "EnQoSMon"), ("RuleVersioning_Ext", "RuleVersioning"), ("2G3GIWK_2", "2G3GIWK"),
  ("DDN_failure_SMPolicy_creation", "DDNEventPolicyControl")]
example : featureNeeds.all (fun (a, b) => (policyFeatures.map (·.2)).contains a && (policyFeatures.map (·.2)).contains b) = true := by decide +kernel
/-- One of these features requires another one. -/
def needSomeFeature (l : List String) : Bool := featureNeeds.any fun (f, _) => l.contains f
/-- Each of these features that requires another one comes with it. -/
def haveWhatTheyNeed (l : List String) : Bool := featureNeeds.all fun (f, g) => !l.contains f || l.contains g

/-- A `suppFeat` with a feature that requires another one has the other one too (`featureNeeds`). -/
abbrev featuresBringThoseTheyNeed : Rule (CommonValue "features bring those they need") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := ["SmPolicyContextData", "SmPolicyDecision"].contains x.type && needSomeFeature (featuresOf x)
  demands x := haveWhatTheyNeed (featuresOf x)
  respected := { type := "SmPolicyDecision", value := readJson "{\"suppFeat\":\"100001\"}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"suppFeat\":\"100000\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresBringThoseTheyNeed.watch : Watch featuresBringThoseTheyNeed where read := valuesInMessages policyBook "features bring those they need"

/-- What a node reports with UeSatUeComm, and the feature that this needs as well. -/
def satelliteNeeds : List (String × String) := [("the serving satellite is reported with access network information", "NetLoc"), ("the serving satellite is reported with the release cause of the access network", "RAN-NAS-Cause")]

/-- A node that supports UeSatUeComm supports NetLoc too to report access network information with it, and RAN-NAS-Cause too for the release cause of the access network (`satelliteNeeds`). -/
abbrev satelliteReportsNeedMoreFeatures : Rule (CommonValue "satellite reports need more features") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := ["SmPolicyContextData", "SmPolicyDecision"].contains x.type && (featuresOf x).contains "UeSatUeComm" && satelliteNeeds.any fun (c, _) => x.holds [c]
  demands x := satelliteNeeds.all fun (c, f) => !x.holds [c] || (featuresOf x).contains f
  respected := { type := "SmPolicyDecision", value := readJson "{\"suppFeat\":\"1000000000000000000000000020\"}", told := [("the serving satellite is reported with access network information", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"suppFeat\":\"1000000000000000000000000000\"}", told := [("the serving satellite is reported with access network information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteReportsNeedMoreFeatures.watch : Watch satelliteReportsNeedMoreFeatures where read := valuesInMessages policyBook "satellite reports need more features"

/-- What each feature brings, with the clauses of 29.512 that describe it where Table 5.8-1 names them. -/
def featureContents : List (String × String × String) := [
  ("TSC", "traffic steering in the N6-LAN or 5G-LAN, and routing of the traffic to a local data network that a DNAI names, as an AF asks", "4.2.6.2.6"),
  ("ResShare", "service data flows that share resources", "4.2.6.2.8"), ("3GPP-PS-Data-Off", "reports of a changed status of 3GPP PS Data Off", ""), ("ADC", "application detection and control", ""),
  ("UMC", "usage monitoring control", ""), ("NetLoc", "reports of access network information", ""),
  ("RAN-NAS-Cause", "detailed release causes from the access network, of 5GS and, with EPS interworking, of EPS", ""), ("ProvAFsignalFlow", "IMS restoration", "4.2.3.17"),
  ("PCSCF-Restoration-Enhancement", "the enhanced restoration of the P-CSCF", ""),
  ("PRA", "reports of a changed presence in a reporting area; what happens when an area for one UE is updated is left open", ""), ("RuleVersioning", "versions of PCC rules", "4.2.6.2.14"),
  ("SponsoredConnectivity", "sponsored data connectivity", ""), ("RAN-Support-Info", "largest packet loss rates of voice flows in uplink and downlink", ""),
  ("PolicyUpdateWhenUESuspends", "reports that the UE is suspended, and resumed afterwards", ""), ("AccessTypeCondition", "an authorized session AMBR that depends on the access type", "4.2.6.3.2.4"),
  ("MultiIpv6AddrPrefix", "reports of additional new or removed IPv6 prefixes, up to two", ""), ("SessionRuleErrorHandling", "the handling of errors of session rules", ""),
  ("AF_Charging_Identifier", "long texts as charging identifiers of the AF", ""), ("ATSSS", "access traffic steering, switching and splitting", "4.2.6.2.17, 4.2.6.3.4"),
  ("PendingTransaction", "the handling of requests that cross each other, as 29.513 says", ""),
  ("URLLC", "the acknowledgement of application relocations by the AF, and the preservation of UE addresses", ""), ("MacAddressRange", "ranges of MAC addresses in the traffic filter", ""),
  ("WWC", "wireless and wireline convergence access", "C"), ("QosMonitoring", "QoS monitoring; when it is used alone, of the packet delay", "4.2.3.25, 4.2.4.24"),
  ("AuthorizationWithRequiredQoS", "policy authorization for an AF session with required QoS", "4.2.3.22"),
  ("EnhancedBackgroundDataTransfer", "the background data transfer policy applied to a PDU session to come", ""), ("DN-Authorization", "authorization data of the DN-AAA server for policy control", ""),
  ("PDUSessionRelCause", "the release cause PS_TO_CS_HO", ""), ("SamePcf", "the same PCF for the same combination of parameters", ""),
  ("ADCmultiRedirection", "several redirections in application detection and control", ""), ("RespBasedSessionRel", "the end of the PDU session asked for in an answer", "4.2.4.22"),
  ("TimeSensitiveNetworking", "the 5G system as a TSN bridge of the external network", ""), ("EMDBV", "the data type ExtMaxDataBurstVol", "4.2.2.1"), ("DNNSelectionMode", "the DNN selection mode", ""),
  ("EPSFallbackReport", "reports of a fallback to EPS", "B.3.3.2, B.3.4.6"),
  ("PolicyDecisionErrorHandling", "reports of errors of policy decisions or condition data to which no rule refers", "4.2.3.26, 4.2.4.26"),
  ("DDNEventPolicyControl", "policy control for failures of downlink data notification and for the delivery status of downlink data", "4.2.4.27"),
  ("ReallocationOfCredit", "notifications that there is credit again", ""), ("BDTPolicyRenegotiation", "a new negotiation of the background data transfer policy", ""),
  ("ExtPolicyDecisionErrorHandling", "reports of a faulty parameter of a policy decision", "4.2.3.26, 4.2.4.26"),
  ("ImmediateTermination", "the end of the PDU session when the SMF cannot be sure that the UE, the RAN, the AMF or the UPF can go back to the state before the modification", "4.2.4.21"),
  ("AggregatedUELocChanges", "notifications that the serving area or the serving cell changed", ""),
  ("ES3XX", "redirection of any operation, for stateless NFs as 29.500 6.5.3.2 and 6.5.3.3 say, and with indirect communication as 29.500 6.10.9 says", ""),
  ("GroupIdListChange", "notifications that the list of internal groups changed", ""),
  ("DisableUENotification", "no signalling of QoS flow parameters to the UE when the NG-RAN notifies a changed QoS situation", ""),
  ("OfflineChOnly", "the indication that the PDU session has offline charging only", "4.2.2.3.3"),
  ("Dual-Connectivity-redundant-UP-paths", "authorization of a user plane path that is redundant from end to end with dual connectivity", "4.2.2.20"),
  ("DDNEventPolicyControl2", "the removal of the policy control when an event about downlink data is cancelled", "4.2.4.27"),
  ("VPLMN-QoS-Control", "QoS limits of the VPLMN when the session AMBR and the default QoS are authorized", ""), ("2G3GIWK", "GERAN and UTRAN access over N7", ""),
  ("TimeSensitiveCommunication", "the 5G system as a TSC user plane node, for time sensitive communication and time synchronization", ""),
  ("AF_latency", "edge relocation that considers the user plane latency", ""),
  ("SatBackhaulCategoryChg", "notifications of a change between kinds of satellite backhaul, or between satellite and other backhaul", ""),
  ("CHFsetSupport", "redundancy and failover between the CHF instances of a CHF set", "4.2.2.3.1"), ("EnATSSS", "enhancements of ATSSS", ""),
  ("MPSforDTS", "MPS for the data transport service", "4.2.6.2.12.4"), ("RoutingInfoRemoval", "the removal of `routeToLocs` from a traffic control decision", ""),
  ("ePRA", "reports of a changed presence in a reporting area, and a new full list of elements in place of the earlier one for an area for one UE", ""),
  ("AMInfluence", "the request of the PCF for the UE to be notified by the PCF for the PDU session that a session starts or ends", ""),
  ("PvsSupport", "remote provisioning of a UE of an SNPN over the user plane", "4.2.2.21"), ("EneNA", "reports of NWDAF data", ""),
  ("BIUMR", "updates of the binding indication for several resource contexts, as 29.500 6.12.1 and 5.2.3.2.6 say", ""), ("EASIPreplacement", "the replacement of the IP address of an EAS", ""),
  ("ExposureToEAS", "results of QoS monitoring for a local AF", ""), ("SimultConnectivity", "connectivity over two paths for a while during an edge relocation", ""),
  ("SGWRest", "the restoration of the S-GW", ""), ("ReleaseToReactivate", "a release cause with which the PCF asks the SMF to activate the PDU session again", ""),
  ("EASDiscovery", "the discovery of an EAS, also once again", ""), ("AccNetChargId_String", "long texts as charging identifiers of the access network", ""),
  ("WLAN_Location", "reports of the WLAN location that the ePDG or the EPC gives, if there is one", ""), ("PackFiltAllocPrecedence", "control of how many packet filters there are in EPS", "B"),
  ("SatBackhaulCategoryChg_v2", "the kind of satellite backhaul, or that there is none, in the answer to an update of the policies", ""),
  ("PacketDelayFailureReport", "reports that a packet delay could not be measured", ""), ("AltQoSProfilesSupportReport", "reports whether the NG-RAN supports alternative QoS parameters", ""),
  ("Ext2PolicyDecisionErrorHandling", "reports of errors of policy decisions or condition data to which no rule refers when no rule is provided, and the handling of partial errors", ""),
  ("UEUnreachable", "reports that the UE is not available for a while", ""),
  ("EnTSCAC", "the extensions of TSCAC, and the feedback of the RAN on the offset of the burst arrival time and on the periodicity", ""),
  ("MTU_Size", "reports of the MTU of the port on the side of the device", ""), ("EnSatBackhaulCatChg", "notifications of the dynamic kinds of satellite backhaul", ""),
  ("SFC", "the influence of an AF on the chaining of service functions", ""), ("EpsUrsp", "the provisioning of URSP in EPS", ""), ("CommonEASDNAI", "the choice of a common EAS or DNAI", ""),
  ("UnlimitedMultiIpv6Prefix", "reports of any number of IPv6 prefixes", ""), ("NscSupportedFeatures", "the features of Nsmf_EventExposure that a consumer supports, as 29.508 has them", ""),
  ("URSPEnforcement", "knowledge of the enforcement of URSP rules", ""),
  ("VBCforIMS", "the caller and the callee for the volume based charging of IMS, as 29.214 A.16 has it with the PCF in place of the PCRF", ""),
  ("ExposureToTSC", "direct notification of TSC management information from the UPF to the TSCTSF or TSN AF", ""), ("NetSliceRepl", "reports of the replacement of a network slice", ""),
  ("SessQoSModEnforcementFailure", "reports that a new default QoS or session AMBR of the active session rule could not be enforced", ""),
  ("HR-SBO", "the offloading policy of the VPLMN for home routed sessions with session breakout", ""),
  ("EnATSSS_v2", "the steering mode REDUNDANT, the functionality MPQUIC-UDP and better interworking of MA PDU sessions", ""),
  ("NetSliceUsageCtrl", "control of the use of a network slice, such as the value of an inactivity timer for its PDU sessions", ""),
  ("VPLMN-5QIPrioLevel", "the 5QI priority level that the VPLMN supports, when the one required is not the default one of 23.501", ""),
  ("PDUSetHandling", "the handling of PDU Sets, which may serve extended reality and interactive media", ""), ("EnQoSMon", "monitoring of the congestion and of the data rate", ""),
  ("PowerSaving", "the periodicity and N6 traffic parameters to measure, and the handling of the end of a data burst", ""), ("L4S", "the indication of the PCF on ECN marking for L4S", ""),
  ("UPEAS", "what the exposure by the UPF needs to identify a subscription to QoS monitoring events", ""),
  ("QoSMonCapRepo", "reports whether monitoring of the packet delay, of the available bit rate and of the congestion is possible", ""),
  ("LocalOffloading", "policies for the management of local offloading via the I-SMF", ""),
  ("TraffRouteReqOutcome", "the notification of the AF on the outcome of the traffic routing that it asked for", ""), ("EnATSSS_v3", "the functionalities MPQUIC-IP and MPQUIC-E", ""),
  ("EnEpsUrsp", "the indication that URSP is provisioned in EPS", ""), ("MpxMedia", "the identification of each flow of multiplexed (S)RTP media", ""),
  ("N6DelayMeasurement", "traffic steering that considers the measured N6 delay", ""), ("Non3gppDevice", "policies based on the non-3GPP device behind the UE", ""),
  ("TrafficCharChange", "traffic characteristics that change: marking of the size of data bursts, expedited transfer and time to the next burst", ""),
  ("HeaderHandling", "control information for the handling of payload headers", ""), ("UeSatUeComm", "reports of the serving satellite for communication between UEs over a satellite in IMS", ""),
  ("ExtQoSR19", "PDU Set parameters in alternative QoS profiles, if PDUSetHandling is supported, the averaging window and burst volume there, reports for one direction whether the QoS targets are guaranteed, and the recommendation of an uplink bit rate by the RAN", ""),
  ("SimConnFailure", "events of failed simultaneous connectivity", ""), ("CHFGroupID", "the CHF group with which a CHF is discovered", ""),
  ("EnQoSMon_v2", "reports of the available bit rate of a GBR QoS flow", ""), ("MultiModaIId", "the multi-modal service identity for the NG-RAN", ""),
  ("OnPathN6MediaInfo", "media information for encrypted traffic with on-path signalling over N6", ""), ("RuleVersioning_Ext", "one or more versions of the content of a PCC rule", ""),
  ("2G3GIWK_2", "HSPA Evolution access over N7", ""), ("DDN_failure_SMPolicy_creation", "policy control for failures of downlink data notification when the policy association is created", ""),
  ("CnHealthMonitor", "reports that a session is being restored after a function of the core, such as an SMF or a UPF, failed", "")]
/-- The table has every feature once, in the order of the numbers. -/
example : (featureContents.map (·.1) == policyFeatures.map (·.2)) = true := by decide +kernel

/-- Each feature of the table is optional: an SMF or a PCF may support it. `about`: the feature. -/
abbrev policyFeaturesAreOptional : Rule (PolicyDeed "policy features are optional") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports a feature" && (featureContents.map (·.1)).contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports a feature", about := "ADC", done := true }
  broken := { nfType := "SMF", deed := "supports a feature", about := "ADC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyFeaturesAreOptional.watch : Watch policyFeaturesAreOptional where read := policyDeeds "policy features are optional"

/-- An SMF or a PCF that supports a feature supports what the feature brings (`featureContents`), as the clauses say that the table names. `about`: the feature. -/
abbrev supportedPolicyFeatureIsCarriedOut : Rule (PolicyDeed "supported policy feature is carried out") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports what the feature brings" && x.holds ["it supports the feature"] && (featureContents.map (·.1)).contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "supports what the feature brings", about := "UMC", told := [("it supports the feature", true)], done := true }
  broken := { nfType := "SMF", deed := "supports what the feature brings", about := "NetLoc", told := [("it supports the feature", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedPolicyFeatureIsCarriedOut.watch : Watch supportedPolicyFeatureIsCarriedOut where read := policyDeeds "supported policy feature is carried out"

/-- What the PCF does when the SMF supports a feature: with TSC, traffic steering as 4.2.6.2.6 says; with ResShare, flows that share resources as 4.2.6.2.8 says. -/
def dutiesOfFeatures : List CommonDuty := [⟨"follows 29.512 4.2.6.2.6", [["the SMF supports TSC"]]⟩, ⟨"follows 29.512 4.2.6.2.8", [["the SMF supports ResShare"]]⟩]
/-- What the PCF may do when the SMF supports a feature. -/
def freedomsOfFeatures : List CommonDuty := [⟨"provisions information on the AF signalling flows", [["the SMF supports ProvAFsignalFlow"]]⟩, ⟨"authorizes sponsored data connectivity", [["the SMF supports SponsoredConnectivity"]]⟩]

/-- When the SMF supports TSC, the PCF behaves as 4.2.6.2.6 says; when it supports ResShare, as 4.2.6.2.8 says (`dutiesOfFeatures`). -/
abbrev pcfActsOnTheFeaturesOfTheSmf : Rule (PolicyDeed "pcf acts on the features of the smf") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue dutiesOfFeatures
  demands x := x.done
  respected := { nfType := "PCF", deed := "follows 29.512 4.2.6.2.6", told := [("the SMF supports TSC", true)], done := true }
  broken := { nfType := "PCF", deed := "follows 29.512 4.2.6.2.8", told := [("the SMF supports ResShare", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfActsOnTheFeaturesOfTheSmf.watch : Watch pcfActsOnTheFeaturesOfTheSmf where read := policyDeeds "pcf acts on the features of the smf"

/-- When the SMF supports ProvAFsignalFlow, the PCF may provision information on the AF signalling flows; when it supports SponsoredConnectivity, the PCF may authorize sponsored data connectivity (`freedomsOfFeatures`). -/
abbrev pcfMayUseTheFeaturesOfTheSmf : Rule (PolicyDeed "pcf may use the features of the smf") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue freedomsOfFeatures
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes sponsored data connectivity", told := [("the SMF supports SponsoredConnectivity", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions information on the AF signalling flows", told := [("the SMF supports ProvAFsignalFlow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayUseTheFeaturesOfTheSmf.watch : Watch pcfMayUseTheFeaturesOfTheSmf where read := policyDeeds "pcf may use the features of the smf"

/-- The features that only apply to the interworking with EPS of Annex B. -/
def interworkingFeatures : List String := ["PolicyUpdateWhenUESuspends", "SGWRest", "WLAN_Location", "PackFiltAllocPrecedence", "EpsUrsp", "EnEpsUrsp"]

/-- What these features bring is used only in the interworking with EPS of Annex B (`interworkingFeatures`). `about`: the feature. -/
abbrev interworkingFeaturesStayThere : Rule (PolicyDeed "interworking features stay there") where
  sources := [⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "uses what the feature brings" && interworkingFeatures.contains x.about && x.told.contains (withEpc, false)
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses what the feature brings", about := "SGWRest", told := [(withEpc, false)], done := false }
  broken := { nfType := "SMF", deed := "uses what the feature brings", about := "SGWRest", told := [(withEpc, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interworkingFeaturesStayThere.watch : Watch interworkingFeaturesStayThere where read := policyDeeds "interworking features stay there"

/-! ## What only exists with a feature -/

/-- It is known of each of these features that it is not in use. -/
def noneInUse {a : String} (x : CommonValue a) (l : List String) : Bool := l.all fun f => x.told.contains (feature f, false)
/-- The attributes of this value that exist only with features of which none is in use. -/
def featurelessAttributes {a : String} (x : CommonValue a) : List String := (attributeFeatures.filter fun (t, _, l) => t == x.type && noneInUse x l).flatMap (·.2.1)
/-- This text is a value of the type that exists only with features of which none is in use. -/
def featurelessValues {a : String} (x : CommonValue a) : List String := (valueFeatures.filter fun (t, _, l) => t == x.type && noneInUse x l).flatMap (·.2.1)

/-- A value of a data type that exists only with a feature is not sent when this feature is not in use; for a type with several features, when none of them is (`typeFeatures`). Null, which takes away what was given before, is no such value. -/
abbrev typesNeedTheirFeature : Rule (CommonValue "types need their feature") where
  sources := [⟨"29.512", "5.6.1"⟩, ⟨"29.512", "5.6.3.2"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := typeFeatures.any fun (t, l) => t.contains x.type && noneInUse x l
  demands x := x.value matches .null
  respected := { type := "DownlinkDataNotificationControlRm", value := readJson "null", told := [(feature "DDNEventPolicyControl2", false)] }
  broken := { type := "CallInfo", value := readJson "{}", told := [(feature "VBCforIMS", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesNeedTheirFeature.watch : Watch typesNeedTheirFeature where read := valuesInMessages policyBook "types need their feature"

/-- In what an SMF sends, an attribute that exists only with a feature is left out when this feature is not in use; for an attribute with several features, when none of them is (`attributeFeatures`). -/
abbrev requestAttributesNeedTheirFeature : Rule (CommonValue "request attributes need their feature") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.28"⟩, ⟨"29.512", "5.6.2.32"⟩,
    ⟨"29.512", "5.6.2.33"⟩, ⟨"29.512", "5.6.2.36"⟩, ⟨"29.512", "5.6.2.38"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.42"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := (x.isOf requestTypes || x.isOf reportTypes) && !(featurelessAttributes x).isEmpty
  demands x := (featurelessAttributes x).any x.value.has == false
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ratType\":\"NR\"}", told := [(feature "UMC", false), (feature "ADC", false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"authProfIndex\":\"a1\"}", told := [(feature "DN-Authorization", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestAttributesNeedTheirFeature.watch : Watch requestAttributesNeedTheirFeature where read := valuesInMessages policyBook "request attributes need their feature"

/-- In what a PCF sends, an attribute that exists only with a feature is left out when this feature is not in use; for an attribute with several features, when none of them is (`attributeFeatures`). -/
abbrev decisionAttributesNeedTheirFeature : Rule (CommonValue "decision attributes need their feature") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩, ⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.14"⟩,
    ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.20"⟩, ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩, ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := (x.isOf decisionTypes || x.isOf decisionDataTypes) && !(featurelessAttributes x).isEmpty
  demands x := (featurelessAttributes x).any x.value.has == false
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}", told := [(feature "UMC", false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"contVer\":3}", told := [(feature "RuleVersioning", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionAttributesNeedTheirFeature.watch : Watch decisionAttributesNeedTheirFeature where read := valuesInMessages policyBook "decision attributes need their feature"

/-- A value of an enumeration that exists only with a feature is not sent when this feature is not in use (`valueFeatures`). -/
abbrev valuesNeedTheirFeature : Rule (CommonValue "values need their feature") where
  sources := [⟨"29.512", "5.6.3.6"⟩, ⟨"29.512", "5.6.3.7"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.10"⟩, ⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.6.3.17"⟩, ⟨"29.512", "5.6.3.18"⟩, ⟨"29.512", "5.6.3.19"⟩,
    ⟨"29.512", "5.6.3.20"⟩, ⟨"29.512", "5.6.3.21"⟩, ⟨"29.512", "5.6.3.23"⟩, ⟨"29.512", "5.6.3.24"⟩, ⟨"29.512", "5.6.3.26"⟩, ⟨"29.512", "5.6.3.27"⟩, ⟨"29.512", "5.6.3.28"⟩, ⟨"29.512", "5.6.3.33"⟩,
    ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(featurelessValues x).isEmpty
  demands x := (featurelessValues x).contains (x.text) == false
  respected := { type := "SteerModeValue", value := readJson "\"LOAD_BALANCING\"", told := [(feature "EnATSSS_v2", false)] }
  broken := { type := "SteerModeValue", value := readJson "\"REDUNDANT\"", told := [(feature "EnATSSS_v2", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesNeedTheirFeature.watch : Watch valuesNeedTheirFeature where read := valuesInMessages policyBook "values need their feature"

/-- The rows of `attributeValueFeatures` for this value whose features are not in use. -/
def featurelessOther {a : String} (x : CommonValue a) : List (String × String × List String × List String) := attributeValueFeatures.filter fun (t, n, _, l) => t == x.type && x.value.has n && noneInUse x l

/-- The dynamic kinds of satellite backhaul are not given when EnSatBackhaulCatChg is not in use, and the values of `notifType` for one direction, NOT_GUARANTEED_DL and NOT_GUARANTEED_UL, not when ExtQoSR19 is not (`attributeValueFeatures`). -/
abbrev valuesOfOtherTypesNeedTheirFeature : Rule (CommonValue "values of other types need their feature") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(featurelessOther x).isEmpty
  demands x := (featurelessOther x).all fun (_, n, l, _) => !l.contains (x.text n)
  respected := { type := "UeCampingRep", value := readJson "{\"satBackhaulCategory\":\"GEO\"}", told := [(feature "EnSatBackhaulCatChg", false)] }
  broken := { type := "UeCampingRep", value := readJson "{\"satBackhaulCategory\":\"DYNAMIC_GEO\"}", told := [(feature "EnSatBackhaulCatChg", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfOtherTypesNeedTheirFeature.watch : Watch valuesOfOtherTypesNeedTheirFeature where read := valuesInMessages policyBook "values of other types need their feature"

end FiveG.SmPolicy
