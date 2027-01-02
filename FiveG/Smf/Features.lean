import FiveG.Smf.Service
import FiveG.SmPolicy.Shared
import FiveG.SmPolicy.Features
import FiveG.Amf.Conditions

/-! The features of the PDU session service of the SMF: how each side tells them, what each one brings, and the attributes and the notifications that exist only with one (29.502 6.1.8). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds someFeatureSupported)
open FiveG.SmPolicy (feature givesAttribute toTell valuesAlong)

/-! ## The table of the features -/

/-- A feature of the service: its number in `supportedFeatures`, its name, whether its implementation is mandatory, the types of node that take part, and what it brings.
From: 29.502 6.1.8
Differs: FiveG.Amf.AmfFeature, which has no types of node -/
structure SmfFeature where
  number : Nat
  name : String
  isMandatory : Bool := false
  sides : List String
  brings : String
def sessionFeatures : List SmfFeature := [
  ⟨1, "CIOT", false, ["AMF", "SMF"], "all the features for cellular IoT of 23.501 5.31: the RAT types NB-IoT and LTE-M, the Control Plane CIoT 5GS Optimisation, the rate control of user data, and the mobility in idle mode with data forwarding over N26"⟩,
  ⟨2, "MAPDU", false, ["SMF"], "the procedures of 23.501 and 23.502 for multi-access PDU sessions, with ATSSS"⟩,
  ⟨3, "DTSSA", false, ["AMF", "SMF"], "the procedures of 23.501 5.34 and of 23.502 4.23, for service areas of SMFs"⟩,
  ⟨4, "CARPT", false, ["AMF", "SMF"], "parameters that the SMF derives to assist the RAN, in the notification of the SM context status"⟩,
  ⟨5, "CTXTR", false, ["AMF", "SMF"], "the transfer of SMF contexts of 23.502 4.26"⟩,
  ⟨6, "VQOS", false, ["SMF"], "the QoS constraints of the visited network at the establishment of a home-routed PDU session, 23.502 4.3.2.2.2, and modifications of the QoS that the visited network starts, 23.502 4.3.3.3"⟩,
  ⟨7, "HOFAIL", true, ["AMF", "SMF"], "the notification, with the status UPDATED, that a handover between 3GPP and non-3GPP access failed"⟩,
  ⟨8, "ES3XX", true, ["AMF", "SMF"], "the handling of an answer 307 or 308 to any operation of the service"⟩,
  ⟨9, "DCE2ER", false, ["SMF"], "the redundant user plane paths from end to end with dual connectivity of 23.501 5.33.2.1"⟩,
  ⟨10, "AASN", true, ["AMF", "SMF"], "the notification that the PDU session is established at another anchor SMF"⟩,
  ⟨11, "EnEDGE", false, ["AMF", "SMF"], "the target DNAI, and the URIs of the SM context and of the PDU session from which the coordination with the AF is fetched, in the notifications and the creations"⟩,
  ⟨12, "SCPBU", false, ["SMF"], "n4InfoExt3 in the update from the anchor SMF, its answer and its errors, for a change of the anchor UPF and of the branching point or uplink classifier at the same time"⟩,
  ⟨13, "ENPN", false, ["AMF", "SMF"], "the remote provisioning of UEs in an onboarding network of 23.501 5.30.2.10.4 and 23.502 4.3.2.2.1"⟩,
  ⟨14, "SPAE", false, ["AMF", "SMF"], "the handling of what notifies the establishment and the end of SM policy associations, for a PCF for the UE that subscribes to them through the AMF and the SMF"⟩,
  ⟨15, "5GSAT", false, ["AMF", "SMF"], "the reports on satellite backhaul of 23.501 5.43.4"⟩,
  ⟨16, "UPIPE", false, ["AMF", "SMF"], "the integrity protection of the user plane with EPS of 23.502 4.11.1 and 4.11.5.3"⟩,
  ⟨17, "BIUMR", false, ["AMF", "SMF"], "a binding indication that is updated for several resource contexts, 29.500 6.12.1 and 5.2.3.2.6"⟩,
  ⟨18, "ACSCR", false, ["AMF", "SMF"], "the creation of an SM context without smfUri and hSmfUri when an I-SMF or a V-SMF is inserted or changed in another procedure than the establishment of a PDU session or a mobility from EPS"⟩,
  ⟨19, "PSETR", false, ["SMF"], "the selection of another peer SMF when the SMF finds that the first one failed"⟩,
  ⟨20, "DLSET", false, ["SMF"], "PDU session resources that several service instances of the SMF share"⟩,
  ⟨21, "N9FSC", false, ["SMF"], "the N9 forwarding tunnels between branching points or uplink classifiers of 23.502 4.23.9.4 and 4.23.9.5"⟩,
  ⟨22, "DTSSA-Ext1", false, ["SMF"], "the full list of the DNAIs of interest, those that the I-SMF does not support included, given by the anchor SMF or handled by the I-SMF"⟩,
  ⟨23, "5GSATB", false, ["AMF"], "the knowledge that the UE is behind a GEO satellite backhaul, and the identity of the satellite for the SMF"⟩,
  ⟨24, "HR-SBO", false, ["AMF", "SMF"], "the local routing in the visited network for the session breakout of 23.548 6.7"⟩,
  ⟨25, "N3GPS", false, ["AMF", "SMF"], "the switch of the path in non-3GPP access while two N2 connections are kept"⟩,
  ⟨26, "NSRP", false, ["AMF", "SMF"], "the replacement of network slices of 23.501 5.15.19"⟩,
  ⟨27, "UPCSMT", false, ["SMF"], "the suspension of the user plane connection of a UE in RRC suspend or in RRC inactive with long eDRX, and the request to the AMF to make the UE reachable when downlink data come"⟩,
  ⟨28, "PSER", false, ["SMF"], "an establishment that the AMF wants to be rejected, with the cause that the AMF gives"⟩,
  ⟨29, "SCID", true, ["SMF"], "charging identifiers that are texts"⟩,
  ⟨30, "PDUSH", false, ["SMF"], "the requirements of 23.501 5.37.5, with the QoS parameters of PDU sets and the protocol description for the uplink over N16 and N16a"⟩,
  ⟨31, "EMECI", false, ["SMF"], "the requirements of 23.501 5.37.3 or 5.37.4, with the request and the status of ECN marking and of congestion reports over N16 and N16a"⟩,
  ⟨32, "UEPSM", false, ["SMF"], "the requirements of 23.501 5.37.8, with the periodicity and the N6 jitter of the traffic over N16 and N16a"⟩,
  ⟨33, "SAR", false, ["AMF", "SMF"], "a PDU session whose slice is restricted to an area, and the indication of the AMF on it"⟩,
  ⟨34, "QME", false, ["AMF", "SMF"], "the capabilities of the NG-RAN to monitor the packet delay and the congestion, 23.501 5.45.1"⟩,
  ⟨35, "NLIRN16", false, ["SMF"], "the procedure of 29.502 5.2.2.8.3.12 to fetch the location of the UE over N16 and N16a"⟩,
  ⟨36, "ISMF-LOM", false, ["AMF", "SMF"], "the management of local offloading by an I-SMF of 23.548"⟩,
  ⟨37, "N1N2BGER", false, ["AMF", "SMF"], "N1 and N2 information in an answer 502 to the creation and the update of an SM context"⟩,
  ⟨38, "SUBDMIG", false, ["AMF", "SMF"], "the discovery of another UDM and the synchronisation with it after a migration of subscribers"⟩,
  ⟨39, "AMF-RESYNCHED", false, ["AMF", "SMF"], "the synchronisation of 23.527 6.7.4 after the AMF restored its data"⟩,
  ⟨40, "5GSAT-ACCESS", false, ["AMF"], "the knowledge that the gNB is on board of a satellite, and the identity of the satellite for the SMF"⟩,
  ⟨41, "AVABIT", false, ["AMF", "SMF"], "the capability of the NG-RAN to monitor the available bit rate of a GBR QoS flow, 23.501 5.45.1, and the attributes for it"⟩]
example : sessionFeatures.map (·.number) = List.range' 1 41 := by decide +kernel
/-- The deeds on features: a node supports one; it carries out what one brings. -/
def supportsIt : String := "supports a feature of Nsmf_PDUSession"
def carriesItOut : String := "supports what the feature of Nsmf_PDUSession brings"

/-- A feature that the table calls mandatory is supported: HOFAIL, ES3XX, AASN and SCID. `about`: the feature. -/
abbrev mandatorySessionFeatureIsSupported : Rule (AmfDeed "mandatory session feature is supported") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == supportsIt && sessionFeatures.any fun f => f.isMandatory && f.name == x.about && f.sides.contains x.nfType
  demands x := x.done
  respected := { nfType := "SMF", deed := supportsIt, about := "HOFAIL", done := true }
  broken := { nfType := "SMF", deed := supportsIt, about := "HOFAIL", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatorySessionFeatureIsSupported.watch : Watch mandatorySessionFeatureIsSupported where read := amfDeeds "mandatory session feature is supported"

/-- A node may support each of the features that the table calls optional. `about`: the feature. -/
abbrev sessionFeaturesAreOptional : Rule (AmfDeed "session features are optional") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == supportsIt && sessionFeatures.any fun f => !f.isMandatory && f.name == x.about && f.sides.contains x.nfType
  demands x := x.done
  respected := { nfType := "SMF", deed := supportsIt, about := "VQOS", done := true }
  broken := { nfType := "SMF", deed := supportsIt, about := "VQOS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionFeaturesAreOptional.watch : Watch sessionFeaturesAreOptional where read := amfDeeds "session features are optional"

/-- A node that supports a feature supports what the feature brings (`sessionFeatures`). `about`: the feature. -/
abbrev supportedSessionFeatureIsCarriedOut : Rule (AmfDeed "supported session feature is carried out") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == carriesItOut && x.holds ["it supports the feature"] && sessionFeatures.any fun f => f.name == x.about && f.sides.contains x.nfType
  demands x := x.done
  respected := { nfType := "SMF", deed := carriesItOut, about := "MAPDU", told := [("it supports the feature", true)], done := true }
  broken := { nfType := "AMF", deed := carriesItOut, about := "ES3XX", told := [("it supports the feature", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedSessionFeatureIsCarriedOut.watch : Watch supportedSessionFeatureIsCarriedOut where read := amfDeeds "supported session feature is carried out"

/-- What a node does or is, and the feature that it then supports, or tells that it supports: the feature, the circumstances, the types of node. -/
def featuresThatFollow : List (String × List String × List String) := [("ACSCR", ["it supports DTSSA"], ["AMF", "SMF"]),
  ("SCID", ["it is an H-SMF", "the SMF, the PCF and the CHF of its network handle charging identifiers that are texts"], ["SMF"]), ("SCID", ["it is a V-SMF", "the SMF and the CHF of its network handle charging identifiers that are texts"], ["SMF"])]

/-- A node that supports DTSSA supports ACSCR too. An H-SMF tells that it supports SCID when the SMF, the PCF and the CHF of its network handle charging identifiers that are texts; a V-SMF, when the SMF and the CHF of its network do (`featuresThatFollow`). `about`: the feature. -/
abbrev featuresFollowFromOthers : Rule (AmfDeed "features follow from others") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == supportsIt && featuresThatFollow.any fun (f, c, l) => f == x.about && l.contains x.nfType && x.holds c
  demands x := x.done
  respected := { nfType := "AMF", deed := supportsIt, about := "ACSCR", told := [("it supports DTSSA", true)], done := true }
  broken := { nfType := "AMF", deed := supportsIt, about := "ACSCR", told := [("it supports DTSSA", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresFollowFromOthers.watch : Watch featuresFollowFromOthers where read := amfDeeds "features follow from others"

/-- An SMF should support PSETR: the selection of another service instance of a peer SMF when this one fails. -/
abbrev reselectionOfPeersShouldBeSupported : Rule (AmfDeed "reselection of peers should be supported") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == supportsIt && x.about == "PSETR"
  demands x := x.done
  respected := { nfType := "SMF", deed := supportsIt, about := "PSETR", done := true }
  broken := { nfType := "SMF", deed := supportsIt, about := "PSETR", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectionOfPeersShouldBeSupported.watch : Watch reselectionOfPeersShouldBeSupported where read := amfDeeds "reselection of peers should be supported"

/-- What the descriptions of some features ask a node to do. -/
def featureDuties : List CommonDuty := [
  ⟨"registers CIOT in supportedFeatures of its profile in the NRF", [["it supports CIOT"]]⟩, ⟨"registers ENPN in supportedFeatures of its profile in the NRF", [["it supports ENPN"]]⟩,
  ⟨"rejects the establishment of the PDU session with the cause that the AMF gave", [["it supports PSER", "the AMF said that the establishment has to be rejected"]]⟩,
  ⟨"takes the slice of the PDU session as not restricted to an area any more", [["it supports SAR", "the UE moved from an AMF with SAR to one without it"]]⟩]

/-- An SMF registers CIOT and ENPN in its profile in the NRF when it supports them; with PSER it rejects an establishment as the AMF says; with SAR it takes the restriction of the slice for ended when the UE moves to an AMF without the feature (`featureDuties`). -/
abbrev smfDoesWhatItsFeaturesAsk : Rule (AmfDeed "smf does what its features ask") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue featureDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the slice of the PDU session as not restricted to an area any more", told := [("it supports SAR", true), ("the UE moved from an AMF with SAR to one without it", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the slice of the PDU session as not restricted to an area any more", told := [("it supports SAR", true), ("the UE moved from an AMF with SAR to one without it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfDoesWhatItsFeaturesAsk.watch : Watch smfDoesWhatItsFeaturesAsk where read := amfDeeds "smf does what its features ask"

/-- What a consumer that selects an SMF does when the PDU session needs a feature. -/
def selectionsWithFeature : List CommonDuty := [
  ⟨"selects an SMF that supports ENPN", [["it selects an SMF for a PDU session for the remote provisioning of a UE in an onboarding network"]]⟩,
  ⟨"selects an SMF that supports CIOT", [["it selects an SMF for a PDU session with the Control Plane CIoT 5GS Optimisation"]]⟩]

/-- A consumer selects an SMF that supports CIOT for a PDU session with the Control Plane CIoT 5GS Optimisation, and one that supports ENPN for the remote provisioning of a UE in an onboarding network (`selectionsWithFeature`). -/
abbrev smfIsSelectedByItsFeature : Rule (AmfDeed "smf is selected by its feature") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.isDue selectionsWithFeature
  demands x := x.done
  respected := { nfType := "AMF", deed := "selects an SMF that supports ENPN", told := [("it selects an SMF for a PDU session for the remote provisioning of a UE in an onboarding network", true)], done := true }
  broken := { nfType := "AMF", deed := "selects an SMF that supports ENPN", told := [("it selects an SMF for a PDU session for the remote provisioning of a UE in an onboarding network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfIsSelectedByItsFeature.watch : Watch smfIsSelectedByItsFeature where read := amfDeeds "smf is selected by its feature"

/-- What an SMF does not start towards a consumer that did not tell the feature. -/
def startedWithoutSupport : List CommonDuty := [
  ⟨"starts a transfer of the SMF context", [["the consumer did not tell that it supports CTXTR"]]⟩, ⟨"notifies that a handover between access types failed", [["the consumer did not tell that it supports HOFAIL"]]⟩,
  ⟨"notifies that the PDU session is at another anchor SMF", [["the consumer did not tell that it supports AASN"]]⟩]

/-- An SMF does not start the transfer of an SMF context without CTXTR, does not notify the failure of a handover between access types without HOFAIL, and does not notify another anchor SMF without AASN, as the features that the consumer told (`startedWithoutSupport`). -/
abbrev proceduresNeedTheFeatureOfTheConsumer : Rule (AmfDeed "procedures need the feature of the consumer") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.isDue startedWithoutSupport
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "starts a transfer of the SMF context", told := [("the consumer did not tell that it supports CTXTR", true)], done := false }
  broken := { nfType := "SMF", deed := "starts a transfer of the SMF context", told := [("the consumer did not tell that it supports CTXTR", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceduresNeedTheFeatureOfTheConsumer.watch : Watch proceduresNeedTheFeatureOfTheConsumer where read := amfDeeds "procedures need the feature of the consumer"

/-- The status notifications that need a feature of the consumer: the resource status, the causes of which one is given, or none when the status alone counts, and the feature. -/
def statusFeatures : List (String × List String × String) := [("TRANSFERRED", [], "CTXTR"), ("UPDATED", ["HO_FAILURE"], "HOFAIL"), ("ALT_ANCHOR_SMF", [], "AASN")]

/-- A notification to a consumer without the feature does not have the resource status that belongs to it (`statusFeatures`): TRANSFERRED without CTXTR, UPDATED for a handover that failed without HOFAIL, ALT_ANCHOR_SMF without AASN. -/
abbrev statusesNeedTheirFeature : Rule (CommonValue "statuses need their feature") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SmContextStatusNotification", "StatusNotification"].contains x.type && statusFeatures.any fun (_, _, f) => x.told.contains (feature f, false)
  demands x := (statusFeatures.any fun (s, l, f) => x.told.contains (feature f, false) && (valuesAlong ["statusInfo", "resourceStatus"] x.value).any (plainText · == s) && (l.isEmpty || (valuesAlong ["statusInfo", "cause"] x.value).any fun c => l.contains (plainText c))) == false
  respected := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [(feature "AASN", false)] }
  broken := { type := "SmContextStatusNotification", value := readJson "{\"statusInfo\":{\"resourceStatus\":\"ALT_ANCHOR_SMF\"}}", told := [(feature "AASN", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusesNeedTheirFeature.watch : Watch statusesNeedTheirFeature where read := sessionValues "statuses need their feature"

/-! ## How the features are told -/

/-- The consumer changes: a new AMF, V-SMF or I-SMF takes over. -/
def consumerChanges {a : String} (x : AmfSent a) : Bool := asksFor x [.updateContext] && x.is amfChange || asksFor x [.updateSession] && (x.is vsmfChanged || x.is ismfChanged)

/-- A consumer that supports a feature of the service tells it with `supportedFeatures` in its request to create an SM context or a PDU session, and, when it is a new AMF, V-SMF or I-SMF, in the request to update them that makes it the consumer. -/
abbrev consumersTellTheirSessionFeatures : Rule (AmfSent "consumers tell their session features") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.byNf && x.is someFeatureSupported && (asksFor x [.createContext, .createSession] || consumerChanges x)
  demands x := x.json.has "supportedFeatures"
  respected := { sent := sessionAsk .createSession "{\"supportedFeatures\":\"80\"}", told := [(someFeatureSupported, true)] }
  broken := { sent := sessionAsk .updateContext "{}", told := [(someFeatureSupported, true), (amfChange, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersTellTheirSessionFeatures.watch : Watch consumersTellTheirSessionFeatures where read := amfMessages "consumers tell their session features"

/-- The SMF gives the supported features with `supportedFeatures` in its answer that confirms the creation of an SM context or of a PDU session, or its update by a new consumer, when the request told features. -/
abbrev smfAnswersWithTheFeatures : Rule (AmfSent "smf answers with the features") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.askedJson.has "supportedFeatures" && grants x [.createContext, .createSession, .updateContext, .updateSession]
  demands x := x.json.has "supportedFeatures"
  respected := { sent := sessionAnswer .createSession 201 "{\"supportedFeatures\":\"80\"}" (asked := "{\"supportedFeatures\":\"80\"}") }
  broken := { sent := sessionAnswer .createSession 201 "{}" (asked := "{\"supportedFeatures\":\"80\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAnswersWithTheFeatures.watch : Watch smfAnswersWithTheFeatures where read := amfMessages "smf answers with the features"

/-- When another SMF of the same set takes over, it may leave `supportedFeatures` out of its update request, since it supports the same features. -/
abbrev newSmfOfTheSetMayBeSilent : Rule (AmfSent "new smf of the set may be silent") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.byNf && asksFor x [.updateContext, .updateSession, .updateVisited] && x.is "another SMF of the same set took over"
  demands x := !x.json.has "supportedFeatures"
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\"}", told := [("another SMF of the same set took over", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"supportedFeatures\":\"80\"}", told := [("another SMF of the same set took over", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSmfOfTheSetMayBeSilent.watch : Watch newSmfOfTheSetMayBeSilent where read := amfMessages "new smf of the set may be silent"

/-- `supportedFeatures` has the bit of each feature that the sender has to tell, and of no other one, by the numbers of `sessionFeatures`: the first one is 1. -/
abbrev sessionFeatureMaskIsTrue : Rule (CommonValue "session feature mask is true") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩,
    ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isOf sessionObjects && x.value.has "supportedFeatures" && x.told.any fun (c, _) => sessionFeatures.any fun f => toTell f.name == c
  demands x := sessionFeatures.all fun f => !x.told.contains (toTell f.name, !featureIn (x.text "supportedFeatures") f.number)
  respected := { type := "PduSessionCreateData", value := readJson "{\"supportedFeatures\":\"80\"}", told := [((toTell "ES3XX"), true)] }
  broken := { type := "PduSessionCreateData", value := readJson "{\"supportedFeatures\":\"40\"}", told := [((toTell "ES3XX"), true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionFeatureMaskIsTrue.watch : Watch sessionFeatureMaskIsTrue where read := sessionValues "session feature mask is true"

/-- The features of the service are negotiated between the SMF and its consumer with the mechanism of 29.500 6.6, and the SMF determines with it which ones are supported. -/
abbrev sessionFeaturesAreNegotiated : Rule (AmfDeed "session features are negotiated") where
  sources := [⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && ["negotiates features of Nsmf_PDUSession as 29.500 6.6 says", "determines the supported features of Nsmf_PDUSession as 29.500 6.6 says"].contains x.deed
  demands x := x.done
  respected := { nfType := "SMF", deed := "negotiates features of Nsmf_PDUSession as 29.500 6.6 says", done := true }
  broken := { nfType := "SMF", deed := "determines the supported features of Nsmf_PDUSession as 29.500 6.6 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionFeaturesAreNegotiated.watch : Watch sessionFeaturesAreNegotiated where read := amfDeeds "session features are negotiated"

/-! ## What exists only with a feature -/

/-- The attributes that exist only with a feature, or with one of several: the type, the attributes, the features. These are the entries of the column on applicability. -/
def attributesWithFeature : List (String × List String × List String) := [
  ("SmContextCreateData", ["altSnssai", "altHplmnSnssai"], ["NSRP"]), ("SmContextCreateData", ["additionalAnType", "maRequestInd", "maNwUpgradeInd"], ["MAPDU"]),
  ("SmContextCreateData", ["smfUri", "smfId", "additionalSmfUri", "additionalSmfId", "n2SmInfo", "n2SmInfoType", "n2SmInfoExt1", "n2SmInfoTypeExt1", "smContextRef", "smContextSmfPlmnId", "smContextSmfId", "smContextSmfSetId", "smContextSmfServiceSetId", "smContextSmfBinding", "upCnxState", "ranUnchangedInd", "smfBindingInfo"], ["DTSSA"]),
  ("SmContextCreateData", ["cpCiotEnabled", "cpOnlyInd", "invokeNef", "smallDataRateStatus", "apnRateStatus", "extendedNasSmTimerInd", "dlDataWaitingInd", "ddnFailureSubs"], ["CIOT"]),
  ("SmContextCreateData", ["n3gPathSwitchSupportInd"], ["N3GPS"]), ("SmContextCreateData", ["smfTransferInd", "oldSmfId"], ["CTXTR"]), ("SmContextCreateData", ["oldSmContextRef"], ["CTXTR", "EnEDGE"]),
  ("SmContextCreateData", ["targetDnai"], ["EnEDGE", "HR-SBO"]), ("SmContextCreateData", ["pvsInfo", "onboardingInd"], ["ENPN"]), ("SmContextCreateData", ["oldPduSessionRef"], ["EnEDGE"]),
  ("SmContextCreateData", ["smPolicyNotifyInd", "pcfUeCallbackInfo"], ["SPAE"]), ("SmContextCreateData", ["satelliteBackhaulCat"], ["5GSAT"]), ("SmContextCreateData", ["upipSupported"], ["UPIPE"]),
  ("SmContextCreateData", ["geoSatelliteId"], ["5GSATB"]), ("SmContextCreateData", ["servingSatelliteId"], ["5GSAT-ACCESS"]), ("SmContextCreateData", ["hrsboAllowedInd"], ["HR-SBO"]),
  ("SmContextCreateData", ["estabRejectionInd", "estabRejectionCause"], ["PSER"]), ("SmContextCreateData", ["sliceAreaRestrictInd"], ["SAR"]),
  ("SmContextCreateData", ["qosMonitoringPdSupported", "qosMonitoringPdMethods", "qosMonitoringCongestionSupported"], ["QME"]), ("SmContextCreateData", ["availBitRateMonSupported"], ["AVABIT"]),
  ("SmContextCreateData", ["localOffloadingMgtAllowedInd"], ["ISMF-LOM"]), ("SmContextCreatedData", ["smfUri", "selectedSmfId", "selectedOldSmfId"], ["DTSSA"]),
  ("SmContextUpdateData", ["additionalAnType", "anTypeToReactivate", "maReleaseInd", "maNwUpgradeInd", "maRequestInd"], ["MAPDU"]),
  ("SmContextUpdateData", ["n9ForwardingTunnel", "n9DlForwardingTnlList", "n9UlForwardingTnlList"], ["DTSSA"]), ("SmContextUpdateData", ["n9DlForwardingTunnel", "n9InactivityTimer"], ["N9FSC"]),
  ("SmContextUpdateData", ["n3gPathSwitchExecutionInd"], ["N3GPS"]), ("SmContextUpdateData", ["moExpDataCounter", "extendedNasSmTimerInd", "forwardingFTeid", "forwardingBearerContexts", "ddnFailureSubs"], ["CIOT"]),
  ("SmContextUpdateData", ["smPolicyNotifyInd", "pcfUeCallbackInfo"], ["SPAE"]), ("SmContextUpdateData", ["satelliteBackhaulCat"], ["5GSAT"]), ("SmContextUpdateData", ["geoSatelliteId"], ["5GSATB"]),
  ("SmContextUpdateData", ["servingSatelliteId"], ["5GSAT-ACCESS"]), ("SmContextUpdateData", ["altSnssai", "altHplmnSnssai", "nsReplTerminInd"], ["NSRP"]), ("SmContextUpdateData", ["sliceAreaRestrictInd"], ["SAR"]),
  ("SmContextUpdateData", ["qosMonitoringPdSupported", "qosMonitoringPdMethods", "qosMonitoringCongestionSupported"], ["QME"]), ("SmContextUpdateData", ["availBitRateMonSupported"], ["AVABIT"]),
  ("SmContextUpdateData", ["udmGroupId"], ["SUBDMIG"]), ("SmContextUpdateData", ["amfResynchedInd"], ["AMF-RESYNCHED"]), ("SmContextUpdateData", ["localOffloadingMgtAllowedInd"], ["ISMF-LOM"]),
  ("SmContextUpdatedData", ["n3DlForwardingTnlList", "n3UlForwardingTnlList", "selectedSmfId", "selectedOldSmfId"], ["DTSSA"]), ("SmContextUpdatedData", ["n9UlForwardingTunnel"], ["N9FSC"]),
  ("SmContextUpdatedData", ["maAcceptedInd"], ["MAPDU"]), ("SmContextUpdatedData", ["forwardingFTeid", "forwardingBearerContexts"], ["CIOT"]), ("SmContextReleaseData", ["ismfReleaseOnly"], ["DTSSA"]),
  ("SmContextRetrieveData", ["smContextType"], ["DTSSA", "CTXTR", "EnEDGE"]), ("SmContextRetrieveData", ["servingNetwork", "ranUnchangedInd"], ["DTSSA"]),
  ("SmContextRetrieveData", ["storedOffloadIds"], ["HR-SBO", "ISMF-LOM"]), ("SmContextStatusNotification", ["smallDataRateStatus", "apnRateStatus", "ddnFailureStatus", "notifyCorrelationIdsForddnFailure"], ["CIOT"]),
  ("SmContextStatusNotification", ["newIntermediateSmfId"], ["ES3XX"]), ("SmContextStatusNotification", ["newSmfId"], ["CTXTR", "ES3XX"]), ("SmContextStatusNotification", ["newSmfSetId", "oldSmfId"], ["CTXTR"]),
  ("SmContextStatusNotification", ["oldSmContextRef"], ["CTXTR", "EnEDGE"]), ("SmContextStatusNotification", ["altAnchorSmfUri", "altAnchorSmfId"], ["AASN"]),
  ("SmContextStatusNotification", ["targetDnaiInfo", "oldPduSessionRef"], ["EnEDGE"]), ("SmContextStatusNotification", ["targetDnai"], ["HR-SBO"]), ("PduSessionCreateData", ["altSnssai"], ["NSRP"]),
  ("PduSessionCreateData", ["hplmnSnssai", "ismfId", "ismfPduSessionUri", "icnTunnelInfo", "n9ForwardingTunnelInfo", "pcfId", "iSmfServiceInstanceId", "dnaiList", "presenceInLadn", "secondaryRatUsageInfo", "upSecurityInfo"], ["DTSSA"]),
  ("PduSessionCreateData", ["additionalCnTunnelInfo", "additionalAnType", "maRequestInd", "maNwUpgradeInd"], ["MAPDU"]), ("PduSessionCreateData", ["smfChargingId"], ["SCID"]),
  ("PduSessionCreateData", ["cpCiotEnabled", "cpOnlyInd", "invokeNef", "smallDataRateStatus", "apnRateStatus", "dlServingPlmnRateCtl"], ["CIOT"]), ("PduSessionCreateData", ["vplmnQos"], ["VQOS"]),
  ("PduSessionCreateData", ["oldSmContextRef", "oldPduSessionRef"], ["EnEDGE"]), ("PduSessionCreateData", ["redundantPduSessionInfo"], ["DCE2ER"]),
  ("PduSessionCreateData", ["smPolicyNotifyInd", "pcfUeCallbackInfo"], ["SPAE"]), ("PduSessionCreateData", ["satelliteBackhaulCat"], ["5GSAT"]), ("PduSessionCreateData", ["upipSupported"], ["UPIPE"]),
  ("PduSessionCreateData", ["hrsboInfo", "ecsAddrConfigInfos"], ["HR-SBO"]), ("PduSessionCreateData", ["localOffloadMgtInfo"], ["ISMF-LOM"]), ("PduSessionCreateData", ["pduSetSupportInd"], ["PDUSH"]),
  ("PduSessionCreateData", ["ecnMarkingCongestionInfoStatus"], ["EMECI"]), ("PduSessionCreateData", ["qosMonitoringPdSupported", "qosMonitoringPdMethods", "qosMonitoringCongestionSupported"], ["QME"]),
  ("PduSessionCreateData", ["availBitRateMonSupported"], ["AVABIT"]), ("PduSessionCreatedData", ["cnTunnelInfo", "smfInstanceId", "smfServiceInstanceId", "ipv6MultiHomingInd", "ipv6Index", "dnAaaAddress"], ["DTSSA"]),
  ("PduSessionCreatedData", ["additionalCnTunnelInfo", "maAcceptedInd"], ["MAPDU"]), ("PduSessionCreatedData", ["dnaiList"], ["DTSSA", "DTSSA-Ext1"]), ("PduSessionCreatedData", ["homeProvidedSmfChargingId"], ["SCID"]),
  ("PduSessionCreatedData", ["nefExtBufSupportInd", "smallDataRateControlEnabled"], ["CIOT"]), ("PduSessionCreatedData", ["redundantPduSessionInfo"], ["DCE2ER"]), ("PduSessionCreatedData", ["hrsboInfo"], ["HR-SBO"]),
  ("PduSessionCreatedData", ["localOffloadMgtInfo"], ["ISMF-LOM"]),
  ("HsmfUpdateData", ["icnTunnelInfo", "psaInfo", "ulclBpInfo", "n4Info", "n4InfoExt1", "n4InfoExt2", "presenceInLadn", "vsmfPduSessionUri", "ismfPduSessionUri", "vsmfId", "ismfId", "vSmfServiceInstanceId", "iSmfServiceInstanceId", "dnaiList"], ["DTSSA"]),
  ("HsmfUpdateData", ["additionalCnTunnelInfo", "additionalAnType", "maReleaseInd", "maNwUpgradeInd", "maRequestInd", "unavailableAccessInd"], ["MAPDU"]),
  ("HsmfUpdateData", ["dlServingPlmnRateCtl", "moExpDataCounter"], ["CIOT"]), ("HsmfUpdateData", ["vplmnQos"], ["VQOS"]), ("HsmfUpdateData", ["smPolicyNotifyInd", "pcfUeCallbackInfo"], ["SPAE"]),
  ("HsmfUpdateData", ["satelliteBackhaulCat"], ["5GSAT"]), ("HsmfUpdateData", ["ecsAddrConfigInfos", "hrsboInfo"], ["HR-SBO"]), ("HsmfUpdateData", ["localOffloadMgtInfo"], ["ISMF-LOM"]),
  ("HsmfUpdateData", ["altSnssai", "nsReplTerminInd"], ["NSRP"]), ("HsmfUpdateData", ["pduSetSupportInd"], ["PDUSH"]), ("HsmfUpdateData", ["ecnMarkingCongestionInfoStatus"], ["EMECI"]),
  ("HsmfUpdateData", ["qosMonitoringPdSupported", "qosMonitoringPdMethods", "qosMonitoringCongestionSupported"], ["QME"]), ("HsmfUpdateData", ["availBitRateMonSupported"], ["AVABIT"]),
  ("HsmfUpdateData", ["udmGroupId"], ["SUBDMIG"]), ("HsmfUpdateData", ["amfResynchedInd"], ["AMF-RESYNCHED"]),
  ("HsmfUpdatedData", ["n4Info", "n4InfoExt1", "n4InfoExt2", "homeProvidedChargingId", "ipv6MultiHomingInd"], ["DTSSA"]), ("HsmfUpdatedData", ["dnaiList"], ["DTSSA", "DTSSA-Ext1"]),
  ("HsmfUpdatedData", ["homeProvidedSmfChargingId"], ["DTSSA", "SCID"]), ("HsmfUpdatedData", ["hrsboInfo"], ["HR-SBO"]), ("HsmfUpdatedData", ["localOffloadMgtInfo"], ["ISMF-LOM"]),
  ("ReleaseData", ["n4Info", "n4InfoExt1", "n4InfoExt2"], ["DTSSA"]), ("VsmfUpdateData", ["maReleaseInd", "maAcceptedInd", "additionalCnTunnelInfo"], ["MAPDU"]),
  ("VsmfUpdateData", ["dnaiList"], ["DTSSA", "DTSSA-Ext1"]), ("VsmfUpdateData", ["n4Info", "n4InfoExt1", "n4InfoExt2", "qosMonitoringInfo"], ["DTSSA"]), ("VsmfUpdateData", ["n4InfoExt3"], ["SCPBU"]),
  ("VsmfUpdateData", ["smallDataRateControlEnabled"], ["CIOT"]), ("VsmfUpdateData", ["n9DataForwardingInd", "n9InactivityTimer"], ["N9FSC"]), ("VsmfUpdateData", ["hrsboInfo"], ["HR-SBO"]),
  ("VsmfUpdateData", ["localOffloadMgtInfo"], ["ISMF-LOM"]), ("VsmfUpdateData", ["altHplmnSnssai", "pduSessionRetainInd"], ["NSRP"]), ("VsmfUpdateData", ["netLocInfoReqInd"], ["NLIRN16"]),
  ("VsmfUpdatedData", ["n4Info", "n4InfoExt1", "n4InfoExt2"], ["DTSSA"]), ("VsmfUpdatedData", ["n4InfoExt3"], ["SCPBU"]), ("VsmfUpdatedData", ["ecnMarkingCongestionInfoStatus"], ["EMECI"]),
  ("VsmfUpdatedData", ["pduSetSupportInd"], ["PDUSH"]), ("VsmfUpdatedData", ["qosMonitoringPdSupported", "qosMonitoringPdMethods", "qosMonitoringCongestionSupported"], ["QME"]),
  ("VsmfUpdatedData", ["availBitRateMonSupported"], ["AVABIT"]), ("StatusNotification", ["smallDataRateStatus", "apnRateStatus"], ["CIOT"]), ("StatusNotification", ["targetDnaiInfo", "oldPduSessionRef"], ["EnEDGE"]),
  ("StatusNotification", ["newSmfId", "epsPdnCnxInfo"], ["ES3XX"]), ("QosFlowSetupItem", ["protocDesc"], ["PDUSH"]), ("QosFlowSetupItem", ["associatedAnType"], ["MAPDU"]),
  ("QosFlowSetupItem", ["ecnMarkingCongestInfoReq"], ["EMECI"]), ("QosFlowAddModifyRequestItem", ["protocDesc"], ["PDUSH"]), ("QosFlowAddModifyRequestItem", ["associatedAnType"], ["MAPDU"]),
  ("QosFlowAddModifyRequestItem", ["ecnMarkingCongestInfoReq"], ["EMECI"]), ("QosFlowAddModifyRequestItem", ["tscaiUl", "tscaiDl"], ["UEPSM"]), ("QosFlowProfile", ["pduSetQosDl", "pduSetQosUl"], ["PDUSH"]),
  ("GbrQosFlowInformation", ["availBitrateMonReq"], ["AVABIT"]), ("SmContextRetrievedData", ["smContext"], ["DTSSA"]), ("SmContextRetrievedData", ["smallDataRateStatus", "apnRateStatus", "dlDataWaitingInd"], ["CIOT"]),
  ("SmContextRetrievedData", ["afCoordinationInfo"], ["EnEDGE"]), ("TunnelInfo", ["anType"], ["MAPDU"]), ("StatusInfo", ["cnAssistedRanPara"], ["CARPT"]), ("StatusInfo", ["anType"], ["HOFAIL"]),
  ("VsmfUpdateError", ["n4Info", "n4InfoExt1", "n4InfoExt2"], ["DTSSA"]), ("VsmfUpdateError", ["n4InfoExt3"], ["SCPBU"]), ("SmContext", ["altSnssai", "altHplmnSnssai"], ["NSRP"]),
  ("SmContext", ["smfChargingId"], ["SCID"]), ("SmContext", ["fullDnaiList"], ["DTSSA-Ext1"]),
  ("SmContext", ["hrsboAuthResult", "hDnsAddr", "hPlmnAddr", "vplmnOffloadingInfoList", "vplmnDlAmbr", "targetDnai"], ["HR-SBO"]),
  ("SmContext", ["offloadIds", "easInfoToRefresh", "trafficInfluInfo"], ["HR-SBO", "ISMF-LOM"]), ("SmContext", ["localOffloadingMgtAllowedInd", "dnsAddr", "psaUpfAddr", "localOffloadingInfoList"], ["ISMF-LOM"]),
  ("N4Information", ["n9UlPdrIdList"], ["N9FSC"]), ("SmContextReleasedData", ["smallDataRateStatus", "apnRateStatus"], ["CIOT"]), ("ReleasedData", ["smallDataRateStatus", "apnRateStatus"], ["CIOT"]),
  ("ReleasedData", ["n4Info", "n4InfoExt1", "n4InfoExt2"], ["DTSSA"]), ("SendMoDataReqData", ["moData", "moExpDataCounter", "ueLocation"], ["CIOT"]),
  ("TransferMoDataReqData", ["moData", "moExpDataCounter", "ueLocation"], ["CIOT"]), ("TransferMtDataReqData", ["mtData"], ["CIOT"]), ("TransferMtDataAddInfo", ["maxWaitingTime"], ["CIOT"]),
  ("RetrieveData", ["smallDataRateStatusReq"], ["CIOT"]), ("RetrieveData", ["pduSessionContextType"], ["EnEDGE"]), ("RetrievedData", ["smallDataRateStatus"], ["CIOT"]),
  ("RetrievedData", ["afCoordinationInfo"], ["EnEDGE"]), ("EcnMarkingCongestionInfoReq", ["ecnMarkingRanReq", "ecnMarkingUpfReq", "congestionInfoReq"], ["EMECI"]),
  ("EcnMarkingCongestionInfoStatus", ["qfi", "activationStatus"], ["EMECI"]), ("TscAssistanceInformation", ["periodicity", "n6JitterInformation"], ["UEPSM"]),
  ("N6JitterInformation", ["lowerJitterInfo", "higherJitterInfo"], ["UEPSM"])]
/-- The attributes of this value none of whose features is in use. -/
def attributesWithoutFeature {a : String} (x : CommonValue a) : List String := (attributesWithFeature.filter fun (t, _, l) => t == x.type && l.all fun f => x.told.contains (feature f, false)).flatMap (·.2.1)

/-- An attribute with a feature in the column on applicability is left out when this feature is not in use; one with several features, when none of them is (`attributesWithFeature`). -/
abbrev sessionAttributesNeedTheirFeature : Rule (CommonValue "session attributes need their feature") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.6.2.3"⟩, ⟨"29.502", "6.1.6.2.4"⟩, ⟨"29.502", "6.1.6.2.5"⟩, ⟨"29.502", "6.1.6.2.6"⟩, ⟨"29.502", "6.1.6.2.7"⟩, ⟨"29.502", "6.1.6.2.8"⟩,
    ⟨"29.502", "6.1.6.2.9"⟩, ⟨"29.502", "6.1.6.2.10"⟩, ⟨"29.502", "6.1.6.2.11"⟩, ⟨"29.502", "6.1.6.2.12"⟩, ⟨"29.502", "6.1.6.2.13"⟩, ⟨"29.502", "6.1.6.2.15"⟩, ⟨"29.502", "6.1.6.2.16"⟩,
    ⟨"29.502", "6.1.6.2.17"⟩, ⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.22"⟩, ⟨"29.502", "6.1.6.2.23"⟩, ⟨"29.502", "6.1.6.2.27"⟩, ⟨"29.502", "6.1.6.2.28"⟩,
    ⟨"29.502", "6.1.6.2.29"⟩, ⟨"29.502", "6.1.6.2.30"⟩, ⟨"29.502", "6.1.6.2.39"⟩, ⟨"29.502", "6.1.6.2.43"⟩, ⟨"29.502", "6.1.6.2.45"⟩, ⟨"29.502", "6.1.6.2.46"⟩, ⟨"29.502", "6.1.6.2.47"⟩,
    ⟨"29.502", "6.1.6.2.50"⟩, ⟨"29.502", "6.1.6.2.51"⟩, ⟨"29.502", "6.1.6.2.53"⟩, ⟨"29.502", "6.1.6.2.56"⟩, ⟨"29.502", "6.1.6.2.57"⟩, ⟨"29.502", "6.1.6.2.75"⟩, ⟨"29.502", "6.1.6.2.76"⟩,
    ⟨"29.502", "6.1.6.2.77"⟩, ⟨"29.502", "6.1.6.2.78"⟩, ⟨"29.502", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(attributesWithoutFeature x).isEmpty
  demands x := (attributesWithoutFeature x).any (givesAttribute x) == false
  respected := { type := "RetrievedData", value := readJson "{}", told := [(feature "CIOT", false)] }
  broken := { type := "RetrievedData", value := readJson "{\"smallDataRateStatus\":{}}", told := [(feature "CIOT", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAttributesNeedTheirFeature.watch : Watch sessionAttributesNeedTheirFeature where read := sessionValues "session attributes need their feature"

/-- With ACSCR, an AMF may leave out `smfUri` and `hSmfUri` when an I-SMF or a V-SMF is inserted or changed, in another procedure than the establishment of a PDU session or a mobility from EPS. -/
abbrev anchorUrisMayBeLeftOut : Rule (CommonValue "anchor uris may be left out") where
  sources := [⟨"29.502", "6.1.6.2.2"⟩, ⟨"29.502", "6.1.8"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.type == "SmContextCreateData" && x.holds [anchorLeftOut] && [ismfInserted, ismfChanged, vsmfInserted, vsmfChanged].any (fun c => x.holds [c]) && ![establishes, epsIdle, epsHandover].any fun c => x.holds [c]
  demands x := !x.value.has "smfUri" && !x.value.has "hSmfUri"
  respected := { type := "SmContextCreateData", value := readJson "{}", told := [(anchorLeftOut, true), (vsmfChanged, true)] }
  broken := { type := "SmContextCreateData", value := readJson "{\"hSmfUri\":\"https://smf2.example.com/nsmf-pdusession/v1\"}", told := [(anchorLeftOut, true), (vsmfChanged, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUrisMayBeLeftOut.watch : Watch anchorUrisMayBeLeftOut where read := sessionValues "anchor uris may be left out"

end FiveG.Smf
