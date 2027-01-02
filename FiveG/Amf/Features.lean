import FiveG.Amf.Communication
import FiveG.CommonData.Readings
import FiveG.SmPolicy.Features

/-! The features of the communication service of the AMF: how each side tells them, what each one brings, and the attributes and values that exist only with one (29.518 6.1.8). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (feature givesAttribute toTell)

/-! ## The table of the features -/

/-- What a feature is: its number in `supportedFeatures`, its name, whether its implementation is mandatory, and what it brings.
From: 29.518 6.1.8 -/
structure AmfFeature where
  number : Nat
  name : String
  isMandatory : Bool := false
  brings : String
def commFeatures : List AmfFeature := [
  ⟨1, "DTSSA", false, "the procedures of 23.501 5.34 and of 23.502 4.23, for service areas of SMFs"⟩,
  ⟨2, "ENS", false, "the procedures of 23.501 5.15.7 on network slices, with the operation RelocateUEContext"⟩,
  ⟨3, "CIOT", false, "all the features for cellular IoT of 23.501 5.31: the RAT types NB-IoT and LTE-M, the Control Plane CIoT 5GS Optimisation, and the rate control of user data"⟩,
  ⟨4, "MAPDU", false, "the procedures of multi-access PDU sessions, with ATSSS"⟩,
  ⟨5, "NPN", false, "information on non-public networks, and an error answer with a binary part to the creation of a UE context in an N2 handover between AMFs"⟩,
  ⟨6, "ELCS", false, "enhanced location services, with an LCS message sent over the access type that the LMF asks for"⟩,
  ⟨7, "ES3XX", true, "the handling of an answer 307 or 308 to any operation of the service"⟩,
  ⟨8, "EAEA", false, "the update of the mapping between EPS bearer identity and ARP in an EBI assignment"⟩,
  ⟨9, "ProSe", false, "UE policy and N2 information for 5G ProSe"⟩,
  ⟨10, "UAV", false, "the procedure UUAA-MM of 23.256"⟩,
  ⟨11, "SPAE", false, "the handling of what notifies the establishment and the end of SM policy associations, for a PCF for the UE that subscribes to them through the AMF and the SMF"⟩,
  ⟨12, "eNPN", false, "the registration of a UE for onboarding in an SNPN"⟩,
  ⟨13, "3GA-N3GA-HO", false, "the old access type in targetAccess when the N2 resources of a PDU session are released in the old access, in a handover between 3GPP and non-3GPP access"⟩,
  ⟨14, "PAR-NS", false, "network slices that are partially allowed or partially rejected"⟩,
  ⟨15, "NTSSM", false, "the transfer of information on the timing synchronisation status, and subscriptions to it"⟩,
  ⟨16, "RACS", false, "the signalling optimisation of the UE radio capabilities of 23.501 5.4.4.1a"⟩,
  ⟨17, "Ranging_SL", false, "UE policy and N2 information for ranging and sidelink positioning"⟩,
  ⟨18, "A2X", false, "UE policy and N2 information for A2X communication"⟩,
  ⟨19, "AoV-En", false, "areas of validity with ranges of tracking areas"⟩,
  ⟨20, "ASUC", false, "analytics subscriptions in the context of a UE"⟩,
  ⟨21, "SliceUsageCtrl", false, "the control of the usage of network slices of 23.501 5.15.15"⟩,
  ⟨22, "ProSe_Multihop", false, "the indications on the authorisation of a UE for multi-hop 5G ProSe relays"⟩]
example : commFeatures.map (·.number) = List.range' 1 22 := by decide +kernel

/-- The one feature that the table calls mandatory, ES3XX, is supported. `about`: the feature. -/
abbrev mandatoryFeatureIsSupported : Rule (AmfDeed "mandatory feature is supported") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a feature of Namf_Communication" && commFeatures.any fun f => f.isMandatory && f.name == x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a feature of Namf_Communication", about := "ES3XX", done := true }
  broken := { nfType := "AMF", deed := "supports a feature of Namf_Communication", about := "ES3XX", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryFeatureIsSupported.watch : Watch mandatoryFeatureIsSupported where read := amfDeeds "mandatory feature is supported"

/-- An AMF or a consumer may support each of the features that the table calls optional: all but ES3XX. `about`: the feature. -/
abbrev commFeaturesAreOptional : Rule (AmfDeed "comm features are optional") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && x.deed == "supports a feature of Namf_Communication" && commFeatures.any fun f => !f.isMandatory && f.name == x.about
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a feature of Namf_Communication", about := "RACS", done := true }
  broken := { nfType := "AMF", deed := "supports a feature of Namf_Communication", about := "RACS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commFeaturesAreOptional.watch : Watch commFeaturesAreOptional where read := amfDeeds "comm features are optional"

/-- An AMF that supports a feature supports what the feature brings (`commFeatures`); for ES3XX, this is for a consumer, which then handles a redirection of every operation. `about`: the feature. -/
abbrev supportedCommFeatureIsCarriedOut : Rule (AmfDeed "supported comm feature is carried out") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := (if x.about == "ES3XX" then x.isNf && x.nfType != "AMF" else x.isAmf) && x.deed == "supports what the feature brings" && x.holds ["it supports the feature"] && commFeatures.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports what the feature brings", about := "UAV", told := [("it supports the feature", true)], done := true }
  broken := { nfType := "SMF", deed := "supports what the feature brings", about := "ES3XX", told := [("it supports the feature", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportedCommFeatureIsCarriedOut.watch : Watch supportedCommFeatureIsCarriedOut where read := amfDeeds "supported comm feature is carried out"

/-- What a node does, and the feature that it then supports. -/
def featuresFollowed : List (String × String × List String) := [("3GA-N3GA-HO", "it supports the handover between 3GPP and non-3GPP access", ["AMF", "SMF"]), ("ASUC", "it supports analytics subscriptions in the context of a UE", ["AMF"])]

/-- An AMF or an SMF that supports the handover between 3GPP and non-3GPP access supports 3GA-N3GA-HO; an AMF that supports analytics subscriptions in the context of a UE supports ASUC (`featuresFollowed`). `about`: the feature. -/
abbrev capabilityIsToldByItsFeature : Rule (AmfDeed "capability is told by its feature") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.isNf && x.deed == "supports a feature of Namf_Communication" && featuresFollowed.any fun (f, c, l) => f == x.about && l.contains x.nfType && x.holds [c]
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports a feature of Namf_Communication", about := "ASUC", told := [("it supports analytics subscriptions in the context of a UE", true)], done := true }
  broken := { nfType := "SMF", deed := "supports a feature of Namf_Communication", about := "3GA-N3GA-HO", told := [("it supports the handover between 3GPP and non-3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityIsToldByItsFeature.watch : Watch capabilityIsToldByItsFeature where read := amfDeeds "capability is told by its feature"

/-- What an AMF with the feature ASUC does with analytics subscriptions in an inter-AMF mobility. -/
def analyticsDuties : List CommonDuty := [
  ⟨"puts its analytics subscriptions in the UE context for the target AMF", [["it supports ASUC", "the target AMF supports ASUC", "it has analytics subscriptions on the UE"]]⟩,
  ⟨"tells the source AMF which analytics subscriptions it does not take over", [["it supports ASUC", "it does not take over an analytics subscription of the UE context"]]⟩,
  ⟨"ends the analytics subscriptions that the target AMF does not take over", [["it supports ASUC", "the target AMF told which analytics subscriptions it does not take over"]]⟩]

/-- With the feature ASUC, a source AMF gives its analytics subscriptions on the UE to a target AMF that supports the feature too; the target AMF tells the source AMF which ones it does not take over; the source AMF ends these. -/
abbrev analyticsSubscriptionsMoveOrEnd : Rule (AmfDeed "analytics subscriptions move or end") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue analyticsDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "ends the analytics subscriptions that the target AMF does not take over", told := [("it supports ASUC", true), ("the target AMF told which analytics subscriptions it does not take over", true)], done := true }
  broken := { nfType := "AMF", deed := "ends the analytics subscriptions that the target AMF does not take over", told := [("it supports ASUC", true), ("the target AMF told which analytics subscriptions it does not take over", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def analyticsSubscriptionsMoveOrEnd.watch : Watch analyticsSubscriptionsMoveOrEnd where read := amfDeeds "analytics subscriptions move or end"

/-! ## How the features are told -/

/-- The requests in which a consumer tells its features. -/
def negotiatingOps : List CommOp := [.transferMessage, .subscribeMessages, .subscribeNonUe, .transferContext, .createContext]

/-- A consumer that supports a feature of the service tells it with `supportedFeatures` in the body of its request to transfer an N1 or N2 message, to subscribe to such messages for a UE or to N2 information of no UE, to transfer the context of a UE or to create one. -/
abbrev consumerTellsItsFeatures : Rule (AmfSent "consumer tells its features") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor negotiatingOps && x.byNf && x.is someFeatureSupported
  demands x := x.json.has "supportedFeatures"
  respected := { sent := commAsk .subscribeMessages "{\"supportedFeatures\":\"40\"}", told := [(someFeatureSupported, true)] }
  broken := { sent := commAsk .subscribeMessages "{}", told := [(someFeatureSupported, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerTellsItsFeatures.watch : Watch consumerTellsItsFeatures where read := amfMessages "consumer tells its features"

/-- The AMF answers such a request, when it grants it and the request told features, with the features supported in the `supportedFeatures` of its own body. -/
abbrev amfAnswersWithTheFeatures : Rule (AmfSent "amf answers with the features") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.grants negotiatingOps && x.byAmf && x.askedJson.has "supportedFeatures"
  demands x := x.json.has "supportedFeatures"
  respected := { sent := commAnswer .transferContext 200 "{\"ueContext\":{},\"supportedFeatures\":\"40\"}" (asked := "{\"supportedFeatures\":\"41\"}") }
  broken := { sent := commAnswer .transferContext 200 "{\"ueContext\":{}}" (asked := "{\"supportedFeatures\":\"41\"}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersWithTheFeatures.watch : Watch amfAnswersWithTheFeatures where read := amfMessages "amf answers with the features"

/-- The features in the mask of an object. -/
def featuresTold {a : String} (x : CommonValue a) : List String := (commFeatures.filter fun f => featureIn (x.text "supportedFeatures") f.number).map (·.name)

/-- `supportedFeatures` has the bit of each feature that the sender has to tell, and of no other one, by the numbers of `commFeatures`: the first one is 1. -/
abbrev commFeatureMaskIsTrue : Rule (CommonValue "comm feature mask is true") where
  sources := [⟨"29.518", "6.1.6.2.9"⟩, ⟨"29.518", "6.1.6.2.10"⟩, ⟨"29.518", "6.1.6.2.11"⟩, ⟨"29.518", "6.1.6.2.12"⟩, ⟨"29.518", "6.1.6.2.13"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.19"⟩, ⟨"29.518", "6.1.6.2.23"⟩,
    ⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.33"⟩, ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.6.2.42"⟩, ⟨"29.518", "6.1.6.2.61"⟩, ⟨"29.518", "6.1.6.2.75"⟩, ⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isOf commObjects && x.value.has "supportedFeatures" && x.told.any fun (c, _) => commFeatures.any fun f => toTell f.name == c
  demands x := commFeatures.all fun f => !x.told.contains (toTell f.name, !featureIn (x.text "supportedFeatures") f.number)
  respected := { type := "UpdpSubscriptionData", value := readJson "{\"supportedFeatures\":\"40\"}", told := [(toTell "ES3XX", true), (toTell "ENS", false)] }
  broken := { type := "UpdpSubscriptionData", value := readJson "{\"supportedFeatures\":\"40\"}", told := [(toTell "ES3XX", true), (toTell "ENS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commFeatureMaskIsTrue.watch : Watch commFeatureMaskIsTrue where read := commValues "comm feature mask is true"

/-- An AMF that tells ProSe_Multihop in `supportedFeatures` tells ProSe too. -/
abbrev multihopRelayBringsProSe : Rule (CommonValue "multihop relay brings pro se") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isOf commObjects && (featuresTold x).contains "ProSe_Multihop"
  demands x := (featuresTold x).contains "ProSe"
  respected := { type := "UeContextCreatedData", value := readJson "{\"supportedFeatures\":\"200100\"}" }
  broken := { type := "UeContextCreatedData", value := readJson "{\"supportedFeatures\":\"200000\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multihopRelayBringsProSe.watch : Watch multihopRelayBringsProSe where read := commValues "multihop relay brings pro se"

/-- The features of the service are negotiated between the AMF and the consumer with the mechanism of 29.500 6.6, and the AMF determines with it which ones are supported. -/
abbrev negotiationFollowsItsClause : Rule (AmfDeed "negotiation follows its clause") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && ["negotiates features as 29.500 6.6 says", "determines the supported features as 29.500 6.6 says"].contains x.deed
  demands x := x.done
  respected := { nfType := "AMF", deed := "negotiates features as 29.500 6.6 says", done := true }
  broken := { nfType := "AMF", deed := "determines the supported features as 29.500 6.6 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def negotiationFollowsItsClause.watch : Watch negotiationFollowsItsClause where read := amfDeeds "negotiation follows its clause"

/-! ## What exists only with a feature -/

/-- The attributes that exist only with a feature, or with one of several: the type, the attributes, the features. These are the entries of the column on applicability. -/
def attributeFeatures : List (String × List String × List String) := [
  ("AssignEbiData", ["modifiedEbiList"], ["EAEA"]),
  ("AssignedEbiData", ["modifiedEbiList"], ["EAEA"]),
  ("N2InformationNotification", ["smfChangeInfoList"], ["DTSSA"]),
  ("N2InfoContainer", ["proseInfo"], ["ProSe"]),
  ("N2InfoContainer", ["tssInfo"], ["NTSSM"]),
  ("N2InfoContainer", ["rslpInfo"], ["Ranging_SL"]),
  ("N2InfoContainer", ["a2xInfo"], ["A2X"]),
  ("N1N2MessageTransferReqData", ["mtData"], ["CIOT"]),
  ("N1N2MessageTransferReqData", ["maAcceptedInd"], ["MAPDU"]),
  ("N1N2MessageTransferReqData", ["targetAccess"], ["MAPDU", "ELCS", "3GA-N3GA-HO"]),
  ("AreaOfValidity", ["taiRangeList"], ["AoV-En"]),
  ("UeContextTransferRspData", ["ueNbiotRadioCapability"], ["CIOT"]),
  ("UeContext", ["smallDataRateStatusInfos"], ["CIOT"]),
  ("UeContext", ["cagData"], ["NPN"]),
  ("UeContext", ["proseContext"], ["ProSe", "ProSe_Multihop"]),
  ("UeContext", ["analyticsSubscriptionList"], ["ASUC"]),
  ("UeContext", ["smPolicyNotifyPduList", "pcfUeCallbackInfo"], ["SPAE"]),
  ("UeContext", ["snpnOnboardInd"], ["eNPN"]),
  ("UeContext", ["a2xContext"], ["A2X"]),
  ("N2SmInformation", ["homePlmnSnssai", "iwkSnssai"], ["ENS"]),
  ("MmContext", ["partiallyAllowedNssai"], ["PAR-NS"]),
  ("MmContext", ["deregInactTimerList"], ["SliceUsageCtrl"]),
  ("PduSessionContext", ["ismfId", "ismfSetId", "ismfServiceSetId", "ismfBinding", "ismfBindingInfo"], ["DTSSA"]),
  ("UeRegStatusUpdateReqData", ["smfChangeInfoList"], ["DTSSA"]),
  ("UeContextCreateError", ["targetToSourceFailureData"], ["NPN"]),
  ("ProseContext", ["directDiscovery", "directComm", "l2Relay", "l3Relay", "l2Remote", "l3Remote", "l2UeRelay", "l3UeRelay", "l2End", "l3End", "multiPathComm", "nrUePc5Ambr", "pc5QoSPara"], ["ProSe"]),
  ("ProseContext", ["l3IntermRelay", "l3MultihopRemote", "l3NetMultihopRelay", "l3UeMultihopRelay", "l3EndMultihopRelay", "l2IntermRelay", "l2MultihopRemote", "l2NetMultihopRelay"], ["ProSe_Multihop"])]
/-- The attributes of this value none of whose features is in use. -/
def featurelessAttributes {a : String} (x : CommonValue a) : List String := (attributeFeatures.filter fun (t, _, l) => t == x.type && l.all fun f => x.told.contains (feature f, false)).flatMap (·.2.1)

/-- An attribute with a feature in the column on applicability is left out when this feature is not in use; one with several features, when none of them is (`attributeFeatures`). -/
abbrev attributesNeedTheirFeature : Rule (CommonValue "attributes need their feature") where
  sources := [⟨"29.518", "6.1.6.2.5"⟩, ⟨"29.518", "6.1.6.2.6"⟩, ⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.15"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.21"⟩, ⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.25"⟩,
    ⟨"29.518", "6.1.6.2.26"⟩, ⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.39"⟩, ⟨"29.518", "6.1.6.2.43"⟩, ⟨"29.518", "6.1.6.2.72"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(featurelessAttributes x).isEmpty
  demands x := (featurelessAttributes x).any (givesAttribute x) == false
  respected := { type := "AssignEbiData", value := readJson "{\"pduSessionId\":5}", told := [(feature "EAEA", false)] }
  broken := { type := "AssignEbiData", value := readJson "{\"pduSessionId\":5,\"modifiedEbiList\":[{}]}", told := [(feature "EAEA", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesNeedTheirFeature.watch : Watch attributesNeedTheirFeature where read := commValues "attributes need their feature"

/-- The classes of N2 information that exist only with a feature. -/
def classFeatures : List (String × String) := [("PROSE", "ProSe"), ("RANGING_SL", "Ranging_SL"), ("A2X", "A2X")]

/-- N2 information of the class PROSE, RANGING_SL or A2X is not used when the feature of this class is not in use (`classFeatures`). -/
abbrev classesNeedTheirFeature : Rule (CommonValue "classes need their feature") where
  sources := [⟨"29.518", "6.1.6.3.4"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.type == "N2InformationClass" && classFeatures.any fun (_, f) => x.told.contains (feature f, false)
  demands x := classFeatures.any (fun (c, f) => x.told.contains (feature f, false) && x.text == c) == false
  respected := { type := "N2InformationClass", value := readJson "\"SM\"", told := [(feature "A2X", false)] }
  broken := { type := "N2InformationClass", value := readJson "\"A2X\"", told := [(feature "A2X", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classesNeedTheirFeature.watch : Watch classesNeedTheirFeature where read := commValues "classes need their feature"

/-- One of the mobility management contexts of the UE has this attribute. -/
def contextHas {a : String} (x : CommonValue a) (name : String) : Bool := (x.value.values "ueContext").any fun u => (u.values "mmContextList").any fun l => match l with | .array l => l.any (·.has name) | _ => false

/-- When the target AMF supports RACS, the source AMF may leave out `ueRadioCapability` and `ueRadioCapabilityForPaging` of the answer to a transfer of the context, or of the request to create it: for a mobility within the PLMN when the context has the radio capability identity that the PLMN assigned, and for any mobility when it has the one of the manufacturer. -/
abbrev radioCapabilitiesMayBeLeftOut : Rule (CommonValue "radio capabilities may be left out") where
  sources := [⟨"29.518", "6.1.6.2.24"⟩, ⟨"29.518", "6.1.6.2.41"⟩, ⟨"29.518", "6.1.8"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["UeContextTransferRspData", "UeContextCreateData"].contains x.type && x.holds ["the target AMF supports RACS"] && (x.holds [withinPlmn] && contextHas x "plmnAssiUeRadioCapId" || contextHas x "manAssiUeRadioCapId")
  demands x := !x.value.has "ueRadioCapability" && !x.value.has "ueRadioCapabilityForPaging"
  respected := { type := "UeContextTransferRspData", value := readJson "{\"ueContext\":{\"mmContextList\":[{\"accessType\":\"3GPP_ACCESS\",\"manAssiUeRadioCapId\":\"7C\"}]}}", told := [("the target AMF supports RACS", true)] }
  broken := { type := "UeContextTransferRspData", value := readJson "{\"ueContext\":{\"mmContextList\":[{\"accessType\":\"3GPP_ACCESS\",\"manAssiUeRadioCapId\":\"7C\"}]},\"ueRadioCapability\":{}}", told := [("the target AMF supports RACS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioCapabilitiesMayBeLeftOut.watch : Watch radioCapabilitiesMayBeLeftOut where read := commValues "radio capabilities may be left out"

/-- An SMF that transfers N2 information with an area of validity may give the area with ranges of tracking areas when the AMF supports AoV-En. -/
abbrev rangesMayTellTheAreaOfValidity : Rule (AmfDeed "ranges may tell the area of validity") where
  sources := [⟨"29.518", "6.1.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && x.nfType == "SMF" && x.deed == "gives the area of validity with ranges of tracking areas" && x.holds ["the AMF supports AoV-En"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the area of validity with ranges of tracking areas", told := [("the AMF supports AoV-En", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the area of validity with ranges of tracking areas", told := [("the AMF supports AoV-En", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rangesMayTellTheAreaOfValidity.watch : Watch rangesMayTellTheAreaOfValidity where read := amfDeeds "ranges may tell the area of validity"

end FiveG.Amf
