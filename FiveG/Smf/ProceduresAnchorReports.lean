import FiveG.Smf.ProceduresServices

/-! What a V-SMF or an I-SMF tells to the anchor SMF with Update on local anchors, service requests, satellite backhaul and other matters, and what this SMF does with it (29.502 5.2.2.8.2.7 to 5.2.2.8.2.9, 5.2.2.8.2.11 and 5.2.2.8.2.21 to 5.2.2.8.2.28). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Local anchors of an I-SMF -/

/-- What is not done. -/
def localAnchorsAreNotForHomeRoutingDuties : List StepDuty := [
  { deed := "reports to the anchor SMF a branching point, an uplink classifier or a local anchor that it controls", cases := [["the PDU session is a home-routed one"]] },
  { deed := "sends N4 information on the usage of the traffic to the anchor SMF", cases := [["the PDU session is a home-routed one"]] }]
/-- These procedures of an I-SMF with a branching point or an uplink classifier do not apply to a home-routed PDU session. -/
abbrev localAnchorsAreNotForHomeRouting : Rule (AmfDeed "local anchors are not for home routing") where
  sources := [⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x localAnchorsAreNotForHomeRoutingDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports to the anchor SMF a branching point, an uplink classifier or a local anchor that it controls", told := [("the PDU session is a home-routed one", true)], done := false }
  broken := { nfType := "SMF", deed := "sends N4 information on the usage of the traffic to the anchor SMF", told := [("the PDU session is a home-routed one", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localAnchorsAreNotForHomeRouting.watch : Watch localAnchorsAreNotForHomeRouting where read := amfDeeds "local anchors are not for home routing"

/-- What the request has on the anchors. -/
def localAnchorIsDescribedRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier"]], has := [([["psaInfo"]], []), ([["psaInfo", "*", "psaInd"]], ["PSA_INSERTED"]), ([["psaInfo", "*", "dnaiList"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier"]], has := [([["psaInfo"]], []), ([["psaInfo", "*", "psaInd"]], ["PSA_REMOVED"]), ([["psaInfo", "*", "dnaiList"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", "IPv6 multi-homing applies to the PDU session"], ["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier", "IPv6 multi-homing applies to the PDU session"], ["the I-SMF puts another PDU session anchor in the place of the one that it controls", "IPv6 multi-homing applies to the PDU session"], ["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", "IPv6 multi-homing applies to the PDU session"]], has := [([["psaInfo", "*", "ueIpv6Prefix"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once"]], has := [([["psaInfo"]], []), ([["psaInfo", "*", "psaInd"]], ["PSA_INSERTED"]), ([["psaInfo", "*", "dnaiList"]], []), ([["psaInfo", "*", "psaUpfId"]], [])] }]
/-- The request says in `psaInfo` whether an anchor was inserted or removed: both when one takes the place of another. Each has its DNAIs and, with IPv6 multi-homing, the IPv6 prefix of the UE that is new or that goes. When the branching point or uplink classifier changes at the same time, the new anchor has its identity as well, and the removed one is described only if the I-SMF or the SMF does not support N9FSC. -/
abbrev localAnchorIsDescribed : Rule (AmfSent "local anchor is described") where
  sources := [⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x localAnchorIsDescribedRows).isEmpty
  demands x := (stepsOf x localAnchorIsDescribedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"psaInfo\":[{\"psaInd\":\"PSA_INSERTED\",\"dnaiList\":[\"x\"]}]}", told := [("the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localAnchorIsDescribed.watch : Watch localAnchorIsDescribed where read := amfMessages "local anchor is described"

/-- The entries of `psaInfo` with this indication. -/
def anchorsToldAs {a : String} (x : AmfSent a) (ind : String) : List Json := ((x.json.values "psaInfo").flatMap Json.items).filter fun e => textAt e "psaInd" == some ind
/-- What makes the I-SMF describe the anchor that it removes, in a simultaneous change. -/
def anchorsWithoutForwarding : List String := ["the I-SMF does not support N9FSC", "the SMF does not support N9FSC"]
/-- When an anchor takes the place of another, the request has one entry for the anchor inserted and one for the anchor removed, each with its DNAIs, and with an IPv6 prefix of the UE in IPv6 multi-homing. When the branching point or uplink classifier changes too, this holds if the I-SMF or the SMF does not support N9FSC. -/
abbrev changedAnchorIsDescribedTwice : Rule (AmfSent "changed anchor is described twice") where
  sources := [⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.isRequest && isAbout x [.updateSession] && (x.is "the I-SMF puts another PDU session anchor in the place of the one that it controls" || (x.is "the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once" && anchorsWithoutForwarding.any x.is))
  demands x := ["PSA_INSERTED", "PSA_REMOVED"].all fun i => (anchorsToldAs x i).any fun a => a.has "dnaiList" && (!x.is "IPv6 multi-homing applies to the PDU session" || a.has "ueIpv6Prefix")
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"psaInfo\":[{\"psaInd\":\"PSA_INSERTED\",\"dnaiList\":[\"x\"],\"psaUpfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"},{\"psaInd\":\"PSA_REMOVED\",\"dnaiList\":[\"y\"]}]}", told := [("the I-SMF puts another PDU session anchor in the place of the one that it controls", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"psaInfo\":[{\"psaInd\":\"PSA_INSERTED\",\"dnaiList\":[\"x\"]}]}", told := [("the I-SMF puts another PDU session anchor in the place of the one that it controls", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedAnchorIsDescribedTwice.watch : Watch changedAnchorIsDescribedTwice where read := amfMessages "changed anchor is described twice"

/-- What the request has on the branching point or uplink classifier. -/
def classifierGivesItsTunnelRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", "the branching point or uplink classifier is in another UPF than the earlier I-UPF"]], has := [([["icnTunnelInfo"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier"]], has := [([["icnTunnelInfo"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", "the new branching point or uplink classifier is not in the new anchor"]], has := [([["ulclBpInfo", "ulclBpUpfId"]], [])] }]
/-- The request has the downlink N9 tunnel of the branching point or uplink classifier that was inserted, when it is in another UPF than the earlier I-UPF; that of the I-UPF, when the branching point or uplink classifier was removed; and the identity of the new branching point or uplink classifier, when it changes with the anchor and stands apart from it. -/
abbrev classifierGivesItsTunnel : Rule (AmfSent "classifier gives its tunnel") where
  sources := [⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x classifierGivesItsTunnelRows).isEmpty
  demands x := (stepsOf x classifierGivesItsTunnelRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"icnTunnelInfo\":{\"gtpTeid\":\"0000000a\"},\"psaInfo\":[{\"psaInd\":\"PSA_INSERTED\",\"dnaiList\":[\"x\"]}]}", told := [("the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", true), ("the branching point or uplink classifier is in another UPF than the earlier I-UPF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", true), ("the new branching point or uplink classifier is not in the new anchor", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classifierGivesItsTunnel.watch : Watch classifierGivesItsTunnel where read := amfMessages "classifier gives its tunnel"

/-- Where the prefix comes from. -/
def newPrefixComesFromTheLocalSideDuties : List StepDuty := [
  { deed := "gives the new IPv6 prefix that the I-SMF or the UPF of the anchor assigned", cases := [["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", "IPv6 multi-homing applies to the PDU session"], ["the I-SMF puts another PDU session anchor in the place of the one that it controls", "IPv6 multi-homing applies to the PDU session"], ["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", "IPv6 multi-homing applies to the PDU session"]] }]
/-- With IPv6 multi-homing, the new prefix of the UE at an inserted anchor is one that the I-SMF, or the UPF that is this anchor, assigned. -/
abbrev newPrefixComesFromTheLocalSide : Rule (AmfDeed "new prefix comes from the local side") where
  sources := [⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x newPrefixComesFromTheLocalSideDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the new IPv6 prefix that the I-SMF or the UPF of the anchor assigned", told := [("the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", true), ("IPv6 multi-homing applies to the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the new IPv6 prefix that the I-SMF or the UPF of the anchor assigned", told := [("the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", true), ("IPv6 multi-homing applies to the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPrefixComesFromTheLocalSide.watch : Watch newPrefixComesFromTheLocalSide where read := amfDeeds "new prefix comes from the local side"

/-- What the messages have. -/
def usageIsReportedOverN4Rows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF reports the usage of the traffic with N4 information"]], has := [([["n4Info"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the I-SMF reports the usage of the traffic with N4 information", "the N4 information relates to a local anchor"]], has := [([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"]], [])] },
  { ops := [.updateSession], turn := .code 200, cases := [["the I-SMF reports the usage of the traffic with N4 information"]], has := [([["n4Info"]], [])] },
  { ops := [.updateSession], turn := .code 200, cases := [["the I-SMF reports the usage of the traffic with N4 information", "the N4 information relates to a local anchor"]], has := [([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"]], [])] }]
/-- To report the usage of the traffic, the request has N4 information, with the DNAI of the local anchor that it relates to. The answer has the N4 information that responds, with this DNAI too. -/
abbrev usageIsReportedOverN4 : Rule (AmfSent "usage is reported over n4") where
  sources := [⟨"29.502", "5.2.2.8.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x usageIsReportedOverN4Rows).isEmpty
  demands x := (stepsOf x usageIsReportedOverN4Rows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\"}}", told := [("the I-SMF reports the usage of the traffic with N4 information", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the I-SMF reports the usage of the traffic with N4 information", true), ("the N4 information relates to a local anchor", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsReportedOverN4.watch : Watch usageIsReportedOverN4 where read := amfMessages "usage is reported over n4"

/-- What the N4 information is. -/
def usageTravelsInPfcpDuties : List StepDuty := [
  { deed := "puts a PFCP Session Report Request in the N4 information", cases := [["it is the I-SMF", "the I-SMF reports the usage of the traffic with N4 information"]] },
  { deed := "puts a PFCP Session Report Response in the N4 information", cases := [["it is the SMF behind the I-SMF", "the I-SMF reports the usage of the traffic with N4 information"]] }]
/-- This N4 information is a PFCP Session Report Request, and a PFCP Session Report Response in the answer. -/
abbrev usageTravelsInPfcp : Rule (AmfDeed "usage travels in pfcp") where
  sources := [⟨"29.502", "5.2.2.8.2.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x usageTravelsInPfcpDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts a PFCP Session Report Request in the N4 information", told := [("it is the I-SMF", true), ("the I-SMF reports the usage of the traffic with N4 information", true)], done := true }
  broken := { nfType := "SMF", deed := "puts a PFCP Session Report Response in the N4 information", told := [("it is the SMF behind the I-SMF", true), ("the I-SMF reports the usage of the traffic with N4 information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageTravelsInPfcp.watch : Watch usageTravelsInPfcp where read := amfDeeds "usage travels in pfcp"

/-! ## Satellite backhaul and service requests -/

/-- When a change is reported. -/
def changedBackhaulIsReportedDuties : List StepDuty := [
  { deed := "reports the change of the category of satellite backhaul to the anchor SMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the V-SMF or the I-SMF supports 5GSAT", "the anchor SMF supports 5GSAT", "the AMF gave a category of satellite backhaul that is not the one signalled to the anchor SMF"], ["it is the V-SMF or the I-SMF of the PDU session", "the V-SMF or the I-SMF supports 5GSAT", "the anchor SMF supports 5GSAT", "a new AMF controls the PDU session and gives no category of satellite backhaul", "a category of satellite backhaul had been signalled to the anchor SMF"]] }]
/-- When both the V-SMF or the I-SMF and the anchor SMF support 5GSAT, the former reports a change of the satellite backhaul: when the AMF gives another category than the one that the anchor SMF knows, and when a new AMF gives none although the anchor SMF knows one. -/
abbrev changedBackhaulIsReported : Rule (AmfDeed "changed backhaul is reported") where
  sources := [⟨"29.502", "5.2.2.8.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x changedBackhaulIsReportedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the change of the category of satellite backhaul to the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the V-SMF or the I-SMF supports 5GSAT", true), ("the anchor SMF supports 5GSAT", true), ("the AMF gave a category of satellite backhaul that is not the one signalled to the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the change of the category of satellite backhaul to the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the V-SMF or the I-SMF supports 5GSAT", true), ("the anchor SMF supports 5GSAT", true), ("the AMF gave a category of satellite backhaul that is not the one signalled to the anchor SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedBackhaulIsReported.watch : Watch changedBackhaulIsReported where read := amfDeeds "changed backhaul is reported"

/-- What the report has. -/
def backhaulHasItsCategoryRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["a change of the satellite backhaul has to be reported to the anchor SMF", "the AMF gave a category of satellite backhaul that is not the one signalled to the anchor SMF"]], has := [([["satelliteBackhaulCat"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["a change of the satellite backhaul has to be reported to the anchor SMF", "a new AMF controls the PDU session and gives no category of satellite backhaul", "a category of satellite backhaul had been signalled to the anchor SMF"]], has := [([["satelliteBackhaulCat"]], ["NON_SATELLITE"])] }]
/-- The report has the category that the AMF gave, or NON_SATELLITE when the new AMF gave none. -/
abbrev backhaulHasItsCategory : Rule (AmfSent "backhaul has its category") where
  sources := [⟨"29.502", "5.2.2.8.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x backhaulHasItsCategoryRows).isEmpty
  demands x := (stepsOf x backhaulHasItsCategoryRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"satelliteBackhaulCat\":\"GEO\"}", told := [("a change of the satellite backhaul has to be reported to the anchor SMF", true), ("the AMF gave a category of satellite backhaul that is not the one signalled to the anchor SMF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("a change of the satellite backhaul has to be reported to the anchor SMF", true), ("a new AMF controls the PDU session and gives no category of satellite backhaul", true), ("a category of satellite backhaul had been signalled to the anchor SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backhaulHasItsCategory.watch : Watch backhaulHasItsCategory where read := amfMessages "backhaul has its category"

/-- When the anchor SMF is updated. -/
def serviceRequestUpdatesTheAnchorDuties : List StepDuty := [
  { deed := "updates the anchor SMF with the state of the user plane connection", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a service request is going on", "the I-SMF and the V-SMF do not change", "the I-SMF or the V-SMF is about to set up the user plane"], ["it is the V-SMF or the I-SMF of the PDU session", "a service request is going on", "the I-SMF or the V-SMF changes", "the I-SMF or the V-SMF is about to set up the user plane"], ["it is the V-SMF or the I-SMF of the PDU session", "a service request is going on", "the user plane resources of the PDU session have been established", "ACTIVATING was told to the anchor SMF before in this procedure"], ["it is the V-SMF or the I-SMF of the PDU session", "a service request is going on", "the user plane resources of the PDU session have been established", "the V-SMF or the I-SMF has marked QoS flows to be deleted in the core and synchronized with the UE"]] }]
/-- In a service request in which the V-SMF or the I-SMF stays or changes, or an I-SMF is inserted, the V-SMF or the I-SMF updates the anchor SMF before the user plane is set up, and again when it is set up if it had told ACTIVATING, in an Update or in the creation. -/
abbrev serviceRequestUpdatesTheAnchor : Rule (AmfDeed "service request updates the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x serviceRequestUpdatesTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates the anchor SMF with the state of the user plane connection", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("a service request is going on", true), ("the I-SMF and the V-SMF do not change", true), ("the I-SMF or the V-SMF is about to set up the user plane", true)], done := true }
  broken := { nfType := "SMF", deed := "updates the anchor SMF with the state of the user plane connection", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("a service request is going on", true), ("the I-SMF and the V-SMF do not change", true), ("the I-SMF or the V-SMF is about to set up the user plane", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceRequestUpdatesTheAnchor.watch : Watch serviceRequestUpdatesTheAnchor where read := amfDeeds "service request updates the anchor"

/-- The state in each request. -/
def serviceRequestTellsTheStateRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["a service request is going on, and the anchor SMF is updated at its start", "the I-SMF or the V-SMF is about to set up the user plane"]], has := [([["upCnxState"]], ["ACTIVATING"])] },
  { ops := [.updateSession], turn := .request, cases := [["a service request is going on, and the anchor SMF is updated at its start", "the user plane resources of the PDU session have been established", "the V-SMF or the I-SMF has marked QoS flows to be deleted in the core and synchronized with the UE"]], has := [([["upCnxState"]], ["ACTIVATED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the user plane of the PDU session was set up in a service request, and the anchor SMF is updated", "ACTIVATING was told to the anchor SMF before in this procedure"]], has := [([["upCnxState"]], ["ACTIVATED"])] }]
/-- The first request has the state ACTIVATING when the user plane is about to be set up, or ACTIVATED when it has been set up and the V-SMF or the I-SMF has marked QoS flows to be deleted in the core and synchronized with the UE. The later one, after ACTIVATING, has ACTIVATED. -/
abbrev serviceRequestTellsTheState : Rule (AmfSent "service request tells the state") where
  sources := [⟨"29.502", "5.2.2.8.2.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x serviceRequestTellsTheStateRows).isEmpty
  demands x := (stepsOf x serviceRequestTellsTheStateRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"upCnxState\":\"ACTIVATING\"}", told := [("a service request is going on, and the anchor SMF is updated at its start", true), ("the I-SMF or the V-SMF is about to set up the user plane", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the user plane of the PDU session was set up in a service request, and the anchor SMF is updated", true), ("ACTIVATING was told to the anchor SMF before in this procedure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceRequestTellsTheState.watch : Watch serviceRequestTellsTheState where read := amfMessages "service request tells the state"

/-- What the anchor SMF does. -/
def serviceRequestIsFollowedAtTheAnchorDuties : List StepDuty := [
  { deed := "behaves as 23.502 4.3.3.3, step 7a of 4.23.4.2 and step 8a of 4.23.4.3 say", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "a service request is going on, and the anchor SMF is updated at its start"]] },
  { deed := "behaves as step 16 of 23.502 4.23.4.2 and steps 20a and 20b of 4.23.4.3 say", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the user plane of the PDU session was set up in a service request, and the anchor SMF is updated"]] }]
/-- The anchor SMF then behaves as 23.502 says: after the first request as in 4.3.3.3, in step 7a of 4.23.4.2 and in step 8a of 4.23.4.3; after the later one as in step 16 of 4.23.4.2 and in steps 20a and 20b of 4.23.4.3. -/
abbrev serviceRequestIsFollowedAtTheAnchor : Rule (AmfDeed "service request is followed at the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x serviceRequestIsFollowedAtTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "behaves as 23.502 4.3.3.3, step 7a of 4.23.4.2 and step 8a of 4.23.4.3 say", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("a service request is going on, and the anchor SMF is updated at its start", true)], done := true }
  broken := { nfType := "SMF", deed := "behaves as step 16 of 23.502 4.23.4.2 and steps 20a and 20b of 4.23.4.3 say", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the user plane of the PDU session was set up in a service request, and the anchor SMF is updated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceRequestIsFollowedAtTheAnchor.watch : Watch serviceRequestIsFollowedAtTheAnchor where read := amfDeeds "service request is followed at the anchor"

/-- When the state is reported. -/
def monitoredStateIsReportedDuties : List StepDuty := [
  { deed := "reports the state of the user plane connection with Update", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the monitoring of the packet delay of a QoS flow of the PDU session is active", "noQosMonPdWoN3DlTeid is true for a monitored QoS flow", "the resources of the PDU session in the NG-RAN have been released"], ["it is the V-SMF or the I-SMF of the PDU session", "the monitoring of the packet delay of a QoS flow of the PDU session is active", "noQosMonPdWoN3DlTeid is true for a monitored QoS flow", "the resources of the PDU session in the NG-RAN have been established"]] }]
/-- While the packet delay of a QoS flow is monitored, and `noQosMonPdWoN3DlTeid` is true for a monitored flow, the V-SMF or the I-SMF tells the anchor SMF with Update when the resources in the NG-RAN are released and when they are set up. -/
abbrev monitoredStateIsReported : Rule (AmfDeed "monitored state is reported") where
  sources := [⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x monitoredStateIsReportedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the state of the user plane connection with Update", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the monitoring of the packet delay of a QoS flow of the PDU session is active", true), ("noQosMonPdWoN3DlTeid is true for a monitored QoS flow", true), ("the resources of the PDU session in the NG-RAN have been released", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the state of the user plane connection with Update", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the monitoring of the packet delay of a QoS flow of the PDU session is active", true), ("noQosMonPdWoN3DlTeid is true for a monitored QoS flow", true), ("the resources of the PDU session in the NG-RAN have been released", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredStateIsReported.watch : Watch monitoredStateIsReported where read := amfDeeds "monitored state is reported"

/-- What the request has. -/
def monitoredStateIsNamedRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the state of the user plane connection has to be reported for the monitoring of the packet delay"]], has := [([["upCnxState"]], ["DEACTIVATED", "ACTIVATED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the state of the user plane connection has to be reported for the monitoring of the packet delay", "the resources of the PDU session in the NG-RAN have been released"]], has := [([["upCnxState"]], ["DEACTIVATED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the state of the user plane connection has to be reported for the monitoring of the packet delay", "the resources of the PDU session in the NG-RAN have been established"]], has := [([["upCnxState"]], ["ACTIVATED"])] }]
/-- This request has the state DEACTIVATED or ACTIVATED. -/
abbrev monitoredStateIsNamed : Rule (AmfSent "monitored state is named") where
  sources := [⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x monitoredStateIsNamedRows).isEmpty
  demands x := (stepsOf x monitoredStateIsNamedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"upCnxState\":\"DEACTIVATED\"}", told := [("the state of the user plane connection has to be reported for the monitoring of the packet delay", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the state of the user plane connection has to be reported for the monitoring of the packet delay", true), ("the resources of the PDU session in the NG-RAN have been established", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredStateIsNamed.watch : Watch monitoredStateIsNamed where read := amfMessages "monitored state is named"

/-- What the anchor SMF may do. -/
def monitoringMayFollowTheStateDuties : List StepDuty := [
  { deed := "stops the monitoring of the packet delay in the PSA UPF", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the state of the user plane connection has to be reported for the monitoring of the packet delay", "the resources of the PDU session in the NG-RAN have been released"]] },
  { deed := "starts the monitoring of the packet delay in the PSA UPF again", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the state of the user plane connection has to be reported for the monitoring of the packet delay", "the resources of the PDU session in the NG-RAN have been established"]] }]
/-- After this report the anchor SMF may stop or start again the monitoring of the packet delay in the PSA UPF. -/
abbrev monitoringMayFollowTheState : Rule (AmfDeed "monitoring may follow the state") where
  sources := [⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x monitoringMayFollowTheStateDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "stops the monitoring of the packet delay in the PSA UPF", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the state of the user plane connection has to be reported for the monitoring of the packet delay", true), ("the resources of the PDU session in the NG-RAN have been released", true)], done := true }
  broken := { nfType := "SMF", deed := "starts the monitoring of the packet delay in the PSA UPF again", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the state of the user plane connection has to be reported for the monitoring of the packet delay", true), ("the resources of the PDU session in the NG-RAN have been established", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringMayFollowTheState.watch : Watch monitoringMayFollowTheState where read := amfDeeds "monitoring may follow the state"

/-! ## Other news for the anchor -/

/-- What the request has. -/
def otherNewsReachTheAnchorRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["a remote UE report has to go to the anchor SMF"], ["the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF"]], has := [([["n1SmInfoFromUe"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the anchor SMF has to know the new UDM group of the UE"]], has := [([["udmGroupId"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the anchor SMF has to know that the resynchronization of restored data started for the UE"]], has := [([["amfResynchedInd"]], ["true"])] }]
/-- A remote UE report and the connection information of a device that is not a 3GPP one go to the anchor SMF in the N1 SM information of the UE. The new group of the UDM, and that the AMF started the resynchronization of its restored data, each have their attribute. -/
abbrev otherNewsReachTheAnchor : Rule (AmfSent "other news reach the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x otherNewsReachTheAnchorRows).isEmpty
  demands x := (stepsOf x otherNewsReachTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"n1SmInfoFromUe\":{\"contentId\":\"x\"}}", told := [("a remote UE report has to go to the anchor SMF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the anchor SMF has to know that the resynchronization of restored data started for the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNewsReachTheAnchor.watch : Watch otherNewsReachTheAnchor where read := amfMessages "other news reach the anchor"

/-- What each side does. -/
def otherNewsAreUsedAtTheAnchorDuties : List StepDuty := [
  { deed := "puts \"Remote UE context connected\", \"Remote UE context disconnected\" or both in n1SmInfoFromUe", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a remote UE report has to go to the anchor SMF"]] },
  { deed := "puts the connection information of the device that is not a 3GPP one in n1SmInfoFromUe", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF"]] },
  { deed := "overwrites the stored connection information of the device with the one received", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF"]] },
  { deed := "replaces the UDM group that it stores by the one received", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know the new UDM group of the UE", "the stored UDM group is not the one received"]] },
  { deed := "uses the UDM group received to select the UDM", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know the new UDM group of the UE", "the stored UDM group is not the one received"]] },
  { deed := "checks whether a resynchronization of restored data is pending for the UE", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know that the resynchronization of restored data started for the UE"]] },
  { deed := "performs the resynchronization of the UE at once", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know that the resynchronization of restored data started for the UE", "a resynchronization of restored data is pending for the UE"]] },
  { deed := "ignores amfResynchedInd", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know that the resynchronization of restored data started for the UE", "no resynchronization of restored data is pending for the UE"]] }]
/-- The N1 SM information of a remote UE report says that the context of a remote UE is connected, disconnected, or both. The connection information of a device replaces the one that the anchor SMF stored, as does another UDM group, which is then used to select the UDM. After the news of the resynchronization, the anchor SMF checks whether one is pending for the UE; it performs it at that moment if so, and ignores the news otherwise. -/
abbrev otherNewsAreUsedAtTheAnchor : Rule (AmfDeed "other news are used at the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x otherNewsAreUsedAtTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts \"Remote UE context connected\", \"Remote UE context disconnected\" or both in n1SmInfoFromUe", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("a remote UE report has to go to the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "ignores amfResynchedInd", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF has to know that the resynchronization of restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNewsAreUsedAtTheAnchor.watch : Watch otherNewsAreUsedAtTheAnchor where read := amfDeeds "other news are used at the anchor"

/-- What the anchor SMF does not do. -/
def anchorResynchronizesOnlyWhenPendingDuties : List StepDuty := [
  { deed := "performs the resynchronization of the UE at once", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has to know that the resynchronization of restored data started for the UE", "no resynchronization of restored data is pending for the UE"]] }]
/-- Without a pending resynchronization, the anchor SMF performs none for this indication. -/
abbrev anchorResynchronizesOnlyWhenPending : Rule (AmfDeed "anchor resynchronizes only when pending") where
  sources := [⟨"29.502", "5.2.2.8.2.26"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorResynchronizesOnlyWhenPendingDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "performs the resynchronization of the UE at once", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF has to know that the resynchronization of restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := false }
  broken := { nfType := "SMF", deed := "performs the resynchronization of the UE at once", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF has to know that the resynchronization of restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorResynchronizesOnlyWhenPending.watch : Watch anchorResynchronizesOnlyWhenPending where read := amfDeeds "anchor resynchronizes only when pending"

end FiveG.Smf
