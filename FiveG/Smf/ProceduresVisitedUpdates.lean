import FiveG.Smf.ProceduresServices

/-! What the anchor SMF of a PDU session, an H-SMF or an SMF, asks of the V-SMF or the I-SMF with the operation Update, and what this one answers and does (29.502 5.2.2.8.1 and 5.2.2.8.3). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The request of any update -/

/-- The procedures in which the V-SMF or the I-SMF is updated. -/
def visitedUpdateHasItsOccasionDuties : List StepDuty := [
  { deed := "updates the PDU session at the V-SMF or the I-SMF with Update", cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"], ["the network asks for the release of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"], ["the UE asked for the release of the PDU session, which the anchor SMF carries out at the V-SMF or the I-SMF"], ["the anchor SMF releases a multi-access PDU session over a single access"], ["the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network"], ["the anchor SMF asks for EPS bearer identities, or gives some back"], ["a DN-AAA server authorizes or authenticates the PDU session, and the anchor SMF updates the V-SMF or the I-SMF"], ["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"], ["the policy of a PDU session with an I-SMF is updated"], ["the slice of the home network is replaced, and the H-SMF keeps the PDU session for the other slice"], ["the anchor SMF retrieves the location and the time zone of the UE for the PCF"], ["the network starts a new discovery of the edge server in a PDU session with session breakout, and the H-SMF updates the V-SMF"], ["the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it"]] }]
/-- The H-SMF of a home-routed PDU session, or the SMF of one with an I-SMF, uses the operation Update to change the PDU session in the V-SMF or the I-SMF, to give this one what it needs for its N1 signalling to the UE, or to ask for EPS bearer identities, in each of these procedures. -/
abbrev visitedUpdateHasItsOccasion : Rule (AmfDeed "visited update has its occasion") where
  sources := [⟨"29.502", "5.2.2.8.1"⟩, ⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩,
    ⟨"29.502", "5.2.2.8.3.7"⟩, ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedUpdateHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates the PDU session at the V-SMF or the I-SMF with Update", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "updates the PDU session at the V-SMF or the I-SMF with Update", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateHasItsOccasion.watch : Watch visitedUpdateHasItsOccasion where read := amfDeeds "visited update has its occasion"

/-- The procedures, each with its operation. -/
def visitedUpdateGoesToItsSessionPurposes : List (String × SmfOp) := [
  ("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", .updateVisited),
  ("the network asks for the release of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", .updateVisited),
  ("the UE asked for the release of the PDU session, which the anchor SMF carries out at the V-SMF or the I-SMF", .updateVisited),
  ("the anchor SMF releases a multi-access PDU session over a single access", .updateVisited),
  ("the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network", .updateVisited),
  ("the anchor SMF asks for EPS bearer identities, or gives some back", .updateVisited),
  ("a DN-AAA server authorizes or authenticates the PDU session, and the anchor SMF updates the V-SMF or the I-SMF", .updateVisited),
  ("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", .updateVisited),
  ("the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls", .updateVisited),
  ("the SMF controls the change of the PDU session anchor of an I-SMF", .updateVisited),
  ("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", .updateVisited),
  ("the policy of a PDU session with an I-SMF is updated", .updateVisited),
  ("the slice of the home network is replaced, and the H-SMF keeps the PDU session for the other slice", .updateVisited),
  ("the anchor SMF retrieves the location and the time zone of the UE for the PCF", .updateVisited),
  ("the network starts a new discovery of the edge server in a PDU session with session breakout, and the H-SMF updates the V-SMF", .updateVisited),
  ("the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it", .updateVisited)]
/-- The request is a POST on the custom operation `modify` of the PDU session in the V-SMF or the I-SMF. -/
abbrev visitedUpdateGoesToItsSession : Rule (AmfSent "visited update goes to its session") where
  sources := [⟨"29.502", "5.2.2.8.1"⟩, ⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩,
    ⟨"29.502", "5.2.2.8.3.7"⟩, ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x visitedUpdateGoesToItsSessionPurposes).isEmpty
  demands x := (meantOps x visitedUpdateGoesToItsSessionPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\"}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)] }
  broken := { sent := { sessionAsk .updateVisited with request := { (sessionAsk .updateVisited).request with method := "PUT" } }, told := [("the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateGoesToItsSession.watch : Watch visitedUpdateGoesToItsSession where read := amfMessages "visited update goes to its session"

/-- The request indication of each procedure. -/
def visitedUpdateSaysWhatItIsForRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"], ["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"], ["the policy of a PDU session with an I-SMF is updated"], ["the slice of the home network is replaced, and the H-SMF keeps the PDU session for the other slice"], ["the anchor SMF retrieves the location and the time zone of the UE for the PCF"]], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_MOD"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for the release of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"], ["the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network"]], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_REL"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the UE asked for the release of the PDU session, which the anchor SMF carries out at the V-SMF or the I-SMF"]], has := [([["requestIndication"]], ["UE_REQ_PDU_SES_REL"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back"]], has := [([["requestIndication"]], ["EBI_ASSIGNMENT_REQ"])] }]
/-- The request says what it is for in `requestIndication`: a modification that the network asks for, unless the procedure has its own value; a release that the network asks for, also after a handover; a release that the UE asked for; or a request on EPS bearer identities. -/
abbrev visitedUpdateSaysWhatItIsFor : Rule (AmfSent "visited update says what it is for") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩,
    ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x visitedUpdateSaysWhatItIsForRows).isEmpty
  demands x := (stepsOf x visitedUpdateSaysWhatItIsForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\"}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)] }
  broken := { sent := sessionAsk .updateVisited, told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateSaysWhatItIsFor.watch : Watch visitedUpdateSaysWhatItIsFor where read := amfMessages "visited update says what it is for"

/-- What the anchor SMF does. -/
def visitedUpdateHasItsChangesDuties : List StepDuty := [
  { deed := "puts the changes, or what has to go to the UE on N1, in the Update to the V-SMF or the I-SMF", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it"]] }]
/-- The request has the changes to make, or what the V-SMF or the I-SMF needs for its N1 signalling to the UE. -/
abbrev visitedUpdateHasItsChanges : Rule (AmfDeed "visited update has its changes") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedUpdateHasItsChangesDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the changes, or what has to go to the UE on N1, in the Update to the V-SMF or the I-SMF", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the changes, or what has to go to the UE on N1, in the Update to the V-SMF or the I-SMF", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF has something to tell to the V-SMF or the I-SMF on the PDU session, or to change in it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateHasItsChanges.watch : Watch visitedUpdateHasItsChanges where read := amfDeeds "visited update has its changes"

/-- What the request has in certain cases. -/
def earlyUpdateNamesItsSessionRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the Update goes out before the answer to the creation", "the URI of the PDU session at the anchor SMF was not given before"]], has := [([["hsmfPduSessionUri"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the Update goes out before the answer to the creation", "the URI of the PDU session at the anchor SMF was not given before", "the anchor SMF supports at least one feature"]], has := [([["supportedFeatures"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the PDU session may move to EPS over N26", "the information on the PDN connection of the PDU session changed"]], has := [([["epsPdnCnxInfo"]], [])] }]
/-- A request that goes out before the answer to the creation has the URI of the PDU session at the anchor SMF, when it was not given before, and the features of the anchor SMF, if it supports at least one. A request has the information on the PDN connection in EPS, when this changed and the PDU session may move to EPS over N26. -/
abbrev earlyUpdateNamesItsSession : Rule (AmfSent "early update names its session") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x earlyUpdateNamesItsSessionRows).isEmpty
  demands x := (stepsOf x earlyUpdateNamesItsSessionRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"hsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the Update goes out before the answer to the creation", true), ("the URI of the PDU session at the anchor SMF was not given before", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session may move to EPS over N26", true), ("the information on the PDN connection of the PDU session changed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyUpdateNamesItsSession.watch : Watch earlyUpdateNamesItsSession where read := amfMessages "early update names its session"

/-- The options of the request. -/
def visitedUpdateMayContainMoreRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, has := [([["pendingUpdateInfoList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF was selected anew", "the change of the anchor SMF was not told before to the V-SMF or the I-SMF"]], has := [([["newSmfId"]], []), ([["newSmfPduSessionUri"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF was selected anew", "the change of the anchor SMF was not told before to the V-SMF or the I-SMF"]], has := [([["(header)", "3gpp-sbi-binding"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the PDU session is a home-routed one with session breakout"]], has := [([["hrsboInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the PDU session has an I-SMF"]], has := [([["localOffloadMgtInfo"]], [])] }]
/-- The request may have the changes that need not be told at once; after a new selection of the anchor SMF that was not told before, its identity with the new URI of the PDU session, or a binding indication in a header; the information of the home network on session breakout, for a PDU session with it; and the information on the management of local offloading, for one with an I-SMF. -/
abbrev visitedUpdateMayContainMore : Rule (AmfSent "visited update may contain more") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x visitedUpdateMayContainMoreRows).isEmpty
  demands x := (stepsOf x visitedUpdateMayContainMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"pendingUpdateInfoList\":[\"UE_LOCATION\"]}" }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session has an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateMayContainMore.watch : Watch visitedUpdateMayContainMore where read := amfMessages "visited update may contain more"

/-- What the V-SMF or the I-SMF does. -/
def storedConnectionIsReplacedDuties : List StepDuty := [
  { deed := "overwrites the stored information on the PDN connection with the one received", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update of the anchor SMF has epsPdnCnxInfo"]] }]
/-- The V-SMF or the I-SMF that gets new information on the PDN connection puts it in the place of the one that it stored. -/
abbrev storedConnectionIsReplaced : Rule (AmfDeed "stored connection is replaced") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x storedConnectionIsReplacedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "overwrites the stored information on the PDN connection with the one received", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update of the anchor SMF has epsPdnCnxInfo", true)], done := true }
  broken := { nfType := "SMF", deed := "overwrites the stored information on the PDN connection with the one received", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update of the anchor SMF has epsPdnCnxInfo", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedConnectionIsReplaced.watch : Watch storedConnectionIsReplaced where read := amfDeeds "stored connection is replaced"

/-- What the anchor SMF does. -/
def changedOffloadingReachesEachInstanceDuties : List StepDuty := [
  { deed := "updates the offloading information at the V-SMF instance through one PDU session with session breakout that uses the offload identifier", cases := [["it is the H-SMF", "the offloading information of an offload identifier that the V-SMF instance uses changed"]] },
  { deed := "updates the local offloading information at the I-SMF instance through one PDU session that uses the offload identifier", cases := [["it is the SMF behind the I-SMF", "the local offloading information of an offload identifier that the I-SMF instance uses changed"]] }]
/-- When the offloading information of an offload identifier changes, the H-SMF chooses, for each instance of a V-SMF that uses this identifier, one PDU session with session breakout that this instance serves and that uses it, and gives the new information there. The SMF does the same for each instance of an I-SMF, with the information on the management of local offloading. -/
abbrev changedOffloadingReachesEachInstance : Rule (AmfDeed "changed offloading reaches each instance") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x changedOffloadingReachesEachInstanceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates the offloading information at the V-SMF instance through one PDU session with session breakout that uses the offload identifier", told := [("it is the H-SMF", true), ("the offloading information of an offload identifier that the V-SMF instance uses changed", true)], done := true }
  broken := { nfType := "SMF", deed := "updates the local offloading information at the I-SMF instance through one PDU session that uses the offload identifier", told := [("it is the SMF behind the I-SMF", true), ("the local offloading information of an offload identifier that the I-SMF instance uses changed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedOffloadingReachesEachInstance.watch : Watch changedOffloadingReachesEachInstance where read := amfDeeds "changed offloading reaches each instance"

/-! ## The answer to an update -/

/-- The code of the success in each case. -/
def visitedUpdateHasItsCodeCodes : List StepAnswer := [
  { ops := [.updateVisited], cases := [["the anchor SMF asks for EPS bearer identities, or gives some back", "the AMF assigned at least a part of the EPS bearer identities asked for"], ["the anchor SMF retrieves the location and the time zone of the UE for the PCF"], ["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], codes := [200] },
  { ops := [.updateVisited], cases := [["the policy of a PDU session with an I-SMF is updated"]], asks := [(["n4Info"], "")], codes := [200] },
  { ops := [.updateVisited], codes := [200, 204] }]
/-- An update that succeeds is answered with 200 or 204; with 200 alone when the AMF assigned EPS bearer identities, when the anchor SMF asked for the location of the UE, and when N4 information is returned. -/
abbrev visitedUpdateHasItsCode : Rule (AmfSent "visited update has its code") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩,
    ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x visitedUpdateHasItsCodeCodes).isEmpty
  demands x := (codesFor x visitedUpdateHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateVisited 200 "{\"qosFlowsAddModList\":[{\"qfi\":1}],\"assignedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}", told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true), ("the AMF assigned at least a part of the EPS bearer identities asked for", true)] }
  broken := { sent := sessionAnswer .updateVisited 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateHasItsCode.watch : Watch visitedUpdateHasItsCode where read := amfMessages "visited update has its code"

/-- The answer 200 has the representation of the status of the request, or what came from the UE on N1: a VsmfUpdatedData object. -/
abbrev visitedUpdateIsDescribed : Rule (AmfSent "visited update is described") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 200 && answersTo x [.updateVisited]
  demands x := sessionBook.fitsType "VsmfUpdatedData" x.json
  respected := { sent := sessionAnswer .updateVisited 200 "{\"n1SmInfoFromUe\":{\"contentId\":\"n1\"}}" }
  broken := { sent := sessionAnswer .updateVisited 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateIsDescribed.watch : Watch visitedUpdateIsDescribed where read := amfMessages "visited update is described"

/-- An update that fails or is redirected is answered with a status code that the table of this operation in 6.1.3.7.4.2.2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev visitedUpdateFailureHasAListedCode : Rule (AmfSent "visited update failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩,
    ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateVisited]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateVisited 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateFailureHasAListedCode.watch : Watch visitedUpdateFailureHasAListedCode where read := amfMessages "visited update failure has a listed code"

/-- An error 4xx or 5xx to an update is explained in a VsmfUpdateError, whose `error` has one of the application errors of this table as its cause. -/
abbrev visitedUpdateFailureIsExplained : Rule (AmfSent "visited update failure is explained") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩, ⟨"29.502", "5.2.2.8.3.2"⟩, ⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩, ⟨"29.502", "5.2.2.8.3.5"⟩, ⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩,
    ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩, ⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateVisited] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateVisited 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedUpdateFailureIsExplained.watch : Watch visitedUpdateFailureIsExplained where read := amfMessages "visited update failure is explained"

/-- What the refusal has of the UE. -/
def refusedVisitedUpdatePassesTheUeOnRows : List StepContent := [
  { ops := [.updateVisited], turn := .error, cases := [["the UE returned a 5GSM cause"]], has := [([["n1smCause"]], [])] },
  { ops := [.updateVisited], turn := .error, cases := [["the UE gave a procedure transaction identity"]], has := [([["pti"]], [])] },
  { ops := [.updateVisited], turn := .error, cases := [["the UE sent N1 SM information that has to go to the anchor SMF"]], has := [([["n1SmInfoFromUe"]], [])] },
  { ops := [.updateVisited], turn := .error, cases := [["the UE sent N1 SM information that the sender does not know"]], has := [([["unknownN1SmInfo"]], [])] }]
/-- The refusal has the 5GSM cause and the procedure transaction identity that the UE gave, when they are available; the N1 SM information of the UE that is to go to the anchor SMF; and the one that the V-SMF or the I-SMF does not know. -/
abbrev refusedVisitedUpdatePassesTheUeOn : Rule (AmfSent "refused visited update passes the ue on") where
  sources := [⟨"29.502", "5.2.2.8.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedVisitedUpdatePassesTheUeOnRows).isEmpty
  demands x := (stepsOf x refusedVisitedUpdatePassesTheUeOnRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"},\"n1smCause\":\"1A\"}" (headers := [("content-type", "application/json")]), told := [("the UE returned a 5GSM cause", true)] }
  broken := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]), told := [("the UE sent N1 SM information that the sender does not know", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedVisitedUpdatePassesTheUeOn.watch : Watch refusedVisitedUpdatePassesTheUeOn where read := amfMessages "refused visited update passes the ue on"

/-! ## Modifications -/

/-- The options of the request. -/
def networkModificationMayChangeTheSessionRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], has := [([["sessionAmbr"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], has := [([["qosFlowsAddModRequestList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], has := [([["qosFlowsRelRequestList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the PDU session may move to EPS during its life", "the information on the EPS bearers changed"]], has := [([["epsBearerInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "a modification changed the priority of a QoS flow with an EPS bearer identity"]], has := [([["modifiedEbiList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], has := [([["revokeEbiList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the H-SMF has to update the information on session breakout", "the V-SMF supports HR-SBO"]], has := [([["hrsboInfo"]], [])] }]
/-- In a modification that the network asks for, the request may change the QoS of the PDU session, as its session AMBR; establish, modify or release QoS flows; give information on EPS bearers that changed, for a PDU session that may move to EPS; tell of a changed priority of a QoS flow with an EPS bearer identity; take EPS bearer identities back; and update the information on session breakout, when the V-SMF supports it. -/
abbrev networkModificationMayChangeTheSession : Rule (AmfSent "network modification may change the session") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x networkModificationMayChangeTheSessionRows).isEmpty
  demands x := (stepsOf x networkModificationMayChangeTheSessionRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"sessionAmbr\":{\"downlink\":\"10 Mbps\",\"uplink\":\"10 Mbps\"}}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("the H-SMF has to update the information on session breakout", true), ("the V-SMF supports HR-SBO", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkModificationMayChangeTheSession.watch : Watch networkModificationMayChangeTheSession where read := amfMessages "network modification may change the session"

/-- What the request leaves out. -/
def modificationOptionsNeedTheirCaseRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], fails := ["the V-SMF supports HR-SBO"], has := [([["hrsboInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], fails := ["the PDU session may move to EPS during its life"], has := [([["epsBearerInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], fails := ["the information on the EPS bearers changed"], has := [([["epsBearerInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]], fails := ["a modification changed the priority of a QoS flow with an EPS bearer identity"], has := [([["modifiedEbiList"]], [])] }]
/-- The request has no information on session breakout for a V-SMF that does not support it, no information on EPS bearers for a PDU session that cannot move to EPS or whose bearers have not changed, and no changed priorities when none changed. -/
abbrev modificationOptionsNeedTheirCase : Rule (AmfSent "modification options need their case") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x modificationOptionsNeedTheirCaseRows).isEmpty
  demands x := (stepsOf x modificationOptionsNeedTheirCaseRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\"}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("the V-SMF supports HR-SBO", false)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"modifiedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("a modification changed the priority of a QoS flow with an EPS bearer identity", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationOptionsNeedTheirCase.watch : Watch modificationOptionsNeedTheirCase where read := amfMessages "modification options need their case"

/-- What the anchor SMF may give. -/
def alternativesMayGoToTheVisitedSideDuties : List StepDuty := [
  { deed := "gives alternative QoS profiles for a QoS flow in the Update", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the QoS flow is a GBR one", "notification control is enabled for the QoS flow"]] }]
/-- The anchor SMF may give alternative QoS profiles for each GBR QoS flow with notification control. -/
abbrev alternativesMayGoToTheVisitedSide : Rule (AmfDeed "alternatives may go to the visited side") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x alternativesMayGoToTheVisitedSideDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives alternative QoS profiles for a QoS flow in the Update", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the QoS flow is a GBR one", true), ("notification control is enabled for the QoS flow", true)], done := true }
  broken := { nfType := "SMF", deed := "gives alternative QoS profiles for a QoS flow in the Update", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the QoS flow is a GBR one", true), ("notification control is enabled for the QoS flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativesMayGoToTheVisitedSide.watch : Watch alternativesMayGoToTheVisitedSide where read := amfDeeds "alternatives may go to the visited side"

/-- What the H-SMF does. -/
def breakoutInformationIsWholeDuties : List StepDuty := [
  { deed := "gives the complete information on session breakout in hrsboInfo", cases := [["it is the H-SMF", "it puts hrsboInfo in its Update of the V-SMF"]] }]
/-- When the H-SMF updates the information on session breakout, it gives all of it. -/
abbrev breakoutInformationIsWhole : Rule (AmfDeed "breakout information is whole") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x breakoutInformationIsWholeDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the complete information on session breakout in hrsboInfo", told := [("it is the H-SMF", true), ("it puts hrsboInfo in its Update of the V-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the complete information on session breakout in hrsboInfo", told := [("it is the H-SMF", true), ("it puts hrsboInfo in its Update of the V-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def breakoutInformationIsWhole.watch : Watch breakoutInformationIsWhole where read := amfDeeds "breakout information is whole"

/-- What the V-SMF or the I-SMF does. -/
def visitedSideFollowsTheModificationDuties : List StepDuty := [
  { deed := "replaces the stored list of alternative QoS profiles of the QoS flow by the new one", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has a new list of alternative QoS profiles for a GBR QoS flow"]] },
  { deed := "replaces the earlier information on session breakout by the new one", cases := [["it is the V-SMF", "the Update has hrsboInfo"]] },
  { deed := "stores the information on the EPS bearers that it received", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has information on EPS bearers"]] },
  { deed := "removes the association of the EPS bearer identities of revokeEbiList with their QoS flows", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has revokeEbiList"]] },
  { deed := "deletes the EPS bearer contexts of the identities in revokeEbiList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has revokeEbiList"]] },
  { deed := "asks the AMF to release the EPS bearer identities of revokeEbiList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has revokeEbiList"]] },
  { deed := "asks the AMF to update the mapping of the EPS bearer identities and priorities of modifiedEbiList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has modifiedEbiList", "the AMF supports EAEA", "the V-SMF or the I-SMF supports EAEA"]] },
  { deed := "goes back to the configuration that the QoS flow had before the request", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a QoS flow could not be modified"]] },
  { deed := "determines by its local policy whether the PDU session can be always on", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has alwaysOnGranted with true"]] }]
/-- The V-SMF or the I-SMF puts new alternative QoS profiles of a flow in the place of the stored ones, and new information on session breakout in the place of the earlier one. It stores the information on EPS bearers that it gets. For identities taken back, it takes away their association with the QoS flows, deletes the contexts of these bearers, and asks the AMF to release the identities. For changed priorities, it asks the AMF to update them, when both support EAEA. A QoS flow that could not be modified goes back to its configuration before the request. When `alwaysOnGranted` is true, it checks by its local policy whether the PDU session can be always on. -/
abbrev visitedSideFollowsTheModification : Rule (AmfDeed "visited side follows the modification") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSideFollowsTheModificationDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "replaces the stored list of alternative QoS profiles of the QoS flow by the new one", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has a new list of alternative QoS profiles for a GBR QoS flow", true)], done := true }
  broken := { nfType := "SMF", deed := "determines by its local policy whether the PDU session can be always on", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has alwaysOnGranted with true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSideFollowsTheModification.watch : Watch visitedSideFollowsTheModification where read := amfDeeds "visited side follows the modification"

/-- What the answer should have. -/
def unsentPrioritiesShouldBeReportedRows : List StepContent := [
  { ops := [.updateVisited], turn := .success, cases := [["the AMF does not support EAEA"], ["the V-SMF or the I-SMF does not support EAEA"]], asks := [(["modifiedEbiList"], "")], has := [([["modifiedEbiListNotDelivered"]], ["true"])] }]
/-- When the AMF or the V-SMF or I-SMF does not support EAEA, the answer should say that the changed priorities were not delivered to the AMF. -/
abbrev unsentPrioritiesShouldBeReported : Rule (AmfSent "unsent priorities should be reported") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := !(stepsOf x unsentPrioritiesShouldBeReportedRows).isEmpty
  demands x := (stepsOf x unsentPrioritiesShouldBeReportedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 200 "{\"modifiedEbiListNotDelivered\":true}" (asked := "{\"modifiedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}"), told := [("the AMF does not support EAEA", true)] }
  broken := { sent := sessionAnswer .updateVisited 200 "" (asked := "{\"modifiedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}"), told := [("the AMF does not support EAEA", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsentPrioritiesShouldBeReported.watch : Watch unsentPrioritiesShouldBeReported where read := amfMessages "unsent priorities should be reported"

/-- What the V-SMF or the I-SMF may do. -/
def flowsMayBeAcceptedInPartDuties : List StepDuty := [
  { deed := "accepts all the QoS flows to create or modify", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]] },
  { deed := "accepts only some of the QoS flows to create or modify", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF"]] }]
/-- The V-SMF or the I-SMF may accept all the QoS flows that the request wants created or modified, or only some of them. -/
abbrev flowsMayBeAcceptedInPart : Rule (AmfDeed "flows may be accepted in part") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x flowsMayBeAcceptedInPartDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts all the QoS flows to create or modify", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "accepts only some of the QoS flows to create or modify", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsMayBeAcceptedInPart.watch : Watch flowsMayBeAcceptedInPart where read := amfDeeds "flows may be accepted in part"

/-- The lists of the answer. -/
def answerListsTheFlowsRows : List StepContent := [
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "QoS flows were set up or modified"]], has := [([["qosFlowsAddModList"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "QoS flows could not be set up or modified"]], has := [([["qosFlowsFailedtoAddModList"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "QoS flows were released"]], has := [([["qosFlowsRelList"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "QoS flows could not be released"]], has := [([["qosFlowsFailedtoRelList"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the NG-RAN rejected the establishment of a voice QoS flow because of a fallback to EPS"]], has := [([["qosFlowsFailedtoAddModList", "*", "cause"]], ["EPS_FALLBACK"])] }]
/-- The answer lists the QoS flows that were set up or modified and those that were not, and the ones that were released and those that were not. A voice flow that the NG-RAN rejected for a fallback to EPS has the cause EPS_FALLBACK. -/
abbrev answerListsTheFlows : Rule (AmfSent "answer lists the flows") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x answerListsTheFlowsRows).isEmpty
  demands x := (stepsOf x answerListsTheFlowsRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 200 "{\"qosFlowsAddModList\":[{\"qfi\":1}]}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("QoS flows were set up or modified", true)] }
  broken := { sent := sessionAnswer .updateVisited 200, told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("the NG-RAN rejected the establishment of a voice QoS flow because of a fallback to EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerListsTheFlows.watch : Watch answerListsTheFlows where read := amfMessages "answer lists the flows"

/-- The options of the answer. -/
def answerMayDetailTheFlowsRows : List StepContent := [
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the V-SMF rejected QoS flows to set up or modify"]], has := [([["qosFlowsVsmfRejectedAddModList"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the NG-RAN fulfils an alternative QoS profile of the QoS flow"]], has := [([["qosFlowsAddModList", "*", "currentQosProfileIndex"]], [])] },
  { ops := [.updateVisited], turn := .success, cases := [["the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", "the NG-RAN fulfils not even the lowest alternative QoS profile"]], has := [([["qosFlowsAddModList", "*", "nullQoSProfileIndex"]], ["true"])] }]
/-- The answer may also list the QoS flows that the V-SMF itself rejected, and tell for a flow which alternative QoS profile the NG-RAN fulfils now, or that it cannot even fulfil the lowest one. -/
abbrev answerMayDetailTheFlows : Rule (AmfSent "answer may detail the flows") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x answerMayDetailTheFlowsRows).isEmpty
  demands x := (stepsOf x answerMayDetailTheFlowsRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 200 "{\"qosFlowsVsmfRejectedAddModList\":[1]}", told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("the V-SMF rejected QoS flows to set up or modify", true)] }
  broken := { sent := sessionAnswer .updateVisited 200, told := [("the network asks for a modification of the PDU session, which the anchor SMF starts at the V-SMF or the I-SMF", true), ("the NG-RAN fulfils not even the lowest alternative QoS profile", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerMayDetailTheFlows.watch : Watch answerMayDetailTheFlows where read := amfMessages "answer may detail the flows"

/-- What the anchor SMF may do. -/
def modificationMayBeTriedAgainDuties : List StepDuty := [
  { deed := "tries the same modification again", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the Update was refused with retryAfter or maxWaitingTime", "it knows that the UE can be reached"]] }]
/-- After a refusal with `retryAfter` or `maxWaitingTime`, as when the UE could not be paged or did not respond, the anchor SMF may try the same modification again when it knows that the UE can be reached. -/
abbrev modificationMayBeTriedAgain : Rule (AmfDeed "modification may be tried again") where
  sources := [⟨"29.502", "5.2.2.8.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x modificationMayBeTriedAgainDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tries the same modification again", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the Update was refused with retryAfter or maxWaitingTime", true), ("it knows that the UE can be reached", true)], done := true }
  broken := { nfType := "SMF", deed := "tries the same modification again", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the Update was refused with retryAfter or maxWaitingTime", true), ("it knows that the UE can be reached", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationMayBeTriedAgain.watch : Watch modificationMayBeTriedAgain where read := amfDeeds "modification may be tried again"

/-- What the messages have. -/
def keptSessionAndLocationAreAskedForRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the slice of the home network is replaced, and the H-SMF keeps the PDU session for the other slice"]], has := [([["altHplmnSnssai"]], []), ([["pduSessionRetainInd"]], ["true"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF retrieves the location and the time zone of the UE for the PCF"]], has := [([["netLocInfoReqInd"]], ["true"])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the anchor SMF retrieves the location and the time zone of the UE for the PCF"]], has := [([["ueLocation"]], []), ([["ueTimeZone"]], [])] }]
/-- When the H-SMF keeps the PDU session for the other slice of the home network, the request has this slice and says that the PDU session is kept. To get the location of the UE for the PCF, it has `netLocInfoReqInd` at true, and the answer has the location and the time zone. -/
abbrev keptSessionAndLocationAreAskedFor : Rule (AmfSent "kept session and location are asked for") where
  sources := [⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x keptSessionAndLocationAreAskedForRows).isEmpty
  demands x := (stepsOf x keptSessionAndLocationAreAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"altHplmnSnssai\":{\"sst\":1},\"pduSessionRetainInd\":true}", told := [("the slice of the home network is replaced, and the H-SMF keeps the PDU session for the other slice", true)] }
  broken := { sent := sessionAnswer .updateVisited 200, told := [("the anchor SMF retrieves the location and the time zone of the UE for the PCF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionAndLocationAreAskedFor.watch : Watch keptSessionAndLocationAreAskedFor where read := amfMessages "kept session and location are asked for"

/-- What each side does. -/
def keptSessionAndLocationHaveTheirActsDuties : List StepDuty := [
  { deed := "tells the V-SMF with Update that the PDU session is kept for the alternative slice of the home network", cases := [["it is the H-SMF", "the PDU session is a home-routed one", "the slice of the home network is being replaced", "it has decided to keep the PDU session for the alternative slice"]] },
  { deed := "retrieves the location and the time zone of the UE with Update from the V-SMF or the I-SMF", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the PCF has it report the location and the time zone of the UE"]] },
  { deed := "subscribes to the events of the AMF with a one-time report for the location and the time zone of the UE", cases := [["it is the V-SMF or the I-SMF of the PDU session", "netLocInfoReqInd was received with true"]] }]
/-- An H-SMF that keeps a home-routed PDU session for the other slice of the home network tells the V-SMF so with this procedure. An anchor SMF that the PCF has report the location and the time zone of the UE gets them through the V-SMF or the I-SMF, which subscribes to the events of the AMF, with a report that comes once. -/
abbrev keptSessionAndLocationHaveTheirActs : Rule (AmfDeed "kept session and location have their acts") where
  sources := [⟨"29.502", "5.2.2.8.3.11"⟩, ⟨"29.502", "5.2.2.8.3.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x keptSessionAndLocationHaveTheirActsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tells the V-SMF with Update that the PDU session is kept for the alternative slice of the home network", told := [("it is the H-SMF", true), ("the PDU session is a home-routed one", true), ("the slice of the home network is being replaced", true), ("it has decided to keep the PDU session for the alternative slice", true)], done := true }
  broken := { nfType := "SMF", deed := "subscribes to the events of the AMF with a one-time report for the location and the time zone of the UE", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("netLocInfoReqInd was received with true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionAndLocationHaveTheirActs.watch : Watch keptSessionAndLocationHaveTheirActs where read := amfDeeds "kept session and location have their acts"

/-! ## Releases and EPS bearer identities -/

/-- What the request has. -/
def handedOverSessionHasItsCauseRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network"]], has := [([["cause"]], ["REL_DUE_TO_HO"])] }]
/-- After a handover, this request has the cause REL_DUE_TO_HO. -/
abbrev handedOverSessionHasItsCause : Rule (AmfSent "handed over session has its cause") where
  sources := [⟨"29.502", "5.2.2.8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x handedOverSessionHasItsCauseRows).isEmpty
  demands x := (stepsOf x handedOverSessionHasItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_REL\",\"cause\":\"REL_DUE_TO_HO\"}", told := [("the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session was handed over to another access or system, and the anchor SMF has its resources released in the visited network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverSessionHasItsCause.watch : Watch handedOverSessionHasItsCause where read := amfMessages "handed over session has its cause"

/-- When the anchor SMF asks. -/
def handedOverSessionIsReleasedQuietlyDuties : List StepDuty := [
  { deed := "asks the source V-SMF or I-SMF to release the resources without a release command to the UE", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is a roaming one", "the PDU session is handed over between 3GPP and untrusted non-3GPP access", "the N3IWF is in the home network"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDN connection is handed over from the 5G core with an N3IWF to EPS"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is handed over from 5GS to the EPC over an ePDG"]] }]
/-- The anchor SMF asks the source V-SMF or I-SMF for this release without a command to the UE in three handovers: between 3GPP and untrusted non-3GPP access, for a UE that roams and an N3IWF in the home network; from the 5G core with an N3IWF to EPS; and from 5GS to the EPC over an ePDG. -/
abbrev handedOverSessionIsReleasedQuietly : Rule (AmfDeed "handed over session is released quietly") where
  sources := [⟨"29.502", "5.2.2.8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x handedOverSessionIsReleasedQuietlyDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the source V-SMF or I-SMF to release the resources without a release command to the UE", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the PDU session is a roaming one", true), ("the PDU session is handed over between 3GPP and untrusted non-3GPP access", true), ("the N3IWF is in the home network", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the source V-SMF or I-SMF to release the resources without a release command to the UE", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the PDU session is a roaming one", true), ("the PDU session is handed over between 3GPP and untrusted non-3GPP access", true), ("the N3IWF is in the home network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverSessionIsReleasedQuietly.watch : Watch handedOverSessionIsReleasedQuietly where read := amfDeeds "handed over session is released quietly"

/-- What the V-SMF or the I-SMF does. -/
def visitedSideReleasesItsResourcesDuties : List StepDuty := [
  { deed := "starts the release of the resources in the NG-RAN", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication NW_REQ_PDU_SES_REL", "RAN resources are allocated to the PDU session"], ["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication UE_REQ_PDU_SES_REL", "RAN resources are allocated to the PDU session"]] },
  { deed := "sends a PDU session release command to the UE", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication NW_REQ_PDU_SES_REL", "the Update has another cause than REL_DUE_TO_HO, or none"], ["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication UE_REQ_PDU_SES_REL"]] }]
/-- For a request to release the PDU session, the V-SMF or the I-SMF starts the release of the resources in the NG-RAN, if there are some, and sends the UE a release command, unless the cause is a handover. -/
abbrev visitedSideReleasesItsResources : Rule (AmfDeed "visited side releases its resources") where
  sources := [⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSideReleasesItsResourcesDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "starts the release of the resources in the NG-RAN", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication NW_REQ_PDU_SES_REL", true), ("RAN resources are allocated to the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a PDU session release command to the UE", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication NW_REQ_PDU_SES_REL", true), ("the Update has another cause than REL_DUE_TO_HO, or none", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSideReleasesItsResources.watch : Watch visitedSideReleasesItsResources where read := amfDeeds "visited side releases its resources"

/-- What the V-SMF or the I-SMF does not do. -/
def visitedSideKeepsItsContextDuties : List StepDuty := [
  { deed := "releases the SM context of the PDU session for the Update", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication NW_REQ_PDU_SES_REL"], ["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication UE_REQ_PDU_SES_REL"]] },
  { deed := "sends a PDU session release command to the UE", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication NW_REQ_PDU_SES_REL", "the Update has the cause REL_DUE_TO_HO"]] }]
/-- It does not release the SM context of the PDU session for such a request. When the cause is a handover, it sends the UE no release command. -/
abbrev visitedSideKeepsItsContext : Rule (AmfDeed "visited side keeps its context") where
  sources := [⟨"29.502", "5.2.2.8.3.3"⟩, ⟨"29.502", "5.2.2.8.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSideKeepsItsContextDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "releases the SM context of the PDU session for the Update", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication NW_REQ_PDU_SES_REL", true)], done := false }
  broken := { nfType := "SMF", deed := "sends a PDU session release command to the UE", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication NW_REQ_PDU_SES_REL", true), ("the Update has the cause REL_DUE_TO_HO", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSideKeepsItsContext.watch : Watch visitedSideKeepsItsContext where read := amfDeeds "visited side keeps its context"

/-- The options of the request. -/
def identitiesMayBeAskedForRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back"]], has := [([["assignEbiList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back"]], has := [([["revokeEbiList"]], [])] }]
/-- A request on EPS bearer identities may ask for the assignment of some and for the release of others. -/
abbrev identitiesMayBeAskedFor : Rule (AmfSent "identities may be asked for") where
  sources := [⟨"29.502", "5.2.2.8.3.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x identitiesMayBeAskedForRows).isEmpty
  demands x := (stepsOf x identitiesMayBeAskedForRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"EBI_ASSIGNMENT_REQ\",\"assignEbiList\":[{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1}]}", told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesMayBeAskedFor.watch : Watch identitiesMayBeAskedFor where read := amfMessages "identities may be asked for"

/-- What the V-SMF or the I-SMF does. -/
def identitiesComeFromTheAmfDuties : List StepDuty := [
  { deed := "asks the AMF to assign EPS bearer identities", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication EBI_ASSIGNMENT_REQ", "the Update has assignEbiList"]] },
  { deed := "asks the AMF to release the EPS bearer identities of revokeEbiList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication EBI_ASSIGNMENT_REQ", "the Update has revokeEbiList"]] },
  { deed := "removes the association of the EPS bearer identities of revokeEbiList with their QoS flows", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication EBI_ASSIGNMENT_REQ", "the Update has revokeEbiList"]] },
  { deed := "deletes the EPS bearer contexts of the identities in revokeEbiList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the Update has the request indication EBI_ASSIGNMENT_REQ", "the Update has revokeEbiList"]] }]
/-- The V-SMF or the I-SMF asks the AMF to assign the identities, and to release those taken back, if there are some. It takes away the association of these with their QoS flows, and deletes the contexts of their bearers. -/
abbrev identitiesComeFromTheAmf : Rule (AmfDeed "identities come from the amf") where
  sources := [⟨"29.502", "5.2.2.8.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x identitiesComeFromTheAmfDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the AMF to assign EPS bearer identities", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication EBI_ASSIGNMENT_REQ", true), ("the Update has assignEbiList", true)], done := true }
  broken := { nfType := "SMF", deed := "deletes the EPS bearer contexts of the identities in revokeEbiList", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the Update has the request indication EBI_ASSIGNMENT_REQ", true), ("the Update has revokeEbiList", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesComeFromTheAmf.watch : Watch identitiesComeFromTheAmf where read := amfDeeds "identities come from the amf"

/-- The lists of the answer. -/
def assignedIdentitiesAreListedRows : List StepContent := [
  { ops := [.updateVisited], turn := .code 200, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back", "the AMF assigned at least a part of the EPS bearer identities asked for"]], has := [([["assignedEbiList"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back", "the AMF assigned at least a part of the EPS bearer identities asked for", "the AMF did not assign some of the EPS bearer identities"]], has := [([["failedToAssignEbiList"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back", "the AMF assigned at least a part of the EPS bearer identities asked for", "the AMF released EPS bearer identities of the PDU session"]], has := [([["releasedEbiList"]], [])] },
  { ops := [.updateVisited], turn := .error, cases := [["the anchor SMF asks for EPS bearer identities, or gives some back"]], has := [([["failedToAssignEbiList"]], [])] }]
/-- The answer 200 lists the identities that were assigned, the priorities for which none was, and the identities that the AMF released. A refusal lists the priorities for which none was assigned. -/
abbrev assignedIdentitiesAreListed : Rule (AmfSent "assigned identities are listed") where
  sources := [⟨"29.502", "5.2.2.8.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x assignedIdentitiesAreListedRows).isEmpty
  demands x := (stepsOf x assignedIdentitiesAreListedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 200 "{\"assignedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}", told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true), ("the AMF assigned at least a part of the EPS bearer identities asked for", true)] }
  broken := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]), told := [("the anchor SMF asks for EPS bearer identities, or gives some back", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignedIdentitiesAreListed.watch : Watch assignedIdentitiesAreListed where read := amfMessages "assigned identities are listed"

/-! ## Local anchors of an I-SMF -/

/-- What the request has. -/
def localAnchorHasItsN4InformationRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], has := [([["n4Info"], ["n4InfoExt1"], ["n4InfoExt2"], ["n4InfoExt3"]], []), ([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"], ["n4InfoExt3", "n4DnaiInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "the DNAI must not change"]], has := [([["n4Info", "n4DnaiInfo", "noDnaiChangeInd"], ["n4InfoExt1", "n4DnaiInfo", "noDnaiChangeInd"], ["n4InfoExt2", "n4DnaiInfo", "noDnaiChangeInd"], ["n4InfoExt3", "n4DnaiInfo", "noDnaiChangeInd"]], ["true"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "the local anchor must not change"]], has := [([["n4Info", "n4DnaiInfo", "noLocalPsaChangeInd"], ["n4InfoExt1", "n4DnaiInfo", "noLocalPsaChangeInd"], ["n4InfoExt2", "n4DnaiInfo", "noLocalPsaChangeInd"], ["n4InfoExt3", "n4DnaiInfo", "noLocalPsaChangeInd"]], ["true"])] }]
/-- To control a local anchor of an I-SMF, the request has N4 information, with the DNAI of the local anchor: when an anchor is added, removed or changed, and when it changes with the branching point or uplink classifier. When one is added, it also says that the DNAI, or the local anchor, must not change, if that applies. -/
abbrev localAnchorHasItsN4Information : Rule (AmfSent "local anchor has its n4 information") where
  sources := [⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩, ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x localAnchorHasItsN4InformationRows).isEmpty
  demands x := (stepsOf x localAnchorHasItsN4InformationRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\",\"n4DnaiInfo\":{\"dnai\":\"x\"}}}", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true), ("the local anchor must not change", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localAnchorHasItsN4Information.watch : Watch localAnchorHasItsN4Information where read := amfMessages "local anchor has its n4 information"

/-- What the N4 information is for. -/
def localRulesTravelInN4Duties : List StepDuty := [
  { deed := "gives N4 information for the handling of the offloaded traffic at the inserted anchor", cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]] },
  { deed := "gives N4 information for the offload rules at the branching point or uplink classifier", cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"]] },
  { deed := "gives N4 information for the removal of the offload rules at the branching point or uplink classifier and at the anchor", cases := [["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"]] },
  { deed := "gives N4 information for the removal of the offload rules at the removed anchor", cases := [["the SMF controls the change of the PDU session anchor of an I-SMF"]] },
  { deed := "gives N4 information for the update of the offload rules at the branching point or uplink classifier", cases := [["the SMF controls the change of the PDU session anchor of an I-SMF"]] },
  { deed := "gives N4 information for the removal of the offload rules at the removed anchor", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], fails := ["the SMF may leave the removed anchor and branching point or uplink classifier out"] },
  { deed := "gives N4 information for the removal of the offload rules at the removed branching point or uplink classifier", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], fails := ["the SMF may leave the removed anchor and branching point or uplink classifier out"] },
  { deed := "gives N4 information for the creation of the offload rules at the inserted branching point or uplink classifier", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]] }]
/-- This N4 information is, when an anchor is added, for the handling of the traffic offloaded at it and for the offload rules at the branching point or uplink classifier; when it is removed, for the removal of the rules at both; when it is changed, for the removal at the old anchor, the handling at the new one and the update at the branching point or uplink classifier. When all change at once, it is for the removal at the old ones, the handling at the new anchor and the creation at the new branching point or uplink classifier, unless the SMF leaves the old ones out as it may. -/
abbrev localRulesTravelInN4 : Rule (AmfDeed "local rules travel in n4") where
  sources := [⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩, ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x localRulesTravelInN4Duties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives N4 information for the handling of the offloaded traffic at the inserted anchor", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true)], done := true }
  broken := { nfType := "SMF", deed := "gives N4 information for the creation of the offload rules at the inserted branching point or uplink classifier", told := [("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localRulesTravelInN4.watch : Watch localRulesTravelInN4 where read := amfDeeds "local rules travel in n4"

/-- What the SMF may do. -/
def removedAnchorMayBeLeftOutDuties : List StepDuty := [
  { deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", "the I-SMF described only the new anchor and the new branching point or uplink classifier", "forwarding between the old and the new branching point or uplink classifier is needed"]] }]
/-- When all change at once, the SMF may give N4 information for the new anchor and the new branching point or uplink classifier only, if the I-SMF described only these and data have to be forwarded between the old and the new branching point or uplink classifier. -/
abbrev removedAnchorMayBeLeftOut : Rule (AmfDeed "removed anchor may be left out") where
  sources := [⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x removedAnchorMayBeLeftOutDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", told := [("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", true), ("the I-SMF described only the new anchor and the new branching point or uplink classifier", true), ("forwarding between the old and the new branching point or uplink classifier is needed", true)], done := true }
  broken := { nfType := "SMF", deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", told := [("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", true), ("the I-SMF described only the new anchor and the new branching point or uplink classifier", true), ("forwarding between the old and the new branching point or uplink classifier is needed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removedAnchorMayBeLeftOut.watch : Watch removedAnchorMayBeLeftOut where read := amfDeeds "removed anchor may be left out"

/-- What the SMF does not do. -/
def removedAnchorIsNotLeftOutOtherwiseDuties : List StepDuty := [
  { deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], fails := ["the I-SMF described only the new anchor and the new branching point or uplink classifier"] },
  { deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", cases := [["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], fails := ["forwarding between the old and the new branching point or uplink classifier is needed"] }]
/-- In another case the SMF does not leave the old ones out. -/
abbrev removedAnchorIsNotLeftOutOtherwise : Rule (AmfDeed "removed anchor is not left out otherwise") where
  sources := [⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x removedAnchorIsNotLeftOutOtherwiseDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", told := [("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", true), ("the I-SMF described only the new anchor and the new branching point or uplink classifier", false)], done := false }
  broken := { nfType := "SMF", deed := "gives N4 information only for the inserted anchor and the inserted branching point or uplink classifier", told := [("the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", true), ("forwarding between the old and the new branching point or uplink classifier is needed", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removedAnchorIsNotLeftOutOtherwise.watch : Watch removedAnchorIsNotLeftOutOtherwise where read := amfDeeds "removed anchor is not left out otherwise"

/-- The options of the request. -/
def continuityMayBeSupportedRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "branching points or uplink classifiers of different I-SMFs change at the same time", "an N9 forwarding tunnel is needed for the continuity with the edge server"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", "an N9 forwarding tunnel is needed for the continuity with the edge server"]], has := [([["n9DataForwardingInd"]], ["true"])] },
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "branching points or uplink classifiers of different I-SMFs change at the same time"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], has := [([["n4Info", "n9UlPdrIdList"], ["n4InfoExt1", "n9UlPdrIdList"], ["n4InfoExt2", "n9UlPdrIdList"], ["n4InfoExt3", "n9UlPdrIdList"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "branching points or uplink classifiers of different I-SMFs change at the same time"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], has := [([["n9InactivityTimer"]], [])] }]
/-- When branching points or uplink classifiers of different I-SMFs change at the same time, or the anchor changes with its branching point or uplink classifier, the request may have, to keep the session of the edge server: that an N9 tunnel for forwarding is needed, the uplink PDRs for it, and the inactivity timer for it. -/
abbrev continuityMayBeSupported : Rule (AmfSent "continuity may be supported") where
  sources := [⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x continuityMayBeSupportedRows).isEmpty
  demands x := (stepsOf x continuityMayBeSupportedRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"n9DataForwardingInd\":true,\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\",\"n4DnaiInfo\":{\"dnai\":\"x\"}}}", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true), ("branching points or uplink classifiers of different I-SMFs change at the same time", true), ("an N9 forwarding tunnel is needed for the continuity with the edge server", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true), ("branching points or uplink classifiers of different I-SMFs change at the same time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def continuityMayBeSupported.watch : Watch continuityMayBeSupported where read := amfMessages "continuity may be supported"

/-- The options of the request. -/
def policyUpdateMayChangeTheRulesRows : List StepContent := [
  { ops := [.updateVisited], turn := .request, cases := [["the policy of a PDU session with an I-SMF is updated"]], has := [([["n4Info"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the policy of a PDU session with an I-SMF is updated", "the N4 information relates to a local anchor"]], has := [([["n4Info"]], []), ([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"], ["n4InfoExt3", "n4DnaiInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the policy of a PDU session with an I-SMF is updated"]], has := [([["dnaiList"]], [])] }]
/-- When the policy of a PDU session with an I-SMF is updated, the request may have N4 information that changes the offload rules, with the DNAI if it relates to a local anchor, and a new list of DNAIs of interest. -/
abbrev policyUpdateMayChangeTheRules : Rule (AmfSent "policy update may change the rules") where
  sources := [⟨"29.502", "5.2.2.8.3.9"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x policyUpdateMayChangeTheRulesRows).isEmpty
  demands x := (stepsOf x policyUpdateMayChangeTheRulesRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\"}}", told := [("the policy of a PDU session with an I-SMF is updated", true)] }
  broken := { sent := sessionAsk .updateVisited "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the policy of a PDU session with an I-SMF is updated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyUpdateMayChangeTheRules.watch : Watch policyUpdateMayChangeTheRules where read := amfMessages "policy update may change the rules"

/-- What the answer has. -/
def n4InformationIsAnsweredRows : List StepContent := [
  { ops := [.updateVisited], turn := .code 200, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls"], ["the SMF controls the change of the PDU session anchor of an I-SMF"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF"]], has := [([["n4Info"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the policy of a PDU session with an I-SMF is updated"]], asks := [(["n4Info"], "")], has := [([["n4Info"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "the N4 information relates to a local anchor"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls", "the N4 information relates to a local anchor"], ["the SMF controls the change of the PDU session anchor of an I-SMF", "the N4 information relates to a local anchor"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", "the N4 information relates to a local anchor"], ["the policy of a PDU session with an I-SMF is updated", "the N4 information relates to a local anchor"]], has := [([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"], ["n4InfoExt3", "n4DnaiInfo"]], [])] },
  { ops := [.updateVisited], turn := .error, cases := [["the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", "there is N4 information to respond with"], ["the SMF has the rules removed of a PDU session anchor and of a branching point or an uplink classifier that the I-SMF controls", "there is N4 information to respond with"], ["the SMF controls the change of the PDU session anchor of an I-SMF", "there is N4 information to respond with"], ["the SMF controls the change, at once, of the anchor and of the branching point or uplink classifier of an I-SMF", "there is N4 information to respond with"], ["the policy of a PDU session with an I-SMF is updated", "there is N4 information to respond with"]], has := [([["n4Info"]], [])] }]
/-- The answer has N4 information that responds to the one of the request, with the DNAI of the local anchor that it relates to; a refusal has it when it is available. -/
abbrev n4InformationIsAnswered : Rule (AmfSent "n4 information is answered") where
  sources := [⟨"29.502", "5.2.2.8.3.6"⟩, ⟨"29.502", "5.2.2.8.3.7"⟩, ⟨"29.502", "5.2.2.8.3.8"⟩, ⟨"29.502", "5.2.2.8.3.9"⟩, ⟨"29.502", "5.2.2.8.3.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x n4InformationIsAnsweredRows).isEmpty
  demands x := (stepsOf x n4InformationIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateVisited 200 "{\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\"}}", told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true)] }
  broken := { sent := sessionAnswer .updateVisited 403 "{\"error\":{\"cause\":\"UE_NOT_RESPONDING\"}}" (headers := [("content-type", "application/json")]), told := [("the SMF controls a PDU session anchor that the I-SMF added with a branching point or an uplink classifier", true), ("there is N4 information to respond with", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n4InformationIsAnswered.watch : Watch n4InformationIsAnswered where read := amfMessages "n4 information is answered"

end FiveG.Smf
