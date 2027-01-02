import FiveG.Smf.ProceduresServices

/-! What a V-SMF or an I-SMF tells to the anchor SMF of a PDU session with the operation Update, in general and in modifications, releases and handovers, and what this SMF answers and does (29.502 5.2.2.8.1 and 5.2.2.8.2). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The request of any update -/

/-- The procedures in which the anchor SMF is updated. -/
def anchorUpdateHasItsOccasionDuties : List StepDuty := [
  { deed := "updates the PDU session at the anchor SMF with Update", cases := [["the UE asks for a modification of the PDU session, which the anchor SMF has to know"], ["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it"], ["the UE asks for the release of the PDU session, which the anchor SMF has to know"], ["the network asks for the release of the PDU session at the anchor SMF"], ["the UE asks for a multi-access PDU session over its second access, and the PDU session is there on the first one"], ["a multi-access PDU session is released over a single access, as the V-SMF or the I-SMF has to tell the anchor SMF"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"], ["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF"], ["an Xn based handover is going on, and the anchor SMF is updated"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated"], ["a handover from EPS to 5GS is executed, and the anchor SMF is updated"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"], ["the P-CSCF is restored through the AMF, and the anchor SMF is updated"], ["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF puts another PDU session anchor in the place of the one that it controls"], ["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once"], ["the I-SMF reports the usage of the traffic with N4 information"], ["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated"], ["the AMF revoked EPS bearer identities, and the anchor SMF is updated"], ["a change of the satellite backhaul has to be reported to the anchor SMF"], ["a service request is going on, and the anchor SMF is updated at its start"], ["the user plane of the PDU session was set up in a service request, and the anchor SMF is updated"], ["a remote UE report has to go to the anchor SMF"], ["the anchor SMF has to know the new UDM group of the UE"], ["the anchor SMF has to know that the resynchronization of restored data started for the UE"], ["the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF"], ["the state of the user plane connection has to be reported for the monitoring of the packet delay"], ["the counter of MO exception data has to go to the anchor SMF when the connection of the UE is resumed"], ["the usage of a secondary RAT has to be reported to the anchor SMF"], ["the anchor SMF is updated in a procedure of session breakout in the visited network"], ["the slice of the PDU session is replaced, and the anchor SMF is updated"], ["the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it"]] }]
/-- The V-SMF of a home-routed PDU session, or the I-SMF of one with an I-SMF, uses the operation Update to change the PDU session in its anchor SMF or to tell this one what came from the UE, in each of these procedures. -/
abbrev anchorUpdateHasItsOccasion : Rule (AmfDeed "anchor update has its occasion") where
  sources := [⟨"29.502", "5.2.2.8.1"⟩, ⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩,
    ⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩,
    ⟨"29.502", "5.2.2.8.2.14"⟩, ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩,
    ⟨"29.502", "5.2.2.8.2.21"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩,
    ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorUpdateHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates the PDU session at the anchor SMF with Update", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true)], done := true }
  broken := { nfType := "SMF", deed := "updates the PDU session at the anchor SMF with Update", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateHasItsOccasion.watch : Watch anchorUpdateHasItsOccasion where read := amfDeeds "anchor update has its occasion"

/-- The procedures, each with its operation. -/
def anchorUpdateGoesToItsSessionPurposes : List (String × SmfOp) := [
  ("the UE asks for a modification of the PDU session, which the anchor SMF has to know", .updateSession),
  ("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", .updateSession),
  ("the UE asks for the release of the PDU session, which the anchor SMF has to know", .updateSession),
  ("the network asks for the release of the PDU session at the anchor SMF", .updateSession),
  ("the UE asks for a multi-access PDU session over its second access, and the PDU session is there on the first one", .updateSession),
  ("a multi-access PDU session is released over a single access, as the V-SMF or the I-SMF has to tell the anchor SMF", .updateSession),
  ("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", .updateSession),
  ("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", .updateSession),
  ("an Xn based handover is going on, and the anchor SMF is updated", .updateSession),
  ("an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", .updateSession),
  ("a handover from EPS to 5GS is executed, and the anchor SMF is updated", .updateSession),
  ("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", .updateSession),
  ("a handover from EPS to 5GS is cancelled, and the anchor SMF is updated", .updateSession),
  ("a handover from EPS to 5GS failed, and the anchor SMF is updated", .updateSession),
  ("an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated", .updateSession),
  ("the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated", .updateSession),
  ("an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated", .updateSession),
  ("the P-CSCF is restored through the AMF, and the anchor SMF is updated", .updateSession),
  ("the I-SMF adds a PDU session anchor with a branching point or an uplink classifier", .updateSession),
  ("the I-SMF removes a PDU session anchor with a branching point or an uplink classifier", .updateSession),
  ("the I-SMF puts another PDU session anchor in the place of the one that it controls", .updateSession),
  ("the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once", .updateSession),
  ("the I-SMF reports the usage of the traffic with N4 information", .updateSession),
  ("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", .updateSession),
  ("the AMF revoked EPS bearer identities, and the anchor SMF is updated", .updateSession),
  ("a change of the satellite backhaul has to be reported to the anchor SMF", .updateSession),
  ("a service request is going on, and the anchor SMF is updated at its start", .updateSession),
  ("the user plane of the PDU session was set up in a service request, and the anchor SMF is updated", .updateSession),
  ("a remote UE report has to go to the anchor SMF", .updateSession),
  ("the anchor SMF has to know the new UDM group of the UE", .updateSession),
  ("the anchor SMF has to know that the resynchronization of restored data started for the UE", .updateSession),
  ("the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF", .updateSession),
  ("the state of the user plane connection has to be reported for the monitoring of the packet delay", .updateSession),
  ("the counter of MO exception data has to go to the anchor SMF when the connection of the UE is resumed", .updateSession),
  ("the usage of a secondary RAT has to be reported to the anchor SMF", .updateSession),
  ("the anchor SMF is updated in a procedure of session breakout in the visited network", .updateSession),
  ("the slice of the PDU session is replaced, and the anchor SMF is updated", .updateSession),
  ("the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it", .updateSession)]
/-- The request is a POST on the custom operation `modify` of the PDU session. -/
abbrev anchorUpdateGoesToItsSession : Rule (AmfSent "anchor update goes to its session") where
  sources := [⟨"29.502", "5.2.2.8.1"⟩, ⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩,
    ⟨"29.502", "5.2.2.8.2.7"⟩, ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩,
    ⟨"29.502", "5.2.2.8.2.14"⟩, ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩,
    ⟨"29.502", "5.2.2.8.2.21"⟩, ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩,
    ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x anchorUpdateGoesToItsSessionPurposes).isEmpty
  demands x := (meantOps x anchorUpdateGoesToItsSessionPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true)] }
  broken := { sent := { sessionAsk .updateSession with request := { (sessionAsk .updateSession).request with method := "PUT" } }, told := [("the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateGoesToItsSession.watch : Watch anchorUpdateGoesToItsSession where read := amfMessages "anchor update goes to its session"

/-- The request indication of each procedure. -/
def anchorUpdateSaysWhatItIsForRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the UE asks for a modification of the PDU session, which the anchor SMF has to know"]], has := [([["requestIndication"]], ["UE_REQ_PDU_SES_MOD"])] },
  { ops := [.updateSession], turn := .request, cases := [["the UE asks for the release of the PDU session, which the anchor SMF has to know"]], has := [([["requestIndication"]], ["UE_REQ_PDU_SES_REL"])] },
  { ops := [.updateSession], turn := .request, cases := [["the network asks for the release of the PDU session at the anchor SMF"], ["the P-CSCF is restored through the AMF, and the anchor SMF is updated"]], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_REL"])] },
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"]], has := [([["requestIndication"]], ["PDU_SES_MOB"])] },
  { ops := [.updateSession], turn := .request, cases := [["the AMF revoked EPS bearer identities, and the anchor SMF is updated"]], has := [([["requestIndication"]], ["EBI_ASSIGNMENT_REQ"])] },
  { ops := [.updateSession], turn := .request, cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated"]], has := [([["requestIndication"]], ["REL_DUE_TO_5G_AN_REQUEST"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it"], ["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF puts another PDU session anchor in the place of the one that it controls"], ["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once"], ["the I-SMF reports the usage of the traffic with N4 information"], ["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"], ["the state of the user plane connection has to be reported for the monitoring of the packet delay"], ["the anchor SMF has to know the new UDM group of the UE"], ["the anchor SMF has to know that the resynchronization of restored data started for the UE"], ["a service request is going on, and the anchor SMF is updated at its start"], ["the user plane of the PDU session was set up in a service request, and the anchor SMF is updated"], ["an Xn based handover is going on, and the anchor SMF is updated"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated"], ["a remote UE report has to go to the anchor SMF"], ["the counter of MO exception data has to go to the anchor SMF when the connection of the UE is resumed"]], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_MOD"])] },
  { ops := [.updateSession], turn := .request, cases := [["the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it"]], fails := ["the procedure has another request indication"], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_MOD"])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "the UE asked for a modification of the PDU session"]], has := [([["requestIndication"]], ["UE_REQ_PDU_SES_MOD"])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "the network asked for the modification of the PDU session"]], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_MOD"])] },
  { ops := [.updateSession], turn := .request, cases := [["a change of the satellite backhaul has to be reported to the anchor SMF"]], fails := ["the change of the satellite backhaul is found in a procedure that has another request indication"], has := [([["requestIndication"]], ["NW_REQ_PDU_SES_MOD"])] }]
/-- The request says what it is for in `requestIndication`: a modification or a release that the UE asks for; a release that the network asks for, also in a P-CSCF restoration; the mobility of the PDU session, in a handover from EPS, whether it is executed, fails or is cancelled, and in a handover between accesses; a request on EPS bearer identities, when some are revoked; the release of the resources by the access network; and in the other cases a modification that the network asks for, unless the change of a satellite backhaul is told along with a procedure that has its own value. -/
abbrev anchorUpdateSaysWhatItIsFor : Rule (AmfSent "anchor update says what it is for") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩, ⟨"29.502", "5.2.2.8.2.7"⟩,
    ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩,
    ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩, ⟨"29.502", "5.2.2.8.2.21"⟩,
    ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩, ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x anchorUpdateSaysWhatItIsForRows).isEmpty
  demands x := (stepsOf x anchorUpdateSaysWhatItIsForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true)] }
  broken := { sent := sessionAsk .updateSession, told := [("a change of the satellite backhaul has to be reported to the anchor SMF", true), ("the change of the satellite backhaul is found in a procedure that has another request indication", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateSaysWhatItIsFor.watch : Watch anchorUpdateSaysWhatItIsFor where read := amfMessages "anchor update says what it is for"

/-- What the consumer does. -/
def anchorUpdateHasItsChangesDuties : List StepDuty := [
  { deed := "puts the changes, or what the UE sent on N1, in the Update to the anchor SMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it"]] }]
/-- The request has the changes to make, or what the V-SMF or the I-SMF got from the UE in its N1 signalling. -/
abbrev anchorUpdateHasItsChanges : Rule (AmfDeed "anchor update has its changes") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorUpdateHasItsChangesDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the changes, or what the UE sent on N1, in the Update to the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the changes, or what the UE sent on N1, in the Update to the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateHasItsChanges.watch : Watch anchorUpdateHasItsChanges where read := amfDeeds "anchor update has its changes"

/-- What the request leaves out. -/
def endOfPreparationHasItsPlaceRows : List StepContent := [
  { ops := [.updateSession], turn := .request, fails := ["a handover is being executed", "a handover is being cancelled", "a handover has failed"], has := [([["hoPreparationIndication"]], ["false"])] }]
/-- The request has no `hoPreparationIndication` at false outside of the execution, the cancellation and the failure of a handover. -/
abbrev endOfPreparationHasItsPlace : Rule (AmfSent "end of preparation has its place") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x endOfPreparationHasItsPlaceRows).isEmpty
  demands x := (stepsOf x endOfPreparationHasItsPlaceRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("a handover is being executed", false), ("a handover is being cancelled", false), ("a handover has failed", false)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"hoPreparationIndication\":false}", told := [("a handover is being executed", false), ("a handover is being cancelled", false), ("a handover has failed", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfPreparationHasItsPlace.watch : Watch endOfPreparationHasItsPlace where read := amfMessages "end of preparation has its place"

/-- The options of the request. -/
def anchorUpdateMayContainMoreRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is a home-routed one with session breakout", "the V-SMF asks for the authorization of session breakout"]], has := [([["hrsboInfo"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is a home-routed one with session breakout", "the NEF changed the address configuration information"]], has := [([["ecsAddrConfigInfos"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session has an I-SMF"]], has := [([["localOffloadMgtInfo"]], [])] }]
/-- For a PDU session with session breakout, the request may have the information of the visited network, when the V-SMF asks for its authorization, and the address configuration of the edge configuration server, if the NEF changed it. For one with an I-SMF, it may have the information on the management of local offloading. -/
abbrev anchorUpdateMayContainMore : Rule (AmfSent "anchor update may contain more") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x anchorUpdateMayContainMoreRows).isEmpty
  demands x := (stepsOf x anchorUpdateMayContainMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"hrsboInfo\":{\"hrsboAuthReqInd\":true}}", told := [("the PDU session is a home-routed one with session breakout", true), ("the V-SMF asks for the authorization of session breakout", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session has an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateMayContainMore.watch : Watch anchorUpdateMayContainMore where read := amfMessages "anchor update may contain more"

/-- What the consumer should not do. -/
def pendingChangesShouldWaitDuties : List StepDuty := [
  { deed := "sends an Update that has only elements of the pending update information", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the anchor SMF gave a list of pending update information", "only elements of the list of pending update information have changed"]] }]
/-- The V-SMF or the I-SMF should not send a request for the sake of elements alone that the anchor SMF listed as pending update information. -/
abbrev pendingChangesShouldWait : Rule (AmfDeed "pending changes should wait") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x pendingChangesShouldWaitDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends an Update that has only elements of the pending update information", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the anchor SMF gave a list of pending update information", true), ("only elements of the list of pending update information have changed", true)], done := false }
  broken := { nfType := "SMF", deed := "sends an Update that has only elements of the pending update information", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the anchor SMF gave a list of pending update information", true), ("only elements of the list of pending update information have changed", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingChangesShouldWait.watch : Watch pendingChangesShouldWait where read := amfDeeds "pending changes should wait"

/-- What the consumer may do. -/
def pendingChangesMayTravelAlongDuties : List StepDuty := [
  { deed := "adds the changes of the pending elements to an Update that has other elements", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the anchor SMF gave a list of pending update information"]] }]
/-- It may add the changes of these elements to a later update that has other elements. -/
abbrev pendingChangesMayTravelAlong : Rule (AmfDeed "pending changes may travel along") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x pendingChangesMayTravelAlongDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "adds the changes of the pending elements to an Update that has other elements", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the anchor SMF gave a list of pending update information", true)], done := true }
  broken := { nfType := "SMF", deed := "adds the changes of the pending elements to an Update that has other elements", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the anchor SMF gave a list of pending update information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingChangesMayTravelAlong.watch : Watch pendingChangesMayTravelAlong where read := amfDeeds "pending changes may travel along"

/-! ## The answer to an update -/

/-- The code of the success in each case. -/
def updatedAnchorHasItsCodeCodes : List StepAnswer := [
  { ops := [.updateSession], cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"], ["the I-SMF reports the usage of the traffic with N4 information"], ["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated"]], codes := [200] },
  { ops := [.updateSession], cases := [["the UE asks for a modification of the PDU session, which the anchor SMF has to know"], ["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it"], ["the UE asks for the release of the PDU session, which the anchor SMF has to know"], ["the network asks for the release of the PDU session at the anchor SMF"], ["the UE asks for a multi-access PDU session over its second access, and the PDU session is there on the first one"], ["a multi-access PDU session is released over a single access, as the V-SMF or the I-SMF has to tell the anchor SMF"], ["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF"], ["an Xn based handover is going on, and the anchor SMF is updated"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated"], ["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"], ["the P-CSCF is restored through the AMF, and the anchor SMF is updated"], ["the I-SMF adds a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF removes a PDU session anchor with a branching point or an uplink classifier"], ["the I-SMF puts another PDU session anchor in the place of the one that it controls"], ["the I-SMF changes the branching point or uplink classifier and the PDU session anchor at once"], ["the AMF revoked EPS bearer identities, and the anchor SMF is updated"], ["a change of the satellite backhaul has to be reported to the anchor SMF"], ["a service request is going on, and the anchor SMF is updated at its start"], ["the user plane of the PDU session was set up in a service request, and the anchor SMF is updated"], ["a remote UE report has to go to the anchor SMF"], ["the anchor SMF has to know the new UDM group of the UE"], ["the anchor SMF has to know that the resynchronization of restored data started for the UE"], ["the connection information of a device behind the UE that is not a 3GPP one has to go to the anchor SMF"], ["the state of the user plane connection has to be reported for the monitoring of the packet delay"], ["the counter of MO exception data has to go to the anchor SMF when the connection of the UE is resumed"], ["the usage of a secondary RAT has to be reported to the anchor SMF"], ["the anchor SMF is updated in a procedure of session breakout in the visited network"], ["the slice of the PDU session is replaced, and the anchor SMF is updated"], ["the V-SMF or the I-SMF has something to tell to the anchor SMF on the PDU session, or to change in it"]], codes := [200, 204] }]
/-- An update that succeeds is answered with 200 or 204; with 200 alone in the execution of a handover from EPS or its failed preparation, in the execution of an N2 based handover with the insertion of an I-SMF, in a handover between accesses, for N4 information that reports the usage, and for resources that the access network released. -/
abbrev updatedAnchorHasItsCode : Rule (AmfSent "updated anchor has its code") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩, ⟨"29.502", "5.2.2.8.2.7"⟩,
    ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩,
    ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩, ⟨"29.502", "5.2.2.8.2.21"⟩,
    ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩, ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x updatedAnchorHasItsCodeCodes).isEmpty
  demands x := (codesFor x updatedAnchorHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateSession 200 "{\"n1SmInfoToUe\":{\"contentId\":\"x\"}}", told := [("a handover from EPS to 5GS is executed, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAnswer .updateSession 202, told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedAnchorHasItsCode.watch : Watch updatedAnchorHasItsCode where read := amfMessages "updated anchor has its code"

/-- The answer 200 has the representation of the status of the request, or what the V-SMF or the I-SMF needs for its N1 signalling: an HsmfUpdatedData object. -/
abbrev updatedAnchorIsDescribed : Rule (AmfSent "updated anchor is described") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 200 && answersTo x [.updateSession]
  demands x := sessionBook.fitsType "HsmfUpdatedData" x.json
  respected := { sent := sessionAnswer .updateSession 200 "{\"n1SmInfoToUe\":{\"contentId\":\"n1\"}}" }
  broken := { sent := sessionAnswer .updateSession 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedAnchorIsDescribed.watch : Watch updatedAnchorIsDescribed where read := amfMessages "updated anchor is described"

/-- What the answer has. -/
def changedConnectionIsInTheAnswerRows : List StepContent := [
  { ops := [.updateSession], turn := .success, cases := [["the PDU session may move to EPS over N26", "the information on the PDN connection of the PDU session changed"]], has := [([["epsPdnCnxInfo"]], [])] }]
/-- The answer has the information on the PDN connection in EPS when this information changed and the PDU session may move to EPS over N26. -/
abbrev changedConnectionIsInTheAnswer : Rule (AmfSent "changed connection is in the answer") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x changedConnectionIsInTheAnswerRows).isEmpty
  demands x := (stepsOf x changedConnectionIsInTheAnswerRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"epsPdnCnxInfo\":{\"pgwS8cFteid\":\"AAAA\"}}", told := [("the PDU session may move to EPS over N26", true), ("the information on the PDN connection of the PDU session changed", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the PDU session may move to EPS over N26", true), ("the information on the PDN connection of the PDU session changed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedConnectionIsInTheAnswer.watch : Watch changedConnectionIsInTheAnswer where read := amfMessages "changed connection is in the answer"

/-- What the consumer does. -/
def newConnectionReplacesTheOldDuties : List StepDuty := [
  { deed := "overwrites the stored information on the PDN connection with the one received", cases := [["it is the V-SMF or the I-SMF of the PDU session", "an answer to its Update has epsPdnCnxInfo"]] }]
/-- The V-SMF or the I-SMF that gets this information puts it in the place of the one that it stored. -/
abbrev newConnectionReplacesTheOld : Rule (AmfDeed "new connection replaces the old") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x newConnectionReplacesTheOldDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "overwrites the stored information on the PDN connection with the one received", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("an answer to its Update has epsPdnCnxInfo", true)], done := true }
  broken := { nfType := "SMF", deed := "overwrites the stored information on the PDN connection with the one received", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("an answer to its Update has epsPdnCnxInfo", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newConnectionReplacesTheOld.watch : Watch newConnectionReplacesTheOld where read := amfDeeds "new connection replaces the old"

/-- The options of the answer. -/
def updatedAnchorMayTellMoreRows : List StepContent := [
  { ops := [.updateSession], turn := .code 200, cases := [["the PDU session is a home-routed one with session breakout"]], has := [([["hrsboInfo"]], [])] },
  { ops := [.updateSession], turn := .code 200, cases := [["the PDU session has an I-SMF"]], has := [([["localOffloadMgtInfo"]], [])] }]
/-- The answer may have the information of the home network on session breakout, for a PDU session with it, and the information for the I-SMF on the management of local offloading, for one with an I-SMF. -/
abbrev updatedAnchorMayTellMore : Rule (AmfSent "updated anchor may tell more") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x updatedAnchorMayTellMoreRows).isEmpty
  demands x := (stepsOf x updatedAnchorMayTellMoreRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"hrsboInfo\":{\"hrsboAuthResult\":true}}", told := [("the PDU session is a home-routed one with session breakout", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the PDU session has an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedAnchorMayTellMore.watch : Watch updatedAnchorMayTellMore where read := amfMessages "updated anchor may tell more"

/-- An update that fails or is redirected is answered with a status code that table 6.1.3.6.4.2.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev anchorUpdateFailureHasAListedCode : Rule (AmfSent "anchor update failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩, ⟨"29.502", "5.2.2.8.2.7"⟩,
    ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩,
    ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩, ⟨"29.502", "5.2.2.8.2.21"⟩,
    ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩, ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateSession]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .updateSession 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateSession 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateFailureHasAListedCode.watch : Watch anchorUpdateFailureHasAListedCode where read := amfMessages "anchor update failure has a listed code"

/-- An error 4xx or 5xx to an update is explained in an HsmfUpdateError, whose `error` has one of the application errors of this table as its cause. -/
abbrev anchorUpdateFailureIsExplained : Rule (AmfSent "anchor update failure is explained") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩, ⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.3"⟩, ⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.6"⟩, ⟨"29.502", "5.2.2.8.2.7"⟩,
    ⟨"29.502", "5.2.2.8.2.8"⟩, ⟨"29.502", "5.2.2.8.2.9"⟩, ⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.11"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩,
    ⟨"29.502", "5.2.2.8.2.15"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩, ⟨"29.502", "5.2.2.8.2.18"⟩, ⟨"29.502", "5.2.2.8.2.19"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩, ⟨"29.502", "5.2.2.8.2.21"⟩,
    ⟨"29.502", "5.2.2.8.2.22"⟩, ⟨"29.502", "5.2.2.8.2.23"⟩, ⟨"29.502", "5.2.2.8.2.24"⟩, ⟨"29.502", "5.2.2.8.2.25"⟩, ⟨"29.502", "5.2.2.8.2.26"⟩, ⟨"29.502", "5.2.2.8.2.27"⟩, ⟨"29.502", "5.2.2.8.2.28"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateSession] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .updateSession 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateSession 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorUpdateFailureIsExplained.watch : Watch anchorUpdateFailureIsExplained where read := amfMessages "anchor update failure is explained"

/-- What the refusal has for the UE. -/
def refusedAnchorUpdateAnswersTheUeRows : List StepContent := [
  { ops := [.updateSession], turn := .error, asks := [(["n1SmInfoFromUe"], "")], has := [([["n1smCause"]], [])] },
  { ops := [.updateSession], turn := .error, cases := [["the SMF has N1 SM information for the UE that the I-SMF or the V-SMF need not interpret"]], has := [([["n1SmInfoToUe"]], [])] },
  { ops := [.updateSession], turn := .error, asks := [(["requestIndication"], "UE_REQ_PDU_SES_MOD"), (["pti"], "")], has := [([["pti"]], [])] }]
/-- The refusal has the 5GSM cause that the anchor SMF proposes for the UE, when the request had N1 SM information of the UE; the N1 SM information that the V-SMF or the I-SMF need not interpret, when there is some to return; and the procedure transaction identity of the request, when it refuses a modification that the UE asked for. -/
abbrev refusedAnchorUpdateAnswersTheUe : Rule (AmfSent "refused anchor update answers the ue") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedAnchorUpdateAnswersTheUeRows).isEmpty
  demands x := (stepsOf x refusedAnchorUpdateAnswersTheUeRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"},\"n1smCause\":\"1A\"}" (headers := [("content-type", "application/json")]) (asked := "{\"n1SmInfoFromUe\":{\"contentId\":\"x\"}}") }
  broken := { sent := sessionAnswer .updateSession 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) (asked := "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"pti\":1}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedAnchorUpdateAnswersTheUe.watch : Watch refusedAnchorUpdateAnswersTheUe where read := amfMessages "refused anchor update answers the ue"

/-- What the anchor SMF does. -/
def needlessIndicationIsIgnoredDuties : List StepDuty := [
  { deed := "ignores hoPreparationIndication", cases := [["hoPreparationIndication was received with false"]], fails := ["hoPreparationIndication was received before with true"] },
  { deed := "goes on with the processing of the Update", cases := [["hoPreparationIndication was received with false"]], fails := ["hoPreparationIndication was received before with true"] }]
/-- When `hoPreparationIndication` comes with false and never came with true before, the anchor SMF ignores it and goes on with the request. -/
abbrev needlessIndicationIsIgnored : Rule (AmfDeed "needless indication is ignored") where
  sources := [⟨"29.502", "5.2.2.8.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x needlessIndicationIsIgnoredDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "ignores hoPreparationIndication", told := [("hoPreparationIndication was received with false", true), ("hoPreparationIndication was received before with true", false)], done := true }
  broken := { nfType := "SMF", deed := "goes on with the processing of the Update", told := [("hoPreparationIndication was received with false", true), ("hoPreparationIndication was received before with true", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def needlessIndicationIsIgnored.watch : Watch needlessIndicationIsIgnored where read := amfDeeds "needless indication is ignored"

/-! ## Modifications and releases -/

/-- What the request has. -/
def ueModificationReachesTheAnchorRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the UE asks for a modification of the PDU session, which the anchor SMF has to know", "the UE asked for changes in its N1 SM information"]], has := [([["n1SmInfoFromUe"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the UE asks for a modification of the PDU session, which the anchor SMF has to know", "the UE said that the PDU session may become a multi-access one"]], has := [([["maNwUpgradeInd"]], ["true"])] }]
/-- For a modification that the UE asks for, the request has the N1 SM information of the UE with what it wants changed, or tells that the PDU session may become a multi-access one. -/
abbrev ueModificationReachesTheAnchor : Rule (AmfSent "ue modification reaches the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x ueModificationReachesTheAnchorRows).isEmpty
  demands x := (stepsOf x ueModificationReachesTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"n1SmInfoFromUe\":{\"contentId\":\"x\"}}", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true), ("the UE asked for changes in its N1 SM information", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the UE asks for a modification of the PDU session, which the anchor SMF has to know", true), ("the UE said that the PDU session may become a multi-access one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueModificationReachesTheAnchor.watch : Watch ueModificationReachesTheAnchor where read := amfMessages "ue modification reaches the anchor"

/-- What the request has. -/
def visitedNetworkReportsToTheAnchorRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows were released"]], has := [([["qosFlowsRelNotifyList"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows do not meet their targets any more"], ["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows meet their targets again"]], has := [([["qosFlowsNotifyList"]], []), ([["qosFlowsNotifyList", "*", "notificationCause"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the NG-RAN gave a new status of a user plane security that the policy prefers"]], has := [([["NotifyList"]], []), ([["securityResult"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the access type of the PDU session can be changed"]], has := [([["anTypeCanBeChanged"]], ["true"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "there is a counter of MO exception data to report"], ["the counter of MO exception data has to go to the anchor SMF when the connection of the UE is resumed"]], has := [([["moExpDataCounter"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the visited network wants the QoS to be modified", "the H-SMF supports VQOS"]], has := [([["vplmnQos"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the NG-RAN or the V-SMF rejected QoS flows in the establishment of the PDU session"]], has := [([["qosFlowsRelNotifyList"]], [])] }]
/-- For what the visited network asks or notifies, the request has, as the case is: the QoS flows that are released; the QoS flows whose targets are missed or met again, with a notification cause; the notification on the security of the user plane with its result, when the NG-RAN gave a new status for a policy that prefers it; that the access type can change; the counter of MO exception data; the QoS that the visited network wants, when the H-SMF supports VQOS; and the QoS flows that the NG-RAN or the V-SMF rejected in the establishment. -/
abbrev visitedNetworkReportsToTheAnchor : Rule (AmfSent "visited network reports to the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x visitedNetworkReportsToTheAnchorRows).isEmpty
  demands x := (stepsOf x visitedNetworkReportsToTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"qosFlowsRelNotifyList\":[{\"qfi\":1}]}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("QoS flows were released", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("the NG-RAN or the V-SMF rejected QoS flows in the establishment of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedNetworkReportsToTheAnchor.watch : Watch visitedNetworkReportsToTheAnchor where read := amfMessages "visited network reports to the anchor"

/-- The cause in each case. -/
def qosNotificationHasItsCauseRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows do not meet their targets any more", "no alternative QoS profile is used for the QoS flow"]], has := [([["qosFlowsNotifyList", "*", "notificationCause"]], ["QOS_NOT_FULFILLED", "QOS_NOT_FULFILLED_DL", "QOS_NOT_FULFILLED_UL"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows do not meet their targets any more", "alternative QoS profiles are used for the QoS flow"]], has := [([["qosFlowsNotifyList", "*", "notificationCause"]], ["QOS_NOT_FULFILLED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows meet their targets again"]], has := [([["qosFlowsNotifyList", "*", "notificationCause"]], ["QOS_FULFILLED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the NG-RAN told that it does not fulfil the preferred user plane security"]], has := [([["NotifyList", "*", "notificationCause"]], ["UP_SEC_NOT_FULFILLED"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the NG-RAN told that it fulfils the preferred user plane security again"]], has := [([["NotifyList", "*", "notificationCause"]], ["UP_SEC_FULFILLED"])] }]
/-- The notification cause of a QoS flow is the one that the NG-RAN indicates: for targets that are missed without alternative profiles, QOS_NOT_FULFILLED, for both directions or for one; with alternative profiles, QOS_NOT_FULFILLED; for targets that are met again, QOS_FULFILLED. The notification on a preferred security says whether it is fulfilled. -/
abbrev qosNotificationHasItsCause : Rule (AmfSent "qos notification has its cause") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x qosNotificationHasItsCauseRows).isEmpty
  demands x := (stepsOf x qosNotificationHasItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"qosFlowsNotifyList\":[{\"notificationCause\":\"QOS_NOT_FULFILLED\"}]}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("QoS flows do not meet their targets any more", true), ("no alternative QoS profile is used for the QoS flow", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("the NG-RAN told that it fulfils the preferred user plane security again", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosNotificationHasItsCause.watch : Watch qosNotificationHasItsCause where read := amfMessages "qos notification has its cause"

/-- The options of the request. -/
def currentProfileMayBeReportedRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows do not meet their targets any more", "alternative QoS profiles are used for the QoS flow"]], has := [([["qosFlowsNotifyList", "*", "currentQosProfileIndex"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "QoS flows do not meet their targets any more", "alternative QoS profiles are used for the QoS flow", "the NG-RAN fulfils not even the lowest alternative QoS profile"]], has := [([["qosFlowsNotifyList", "*", "nullQoSProfileIndex"]], ["true"])] },
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", "the V-SMF rejected QoS flows in the establishment of the PDU session"]], has := [([["qosFlowsVsmfRejectedList"]], [])] }]
/-- With alternative profiles, the request may also tell which of them the NG-RAN can fulfil now, or that it cannot even fulfil the lowest one. For QoS flows that the V-SMF rejected in the establishment, it may have the list of these flows. -/
abbrev currentProfileMayBeReported : Rule (AmfSent "current profile may be reported") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x currentProfileMayBeReportedRows).isEmpty
  demands x := (stepsOf x currentProfileMayBeReportedRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"qosFlowsNotifyList\":[{\"currentQosProfileIndex\":1,\"notificationCause\":\"QOS_NOT_FULFILLED\"}]}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("QoS flows do not meet their targets any more", true), ("alternative QoS profiles are used for the QoS flow", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("the V-SMF rejected QoS flows in the establishment of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentProfileMayBeReported.watch : Watch currentProfileMayBeReported where read := amfMessages "current profile may be reported"

/-- What the request leaves out. -/
def vplmnQosNeedsTheFeatureRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it"]], fails := ["the H-SMF supports VQOS"], has := [([["vplmnQos"]], [])] }]
/-- The visited network asks for no change of the QoS of an H-SMF that does not support VQOS. -/
abbrev vplmnQosNeedsTheFeature : Rule (AmfSent "vplmn qos needs the feature") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x vplmnQosNeedsTheFeatureRows).isEmpty
  demands x := (stepsOf x vplmnQosNeedsTheFeatureRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\"}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("the H-SMF supports VQOS", false)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"vplmnQos\":{\"5qi\":1}}", told := [("the visited network asks for a modification of the PDU session at the anchor SMF, or notifies something of it", true), ("the H-SMF supports VQOS", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vplmnQosNeedsTheFeature.watch : Watch vplmnQosNeedsTheFeature where read := amfMessages "vplmn qos needs the feature"

/-- What the SMF may do. -/
def anchorMayCheckTheAdmissionDuties : List StepDuty := [
  { deed := "performs the admission control of the slice before the PDU session moves to 3GPP access", cases := [["anTypeCanBeChanged was received with true", "the PDU session moves from non-3GPP to 3GPP access"]] },
  { deed := "performs the admission control of the slice for the target access", cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"]] },
  { deed := "refuses the Update for the handover between accesses", cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the admission control of the slice failed for the target access"]] }]
/-- When the PDU session is to move from non-3GPP to 3GPP access, and `anTypeCanBeChanged` says so, the SMF may check the admission to the slice before the PDU session moves. In a handover between accesses, it may do this for the target access and refuse the request when the admission fails. -/
abbrev anchorMayCheckTheAdmission : Rule (AmfDeed "anchor may check the admission") where
  sources := [⟨"29.502", "5.2.2.8.2.2"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorMayCheckTheAdmissionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the admission control of the slice before the PDU session moves to 3GPP access", told := [("anTypeCanBeChanged was received with true", true), ("the PDU session moves from non-3GPP to 3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "refuses the Update for the handover between accesses", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the admission control of the slice failed for the target access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorMayCheckTheAdmission.watch : Watch anchorMayCheckTheAdmission where read := amfDeeds "anchor may check the admission"

/-- What the request has. -/
def reactivationReleaseHasItsCauseRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the P-CSCF is restored through the AMF, and the anchor SMF is updated"]], has := [([["cause"]], ["REL_DUE_TO_REACTIVATION"])] }]
/-- In a P-CSCF restoration through the AMF, the request has the cause REL_DUE_TO_REACTIVATION. -/
abbrev reactivationReleaseHasItsCause : Rule (AmfSent "reactivation release has its cause") where
  sources := [⟨"29.502", "5.2.2.8.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x reactivationReleaseHasItsCauseRows).isEmpty
  demands x := (stepsOf x reactivationReleaseHasItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_REL\",\"cause\":\"REL_DUE_TO_REACTIVATION\"}", told := [("the P-CSCF is restored through the AMF, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the P-CSCF is restored through the AMF, and the anchor SMF is updated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactivationReleaseHasItsCause.watch : Watch reactivationReleaseHasItsCause where read := amfMessages "reactivation release has its cause"

/-- What the answer has. -/
def ranReleaseMayEndTheSessionRows : List StepContent := [
  { ops := [.updateSession], turn := .code 200, cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", "the SMF releases the PDU session"]], has := [([["n1SmInfoToUe"]], [])] }]
/-- When the access network released the resources and the SMF keeps the PDU session, the answer 200 has no N1 SM information for the UE; when the SMF releases the PDU session, it has this information. -/
abbrev ranReleaseMayEndTheSession : Rule (AmfSent "ran release may end the session") where
  sources := [⟨"29.502", "5.2.2.8.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x ranReleaseMayEndTheSessionRows).isEmpty
  demands x := (stepsOf x ranReleaseMayEndTheSessionRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"n1SmInfoToUe\":{\"contentId\":\"x\"}}", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF releases the PDU session", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF releases the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranReleaseMayEndTheSession.watch : Watch ranReleaseMayEndTheSession where read := amfMessages "ran release may end the session"

/-- What the answer leaves out. -/
def keptSessionSendsNothingToTheUeRows : List StepContent := [
  { ops := [.updateSession], turn := .code 200, cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", "the SMF keeps the PDU session"]], has := [([["n1SmInfoToUe"]], [])] }]
/-- In the first of these cases, the N1 SM information is absent. -/
abbrev keptSessionSendsNothingToTheUe : Rule (AmfSent "kept session sends nothing to the ue") where
  sources := [⟨"29.502", "5.2.2.8.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x keptSessionSendsNothingToTheUeRows).isEmpty
  demands x := (stepsOf x keptSessionSendsNothingToTheUeRows).all (hasNoneOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"pti\":1}", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF keeps the PDU session", true)] }
  broken := { sent := sessionAnswer .updateSession 200 "{\"n1SmInfoToUe\":{\"contentId\":\"x\"}}", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF keeps the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptSessionSendsNothingToTheUe.watch : Watch keptSessionSendsNothingToTheUe where read := amfMessages "kept session sends nothing to the ue"

/-- What the SMF does. -/
def releaseCommandIsInTheAnswerDuties : List StepDuty := [
  { deed := "puts a PDU Session Release Command in n1SmInfoToUe", cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", "the SMF releases the PDU session"]] }]
/-- This N1 SM information has a PDU Session Release Command. -/
abbrev releaseCommandIsInTheAnswer : Rule (AmfDeed "release command is in the answer") where
  sources := [⟨"29.502", "5.2.2.8.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x releaseCommandIsInTheAnswerDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts a PDU Session Release Command in n1SmInfoToUe", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF releases the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "puts a PDU Session Release Command in n1SmInfoToUe", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF releases the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCommandIsInTheAnswer.watch : Watch releaseCommandIsInTheAnswer where read := amfDeeds "release command is in the answer"

/-- What the SMF may do. -/
def ranReleaseLeavesAChoiceDuties : List StepDuty := [
  { deed := "keeps the PDU session with its user plane connection deactivated", cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated"]] },
  { deed := "releases the PDU session", cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated"]] },
  { deed := "puts PCO and a cause in the PDU Session Release Command", cases := [["the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", "the SMF releases the PDU session"]] }]
/-- After a release of the resources by the access network, the SMF may keep the PDU session without its user plane connection, or release it; the release command may have PCO and a cause. -/
abbrev ranReleaseLeavesAChoice : Rule (AmfDeed "ran release leaves a choice") where
  sources := [⟨"29.502", "5.2.2.8.2.15"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x ranReleaseLeavesAChoiceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the PDU session with its user plane connection deactivated", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true)], done := true }
  broken := { nfType := "SMF", deed := "puts PCO and a cause in the PDU Session Release Command", told := [("the access network released the resources of the PDU session with a notification to the AMF, and the anchor SMF is updated", true), ("the SMF releases the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranReleaseLeavesAChoice.watch : Watch ranReleaseLeavesAChoice where read := amfDeeds "ran release leaves a choice"

/-- What the request has. -/
def revokedIdentitiesAreNamedRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the AMF revoked EPS bearer identities, and the anchor SMF is updated"]], has := [([["revokeEbiList"]], [])] }]
/-- When the AMF revoked EPS bearer identities, the request has the list of those to release. -/
abbrev revokedIdentitiesAreNamed : Rule (AmfSent "revoked identities are named") where
  sources := [⟨"29.502", "5.2.2.8.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x revokedIdentitiesAreNamedRows).isEmpty
  demands x := (stepsOf x revokedIdentitiesAreNamedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"EBI_ASSIGNMENT_REQ\",\"revokeEbiList\":[1]}", told := [("the AMF revoked EPS bearer identities, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the AMF revoked EPS bearer identities, and the anchor SMF is updated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokedIdentitiesAreNamed.watch : Watch revokedIdentitiesAreNamed where read := amfMessages "revoked identities are named"

/-- What the anchor SMF does. -/
def revokedIdentitiesAreFreedDuties : List StepDuty := [
  { deed := "removes the association of the EPS bearer identities of revokeEbiList with their QoS flows", cases := [["revokeEbiList was received from the V-SMF or the I-SMF"]] }]
/-- The anchor SMF takes the association of these identities with their QoS flows away. -/
abbrev revokedIdentitiesAreFreed : Rule (AmfDeed "revoked identities are freed") where
  sources := [⟨"29.502", "5.2.2.8.2.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x revokedIdentitiesAreFreedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "removes the association of the EPS bearer identities of revokeEbiList with their QoS flows", told := [("revokeEbiList was received from the V-SMF or the I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "removes the association of the EPS bearer identities of revokeEbiList with their QoS flows", told := [("revokeEbiList was received from the V-SMF or the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokedIdentitiesAreFreed.watch : Watch revokedIdentitiesAreFreed where read := amfDeeds "revoked identities are freed"

/-! ## The anchor and a handover -/

/-- What the request has. -/
def handoverEndsThePreparationRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"]], has := [([["hoPreparationIndication"]], ["false"])] },
  { ops := [.updateSession], turn := .request, cases := [["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated"]], has := [([["cause"]], ["HO_FAILURE"])] },
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"]], has := [([["cause"]], ["HO_CANCEL"])] },
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated"]], has := [([["epsBearerId"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"]], has := [([["epsBearerId"]], ["[]"])] }]
/-- The request that ends the preparation of a handover from EPS, or of an N2 based one with the insertion of an I-SMF, has `hoPreparationIndication` at false, be it for the execution, the failure or the cancellation. Except in the execution it has the cause, HO_FAILURE or HO_CANCEL. In a handover from EPS it has the EPS bearer identities that were handed over, and an empty list in the other cases. -/
abbrev handoverEndsThePreparation : Rule (AmfSent "handover ends the preparation") where
  sources := [⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x handoverEndsThePreparationRows).isEmpty
  demands x := (stepsOf x handoverEndsThePreparationRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"PDU_SES_MOB\",\"hoPreparationIndication\":false,\"epsBearerId\":[1]}", told := [("a handover from EPS to 5GS is executed, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverEndsThePreparation.watch : Watch handoverEndsThePreparation where read := amfMessages "handover ends the preparation"

/-- What the request has. -/
def handoverGivesItsTunnelRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated", "it is the V-SMF"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", "it is the V-SMF"]], has := [([["vcnTunnelInfo"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated", "it is the I-SMF"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", "it is the I-SMF"]], has := [([["icnTunnelInfo"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated", "the AMF gave containers on the usage of a secondary RAT"]], has := [([["secondaryRatUsageDataReportContainer"]], [])] }]
/-- In the execution of a handover from EPS, and after its failed preparation, the request has the downlink N9 tunnel of the UPF of the V-SMF or of the I-SMF; in the execution also the containers on the usage of a secondary RAT that the AMF gave. -/
abbrev handoverGivesItsTunnel : Rule (AmfSent "handover gives its tunnel") where
  sources := [⟨"29.502", "5.2.2.8.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x handoverGivesItsTunnelRows).isEmpty
  demands x := (stepsOf x handoverGivesItsTunnelRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"PDU_SES_MOB\",\"vcnTunnelInfo\":{\"gtpTeid\":\"0000000a\"},\"hoPreparationIndication\":false,\"epsBearerId\":[1]}", told := [("a handover from EPS to 5GS is executed, and the anchor SMF is updated", true), ("it is the V-SMF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("a handover from EPS to 5GS is executed, and the anchor SMF is updated", true), ("the AMF gave containers on the usage of a secondary RAT", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverGivesItsTunnel.watch : Watch handoverGivesItsTunnel where read := amfMessages "handover gives its tunnel"

/-- What the request has. -/
def failedFlowsAreToldToTheAnchorRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated", "QoS flows could not be established at the target RAN"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "QoS flows could not be established at the target RAN"], ["an Xn based handover is going on, and the anchor SMF is updated", "QoS flows could not be established at the target RAN"]], has := [([["qosFlowsRelNotifyList"]], [])] }]
/-- In the execution of an N2 based handover and in an Xn based one, the request lists the QoS flows that could not be set up at the target. -/
abbrev failedFlowsAreToldToTheAnchor : Rule (AmfSent "failed flows are told to the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x failedFlowsAreToldToTheAnchorRows).isEmpty
  demands x := (stepsOf x failedFlowsAreToldToTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"qosFlowsRelNotifyList\":[{\"qfi\":1}],\"hoPreparationIndication\":false}", told := [("an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated", true), ("QoS flows could not be established at the target RAN", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated", true), ("QoS flows could not be established at the target RAN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedFlowsAreToldToTheAnchor.watch : Watch failedFlowsAreToldToTheAnchor where read := amfMessages "failed flows are told to the anchor"

/-- What the request has. -/
def missedSecurityIsNotifiedRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", "the target NG-RAN rejected the PDU session because it does not support the enforcement of the user plane security", "the user plane security policy requires this enforcement"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated", "the target NG-RAN rejected the PDU session because it does not support the enforcement of the user plane security", "the user plane security policy requires this enforcement"]], has := [([["NotifyList"]], []), ([["NotifyList", "*", "notificationCause"]], ["UP_SEC_NOT_FULFILLED"])] }]
/-- When the target NG-RAN rejected the PDU session in the preparation because it cannot enforce the security of the user plane that the policy requires, the request has a notification with UP_SEC_NOT_FULFILLED. -/
abbrev missedSecurityIsNotified : Rule (AmfSent "missed security is notified") where
  sources := [⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x missedSecurityIsNotifiedRows).isEmpty
  demands x := (stepsOf x missedSecurityIsNotifiedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"PDU_SES_MOB\",\"NotifyList\":[{\"notificationCause\":\"UP_SEC_NOT_FULFILLED\"}],\"hoPreparationIndication\":false,\"cause\":\"HO_FAILURE\",\"epsBearerId\":[]}", told := [("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", true), ("the target NG-RAN rejected the PDU session because it does not support the enforcement of the user plane security", true), ("the user plane security policy requires this enforcement", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", true), ("the target NG-RAN rejected the PDU session because it does not support the enforcement of the user plane security", true), ("the user plane security policy requires this enforcement", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missedSecurityIsNotified.watch : Watch missedSecurityIsNotified where read := amfMessages "missed security is notified"

/-- What the anchor SMF does. -/
def anchorFollowsTheHandoverDuties : List StepDuty := [
  { deed := "switches the downlink user plane of the PDU session to the N9 tunnel received", cases := [["a handover from EPS to 5GS is executed, and the anchor SMF is updated", "hoPreparationIndication was received with false"], ["an N2 based handover with the insertion of an I-SMF is executed, and the SMF is updated", "hoPreparationIndication was received with false"], ["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", "the anchor SMF keeps the PDU session"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated", "the anchor SMF keeps the PDU session"]] },
  { deed := "releases the resources prepared for the handover", cases := [["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"], ["an N2 based handover with the insertion of an I-SMF is cancelled, and the SMF is updated"]] }]
/-- In the execution, the anchor SMF switches the downlink user plane with the N9 tunnel that it got, when `hoPreparationIndication` was false. After a failed preparation, it does so if it keeps the PDU session. After a cancellation, or the failure of a handover from EPS, it releases the resources prepared for the handover. -/
abbrev anchorFollowsTheHandover : Rule (AmfDeed "anchor follows the handover") where
  sources := [⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩, ⟨"29.502", "5.2.2.8.2.13"⟩, ⟨"29.502", "5.2.2.8.2.14"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorFollowsTheHandoverDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "switches the downlink user plane of the PDU session to the N9 tunnel received", told := [("a handover from EPS to 5GS is executed, and the anchor SMF is updated", true), ("hoPreparationIndication was received with false", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the resources prepared for the handover", told := [("a handover from EPS to 5GS is cancelled, and the anchor SMF is updated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorFollowsTheHandover.watch : Watch anchorFollowsTheHandover where read := amfDeeds "anchor follows the handover"

/-- What the anchor SMF should do. -/
def unkeptSessionShouldBeReleasedDuties : List StepDuty := [
  { deed := "triggers the release of the PDU session as 5.2.2.8.3.3 says", cases := [["the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", "the anchor SMF does not keep the PDU session"], ["the preparation of an N2 based handover with the insertion of an I-SMF failed, and the SMF is updated", "the anchor SMF does not keep the PDU session"]] }]
/-- After a failed preparation, an anchor SMF that does not keep the PDU session should start its release as 5.2.2.8.3.3 says. -/
abbrev unkeptSessionShouldBeReleased : Rule (AmfDeed "unkept session should be released") where
  sources := [⟨"29.502", "5.2.2.8.2.4"⟩, ⟨"29.502", "5.2.2.8.2.12"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x unkeptSessionShouldBeReleasedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "triggers the release of the PDU session as 5.2.2.8.3.3 says", told := [("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", true), ("the anchor SMF does not keep the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "triggers the release of the PDU session as 5.2.2.8.3.3 says", told := [("the preparation of a handover from EPS to 5GS failed, and the anchor SMF is updated", true), ("the anchor SMF does not keep the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unkeptSessionShouldBeReleased.watch : Watch unkeptSessionShouldBeReleased where read := amfDeeds "unkept session should be released"

/-- What the anchor SMF does not do. -/
def connectionOutlivesAFailedHandoverDuties : List StepDuty := [
  { deed := "releases the PDN connection that was to be handed over", cases := [["a handover from EPS to 5GS is cancelled, and the anchor SMF is updated"], ["a handover from EPS to 5GS failed, and the anchor SMF is updated"]] }]
/-- After the cancellation or the failure of a handover from EPS, the combined PGW-C+SMF does not release the PDN connection that should have been handed over. -/
abbrev connectionOutlivesAFailedHandover : Rule (AmfDeed "connection outlives a failed handover") where
  sources := [⟨"29.502", "5.2.2.8.2.14"⟩, ⟨"29.502", "5.2.2.8.2.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x connectionOutlivesAFailedHandoverDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "releases the PDN connection that was to be handed over", told := [("a handover from EPS to 5GS is cancelled, and the anchor SMF is updated", true)], done := false }
  broken := { nfType := "SMF", deed := "releases the PDN connection that was to be handed over", told := [("a handover from EPS to 5GS is cancelled, and the anchor SMF is updated", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionOutlivesAFailedHandover.watch : Watch connectionOutlivesAFailedHandover where read := amfDeeds "connection outlives a failed handover"

/-- What the request has. -/
def accessHandoverNamesItsTargetRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"]], has := [([["anType"]], ["3GPP_ACCESS", "NON_3GPP_ACCESS"])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the target access is 3GPP access"]], has := [([["anType"]], ["3GPP_ACCESS"])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the target access is non-3GPP access"]], has := [([["anType"]], ["NON_3GPP_ACCESS"])] }]
/-- In a handover between 3GPP and non-3GPP access, the request has the target access type. -/
abbrev accessHandoverNamesItsTarget : Rule (AmfSent "access handover names its target") where
  sources := [⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x accessHandoverNamesItsTargetRows).isEmpty
  demands x := (stepsOf x accessHandoverNamesItsTargetRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"PDU_SES_MOB\",\"anType\":\"3GPP_ACCESS\"}", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the target access is non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessHandoverNamesItsTarget.watch : Watch accessHandoverNamesItsTarget where read := amfMessages "access handover names its target"

/-- What the answer has. -/
def targetAccessHasItsFlowsRows : List StepContent := [
  { ops := [.updateSession], turn := .code 200, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated"]], has := [([["qosFlowsSetupList"]], [])] },
  { ops := [.updateSession], turn := .code 200, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the PDU session may move to EPS during its life"]], has := [([["epsPdnCnxInfo"]], []), ([["epsBearerInfo"]], [])] }]
/-- The answer has all the information on the QoS flows of the PDU session for the target access; and, in a handover to 3GPP access, the information on the PDN connection and on each EPS bearer, when the PDU session may move to EPS. -/
abbrev targetAccessHasItsFlows : Rule (AmfSent "target access has its flows") where
  sources := [⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x targetAccessHasItsFlowsRows).isEmpty
  demands x := (stepsOf x targetAccessHasItsFlowsRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"qosFlowsSetupList\":[{\"qfi\":1,\"qosRules\":\"AAAA\"}]}", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the PDU session is handed over from non-3GPP to 3GPP access", true), ("the PDU session may move to EPS during its life", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAccessHasItsFlows.watch : Watch targetAccessHasItsFlows where read := amfMessages "target access has its flows"

/-- The options of the answer. -/
def targetAccessMayHaveItsSecurityRows : List StepContent := [
  { ops := [.updateSession], turn := .code 200, cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access"]], has := [([["upSecurity"], ["maxIntegrityProtectedDataRateUl"], ["maxIntegrityProtectedDataRateDl"]], [])] }]
/-- In a handover to 3GPP access, the answer may have the user plane security policy and the maximum integrity protected data rates. -/
abbrev targetAccessMayHaveItsSecurity : Rule (AmfSent "target access may have its security") where
  sources := [⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x targetAccessMayHaveItsSecurityRows).isEmpty
  demands x := (stepsOf x targetAccessMayHaveItsSecurityRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"upSecurity\":{\"upConfid\":\"REQUIRED\",\"upIntegr\":\"REQUIRED\"},\"qosFlowsSetupList\":[{\"qfi\":1,\"qosRules\":\"AAAA\"}]}", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the PDU session is handed over from non-3GPP to 3GPP access", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the PDU session is handed over from non-3GPP to 3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAccessMayHaveItsSecurity.watch : Watch targetAccessMayHaveItsSecurity where read := amfMessages "target access may have its security"

/-- What the consumer does. -/
def targetAccessReplacesTheSourceDuties : List StepDuty := [
  { deed := "deletes the information received earlier for the source access", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the anchor SMF answered 200"]] },
  { deed := "uses the information received for the target access", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the anchor SMF answered 200"]] },
  { deed := "reports the failed QoS flows to the anchor SMF with an Update that has qosFlowsRelNotifyList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "QoS flows could not be established in the target access, and others could"]] },
  { deed := "asks the anchor SMF to release the PDU session with Release", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "no QoS flow can be established in the target access"]] }]
/-- After the answer 200, the V-SMF or the I-SMF deletes what it had for the source access and uses what it got for the target one. It reports QoS flows that cannot be set up in the target access with an Update, or has the PDU session released when none can. -/
abbrev targetAccessReplacesTheSource : Rule (AmfDeed "target access replaces the source") where
  sources := [⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x targetAccessReplacesTheSourceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "deletes the information received earlier for the source access", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the anchor SMF answered 200", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the anchor SMF to release the PDU session with Release", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("no QoS flow can be established in the target access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetAccessReplacesTheSource.watch : Watch targetAccessReplacesTheSource where read := amfDeeds "target access replaces the source"

/-- What the anchor SMF may do. -/
def identitiesMayBeAskedForFirstDuties : List StepDuty := [
  { deed := "asks for EPS bearer identities with an Update before it answers", cases := [["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the PDU session may move to EPS during its life"]] }]
/-- In a handover to 3GPP access of a PDU session that may move to EPS, the anchor SMF may ask for EPS bearer identities with an Update before its answer. -/
abbrev identitiesMayBeAskedForFirst : Rule (AmfDeed "identities may be asked for first") where
  sources := [⟨"29.502", "5.2.2.8.2.5"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x identitiesMayBeAskedForFirstDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks for EPS bearer identities with an Update before it answers", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the PDU session is handed over from non-3GPP to 3GPP access", true), ("the PDU session may move to EPS during its life", true)], done := true }
  broken := { nfType := "SMF", deed := "asks for EPS bearer identities with an Update before it answers", told := [("the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", true), ("the PDU session is handed over from non-3GPP to 3GPP access", true), ("the PDU session may move to EPS during its life", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesMayBeAskedForFirst.watch : Watch identitiesMayBeAskedForFirst where read := amfDeeds "identities may be asked for first"

/-- What the request and the answer have. -/
def xnSecurityReachesTheAnchorRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["an Xn based handover is going on, and the anchor SMF is updated", "the NG-RAN gave the security information of the user plane"]], has := [([["upSecurityInfo"]], [])] },
  { ops := [.updateSession], turn := .success, cases := [["an Xn based handover is going on, and the anchor SMF is updated", "upSecurityInfo was received with the update", "the received user plane security policy is not the stored one"]], has := [([["upSecurity"]], [])] }]
/-- In an Xn based handover, the request has the security information of the user plane that the NG-RAN gave. The answer has the stored policy when the one received differs from it. -/
abbrev xnSecurityReachesTheAnchor : Rule (AmfSent "xn security reaches the anchor") where
  sources := [⟨"29.502", "5.2.2.8.2.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x xnSecurityReachesTheAnchorRows).isEmpty
  demands x := (stepsOf x xnSecurityReachesTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"NW_REQ_PDU_SES_MOD\",\"upSecurityInfo\":{\"upSecurity\":{\"upConfid\":\"REQUIRED\",\"upIntegr\":\"REQUIRED\"}}}", told := [("an Xn based handover is going on, and the anchor SMF is updated", true), ("the NG-RAN gave the security information of the user plane", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("an Xn based handover is going on, and the anchor SMF is updated", true), ("upSecurityInfo was received with the update", true), ("the received user plane security policy is not the stored one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnSecurityReachesTheAnchor.watch : Watch xnSecurityReachesTheAnchor where read := amfMessages "xn security reaches the anchor"

/-- What the anchor SMF does. -/
def anchorComparesTheSecurityDuties : List StepDuty := [
  { deed := "compares the received user plane security policy with the one that it stores", cases := [["an Xn based handover is going on, and the anchor SMF is updated", "upSecurityInfo was received with the update"]] },
  { deed := "sends its stored user plane security policy to the NG-RAN in upSecurity", cases := [["an Xn based handover is going on, and the anchor SMF is updated", "upSecurityInfo was received with the update", "the received user plane security policy is not the stored one"]] }]
/-- The anchor SMF compares the policy received with the one that it stores, and sends its own to the NG-RAN when they differ. -/
abbrev anchorComparesTheSecurity : Rule (AmfDeed "anchor compares the security") where
  sources := [⟨"29.502", "5.2.2.8.2.16"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorComparesTheSecurityDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "compares the received user plane security policy with the one that it stores", told := [("an Xn based handover is going on, and the anchor SMF is updated", true), ("upSecurityInfo was received with the update", true)], done := true }
  broken := { nfType := "SMF", deed := "sends its stored user plane security policy to the NG-RAN in upSecurity", told := [("an Xn based handover is going on, and the anchor SMF is updated", true), ("upSecurityInfo was received with the update", true), ("the received user plane security policy is not the stored one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorComparesTheSecurity.watch : Watch anchorComparesTheSecurity where read := amfDeeds "anchor compares the security"

/-! ## The anchor and a new I-SMF or V-SMF -/

/-- What the request has. -/
def newPartPresentsItselfRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "it is the new V-SMF"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "it is the new V-SMF"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF"]], has := [([["vsmfPduSessionUri"]], []), ([["vsmfId"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "it is the new I-SMF"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "it is the new I-SMF"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new I-SMF"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new I-SMF"]], has := [([["ismfPduSessionUri"]], []), ([["ismfId"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "the new I-SMF or V-SMF supports at least one feature"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "the new I-SMF or V-SMF supports at least one feature"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "the new I-SMF or V-SMF supports at least one feature"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "the new I-SMF or V-SMF supports at least one feature"]], has := [([["supportedFeatures"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "it is the new V-SMF", "the AMF said that the UE is registered for disaster roaming"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "it is the new V-SMF", "the AMF said that the UE is registered for disaster roaming"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF", "the AMF said that the UE is registered for disaster roaming"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF", "the AMF said that the UE is registered for disaster roaming"]], has := [([["disasterRoamingInd"]], ["true"])] }]
/-- A new V-SMF or I-SMF that updates the anchor SMF, in a modification of the PDU session, a handover to 3GPP access with a change of the V-SMF, an Xn based handover or the execution of an N2 based one, gives the callback URI of the PDU session in it, its identity, and the features that it supports, if there is one; a V-SMF also says that the UE is registered for disaster roaming, when the AMF said so. -/
abbrev newPartPresentsItself : Rule (AmfSent "new part presents itself") where
  sources := [⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x newPartPresentsItselfRows).isEmpty
  demands x := (stepsOf x newPartPresentsItselfRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("it is the new V-SMF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("it is the new V-SMF", true), ("the AMF said that the UE is registered for disaster roaming", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartPresentsItself.watch : Watch newPartPresentsItself where read := amfMessages "new part presents itself"

/-- An option of the request. -/
def newPartMayNameItsInstanceRows : List StepContent := [
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "it is the new V-SMF"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "it is the new V-SMF"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new V-SMF"]], has := [([["vSmfServiceInstanceId"]], [])] },
  { ops := [.updateSession], turn := .request, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "it is the new I-SMF"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "it is the new I-SMF"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new I-SMF"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "it is the new I-SMF"]], has := [([["iSmfServiceInstanceId"]], [])] }]
/-- It may also give the identity of its service instance that serves the PDU session. -/
abbrev newPartMayNameItsInstance : Rule (AmfSent "new part may name its instance") where
  sources := [⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x newPartMayNameItsInstanceRows).isEmpty
  demands x := (stepsOf x newPartMayNameItsInstanceRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\",\"vSmfServiceInstanceId\":\"x\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("it is the new V-SMF", true)] }
  broken := { sent := sessionAsk .updateSession "{\"requestIndication\":\"UE_REQ_PDU_SES_MOD\"}", told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("it is the new I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartMayNameItsInstance.watch : Watch newPartMayNameItsInstance where read := amfMessages "new part may name its instance"

/-- What the anchor SMF does. -/
def anchorTurnsToTheNewPartDuties : List StepDuty := [
  { deed := "constructs its callback URIs from the URI of the PDU session in the new V-SMF or I-SMF", cases := [["a new V-SMF or I-SMF updated the PDU session with its URI"]] },
  { deed := "replaces the stored information on the old I-SMF or V-SMF by the information received", cases := [["a new V-SMF or I-SMF updated the PDU session with its URI"]] }]
/-- The anchor SMF builds its callback URIs from the URI received, and puts what it got in the place of what it stored for the old V-SMF or I-SMF. -/
abbrev anchorTurnsToTheNewPart : Rule (AmfDeed "anchor turns to the new part") where
  sources := [⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorTurnsToTheNewPartDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "constructs its callback URIs from the URI of the PDU session in the new V-SMF or I-SMF", told := [("a new V-SMF or I-SMF updated the PDU session with its URI", true)], done := true }
  broken := { nfType := "SMF", deed := "replaces the stored information on the old I-SMF or V-SMF by the information received", told := [("a new V-SMF or I-SMF updated the PDU session with its URI", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorTurnsToTheNewPart.watch : Watch anchorTurnsToTheNewPart where read := amfDeeds "anchor turns to the new part"

/-- What the answer has. -/
def anchorTellsItsFeaturesRows : List StepContent := [
  { ops := [.updateSession], turn := .success, cases := [["the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", "the updated PDU session supports at least one feature"], ["the PDU session is handed over between 3GPP and non-3GPP access within the network, and the anchor SMF is updated", "the PDU session is handed over from non-3GPP to 3GPP access", "the V-SMF changes", "the updated PDU session supports at least one feature"], ["an Xn based handover is going on, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "the updated PDU session supports at least one feature"], ["an N2 based handover is executed, with or without a change of the I-SMF or of the V-SMF, and the anchor SMF is updated", "the I-SMF or the V-SMF changes", "the updated PDU session supports at least one feature"]], asks := [(["supportedFeatures"], "")], has := [([["supportedFeatures"]], [])] }]
/-- The answer has the features of the anchor SMF when the request had those of the new one and the PDU session supports at least one. -/
abbrev anchorTellsItsFeatures : Rule (AmfSent "anchor tells its features") where
  sources := [⟨"29.502", "5.2.2.8.2.10"⟩, ⟨"29.502", "5.2.2.8.2.5"⟩, ⟨"29.502", "5.2.2.8.2.16"⟩, ⟨"29.502", "5.2.2.8.2.20"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x anchorTellsItsFeaturesRows).isEmpty
  demands x := (stepsOf x anchorTellsItsFeaturesRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateSession 200 "{\"supportedFeatures\":\"1\"}" (asked := "{\"supportedFeatures\":\"1\"}"), told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("the updated PDU session supports at least one feature", true)] }
  broken := { sent := sessionAnswer .updateSession 200 "" (asked := "{\"supportedFeatures\":\"1\"}"), told := [("the PDU session is modified while its I-SMF or its V-SMF changes, and the new one updates the anchor SMF", true), ("the updated PDU session supports at least one feature", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorTellsItsFeatures.watch : Watch anchorTellsItsFeatures where read := amfMessages "anchor tells its features"

end FiveG.Smf
