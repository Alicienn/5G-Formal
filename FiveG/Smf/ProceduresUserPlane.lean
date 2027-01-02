import FiveG.Smf.ProceduresServices

/-! How an SM context is updated in general, how its user plane connection is activated and deactivated, and how the PDU session follows an Xn based handover (29.502 5.2.2.3.1 to 5.2.2.3.3). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Any update of an SM context -/

/-- The procedures in which an SM context is updated. -/
def updateHasItsOccasionDuties : List StepDuty := [
  { deed := "updates the SM context with Update SM Context", cases := [["a PDU session is modified"], ["the UE or the network asks for the release of a PDU session"], ["the UE asks for a multi-access PDU session over the other access"], ["a multi-access PDU session is released over a single access"], ["the user plane connection of an existing PDU session is activated or deactivated"], ["an Xn based or an N2 based handover is going on"], ["a PDU session is handed over between 3GPP and untrusted non-3GPP access"], ["the AMF changes because of planned maintenance or of a failure, or in the mobility of an idle UE"], ["the NG-RAN moves QoS flows"], ["N1 or N2 SM information has to go to the SMF"], ["the UE moves from EPS to 5GS over N26, in idle mode or in a handover"], ["the UE is handed over from 5GS to EPS over N26"], ["the UE moves from 5GS to EPS in idle mode over N26 with data forwarding"], ["a PDU session is activated again in a P-CSCF restoration over the AMF"], ["a PDU session has to be released because its slice is no longer available"], ["an initial request has the identity of a PDU session that the AMF already has for the UE"], ["data over a secondary RAT are reported"], ["an I-SMF changes or is removed in a service request while downlink data are buffered at the I-UPF"], ["the connection of the UE is suspended"], ["the connection of a suspended UE in idle mode is resumed"], ["a PDU session over wireline access is established, modified or released, or its user plane connection deactivated"], ["a PDU session or a PDN connection is handed over between 3GPP access and wireline access"], ["a PDU session has to be released because the authentication for its slice failed or was revoked"], ["a PDU session for the control plane only has to be released because this indication does not apply any more"], ["the AMF subscribes to failures of downlink data notifications or ends this subscription"], ["a PDU session has to be released because the operator determined barring changed"], ["branching points or uplink classifiers of different I-SMFs change at the same time"], ["a UE reports the remote UEs that it relays"], ["the UE joins or leaves a multicast session"], ["a multicast session is activated"], ["a UE with a multicast session moves"], ["the connection of the UE becomes inactive and the core handles its mobile terminated data"], ["an inactive UE resumes its connection"], ["the slice of a PDU session is replaced"], ["a PDU session has to be released because the mobile base station relay is not authorized"], ["the AMF has found another UDM for a subscriber whose data were moved"], ["a UE of a PDU session with session breakout is handed over"], ["the AMF restores its data and says that the resynchronization started"]] }]
/-- The consumer, such as the AMF, updates an SM context, or gives N1 or N2 SM information to the SMF, with the operation Update SM Context in each of the procedures that the clause lists. -/
abbrev updateHasItsOccasion : Rule (AmfDeed "update has its occasion") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x updateHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "updates the SM context with Update SM Context", told := [("a PDU session is modified", true)], done := true }
  broken := { nfType := "AMF", deed := "updates the SM context with Update SM Context", told := [("a PDU session is modified", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateHasItsOccasion.watch : Watch updateHasItsOccasion where read := amfDeeds "update has its occasion"

/-- The procedures, each with its operation. -/
def updateGoesToItsContextPurposes : List (String × SmfOp) := [
  ("the AMF gives modification instructions for the SM context", .updateContext),
  ("the AMF gives N1 or N2 SM information that the UE or the access network sent", .updateContext),
  ("the UE said that the PDU session may become a multi-access one", .updateContext),
  ("the AMF subscribes to failures of downlink data notifications, or ends this subscription", .updateContext),
  ("the AMF asks to activate the user plane connection of the PDU session", .updateContext),
  ("the AMF tells how the access network set up the resources for the activation of the user plane connection", .updateContext),
  ("the AMF asks to deactivate the user plane connection of the PDU session", .updateContext),
  ("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", .updateContext),
  ("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", .updateContext),
  ("the AMF says that the target access network could not set up the PDU session in an Xn based handover", .updateContext)]
/-- A request that updates an SM context, gives N1 or N2 SM information, activates or deactivates the user plane connection, says that the access type can change, or tells of an Xn based handover is a POST on the custom operation `modify` of this SM context. -/
abbrev updateGoesToItsContext : Rule (AmfSent "update goes to its context") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.2.3"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantOps x updateGoesToItsContextPurposes).isEmpty
  demands x := (meantOps x updateGoesToItsContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .updateContext "{\"pei\":\"imei-123456789012345\"}", told := [("the AMF gives modification instructions for the SM context", true)] }
  broken := { sent := { sessionAsk .updateContext with request := { (sessionAsk .updateContext).request with method := "PUT" } }, told := [("the AMF says that the target access network could not set up the PDU session in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateGoesToItsContext.watch : Watch updateGoesToItsContext where read := amfMessages "update goes to its context"

/-- An object without an attribute, or no object. -/
def isBare : Json → Bool
  | .object l => l.isEmpty
  | _ => true
/-- A request to update an SM context has a SmContextUpdateData object with the instructions for the change, the N1 or N2 SM information, the permission to make it a multi-access PDU session, or the change of a subscription to failures of downlink data notifications: it is never an empty object. -/
abbrev updateSaysSomething : Rule (AmfSent "update says something") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byNf && asksFor x [.updateContext]
  demands x := sessionBook.fitsType "SmContextUpdateData" x.json && !isBare x.json
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"ACTIVATING\"}" }
  broken := { sent := sessionAsk .updateContext "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateSaysSomething.watch : Watch updateSaysSomething where read := amfMessages "update says something"

/-- What the AMF passes on. -/
def updateTellsTheWishesOfOthersRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the UE said that the PDU session may become a multi-access one"]], has := [([["maNwUpgradeInd"]], ["true"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF subscribes to failures of downlink data notifications, or ends this subscription", "the UDM subscribed to the availability after a failure of a downlink data notification"]], has := [([["ddnFailureSubs", "ddnFailureSubsInd"]], ["true"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF subscribes to failures of downlink data notifications, or ends this subscription", "the UDM ended its subscription to the availability after a failure of a downlink data notification"]], has := [([["ddnFailureSubs", "ddnFailureSubsInd"]], ["false"])] }]
/-- An update has the permission to make the PDU session a multi-access one when the UE gave it, the subscription to failures of downlink data notifications when the UDM asks for it, and the end of this subscription when the UDM ends its own. -/
abbrev updateTellsTheWishesOfOthers : Rule (AmfSent "update tells the wishes of others") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x updateTellsTheWishesOfOthersRows).isEmpty
  demands x := (stepsOf x updateTellsTheWishesOfOthersRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"maNwUpgradeInd\":true}", told := [("the UE said that the PDU session may become a multi-access one", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF subscribes to failures of downlink data notifications, or ends this subscription", true), ("the UDM ended its subscription to the availability after a failure of a downlink data notification", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateTellsTheWishesOfOthers.watch : Watch updateTellsTheWishesOfOthers where read := amfMessages "update tells the wishes of others"

/-- The information of the UE and of the access network. -/
def updateGivesItsInformationRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF gives N1 or N2 SM information that the UE or the access network sent", "the UE sent N1 SM information"]], has := [([["n1SmMsg"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF gives N1 or N2 SM information that the UE or the access network sent", "the access network sent N2 SM information"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], [])] }]
/-- An update that gives N1 or N2 SM information of the UE or of the access network has it. -/
abbrev updateGivesItsInformation : Rule (AmfSent "update gives its information") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x updateGivesItsInformationRows).isEmpty
  demands x := (stepsOf x updateGivesItsInformationRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"n1SmMsg\":{\"contentId\":\"x\"}}", told := [("the AMF gives N1 or N2 SM information that the UE or the access network sent", true), ("the UE sent N1 SM information", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF gives N1 or N2 SM information that the UE or the access network sent", true), ("the access network sent N2 SM information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateGivesItsInformation.watch : Watch updateGivesItsInformation where read := amfMessages "update gives its information"

/-- The code of the success in each case. -/
def updatedContextHasItsCodeCodes : List StepAnswer := [
  { ops := [.updateContext], codes := [200, 204] }]
/-- An update of an SM context that succeeds is answered with 200 or with 204. -/
abbrev updatedContextHasItsCode : Rule (AmfSent "updated context has its code") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x updatedContextHasItsCodeCodes).isEmpty
  demands x := (codesFor x updatedContextHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATED\"}" }
  broken := { sent := sessionAnswer .updateContext 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedContextHasItsCode.watch : Watch updatedContextHasItsCode where read := amfMessages "updated context has its code"

/-- An answer 200 to an update describes the status of the request, or has N1 or N2 SM information, in a SmContextUpdatedData object that is not empty. -/
abbrev updatedContextIsDescribed : Rule (AmfSent "updated context is described") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 200 && answersTo x [.updateContext]
  demands x := sessionBook.fitsType "SmContextUpdatedData" x.json && !isBare x.json
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"DEACTIVATED\"}" }
  broken := { sent := sessionAnswer .updateContext 200 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedContextIsDescribed.watch : Watch updatedContextIsDescribed where read := amfMessages "updated context is described"

/-- An answer 204 to an update has no content. -/
abbrev updateWithoutContentIsEmpty : Rule (AmfSent "update without content is empty") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 204 && answersTo x [.updateContext]
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .updateContext 204 }
  broken := { sent := sessionAnswer .updateContext 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateWithoutContentIsEmpty.watch : Watch updateWithoutContentIsEmpty where read := amfMessages "update without content is empty"

/-- What the SMF does with what it got. -/
def smfActsOnAnUpdateDuties : List StepDuty := [
  { deed := "ends the association of the revoked EPS bearer identities with their QoS flow identities", cases := [["the update has EPS bearer identities to revoke"]] },
  { deed := "verifies that the 5G SM message can be exempted from the NAS SM congestion control of the AMF", cases := [["the update has exemptionInd"]] }]
/-- The SMF takes each EPS bearer identity that an update revokes away from the QoS flow to which it was tied. When the AMF says that it exempted the NAS message from a congestion control, the SMF checks that this message can be exempted from the one that is active in the AMF. -/
abbrev smfActsOnAnUpdate : Rule (AmfDeed "smf acts on an update") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x smfActsOnAnUpdateDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "ends the association of the revoked EPS bearer identities with their QoS flow identities", told := [("the update has EPS bearer identities to revoke", true)], done := true }
  broken := { nfType := "SMF", deed := "verifies that the 5G SM message can be exempted from the NAS SM congestion control of the AMF", told := [("the update has exemptionInd", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfActsOnAnUpdate.watch : Watch smfActsOnAnUpdate where read := amfDeeds "smf acts on an update"

/-- The identities to release. -/
def updateMayReleaseBearerIdentitiesRows : List StepContent := [
  { ops := [.updateContext], turn := .code 200, cases := [["EPS bearer identities assigned to the PDU session are not needed any more"]], has := [([["releaseEbiList"]], [])] }]
/-- The SMF may tell the AMF in the answer which EPS bearer identities of the PDU session it has to release, as when a QoS flow is released. -/
abbrev updateMayReleaseBearerIdentities : Rule (AmfSent "update may release bearer identities") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x updateMayReleaseBearerIdentitiesRows).isEmpty
  demands x := (stepsOf x updateMayReleaseBearerIdentitiesRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"releaseEbiList\":[1]}", told := [("EPS bearer identities assigned to the PDU session are not needed any more", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("EPS bearer identities assigned to the PDU session are not needed any more", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayReleaseBearerIdentities.watch : Watch updateMayReleaseBearerIdentities where read := amfMessages "update may release bearer identities"

/-- An update of an SM context that fails or is redirected is answered with a status code that table 6.1.3.3.4.2.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev updateFailureHasAListedCode : Rule (AmfSent "update failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.2.3"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateFailureHasAListedCode.watch : Watch updateFailureHasAListedCode where read := amfMessages "update failure has a listed code"

/-- An error 4xx or 5xx to an update is explained in a SmContextUpdateError, whose `error` has one of the application errors of this table as its cause. -/
abbrev updateFailureIsExplained : Rule (AmfSent "update failure is explained") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.2.3"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateFailureIsExplained.watch : Watch updateFailureIsExplained where read := amfMessages "update failure is explained"

/-- What the refusal has for others. -/
def refusedUpdateAnswersTheUeAndTheRanRows : List StepContent := [
  { ops := [.updateContext], turn := .error, cases := [["the SMF has to answer the UE, and can"]], has := [([["n1SmMsg"]], [])] },
  { ops := [.updateContext], turn := .error, cases := [["the SMF has to answer the NG-RAN, and can"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], [])] }]
/-- The refusal of an update has N1 SM information when the SMF has to answer the UE and can, and N2 SM information when it has to answer the NG-RAN and can. -/
abbrev refusedUpdateAnswersTheUeAndTheRan : Rule (AmfSent "refused update answers the ue and the ran") where
  sources := [⟨"29.502", "5.2.2.3.1"⟩, ⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.2.3"⟩, ⟨"29.502", "5.2.2.3.2.4"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedUpdateAnswersTheUeAndTheRanRows).isEmpty
  demands x := (stepsOf x refusedUpdateAnswersTheUeAndTheRanRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"},\"n1SmMsg\":{\"contentId\":\"x\"}}" (headers := [("content-type", "application/json")]), told := [("the SMF has to answer the UE, and can", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the SMF has to answer the NG-RAN, and can", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedUpdateAnswersTheUeAndTheRan.watch : Watch refusedUpdateAnswersTheUeAndTheRan where read := amfMessages "refused update answers the ue and the ran"

/-! ## The state of the user plane connection -/

/-- Each state with its tunnel. -/
def userPlaneStateTellsTheTunnelDuties : List StepDuty := [
  { deed := "has the state ACTIVATED for the user plane connection", cases := [["an N3 tunnel is established, with the tunnel endpoints for uplink and downlink data assigned"]] },
  { deed := "has the state DEACTIVATED for the user plane connection", cases := [["no N3 tunnel is established between the access network and the UPF"]] },
  { deed := "has the state ACTIVATING for the user plane connection", cases := [["an N3 tunnel is being established, and the access network has assigned no tunnel endpoint for downlink data yet"]] }]
/-- The state of the user plane connection tells of its N3 tunnel: ACTIVATED when the tunnel is established, with both tunnel endpoints; DEACTIVATED when there is none; ACTIVATING while it is being established and the access network has not yet assigned its endpoint for downlink data. -/
abbrev userPlaneStateTellsTheTunnel : Rule (AmfDeed "user plane state tells the tunnel") where
  sources := [⟨"29.502", "5.2.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x userPlaneStateTellsTheTunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "has the state ACTIVATED for the user plane connection", told := [("an N3 tunnel is established, with the tunnel endpoints for uplink and downlink data assigned", true)], done := true }
  broken := { nfType := "SMF", deed := "has the state ACTIVATING for the user plane connection", told := [("an N3 tunnel is being established, and the access network has assigned no tunnel endpoint for downlink data yet", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneStateTellsTheTunnel.watch : Watch userPlaneStateTellsTheTunnel where read := amfDeeds "user plane state tells the tunnel"

/-- The states that do not fit. -/
def userPlaneStateIsNotFalseDuties : List StepDuty := [
  { deed := "has the state ACTIVATED for the user plane connection", cases := [["no N3 tunnel is established between the access network and the UPF"], ["an N3 tunnel is being established, and the access network has assigned no tunnel endpoint for downlink data yet"]] },
  { deed := "has the state DEACTIVATED for the user plane connection", cases := [["an N3 tunnel is established, with the tunnel endpoints for uplink and downlink data assigned"]] }]
/-- The user plane connection does not have the state ACTIVATED without an N3 tunnel with its two endpoints, nor the state DEACTIVATED with an N3 tunnel. -/
abbrev userPlaneStateIsNotFalse : Rule (AmfDeed "user plane state is not false") where
  sources := [⟨"29.502", "5.2.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x userPlaneStateIsNotFalseDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "has the state ACTIVATED for the user plane connection", told := [("no N3 tunnel is established between the access network and the UPF", true)], done := false }
  broken := { nfType := "SMF", deed := "has the state DEACTIVATED for the user plane connection", told := [("an N3 tunnel is established, with the tunnel endpoints for uplink and downlink data assigned", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneStateIsNotFalse.watch : Watch userPlaneStateIsNotFalse where read := amfDeeds "user plane state is not false"

/-- What the SMF starts. -/
def smfMovesTheUserPlaneThroughTheAmfDuties : List StepDuty := [
  { deed := "invokes N1N2MessageTransfer with N2 SM information for the resources of the PDU session in the access network", cases := [["the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session"]] }]
/-- When the SMF takes the initiative to activate or deactivate the user plane connection, it invokes Namf_Communication N1N2MessageTransfer with N2 SM information, to have the resources in the access network set up or released. -/
abbrev smfMovesTheUserPlaneThroughTheAmf : Rule (AmfDeed "smf moves the user plane through the amf") where
  sources := [⟨"29.502", "5.2.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x smfMovesTheUserPlaneThroughTheAmfDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes N1N2MessageTransfer with N2 SM information for the resources of the PDU session in the access network", told := [("the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes N1N2MessageTransfer with N2 SM information for the resources of the PDU session in the access network", told := [("the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMovesTheUserPlaneThroughTheAmf.watch : Watch smfMovesTheUserPlaneThroughTheAmf where read := amfDeeds "smf moves the user plane through the amf"

/-- An option of this message. -/
def smfMayAddAnN1ContainerDuties : List StepDuty := [
  { deed := "adds an N1 SM container to the N1N2MessageTransfer for the user plane connection", cases := [["the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session"]] }]
/-- The SMF may put an N1 SM container in this message too. -/
abbrev smfMayAddAnN1Container : Rule (AmfDeed "smf may add an n1 container") where
  sources := [⟨"29.502", "5.2.2.3.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x smfMayAddAnN1ContainerDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "adds an N1 SM container to the N1N2MessageTransfer for the user plane connection", told := [("the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "adds an N1 SM container to the N1N2MessageTransfer for the user plane connection", told := [("the SMF takes the initiative to activate or to deactivate the user plane connection of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayAddAnN1Container.watch : Watch smfMayAddAnN1Container where read := amfDeeds "smf may add an n1 container"

/-- How the answer comes back. -/
def amfBringsTheAnswerBackDuties : List StepDuty := [
  { deed := "transfers the response to the SMF with Update SM Context", cases := [["the SMF asked through N1N2MessageTransfer to set up or to release the resources of the PDU session", "the response of the access network arrived"]] }]
/-- The AMF gives the answer of the access network to this message to the SMF with Update SM Context. -/
abbrev amfBringsTheAnswerBack : Rule (AmfDeed "amf brings the answer back") where
  sources := [⟨"29.502", "5.2.2.3.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x amfBringsTheAnswerBackDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "transfers the response to the SMF with Update SM Context", told := [("the SMF asked through N1N2MessageTransfer to set up or to release the resources of the PDU session", true), ("the response of the access network arrived", true)], done := true }
  broken := { nfType := "AMF", deed := "transfers the response to the SMF with Update SM Context", told := [("the SMF asked through N1N2MessageTransfer to set up or to release the resources of the PDU session", true), ("the response of the access network arrived", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfBringsTheAnswerBack.watch : Watch amfBringsTheAnswerBack where read := amfDeeds "amf brings the answer back"

/-! ## Activation of the user plane connection -/

/-- What the request has. -/
def activationIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session"]], has := [([["upCnxState"]], ["ACTIVATING"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the location of the UE for the PDU session changed"]], has := [([["ueLocation"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the access type of the PDU session changed"]], has := [([["anType"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the DNN is one of a LADN"]], has := [([["presenceInLadn"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the PDU session is a multi-access one"]], has := [([["anTypeToReactivate"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the UE accessed the network with the establishment cause for MO exception data"]], has := [([["moExpDataCounter"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to activate the user plane connection of the PDU session", "the UE said that it switches its path over non-3GPP access while the old resources stay in use", "the SMF supports the change of path over non-3GPP access"]], has := [([["n3gPathSwitchExecutionInd"]], ["true"])] }]
/-- To have the user plane connection of an existing PDU session activated, the AMF sends the state ACTIVATING; the location of the UE and the access type when they changed; whether the UE is in the service area when the DNN is one of a LADN; the access type to activate again for a multi-access PDU session; the counter of MO exception data when the UE used this cause to access the network; and the indication to execute the change of path over non-3GPP access when the UE said that it changes the path while the old resources stay in use and the SMF supports it. -/
abbrev activationIsAskedFor : Rule (AmfSent "activation is asked for") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x activationIsAskedForRows).isEmpty
  demands x := (stepsOf x activationIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"ACTIVATING\"}", told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the UE said that it switches its path over non-3GPP access while the old resources stay in use", true), ("the SMF supports the change of path over non-3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationIsAskedFor.watch : Watch activationIsAskedFor where read := amfMessages "activation is asked for"

/-- Which access type it is. -/
def activationNamesTheAccessOfTheUeDuties : List StepDuty := [
  { deed := "gives in anTypeToReactivate the access type over which the registration or the service request was received", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the PDU session is a multi-access one"]] }]
/-- For a multi-access PDU session, the access type to activate again is the one over which the registration or the service request came. -/
abbrev activationNamesTheAccessOfTheUe : Rule (AmfDeed "activation names the access of the ue") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x activationNamesTheAccessOfTheUeDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives in anTypeToReactivate the access type over which the registration or the service request was received", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is a multi-access one", true)], done := true }
  broken := { nfType := "AMF", deed := "gives in anTypeToReactivate the access type over which the registration or the service request was received", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is a multi-access one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationNamesTheAccessOfTheUe.watch : Watch activationNamesTheAccessOfTheUe where read := amfDeeds "activation names the access of the ue"

/-- What the answer has. -/
def activationAsksTheAccessNetworkRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to activate the user plane connection of the PDU session"]], has := [([["upCnxState"]], ["ACTIVATING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] }]
/-- When the SMF can go on with the activation, its answer is 200 with the state ACTIVATING and N2 SM information that asks the access network for resources. -/
abbrev activationAsksTheAccessNetwork : Rule (AmfSent "activation asks the access network") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x activationAsksTheAccessNetworkRows).isEmpty
  demands x := (stepsOf x activationAsksTheAccessNetworkRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}", told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationAsksTheAccessNetwork.watch : Watch activationAsksTheAccessNetwork where read := amfMessages "activation asks the access network"

/-- The code of the success in each case. -/
def activationHasItsCodeCodes : List StepAnswer := [
  { ops := [.updateContext], cases := [["the AMF asks to activate the user plane connection of the PDU session"], ["the AMF tells how the access network set up the resources for the activation of the user plane connection"], ["the AMF asks to deactivate the user plane connection of the PDU session"], ["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover"]], codes := [200] },
  { ops := [.updateContext], cases := [["the AMF says that the target access network could not set up the PDU session in an Xn based handover"]], codes := [204] }]
/-- A successful request to activate the user plane connection, the one that follows it with the answer of the access network, a request to deactivate the connection, and a request to switch the PDU session in an Xn based handover are answered with 200; the message that the target access network could not set it up is answered with 204. -/
abbrev activationHasItsCode : Rule (AmfSent "activation has its code") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.2.3"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x activationHasItsCodeCodes).isEmpty
  demands x := (codesFor x activationHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}", told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 202, told := [("the AMF says that the target access network could not set up the PDU session in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationHasItsCode.watch : Watch activationHasItsCode where read := amfMessages "activation has its code"

/-- What the SMF does first. -/
def activationIsPreparedDuties : List StepDuty := [
  { deed := "sets the state of the user plane connection to ACTIVATING", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the SMF can go on with the activation"]] },
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the SMF can go on with the activation"]] },
  { deed := "deletes the information on the N3 tunnel and updates the UPF accordingly", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the PDU session is already activated"]] }]
/-- When it can go on, the SMF sets the state of the user plane connection to ACTIVATING, and puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information. When the PDU session is already active, it deletes the information on the N3 tunnel and updates the UPF. -/
abbrev activationIsPrepared : Rule (AmfDeed "activation is prepared") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x activationIsPreparedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the state of the user plane connection to ACTIVATING", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the SMF can go on with the activation", true)], done := true }
  broken := { nfType := "SMF", deed := "deletes the information on the N3 tunnel and updates the UPF accordingly", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is already activated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationIsPrepared.watch : Watch activationIsPrepared where read := amfDeeds "activation is prepared"

/-- For which access it is done. -/
def activationConcernsOneAccessDuties : List StepDuty := [
  { deed := "activates the user plane connection over the access type of anTypeToReactivate", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the PDU session is a multi-access one", "the SMF can go on with the activation"]] }]
/-- For a multi-access PDU session, the SMF does this for the access type that `anTypeToReactivate` names. -/
abbrev activationConcernsOneAccess : Rule (AmfDeed "activation concerns one access") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x activationConcernsOneAccessDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "activates the user plane connection over the access type of anTypeToReactivate", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is a multi-access one", true), ("the SMF can go on with the activation", true)], done := true }
  broken := { nfType := "SMF", deed := "activates the user plane connection over the access type of anTypeToReactivate", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is a multi-access one", true), ("the SMF can go on with the activation", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationConcernsOneAccess.watch : Watch activationConcernsOneAccess where read := amfDeeds "activation concerns one access"

/-- What stays. -/
def otherAccessStaysAsItIsDuties : List StepDuty := [
  { deed := "changes the state of the user plane connection over the other access type", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the PDU session is a multi-access one"]] },
  { deed := "starts the release of the user plane connection over the old non-3GPP access", cases := [["the AMF asks to activate the user plane connection of the PDU session", "n3gPathSwitchExecutionInd was received"]] }]
/-- The SMF changes nothing in the user plane connection over the other access type of a multi-access PDU session, and does not start the release of the one over the old non-3GPP access when the AMF asked to execute the change of path. -/
abbrev otherAccessStaysAsItIs : Rule (AmfDeed "other access stays as it is") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x otherAccessStaysAsItIsDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "changes the state of the user plane connection over the other access type", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the PDU session is a multi-access one", true)], done := false }
  broken := { nfType := "SMF", deed := "starts the release of the user plane connection over the old non-3GPP access", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("n3gPathSwitchExecutionInd was received", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessStaysAsItIs.watch : Watch otherAccessStaysAsItIs where read := amfDeeds "other access stays as it is"

/-- What goes on to the anchor SMF. -/
def exceptionCounterGoesToTheAnchorDuties : List StepDuty := [
  { deed := "forwards the counter of MO exception data to the anchor SMF", cases := [["the AMF asks to activate the user plane connection of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "the request has the counter of MO exception data", "small data rate control is enabled for the PDU session"]] }]
/-- When small data rate control is enabled for the PDU session, the V-SMF or the I-SMF passes the counter of MO exception data on to the anchor SMF. -/
abbrev exceptionCounterGoesToTheAnchor : Rule (AmfDeed "exception counter goes to the anchor") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x exceptionCounterGoesToTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "forwards the counter of MO exception data to the anchor SMF", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("the request has the counter of MO exception data", true), ("small data rate control is enabled for the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards the counter of MO exception data to the anchor SMF", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("the request has the counter of MO exception data", true), ("small data rate control is enabled for the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exceptionCounterGoesToTheAnchor.watch : Watch exceptionCounterGoesToTheAnchor where read := amfDeeds "exception counter goes to the anchor"

/-- What the silence of the AMF means. -/
def silenceOnTheLadnMeansOutsideDuties : List StepDuty := [
  { deed := "takes the UE to be outside of the service area of the LADN", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the request does not say whether the UE is in the service area of the LADN", "the SMF finds that the DNN is one of a LADN"], ["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the request does not say whether the UE is in the service area of the LADN", "the SMF finds that the DNN is one of a LADN"]] },
  { deed := "goes on as 23.501 5.6.5 says for a UE outside of the service area of a LADN", cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the SMF takes the UE to be outside of the service area of the LADN"]] }]
/-- When neither a request to activate the user plane connection nor one to switch it in an Xn based handover says whether the UE is in the service area, and the SMF finds that the DNN is one of a LADN, it takes the UE to be outside of the service area. In the handover it then goes on as 23.501 5.6.5 says. -/
abbrev silenceOnTheLadnMeansOutside : Rule (AmfDeed "silence on the ladn means outside") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x silenceOnTheLadnMeansOutsideDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the UE to be outside of the service area of the LADN", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the request does not say whether the UE is in the service area of the LADN", true), ("the SMF finds that the DNN is one of a LADN", true)], done := true }
  broken := { nfType := "SMF", deed := "goes on as 23.501 5.6.5 says for a UE outside of the service area of a LADN", told := [("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", true), ("the SMF takes the UE to be outside of the service area of the LADN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceOnTheLadnMeansOutside.watch : Watch silenceOnTheLadnMeansOutside where read := amfDeeds "silence on the ladn means outside"

/-- The refusals, each with its case. -/
def activationOutsideOfTheLadnIsRefusedCases : List StepRefusal := [
  { ops := [.updateContext], cases := [["the AMF asks to activate the user plane connection of the PDU session", "the UE is outside of the service area of the LADN"]], code := 403, causes := ["OUT_OF_LADN_SERVICE_AREA"] }]
/-- The SMF refuses to activate the user plane connection when the UE is outside of the service area of the LADN. -/
abbrev activationOutsideOfTheLadnIsRefused : Rule (AmfSent "activation outside of the ladn is refused") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x activationOutsideOfTheLadnIsRefusedCases).isEmpty
  demands x := (refusalsFor x activationOutsideOfTheLadnIsRefusedCases).any (refusesSo x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"OUT_OF_LADN_SERVICE_AREA\"},\"upCnxState\":\"DEACTIVATED\"}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the UE is outside of the service area of the LADN", true)] }
  broken := { sent := sessionAnswer .updateContext 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the UE is outside of the service area of the LADN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationOutsideOfTheLadnIsRefused.watch : Watch activationOutsideOfTheLadnIsRefused where read := amfMessages "activation outside of the ladn is refused"

/-- When the answer is an error. -/
def whatCannotGoOnIsAnErrorDuties : List StepDuty := [
  { deed := "answers with an error 4xx or 5xx", cases := [["the AMF asks to activate the user plane connection of the PDU session", "the SMF cannot go on with the activation"], ["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the SMF cannot switch the user plane connection of the PDU session"]] }]
/-- When the SMF cannot go on with the activation of the user plane connection, or cannot switch it in an Xn based handover, it answers with an error. -/
abbrev whatCannotGoOnIsAnError : Rule (AmfDeed "what cannot go on is an error") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩, ⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x whatCannotGoOnIsAnErrorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the SMF cannot go on with the activation", true)], done := true }
  broken := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the AMF asks to activate the user plane connection of the PDU session", true), ("the SMF cannot go on with the activation", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whatCannotGoOnIsAnError.watch : Watch whatCannotGoOnIsAnError where read := amfDeeds "what cannot go on is an error"

/-- What the refusal has. -/
def refusedActivationLeavesItDeactivatedRows : List StepContent := [
  { ops := [.updateContext], turn := .error, cases := [["the AMF asks to activate the user plane connection of the PDU session"]], has := [([["upCnxState"]], ["DEACTIVATED"])] }]
/-- The refusal of an activation has the state DEACTIVATED in its SmContextUpdateError. -/
abbrev refusedActivationLeavesItDeactivated : Rule (AmfSent "refused activation leaves it deactivated") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedActivationLeavesItDeactivatedRows).isEmpty
  demands x := (stepsOf x refusedActivationLeavesItDeactivatedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"},\"upCnxState\":\"DEACTIVATED\"}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to activate the user plane connection of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedActivationLeavesItDeactivated.watch : Watch refusedActivationLeavesItDeactivated where read := amfMessages "refused activation leaves it deactivated"

/-- What the AMF passes on. -/
def accessNetworkAnswerIsPassedOnRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network set up the resources of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_RSP"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network could not set up the resources of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_FAIL"])] }]
/-- After an answer 200 to the activation, the AMF updates the SM context with the N2 SM information of the access network: that of a successful set-up when the resources are there, and that of an unsuccessful one when they are not. -/
abbrev accessNetworkAnswerIsPassedOn : Rule (AmfSent "access network answer is passed on") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x accessNetworkAnswerIsPassedOnRows).isEmpty
  demands x := (stepsOf x accessNetworkAnswerIsPassedOnRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_RSP\"}", told := [("the AMF tells how the access network set up the resources for the activation of the user plane connection", true), ("the access network set up the resources of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF tells how the access network set up the resources for the activation of the user plane connection", true), ("the access network could not set up the resources of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessNetworkAnswerIsPassedOn.watch : Watch accessNetworkAnswerIsPassedOn where read := amfMessages "access network answer is passed on"

/-- How the activation ends. -/
def activationIsCarriedThroughDuties : List StepDuty := [
  { deed := "sends the N2 SM information of the access network to the SMF with Update SM Context", cases := [["it is the AMF", "the SMF answered 200 to the activation of the user plane connection"]] },
  { deed := "updates the UPF with the tunnel endpoints of the access network", cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network set up the resources of the PDU session"]] },
  { deed := "sets the state of the user plane connection to ACTIVATED", cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network set up the resources of the PDU session"]] },
  { deed := "considers that the activation of the user plane connection has failed", cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network could not set up the resources of the PDU session"]] },
  { deed := "sets the state of the user plane connection to DEACTIVATED", cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network could not set up the resources of the PDU session"]] }]
/-- The AMF sends this second update after each answer 200. With its arrival, the SMF gives the tunnel endpoints of the access network to the UPF and sets the state to ACTIVATED, when the resources were set up; otherwise it takes the activation as failed and sets the state to DEACTIVATED. -/
abbrev activationIsCarriedThrough : Rule (AmfDeed "activation is carried through") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x activationIsCarriedThroughDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the N2 SM information of the access network to the SMF with Update SM Context", told := [("it is the AMF", true), ("the SMF answered 200 to the activation of the user plane connection", true)], done := true }
  broken := { nfType := "AMF", deed := "sets the state of the user plane connection to DEACTIVATED", told := [("the AMF tells how the access network set up the resources for the activation of the user plane connection", true), ("the access network could not set up the resources of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationIsCarriedThrough.watch : Watch activationIsCarriedThrough where read := amfDeeds "activation is carried through"

/-- What the last answer has. -/
def activationEndsWithItsStateRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network set up the resources of the PDU session"]], has := [([["upCnxState"]], ["ACTIVATED"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the access network could not set up the resources of the PDU session"]], has := [([["upCnxState"]], ["DEACTIVATED"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF tells how the access network set up the resources for the activation of the user plane connection", "the activation failed for lack of resources"]], has := [([["cause"]], ["INSUFFICIENT_UP_RESOURCES"])] }]
/-- The answer to this second update has the final state of the user plane connection, and the cause INSUFFICIENT_UP_RESOURCES when the activation failed for lack of resources. -/
abbrev activationEndsWithItsState : Rule (AmfSent "activation ends with its state") where
  sources := [⟨"29.502", "5.2.2.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x activationEndsWithItsStateRows).isEmpty
  demands x := (stepsOf x activationEndsWithItsStateRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATED\"}", told := [("the AMF tells how the access network set up the resources for the activation of the user plane connection", true), ("the access network set up the resources of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF tells how the access network set up the resources for the activation of the user plane connection", true), ("the activation failed for lack of resources", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationEndsWithItsState.watch : Watch activationEndsWithItsState where read := amfMessages "activation ends with its state"

/-! ## Deactivation of the user plane connection, and change of its access -/

/-- What the request has. -/
def deactivationIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to deactivate the user plane connection of the PDU session"]], has := [([["upCnxState"]], ["DEACTIVATED"]), ([["ueLocation", "nrLocation", "ueLocationTimestamp"], ["ueLocation", "eutraLocation", "ueLocationTimestamp"], ["ueLocation", "n3gaLocation", "ueLocationTimestamp"], ["ueLocation", "utraLocation", "ueLocationTimestamp"], ["ueLocation", "geraLocation", "ueLocationTimestamp"]], []), ([["cause"], ["ngApCause"], ["5gMmCauseValue"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_NTY_REL"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the connection of the UE in the access network is released"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_REL_RSP"])] }]
/-- To have the user plane connection of an existing PDU session deactivated, the AMF sends the state DEACTIVATED, the location of the UE with its time stamp, the cause, and the N2 SM information of the access network when this network asked to release the resources or the connection of the UE was released. -/
abbrev deactivationIsAskedFor : Rule (AmfSent "deactivation is asked for") where
  sources := [⟨"29.502", "5.2.2.3.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x deactivationIsAskedForRows).isEmpty
  demands x := (stepsOf x deactivationIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"DEACTIVATED\",\"ueLocation\":{\"nrLocation\":{\"ueLocationTimestamp\":\"2026-12-01T10:00:00Z\"}},\"cause\":\"REL_DUE_TO_HO\"}", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the connection of the UE in the access network is released", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivationIsAskedFor.watch : Watch deactivationIsAskedFor where read := amfMessages "deactivation is asked for"

/-- What the SMF does. -/
def deactivationReleasesTheTunnelDuties : List StepDuty := [
  { deed := "releases the N3 tunnel of the PDU session", cases := [["the AMF asks to deactivate the user plane connection of the PDU session"]] },
  { deed := "sets the state of the user plane connection to DEACTIVATED", cases := [["the AMF asks to deactivate the user plane connection of the PDU session"]] }]
/-- The SMF then releases the N3 tunnel of the PDU session and sets the state of its user plane connection to DEACTIVATED. -/
abbrev deactivationReleasesTheTunnel : Rule (AmfDeed "deactivation releases the tunnel") where
  sources := [⟨"29.502", "5.2.2.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x deactivationReleasesTheTunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases the N3 tunnel of the PDU session", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "sets the state of the user plane connection to DEACTIVATED", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivationReleasesTheTunnel.watch : Watch deactivationReleasesTheTunnel where read := amfDeeds "deactivation releases the tunnel"

/-- What the answer has. -/
def deactivationIsConfirmedRows : List StepContent := [
  { ops := [.updateContext], turn := .code 200, cases := [["the AMF asks to deactivate the user plane connection of the PDU session"]], has := [([["upCnxState"]], ["DEACTIVATED"])] },
  { ops := [.updateContext], turn := .code 200, cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session, and the SMF releases the PDU session"]], has := [([["n1SmMsg"]], [])] }]
/-- The answer 200 to a deactivation has the state DEACTIVATED. It also has N1 SM information when the access network asked to release the resources and the SMF decides to release the PDU session. -/
abbrev deactivationIsConfirmed : Rule (AmfSent "deactivation is confirmed") where
  sources := [⟨"29.502", "5.2.2.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x deactivationIsConfirmedRows).isEmpty
  demands x := (stepsOf x deactivationIsConfirmedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"DEACTIVATED\"}", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the access network asked to release the resources of the PDU session, and the SMF releases the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deactivationIsConfirmed.watch : Watch deactivationIsConfirmed where read := amfMessages "deactivation is confirmed"

/-- The choice of the SMF. -/
def releasedResourcesLeaveAChoiceDuties : List StepDuty := [
  { deed := "keeps the PDU session with its user plane connection deactivated", cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session"]] },
  { deed := "releases the PDU session", cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session"]] }]
/-- When the access network asked to release the resources, the SMF may keep the PDU session with a deactivated user plane connection, or release it. -/
abbrev releasedResourcesLeaveAChoice : Rule (AmfDeed "released resources leave a choice") where
  sources := [⟨"29.502", "5.2.2.3.2.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x releasedResourcesLeaveAChoiceDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the PDU session with its user plane connection deactivated", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the access network asked to release the resources of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the PDU session", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the access network asked to release the resources of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedResourcesLeaveAChoice.watch : Watch releasedResourcesLeaveAChoice where read := amfDeeds "released resources leave a choice"

/-- What this answer leaves out. -/
def answerToReleasedResourcesIsShortRows : List StepContent := [
  { ops := [.updateContext], turn := .code 200, cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session, and the SMF keeps the PDU session"]], has := [([["n1SmMsg"]], []), ([["n2SmInfo"]], [])] },
  { ops := [.updateContext], turn := .code 200, cases := [["the AMF asks to deactivate the user plane connection of the PDU session", "the access network asked to release the resources of the PDU session, and the SMF releases the PDU session"]], has := [([["n2SmInfo"]], [])] }]
/-- In this case the answer has no N2 SM information, and, when the SMF keeps the PDU session, no N1 SM information either. -/
abbrev answerToReleasedResourcesIsShort : Rule (AmfSent "answer to released resources is short") where
  sources := [⟨"29.502", "5.2.2.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x answerToReleasedResourcesIsShortRows).isEmpty
  demands x := (stepsOf x answerToReleasedResourcesIsShortRows).all (hasNoneOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"DEACTIVATED\"}", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the access network asked to release the resources of the PDU session, and the SMF keeps the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200 "{\"n2SmInfo\":{\"contentId\":\"x\"}}", told := [("the AMF asks to deactivate the user plane connection of the PDU session", true), ("the access network asked to release the resources of the PDU session, and the SMF releases the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerToReleasedResourcesIsShort.watch : Watch answerToReleasedResourcesIsShort where read := amfMessages "answer to released resources is short"

/-- What the request has. -/
def accessChangeIsAllowedRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access"]], has := [([["anTypeCanBeChanged"]], ["true"])] }]
/-- To say that the access type of a PDU session can be changed, the AMF sends `anTypeCanBeChanged` at true. -/
abbrev accessChangeIsAllowed : Rule (AmfSent "access change is allowed") where
  sources := [⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x accessChangeIsAllowedRows).isEmpty
  demands x := (stepsOf x accessChangeIsAllowedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"anTypeCanBeChanged\":true}", told := [("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessChangeIsAllowed.watch : Watch accessChangeIsAllowed where read := amfMessages "access change is allowed"

/-- What follows. -/
def accessChangeReachesTheAnchorDuties : List StepDuty := [
  { deed := "tells the H-SMF with the operation Update that the access type of the PDU session can be changed", cases := [["the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", "the PDU session is a home-routed one", "it is the V-SMF"]] },
  { deed := "updates the access associated with the PDU session", cases := [["the N3 tunnel of the PDU session is established over 3GPP access after it was moved from non-3GPP access"]] }]
/-- In a home-routed roaming the V-SMF then tells the H-SMF with the operation Update that the access type can be changed. Once the PDU session has moved to 3GPP access, with its N3 tunnel established, the SMF and the AMF both change the access of the PDU session. -/
abbrev accessChangeReachesTheAnchor : Rule (AmfDeed "access change reaches the anchor") where
  sources := [⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .must
  actors := ["SMF", "AMF"]
  applies x := ["SMF", "AMF"].contains x.nfType && isStep x accessChangeReachesTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tells the H-SMF with the operation Update that the access type of the PDU session can be changed", told := [("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", true), ("the PDU session is a home-routed one", true), ("it is the V-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "updates the access associated with the PDU session", told := [("the N3 tunnel of the PDU session is established over 3GPP access after it was moved from non-3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessChangeReachesTheAnchor.watch : Watch accessChangeReachesTheAnchor where read := amfDeeds "access change reaches the anchor"

/-- What may come before the move. -/
def admissionMayPrecedeTheAccessChangeDuties : List StepDuty := [
  { deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", cases := [["the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access"]] }]
/-- The SMF may have the admission to the slice controlled before the PDU session moves from non-3GPP to 3GPP access, that is before its N3 tunnel is established. -/
abbrev admissionMayPrecedeTheAccessChange : Rule (AmfDeed "admission may precede the access change") where
  sources := [⟨"29.502", "5.2.2.3.2.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x admissionMayPrecedeTheAccessChangeDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the AMF says that the access type of the PDU session can be changed from non-3GPP to 3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def admissionMayPrecedeTheAccessChange.watch : Watch admissionMayPrecedeTheAccessChange where read := amfDeeds "admission may precede the access change"

/-! ## Xn based handover -/

/-- What the two requests have. -/
def switchIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover"]], has := [([["toBeSwitched"]], ["true"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ"]), ([["ueLocation"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the DNN is one of a LADN"]], has := [([["presenceInLadn"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the source access network sent a report of data over a secondary RAT"], ["the AMF says that the target access network could not set up the PDU session in an Xn based handover", "the source access network sent a report of data over a secondary RAT"]], has := [([["n2SmInfoExt1"]], []), ([["n2SmInfoTypeExt1"]], ["SECONDARY_RAT_USAGE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF says that the target access network could not set up the PDU session in an Xn based handover"]], has := [([["failedToBeSwitched"]], ["true"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_SETUP_FAIL"])] }]
/-- To switch the downlink N3 tunnel in an Xn based handover, the AMF sends the indication to switch the PDU session, the path switch request transfer of the target access network, the location of the UE, and, when the DNN is one of a LADN, whether the UE is in the service area. For a PDU session that the target access network could not set up, it sends the indication that the switch failed and the transfer of the failed set-up. In both cases it adds the report of data over a secondary RAT that the source access network sent, if any. -/
abbrev switchIsAskedFor : Rule (AmfSent "switch is asked for") where
  sources := [⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x switchIsAskedForRows).isEmpty
  demands x := (stepsOf x switchIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"toBeSwitched\":true,\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\",\"ueLocation\":{\"eutraLocation\":{\"ecgi\":{\"eutraCellId\":\"0000001\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"}}}}", told := [("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF says that the target access network could not set up the PDU session in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchIsAskedFor.watch : Watch switchIsAskedFor where read := amfMessages "switch is asked for"

/-- The N2 SM information in the answer. -/
def switchIsAnsweredRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ_ACK"])] },
  { ops := [.updateContext], turn := .error, cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ_FAIL"])] }]
/-- When the SMF can switch the user plane connection, the answer has the acknowledgement of the path switch as N2 SM information; when it cannot, the refusal has the N2 SM information of an unsuccessful path switch. -/
abbrev switchIsAnswered : Rule (AmfSent "switch is answered") where
  sources := [⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x switchIsAnsweredRows).isEmpty
  demands x := (stepsOf x switchIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ_ACK\"}", told := [("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchIsAnswered.watch : Watch switchIsAnswered where read := amfMessages "switch is answered"

/-- What the SMF does. -/
def switchGivesTheUplinkTunnelDuties : List StepDuty := [
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the SMF can switch the user plane connection of the PDU session"]] },
  { deed := "puts the cause of the failure in the N2 SM information", cases := [["the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", "the SMF cannot switch the user plane connection of the PDU session"]] },
  { deed := "decides whether to release the PDU session or to deactivate its user plane connection", cases := [["the AMF says that the target access network could not set up the PDU session in an Xn based handover"]] }]
/-- This acknowledgement has the address and the tunnel endpoint of the UPF for uplink data; the information of an unsuccessful switch has the cause of the failure. For a PDU session that the target access network could not set up, the SMF decides, as 23.502 4.9.1.2 says, whether to release the PDU session or to deactivate its user plane connection. -/
abbrev switchGivesTheUplinkTunnel : Rule (AmfDeed "switch gives the uplink tunnel") where
  sources := [⟨"29.502", "5.2.2.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x switchGivesTheUplinkTunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", told := [("the AMF asks to switch the PDU session to a new downlink N3 tunnel in an Xn based handover", true), ("the SMF can switch the user plane connection of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "decides whether to release the PDU session or to deactivate its user plane connection", told := [("the AMF says that the target access network could not set up the PDU session in an Xn based handover", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchGivesTheUplinkTunnel.watch : Watch switchGivesTheUplinkTunnel where read := amfDeeds "switch gives the uplink tunnel"

end FiveG.Smf
