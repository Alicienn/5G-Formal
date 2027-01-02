import FiveG.Amf.Node
import FiveG.Smf.Tables

/-! The PDU session service of the SMF, Nsmf_PDUSession, as `FiveG/Amf/Node.lean` needs it: its operations, with their methods and resources, who asks for each, the types of their bodies, errors included, and what a message says of the values in it (29.502 6.1.1, 6.1.3, 6.1.5). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (NrfTurn textAt)
open FiveG.CommonData
open FiveG.Amf (AmfRow AmfBody AmfService AmfSent amfResponse valuesInService)

/-- The operations of Nsmf_PDUSession as requests. On an SM context: an AMF asks the SMF that serves it, or a V-SMF, an I-SMF or an SMF asks the one that had it; the last operation tells the AMF about it. On a PDU session: a V-SMF or an I-SMF asks the anchor SMF, and the anchor SMF asks them back (`notifyStatus`, `updateVisited`, `transferMtData`).
From: 29.502 6.1.3.1, 29.502 6.1.5.1 -/
inductive SmfOp where
  | createContext | retrieveContext | updateContext | releaseContext | sendMoData
  | createSession | updateSession | releaseSession | retrieveSession | transferMoData
  | notifyStatus | updateVisited | transferMtData | notifyContextStatus
deriving DecidableEq

/-- The operations with their names, their methods and the paths of their resources (Table 6.1.3.1-1), and those that the SMF starts towards a URI that it was given, with their names in the header 3gpp-Sbi-Callback. These are the names that 29.500 B lists, and those that the OpenAPI file gives to the callbacks. -/
def sessionRows : List (SmfOp × AmfRow) := [
  (.createContext, ⟨"Create SM Context", "POST", ["sm-contexts"], [], ""⟩), (.retrieveContext, ⟨"Retrieve SM Context", "POST", ["sm-contexts", "*", "retrieve"], [], ""⟩), (.updateContext, ⟨"Update SM Context", "POST", ["sm-contexts", "*", "modify"], [], ""⟩),
  (.releaseContext, ⟨"Release SM Context", "POST", ["sm-contexts", "*", "release"], [], ""⟩), (.sendMoData, ⟨"Send MO Data", "POST", ["sm-contexts", "*", "send-mo-data"], [], ""⟩),
  (.createSession, ⟨"Create", "POST", ["pdu-sessions"], [], ""⟩), (.updateSession, ⟨"Update, asked by a V-SMF or an I-SMF", "POST", ["pdu-sessions", "*", "modify"], [], ""⟩), (.releaseSession, ⟨"Release", "POST", ["pdu-sessions", "*", "release"], [], ""⟩),
  (.retrieveSession, ⟨"Retrieve", "POST", ["pdu-sessions", "*", "retrieve"], [], ""⟩), (.transferMoData, ⟨"Transfer MO Data", "POST", ["pdu-sessions", "*", "transfer-mo-data"], [], ""⟩),
  (.notifyStatus, ⟨"Notify Status", "POST", [], ["StatusNotify", "statusNotification", "statusNotification-ismf"], ""⟩), (.updateVisited, ⟨"Update, asked by an H-SMF or an SMF", "POST", [], ["Update", "update", "update-ismf"], ""⟩),
  (.transferMtData, ⟨"Transfer MT Data", "POST", [], ["transferMtData", "transferMtData-ismf"], ""⟩), (.notifyContextStatus, ⟨"Notify SM Context Status", "POST", [], ["smContextStatusNotification"], ""⟩)]
namespace SmfOp
def row (o : SmfOp) : AmfRow := ((sessionRows.find? (·.1 == o)).map (·.2)).getD ⟨"", "", [], [], ""⟩
def name (o : SmfOp) : String := o.row.op
def ofName (s : String) : Option SmfOp := (sessionRows.find? (·.2.op == s)).map (·.1)
def all : List SmfOp := sessionRows.map (·.1)
/-- The request goes to a URI that an earlier message gave. -/
def isCallback (o : SmfOp) : Bool := o.row.isNotification
/-- What stands behind the URI that the V-SMF or the I-SMF gave for its PDU session. -/
def tail : SmfOp → List String | .updateVisited => ["modify"] | .transferMtData => ["transfer-mt-data"] | _ => []
end SmfOp
example : SmfOp.all.all (fun o => SmfOp.ofName o.name == some o) = true := by decide +kernel
/-- The operations on the SM contexts, those on the PDU sessions of an anchor SMF, and those on the PDU sessions of a V-SMF or an I-SMF. -/
def onContexts : List SmfOp := [.createContext, .retrieveContext, .updateContext, .releaseContext, .sendMoData]
def onSessions : List SmfOp := [.createSession, .updateSession, .releaseSession, .retrieveSession, .transferMoData]
def onVisited : List SmfOp := [.notifyStatus, .updateVisited, .transferMtData]

/-! ## The bodies -/

/-- A row of a table of data structures: the operation, the status, or 0 for the request, the data types, and whether the body may be left out.
From: 29.502 6.1.3, 29.502 6.1.5 -/
structure SessionBody where
  op : SmfOp
  status : Nat
  types : List String
  optional : Bool := false
/-- The requests and the successful answers. An answer without a body has 204. -/
def plainBodies : List SessionBody := [
  ⟨.createContext, 0, ["SmContextCreateData"], false⟩, ⟨.createContext, 201, ["SmContextCreatedData"], false⟩, ⟨.retrieveContext, 0, ["SmContextRetrieveData"], true⟩, ⟨.retrieveContext, 200, ["SmContextRetrievedData"], false⟩,
  ⟨.updateContext, 0, ["SmContextUpdateData"], false⟩, ⟨.updateContext, 200, ["SmContextUpdatedData"], false⟩, ⟨.releaseContext, 0, ["SmContextReleaseData"], true⟩, ⟨.releaseContext, 200, ["SmContextReleasedData"], false⟩,
  ⟨.sendMoData, 0, ["SendMoDataReqData"], false⟩, ⟨.createSession, 0, ["PduSessionCreateData"], false⟩, ⟨.createSession, 201, ["PduSessionCreatedData"], false⟩, ⟨.updateSession, 0, ["HsmfUpdateData"], false⟩,
  ⟨.updateSession, 200, ["HsmfUpdatedData"], false⟩, ⟨.releaseSession, 0, ["ReleaseData"], true⟩, ⟨.releaseSession, 200, ["ReleasedData"], false⟩, ⟨.retrieveSession, 0, ["RetrieveData"], false⟩, ⟨.retrieveSession, 200, ["RetrievedData"], false⟩,
  ⟨.transferMoData, 0, ["TransferMoDataReqData"], false⟩, ⟨.notifyStatus, 0, ["StatusNotification"], false⟩, ⟨.updateVisited, 0, ["VsmfUpdateData"], false⟩, ⟨.updateVisited, 200, ["VsmfUpdatedData"], false⟩,
  ⟨.transferMtData, 0, ["TransferMtDataReqData"], false⟩, ⟨.notifyContextStatus, 0, ["SmContextStatusNotification"], false⟩]
/-- The errors, with the types of their bodies. In four operations an error has a type of its own, beside which Problem Details stand for what a proxy answers, and for an answer without detail of this service. The redirections are in `redirectBodies`. -/
def errorBodies : List SessionBody :=
  ([400, 403, 404, 500, 503, 504].map fun s => ⟨.createContext, s, ["SmContextCreateError", "ProblemDetails"], true⟩) ++ ([413, 415, 429].map fun s => ⟨.createContext, s, ["ExtProblemDetails"], true⟩) ++
  [⟨.createContext, 502, ["SmContextCreateError", "ExtProblemDetails"], true⟩, ⟨.retrieveContext, 403, ["ProblemDetails"], false⟩, ⟨.retrieveContext, 504, ["ProblemDetails"], true⟩] ++
  ([400, 403, 404, 500, 503, 504].map fun s => ⟨.updateContext, s, ["SmContextUpdateError", "ProblemDetails"], true⟩) ++ ([413, 415, 429].map fun s => ⟨.updateContext, s, ["ExtProblemDetails"], true⟩) ++
  [⟨.updateContext, 502, ["SmContextUpdateError", "ExtProblemDetails"], true⟩] ++ ([400, 401, 403, 404, 413, 415, 429, 500, 503].map fun s => ⟨.sendMoData, s, ["ExtProblemDetails"], true⟩) ++
  ([400, 403, 404, 500, 503, 504].map fun s => ⟨.createSession, s, ["PduSessionCreateError", "ProblemDetails"], true⟩) ++ ([400, 403, 404, 500, 503].map fun s => ⟨.updateSession, s, ["HsmfUpdateError", "ProblemDetails"], true⟩) ++
  [⟨.retrieveSession, 504, ["ProblemDetails"], true⟩] ++ ([400, 403, 404, 409, 500, 503, 504].map fun s => ⟨.updateVisited, s, ["VsmfUpdateError", "ProblemDetails"], true⟩) ++ [⟨.transferMtData, 504, ["TransferMtDataError"], false⟩]
/-- The redirections, with the same optional body in every operation. -/
def redirectBodies : List SessionBody := SmfOp.all.flatMap fun o => [307, 308].map fun s => ⟨o, s, ["RedirectResponse"], true⟩
def sessionBodies : List SessionBody := plainBodies ++ errorBodies ++ redirectBodies
def bodyOf (o : SmfOp) (status : Nat) : Option SessionBody := sessionBodies.find? fun b => b.op == o && b.status == status
example : sessionBodies.all (fun b => b.types.all fun t => sessionBook.names.contains t || typeNames.contains t) = true := by decide +kernel
example : (sessionBodies.all fun b => (sessionBodies.filter fun c => c.op == b.op && c.status == b.status).length == 1) = true := by decide +kernel

/-! ## What a message says of the values in it -/

/-- The attributes of a request on which the answer depends. -/
def askedAttributes : List String := ["additionalHsmfUri", "additionalSmfUri", "gpsi", "dataForwarding", "n9DlForwardingTnlList", "n9UlForwardingTnlList", "supportedFeatures", "alwaysOnRequested", "hrsboInfo", "upSecurityInfo", "n1SmInfoFromUe",
  "netLocInfoReqInd", "revokeEbiList", "modifiedEbiList", "n1SmMsg", "smallDataRateStatusReq"]
def saysYes (j : Json) (way : List String) : Bool := match way with | [a] => textIn j a == "true" | [a, b] => (j.values a).any fun v => textIn v b == "true" | _ => false
/-- What a message tells of the values in it, besides what its sender says: whether it is a request or an answer, and to create or to update; what the request that is answered had; and the status and the cause in a notification. A circumstance that the message does not settle is not there. -/
def sessionPlaces (op : String) (status : Nat) (asked own : Json) : List (String × Bool) :=
  let isAnswer := 200 ≤ status && status < 300
  let asks (o : SmfOp) (l : List (String × Bool)) : List (String × Bool) := if SmfOp.ofName op == some o && isAnswer then l else []
  let isIn (l : List SmfOp) : Bool := (SmfOp.ofName op).any l.contains
  [(atCreation, isIn [.createContext, .createSession] && status == 0), (atUpdate, isIn [.updateContext, .updateSession, .updateVisited] && status == 0), (atCreationAnswer, isIn [.createContext, .createSession] && isAnswer),
    (atUpdateAnswer, isIn [.updateContext, .updateSession, .updateVisited] && isAnswer)] ++
  (if status == 0 then [] else askedAttributes.map fun a => (askedHas a, asked.has a)) ++
  asks .createContext [("the request asks to prepare a handover from EPS", textIn asked "hoState" == "PREPARING"), (askedToActivate, ["ACTIVATED", "ACTIVATING"].contains (textIn asked "upCnxState"))] ++
  asks .updateContext [("the request asks for a step of a handover", asked.has "hoState"), (askedToActivate, ["ACTIVATED", "ACTIVATING"].contains (textIn asked "upCnxState")), (askedToDeactivate, textIn asked "upCnxState" == "DEACTIVATED")] ++
  asks .retrieveContext [(wholeContextAsked, textIn asked "smContextType" == "SM_CONTEXT"), (epsTypeAsked, textIn asked "smContextType" == "EPS_PDN_CONNECTION"), (noTypeAsked, !asked.has "smContextType"),
    (coordinationAsked, textIn asked "smContextType" == "AF_COORDINATION_INFO"), (ranTunnelAsked, saysYes asked ["ranUnchangedInd"]), (newVsmfHasSbo, saysYes asked ["hrsboSupportInd"]), (newIsmfHasLom, saysYes asked ["ismfLomSupportInd"])] ++
  asks .retrieveSession [(coordinationAsked, textIn asked "pduSessionContextType" == "AF_COORDINATION_INFO")] ++
  asks .createSession [(sboAsked, saysYes asked ["hrsboInfo", "hrsboAuthReqInd"]), (lomAsked, saysYes asked ["localOffloadMgtInfo", "localOffloadingMgtAllowedInd"])] ++
  asks .updateSession [(sboAsked, saysYes asked ["hrsboInfo", "hrsboAuthReqInd"]), (lomAsked, saysYes asked ["localOffloadMgtInfo", "localOffloadingMgtAllowedInd"])] ++
  if isIn [.notifyStatus, .notifyContextStatus] && status == 0 then (match own.values "statusInfo" with
    | s :: _ => (["RELEASED", "UNCHANGED", "TRANSFERRED", "UPDATED", "ALT_ANCHOR_SMF"].map fun v => (statusIs v, textIn s "resourceStatus" == v)) ++ sessionCauses.values.map fun (v, _) => (statusCause v, textIn s "cause" == v)
    | [] => []) else []

def sessionService : AmfService := {
  api := "nsmf-pdusession", callbackApi := "Nsmf_PDUSession", rows := sessionRows.map (·.2), book := sessionBook, places := sessionPlaces,
  bodies := (plainBodies ++ errorBodies).map fun b => ⟨b.op.name, b.status, b.types.map one, b.optional⟩ }
/-- The values of the types of this service in the messages. -/
def sessionValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) := valuesInService sessionService aspect es

/-! ## Questions to a message of this service -/

/-- The operation of the request, or of the request that is answered. -/
def opIn {a : String} (x : AmfSent a) : Option SmfOp := (x.opFrom sessionService).bind SmfOp.ofName
def isAbout {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := (opIn x).any l.contains
/-- It asks for one of these operations. -/
def asksFor {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := x.isRequest && isAbout x l
/-- It answers one of these operations. -/
def answersTo {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := !x.isRequest && isAbout x l
/-- It is a successful answer to one of these operations. -/
def grants {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := answersTo x l && x.succeeds
/-- It is an error that answers one of these operations. -/
def refuses {a : String} (x : AmfSent a) (l : List SmfOp) : Bool := answersTo x l && 400 ≤ x.status
/-- The sender is a network function of this type. -/
def isSentBy {a : String} (x : AmfSent a) (type : String) : Bool := x.byNf && x.sent.sender.nfType == type

/-! ## Examples -/

def theAmf : SbiNode := { nfType := "AMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14c01", fqdn := "amf1.example.com", network := "123-45" }
/-- The SMF that the AMF turns to: the V-SMF, the I-SMF, or the only SMF. -/
def theSmf : SbiNode := { nfType := "SMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02", fqdn := "smf1.example.com", network := "123-45" }
/-- The H-SMF, or the SMF behind an I-SMF. -/
def theAnchor : SbiNode := { nfType := "SMF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14c03", fqdn := "smf2.example.com", network := "123-45" }
/-- Who asks for the operation, and who answers. -/
def SmfOp.sides (o : SmfOp) : SbiNode × SbiNode := if onContexts.contains o then (theAmf, theSmf) else if onSessions.contains o then (theSmf, theAnchor) else if onVisited.contains o then (theAnchor, theSmf) else (theSmf, theAmf)
def mediaOf (body : String) (headers : List (String × String)) : List (String × String) := if body == "" || headers.any (·.1 == "content-type") then headers else ("content-type", "application/json") :: headers
/-- The request for this operation, on the SM context or the PDU session `r7`. What goes to a URI that was given goes to `/cb/7`, with its own segment behind. -/
def sessionRequest (o : SmfOp) (body : String := "") (headers : List (String × String) := []) : Http.Request :=
  { method := o.row.method, path := if o.isCallback then ["cb", "7"] ++ o.tail else ["nsmf-pdusession", "v1"] ++ o.row.path.map (fun s => if s == "*" then "r7" else s), query := none, body := ascii body,
    headers := ("host", o.sides.2.fqdn) :: mediaOf body headers }
/-- The facts that a request to a given URI has beside those given. -/
def sessionFacts (o : SmfOp) (facts : List SbiFact) : List SbiFact := match o.row.callbacks with | c :: _ => .callback ("Nsmf_PDUSession_" ++ c) 1 :: facts | [] => facts
/-- The message that asks for this operation. -/
def sessionAsk (o : SmfOp) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) : SbiSent :=
  { sender := o.sides.1, next := some o.sides.2, request := sessionRequest o body headers, asked := sessionFacts o facts, facts := sessionFacts o facts }
/-- The message that answers the request for this operation. -/
def sessionAnswer (o : SmfOp) (status : Nat) (body : String := "") (headers : List (String × String) := []) (facts : List SbiFact := []) (asked : String := "") : SbiSent :=
  { sender := o.sides.2, next := some o.sides.1, request := sessionRequest o asked, asked := sessionFacts o [], response := some (amfResponse status body headers), facts := facts }
/-- An exchange of this operation, on which another one rests. -/
def sessionTurn (o : SmfOp) (body : String) (status : Nat) (answer : String) (headers : List (String × String) := []) : NrfTurn := ⟨sessionRequest o body, some (amfResponse status answer headers)⟩

/-- Each operation is read back from an example of its request. -/
example : SmfOp.all.all (fun o => opIn ({ sent := sessionAsk o } : AmfSent "") == some o) = true := by decide +kernel

end FiveG.Smf
