import FiveG.Smf.ProceduresServices

/-! How an SM context is created in the SMF, in the V-SMF or in the I-SMF: what the AMF sends in each procedure, what the SMF answers, and what each of the two does (29.502 5.2.2.2). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The request of any creation -/

/-- The procedures in which an SM context is created. -/
def creationHasItsOccasionDuties : List StepDuty := [
  { deed := "has the SM context created with Create SM Context", cases := [["the UE asks for the establishment of the PDU session"], ["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"], ["the UE moves from EPS to 5GS without N26"], ["the PDU session is handed over between 3GPP and non-3GPP access, and the target AMF does not know the SM context that the source AMF used"], ["the PDN connection is handed over from EPS to the 5G core over an N3IWF"], ["the PDN connection is handed over from the EPC over an ePDG to 5GS"], ["an I-SMF is inserted in an Xn based handover"], ["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"], ["an I-SMF is inserted in an N2 based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"], ["a V-SMF is inserted or changes in an Xn based handover"], ["a V-SMF is inserted or changes in an N2 based handover"], ["an I-SMF is inserted in a service request"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the V-SMF changes in a service request"], ["an I-SMF is inserted in a registration"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["a V-SMF is inserted in a registration"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["an I-SMF is inserted in a handover from the EPC over an ePDG to 5GS"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access"], ["the I-SMF is removed in a handover from 3GPP to non-3GPP access"], ["the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred"], ["the context of an I-SMF is being transferred"], ["a residential gateway, or a device behind it, asks for a PDU session over wireline access"], ["the PDN connection is handed over from EPS, or the PDU session from 3GPP access, to wireline access of the 5G core"], ["the SMF has an I-SMF inserted that can serve the target DNAI"], ["the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"], ["the V-SMF has to change for one that can serve the target DNAI"], ["the UE joins a multicast session with the establishment of its PDU session"], ["the V-SMF of a PDU session with session breakout is inserted, changed or removed in an N2 based handover"], ["the V-SMF of a PDU session with session breakout changes in a mobility registration"]] }]
/-- The AMF has an individual SM context created for a PDU session with the operation Create SM Context in each of these procedures: an establishment that the UE asks for, a move from EPS with N26 or without, a handover between accesses or from an ePDG, a handover, a service request or a registration in which an I-SMF or a V-SMF is inserted, changed or removed, the transfer of an SMF context, a PDU session over wireline access, a choice of the I-SMF or V-SMF that the SMF started for a DNAI, the joining of a multicast session, and the moves of a PDU session with session breakout. -/
abbrev creationHasItsOccasion : Rule (AmfDeed "creation has its occasion") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x creationHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "has the SM context created with Create SM Context", told := [("the UE asks for the establishment of the PDU session", true)], done := true }
  broken := { nfType := "AMF", deed := "has the SM context created with Create SM Context", told := [("the UE asks for the establishment of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationHasItsOccasion.watch : Watch creationHasItsOccasion where read := amfDeeds "creation has its occasion"

/-- The procedures that create an SM context. -/
def creationGoesToTheCollectionPurposes : List (String × SmfOp) := [
  ("the UE asks for the establishment of the PDU session", .createContext),
  ("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", .createContext),
  ("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", .createContext),
  ("the UE moves from EPS to 5GS without N26", .createContext),
  ("the PDU session is handed over between 3GPP and non-3GPP access, and the target AMF does not know the SM context that the source AMF used", .createContext),
  ("the PDN connection is handed over from EPS to the 5G core over an N3IWF", .createContext),
  ("the PDN connection is handed over from the EPC over an ePDG to 5GS", .createContext),
  ("an I-SMF is inserted in an Xn based handover", .createContext),
  ("the I-SMF changes in an Xn based handover", .createContext),
  ("the I-SMF is removed in an Xn based handover", .createContext),
  ("an I-SMF is inserted in an N2 based handover", .createContext),
  ("the I-SMF changes in an N2 based handover", .createContext),
  ("the I-SMF is removed in an N2 based handover", .createContext),
  ("a V-SMF is inserted or changes in an Xn based handover", .createContext),
  ("a V-SMF is inserted or changes in an N2 based handover", .createContext),
  ("an I-SMF is inserted in a service request", .createContext),
  ("the I-SMF changes in a service request", .createContext),
  ("the I-SMF is removed in a service request", .createContext),
  ("the V-SMF changes in a service request", .createContext),
  ("an I-SMF is inserted in a registration", .createContext),
  ("the I-SMF changes in a registration", .createContext),
  ("the I-SMF is removed in a registration", .createContext),
  ("a V-SMF is inserted in a registration", .createContext),
  ("the V-SMF changes in a registration", .createContext),
  ("the V-SMF is removed in a registration", .createContext),
  ("an I-SMF is inserted in a handover from the EPC over an ePDG to 5GS", .createContext),
  ("an I-SMF is inserted in a handover from non-3GPP to 3GPP access", .createContext),
  ("the V-SMF changes in a handover from non-3GPP to 3GPP access", .createContext),
  ("the I-SMF is removed in a handover from 3GPP to non-3GPP access", .createContext),
  ("the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred", .createContext),
  ("the context of an I-SMF is being transferred", .createContext),
  ("a residential gateway, or a device behind it, asks for a PDU session over wireline access", .createContext),
  ("the PDN connection is handed over from EPS, or the PDU session from 3GPP access, to wireline access of the 5G core", .createContext),
  ("the SMF has an I-SMF inserted that can serve the target DNAI", .createContext),
  ("the SMF has the I-SMF changed for one that can serve the target DNAI", .createContext),
  ("the SMF has the I-SMF removed, because it serves the target DNAI itself", .createContext),
  ("the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more", .createContext),
  ("the V-SMF has to change for one that can serve the target DNAI", .createContext),
  ("the UE joins a multicast session with the establishment of its PDU session", .createContext),
  ("the V-SMF of a PDU session with session breakout is inserted, changed or removed in an N2 based handover", .createContext),
  ("the V-SMF of a PDU session with session breakout changes in a mobility registration", .createContext)]
/-- The request that creates an SM context, whatever its procedure, is a POST on the resource of the collection of SM contexts. -/
abbrev creationGoesToTheCollection : Rule (AmfSent "creation goes to the collection") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantOps x creationGoesToTheCollectionPurposes).isEmpty
  demands x := (meantOps x creationGoesToTheCollectionPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of the PDU session", true)] }
  broken := { sent := { sessionAsk .createContext with request := { (sessionAsk .createContext).request with method := "PUT" } }, told := [("the V-SMF of a PDU session with session breakout changes in a mobility registration", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationGoesToTheCollection.watch : Watch creationGoesToTheCollection where read := amfMessages "creation goes to the collection"

/-- What each request has. -/
def creationHasWhatItAlwaysNeedsRows : List StepContent := [
  { ops := [.createContext], turn := .request, has := [([["servingNfId"]], []), ([["servingNetwork"]], []), ([["anType"]], []), ([["smContextStatusUri"]], [])] }]
/-- A request to create an SM context represents the context to create: it has the serving AMF in `servingNfId`, the serving network, the access type, and in `smContextStatusUri` the subscription to the notifications of the status of the context. -/
abbrev creationHasWhatItAlwaysNeeds : Rule (AmfSent "creation has what it always needs") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x creationHasWhatItAlwaysNeedsRows).isEmpty
  demands x := (stepsOf x creationHasWhatItAlwaysNeedsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}" }
  broken := { sent := sessionAsk .createContext }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationHasWhatItAlwaysNeeds.watch : Watch creationHasWhatItAlwaysNeeds where read := amfMessages "creation has what it always needs"

/-- What the request has of the wishes of the UE. -/
def creationTellsWhatTheUeAskedRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the UE gave a request type", "the request is for a PDU session with a single access", "the request refers to an existing PDU session, for emergency or not"]], has := [([["requestType"]], ["EXISTING_PDU_SESSION", "EXISTING_EMERGENCY_PDU_SESSION"])] },
  { ops := [.createContext], turn := .request, cases := [["the UE gave an old PDU session identity"]], has := [([["oldPduSessionId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE asks for a multi-access PDU session"]], has := [([["maRequestInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the UE said that the PDU session may become a multi-access one"]], has := [([["maNwUpgradeInd"]], ["true"])] }]
/-- The request to create an SM context has the request type when the UE gave it for a PDU session with a single access and the request refers to an existing PDU session, for emergency or not; the old PDU session identity when the UE gave one; the request for a multi-access PDU session when the UE asks for one; and the permission to make it a multi-access one when the UE said so. -/
abbrev creationTellsWhatTheUeAsked : Rule (AmfSent "creation tells what the ue asked") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x creationTellsWhatTheUeAskedRows).isEmpty
  demands x := (stepsOf x creationTellsWhatTheUeAskedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"requestType\":\"EXISTING_PDU_SESSION\"}", told := [("the UE gave a request type", true), ("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE said that the PDU session may become a multi-access one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationTellsWhatTheUeAsked.watch : Watch creationTellsWhatTheUeAsked where read := amfMessages "creation tells what the ue asked"

/-- What this request leaves out. -/
def multiAccessRequestHasNoRequestTypeRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the UE asks for a multi-access PDU session"]], has := [([["requestType"]], [])] },
  { ops := [.createContext], turn := .request, shows := [(["maRequestInd"], "true")], has := [([["requestType"]], [])] }]
/-- A request to create an SM context for a multi-access PDU session has no request type. -/
abbrev multiAccessRequestHasNoRequestType : Rule (AmfSent "multi access request has no request type") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x multiAccessRequestHasNoRequestTypeRows).isEmpty
  demands x := (stepsOf x multiAccessRequestHasNoRequestTypeRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"maRequestInd\":true}", told := [("the UE asks for a multi-access PDU session", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"maRequestInd\":true,\"requestType\":\"INITIAL_REQUEST\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessRequestHasNoRequestType.watch : Watch multiAccessRequestHasNoRequestType where read := amfMessages "multi access request has no request type"

/-- The cases that the text leaves open. -/
def requestTypeMayBeGivenOtherwiseRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the request is for a PDU session with a single access"]], fails := ["the request refers to an existing PDU session, for emergency or not"], has := [([["requestType"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the request is for a PDU session with a single access", "the request refers to an existing PDU session, for emergency or not"]], fails := ["the UE gave a request type"], has := [([["requestType"]], [])] }]
/-- In a case that neither asks for the request type nor excludes it, such as a PDU session with a single access that is a new one, the request to create an SM context may have a request type. -/
abbrev requestTypeMayBeGivenOtherwise : Rule (AmfSent "request type may be given otherwise") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x requestTypeMayBeGivenOtherwiseRows).isEmpty
  demands x := (stepsOf x requestTypeMayBeGivenOtherwiseRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"requestType\":\"INITIAL_REQUEST\"}", told := [("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", false)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", true), ("the UE gave a request type", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestTypeMayBeGivenOtherwise.watch : Watch requestTypeMayBeGivenOtherwise where read := amfMessages "request type may be given otherwise"

/-- What the request has in certain cases. -/
def creationTellsWhatTheAmfKnowsRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the DNN is one of a LADN"]], has := [([["presenceInLadn"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF enforces the service area of the LADN for the DNN with the slice"]], has := [([["perLadnDnnSnssaiInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF supports the change of path over non-3GPP access while two N2 connections are kept", "the SMF supports the change of path over non-3GPP access", "the UE supports the change of path over non-3GPP access"]], has := [([["n3gPathSwitchSupportInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the subscription of the UE asks for the same PCF for the DNN and the slice"]], has := [([["samePcfSelectionInd"]], ["true"]), ([["pcfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF and the UE support the replacement of slices", "the slice of the serving network has to be replaced"]], has := [([["altSnssai"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF and the UE support the replacement of slices", "the slice of the home network has to be replaced", "the PDU session is a roaming one"]], has := [([["altHplmnSnssai"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE is registered over both accesses"]], has := [([["additionalAnType"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["a trace has to be activated"]], has := [([["traceData"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF has the identifiers of the N3 terminations of the non-3GPP access"]], has := [([["wAgfInfo"], ["tngfInfo"], ["twifInfo"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UDM subscribed to the availability after a failure of a downlink data notification"]], has := [([["ddnFailureSubs", "ddnFailureSubsInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the UE supports user plane integrity protection in EPS", "the AMF supports the functions for user plane integrity protection in EPS"]], has := [([["upipSupported"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the subscription allows the management of local offloading", "the UE is in a service area of the management of local offloading"]], has := [([["localOffloadingMgtAllowedInd"]], ["true"])] }]
/-- The request to create an SM context has, each in its case: whether the UE is in the service area of the LADN; that the LADN is enforced for the DNN with the slice; the support of a change of path over non-3GPP access with two N2 connections, when the AMF, the SMF and the UE all have it; that the same PCF is needed, with the identity of the PCF that the AMF selected; the slice that replaces the one of the serving network, and the one that replaces that of the home network; the additional access type of a UE registered over both accesses; the trace data; the N3 terminations of a W-AGF, a TNGF or a TWIF; the subscription to failures of downlink data notifications; the support of user plane integrity protection in EPS; and that local offloading may be managed. -/
abbrev creationTellsWhatTheAmfKnows : Rule (AmfSent "creation tells what the amf knows") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x creationTellsWhatTheAmfKnowsRows).isEmpty
  demands x := (stepsOf x creationTellsWhatTheAmfKnowsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"presenceInLadn\":\"IN_AREA\"}", told := [("the DNN is one of a LADN", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the subscription allows the management of local offloading", true), ("the UE is in a service area of the management of local offloading", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationTellsWhatTheAmfKnows.watch : Watch creationTellsWhatTheAmfKnows where read := amfMessages "creation tells what the amf knows"

/-- What the request has on the optimisation for CIoT. -/
def creationTellsOfCiotRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the consumer checked that the SMF supports CIOT, and the H-SMF of a home-routed PDU session too", "the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"]], has := [([["cpCiotEnabled"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the PDU session may use only the Control Plane CIoT 5GS Optimisation"]], has := [([["cpOnlyInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the PDU session is a home-routed one", "delivery of the data through the NEF is selected for the PDU session"]], shows := [(["cpCiotEnabled"], "true")], has := [([["invokeNef"]], ["true"])] }]
/-- The request to create an SM context says that the Control Plane CIoT 5GS Optimisation is enabled for the PDU session, when the AMF checked that the SMF supports CIOT, and the H-SMF too for a home-routed PDU session; that the PDU session uses only this optimisation, when that is so; and that the NEF has to be invoked, when a home-routed PDU session has the optimisation enabled and its data are delivered through the NEF. -/
abbrev creationTellsOfCiot : Rule (AmfSent "creation tells of ciot") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x creationTellsOfCiotRows).isEmpty
  demands x := (stepsOf x creationTellsOfCiotRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"cpCiotEnabled\":true}", told := [("the consumer checked that the SMF supports CIOT, and the H-SMF of a home-routed PDU session too", true), ("the Control Plane CIoT 5GS Optimisation is enabled for the PDU session", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"cpCiotEnabled\":true}", told := [("the PDU session is a home-routed one", true), ("delivery of the data through the NEF is selected for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationTellsOfCiot.watch : Watch creationTellsOfCiot where read := amfMessages "creation tells of ciot"

/-- The options of the request, with their cases. -/
def creationMayContainMoreRows : List StepContent := [
  { ops := [.createContext], turn := .request, has := [([["serviceName"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["both the AMF and the SMF support remote provisioning in an onboarding network", "the AUSF gave the AMF the servers for remote provisioning over the user plane"]], has := [([["pvsInfo"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE is registered for onboarding in an SNPN"]], has := [([["onboardingInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["both the AMF and the SMF support SPAE", "the PCF for the UE has to be told of the events of the SM policy association of the PDU session"]], has := [([["smPolicyNotifyInd"]], ["true"]), ([["pcfUeCallbackInfo"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the AMF knows of a satellite backhaul towards the access network that serves the UE"]], has := [([["satelliteBackhaulCat"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE is registered for disaster roaming"]], has := [([["disasterRoamingInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["session breakout of a home-routed PDU session in the visited network is allowed"]], has := [([["hrsboAllowedInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the SMF supports PSER", "the AMF has found that the establishment has to be rejected"]], has := [([["estabRejectionInd"]], ["true"]), ([["estabRejectionCause"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the slice is part of the partially allowed NSSAI"], ["the support of the slice is restricted to an area of its own"]], has := [([["sliceAreaRestrictInd"]], ["true"])] }]
/-- The request to create an SM context may also have, each in its case: the name of the AMF service for the notifications; the servers for remote provisioning; the indication of onboarding; the indication that the PCF for the UE wants the events of SM policy associations, with its callback information; the category of the satellite backhaul; that the UE is registered for disaster roaming; that session breakout is allowed; that the establishment has to be rejected, with the cause; and that the slice is restricted to an area. -/
abbrev creationMayContainMore : Rule (AmfSent "creation may contain more") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x creationMayContainMoreRows).isEmpty
  demands x := (stepsOf x creationMayContainMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"serviceName\":\"nnrf-nfm\"}" }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the slice is part of the partially allowed NSSAI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationMayContainMore.watch : Watch creationMayContainMore where read := amfMessages "creation may contain more"

/-- What the request does not have without its case. -/
def creationOptionsNeedTheirCaseRows : List StepContent := [
  { ops := [.createContext], turn := .request, fails := ["both the AMF and the SMF support remote provisioning in an onboarding network"], has := [([["pvsInfo"]], [])] },
  { ops := [.createContext], turn := .request, fails := ["the AUSF gave the AMF the servers for remote provisioning over the user plane"], has := [([["pvsInfo"]], [])] },
  { ops := [.createContext], turn := .request, fails := ["the UE is registered for onboarding in an SNPN"], has := [([["onboardingInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["both the AMF and the SMF support SPAE"], has := [([["smPolicyNotifyInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["the PCF for the UE has to be told of the events of the SM policy association of the PDU session"], has := [([["smPolicyNotifyInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["the AMF knows of a satellite backhaul towards the access network that serves the UE"], has := [([["satelliteBackhaulCat"]], [])] },
  { ops := [.createContext], turn := .request, fails := ["the UE is registered for disaster roaming"], has := [([["disasterRoamingInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["session breakout of a home-routed PDU session in the visited network is allowed"], has := [([["hrsboAllowedInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["the SMF supports PSER"], has := [([["estabRejectionInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["the AMF has found that the establishment has to be rejected"], has := [([["estabRejectionInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, fails := ["the slice is part of the partially allowed NSSAI", "the support of the slice is restricted to an area of its own"], has := [([["sliceAreaRestrictInd"]], ["true"])] }]
/-- Each of these indications of a request to create an SM context belongs to its case, and is not given without it: the servers for remote provisioning, the onboarding, the events for the PCF for the UE, the satellite backhaul, the disaster roaming, the permission of session breakout, the rejection of the establishment, and the restriction of the slice to an area. -/
abbrev creationOptionsNeedTheirCase : Rule (AmfSent "creation options need their case") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x creationOptionsNeedTheirCaseRows).isEmpty
  demands x := (stepsOf x creationOptionsNeedTheirCaseRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("both the AMF and the SMF support remote provisioning in an onboarding network", false)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"sliceAreaRestrictInd\":true}", told := [("the slice is part of the partially allowed NSSAI", false), ("the support of the slice is restricted to an area of its own", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationOptionsNeedTheirCase.watch : Watch creationOptionsNeedTheirCase where read := amfMessages "creation options need their case"

/-! ## The anchor SMF of a new PDU session -/

/-- The URI of the anchor SMF. -/
def establishmentNamesTheAnchorRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session is a home-routed one"]], has := [([["hSmfUri"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session has an I-SMF"]], has := [([["smfUri"]], [])] }]
/-- In an establishment that the UE asks for, the AMF gives the V-SMF of a home-routed PDU session the URI of the service of the H-SMF in `hSmfUri`, and the I-SMF of a PDU session with an I-SMF that of the SMF in `smfUri`. -/
abbrev establishmentNamesTheAnchor : Rule (AmfSent "establishment names the anchor") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x establishmentNamesTheAnchorRows).isEmpty
  demands x := (stepsOf x establishmentNamesTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"hSmfUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of the PDU session", true), ("the PDU session is a home-routed one", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of the PDU session", true), ("the PDU session has an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentNamesTheAnchor.watch : Watch establishmentNamesTheAnchor where read := amfMessages "establishment names the anchor"

/-- The options on the anchor SMF. -/
def establishmentMayNameMoreAnchorsRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session is a home-routed one"]], has := [([["hSmfUri"]], []), ([["hSmfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session is a home-routed one"]], has := [([["additionalHsmfUri"]], []), ([["additionalHsmfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session has an I-SMF"]], has := [([["smfUri"]], []), ([["smfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the PDU session has an I-SMF"]], has := [([["additionalSmfUri"]], []), ([["additionalSmfId"]], [])] }]
/-- In such an establishment the AMF may give the identity of this anchor SMF as well, and the URIs and the identities of additional ones. -/
abbrev establishmentMayNameMoreAnchors : Rule (AmfSent "establishment may name more anchors") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x establishmentMayNameMoreAnchorsRows).isEmpty
  demands x := (stepsOf x establishmentMayNameMoreAnchorsRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"hSmfUri\":\"http://smf2.example.com/x/7\",\"hSmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\"}", told := [("the UE asks for the establishment of the PDU session", true), ("the PDU session is a home-routed one", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of the PDU session", true), ("the PDU session has an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentMayNameMoreAnchors.watch : Watch establishmentMayNameMoreAnchors where read := amfMessages "establishment may name more anchors"

/-- Where the PDU session is created. -/
def anchorIsTriedAtItsUriDuties : List StepDuty := [
  { deed := "tries to create the PDU session at hSmfUri", cases := [["the UE asks for the establishment of the PDU session", "the PDU session is a home-routed one", "it is the V-SMF"]] },
  { deed := "tries to create the PDU session at smfUri", cases := [["the UE asks for the establishment of the PDU session", "it is the I-SMF"]] }]
/-- In such an establishment the V-SMF tries to create the PDU session at the URI in `hSmfUri`, and the I-SMF at the one in `smfUri`. -/
abbrev anchorIsTriedAtItsUri : Rule (AmfDeed "anchor is tried at its uri") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorIsTriedAtItsUriDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tries to create the PDU session at hSmfUri", told := [("the UE asks for the establishment of the PDU session", true), ("the PDU session is a home-routed one", true), ("it is the V-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "tries to create the PDU session at smfUri", told := [("the UE asks for the establishment of the PDU session", true), ("it is the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorIsTriedAtItsUri.watch : Watch anchorIsTriedAtItsUri where read := amfDeeds "anchor is tried at its uri"

/-- What may be tried next. -/
def otherWaysToTheAnchorMayBeTriedDuties : List StepDuty := [
  { deed := "tries the URI of the anchor SMF by another path", cases := [["the UE asks for the establishment of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "no response came from the anchor SMF, because the communication with it failed", "the policy of the operator lets it try another path"]] },
  { deed := "tries to create the PDU session at an additional anchor SMF", cases := [["the UE asks for the establishment of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "no response came from the anchor SMF, because the communication with it failed", "additional anchor SMFs were given"], ["the UE asks for the establishment of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "the anchor SMF could not create the PDU session because of a failure of the server", "additional anchor SMFs were given"]] }]
/-- When a failure of the communication leaves the V-SMF or the I-SMF without a response of the anchor SMF, it may try the same URI by another path, as the policy of the operator says, or an additional anchor SMF, if it was given one. It may also try an additional one when the anchor SMF could not create the PDU session because of a failure of the server. -/
abbrev otherWaysToTheAnchorMayBeTried : Rule (AmfDeed "other ways to the anchor may be tried") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x otherWaysToTheAnchorMayBeTriedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tries the URI of the anchor SMF by another path", told := [("the UE asks for the establishment of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("no response came from the anchor SMF, because the communication with it failed", true), ("the policy of the operator lets it try another path", true)], done := true }
  broken := { nfType := "SMF", deed := "tries to create the PDU session at an additional anchor SMF", told := [("the UE asks for the establishment of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("no response came from the anchor SMF, because the communication with it failed", true), ("additional anchor SMFs were given", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherWaysToTheAnchorMayBeTried.watch : Watch otherWaysToTheAnchorMayBeTried where read := amfDeeds "other ways to the anchor may be tried"

/-- What is not tried. -/
def otherAnchorNeedsAReasonDuties : List StepDuty := [
  { deed := "tries to create the PDU session at an additional anchor SMF", cases := [["the UE asks for the establishment of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "additional anchor SMFs were given"]], fails := ["no response came from the anchor SMF, because the communication with it failed", "the anchor SMF could not create the PDU session because of a failure of the server"] },
  { deed := "tries the URI of the anchor SMF by another path", cases := [["the UE asks for the establishment of the PDU session", "it is the V-SMF or the I-SMF of the PDU session", "no response came from the anchor SMF, because the communication with it failed"]], fails := ["the policy of the operator lets it try another path"] }]
/-- The V-SMF or the I-SMF does not turn to an additional anchor SMF while neither a failure of the communication nor a failure of the server keeps the one that it was given first from creating the PDU session, and does not take another path against the policy of the operator. -/
abbrev otherAnchorNeedsAReason : Rule (AmfDeed "other anchor needs a reason") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x otherAnchorNeedsAReasonDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "tries to create the PDU session at an additional anchor SMF", told := [("the UE asks for the establishment of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("additional anchor SMFs were given", true), ("no response came from the anchor SMF, because the communication with it failed", false), ("the anchor SMF could not create the PDU session because of a failure of the server", false)], done := false }
  broken := { nfType := "SMF", deed := "tries the URI of the anchor SMF by another path", told := [("the UE asks for the establishment of the PDU session", true), ("it is the V-SMF or the I-SMF of the PDU session", true), ("no response came from the anchor SMF, because the communication with it failed", true), ("the policy of the operator lets it try another path", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAnchorNeedsAReason.watch : Watch otherAnchorNeedsAReason where read := amfDeeds "other anchor needs a reason"

/-- What the AMF may do with one more PDU session. -/
def thirdNarrowbandSessionMayGoOnDuties : List StepDuty := [
  { deed := "goes on with the establishment, with cpCiotEnabled or cpOnlyInd at true", cases := [["the UE asks for the establishment of the PDU session", "the RAT type is NB-IoT", "the UE already has two PDU sessions with active user plane resources"]] }]
/-- When the RAT type is NB-IoT and the UE already has two PDU sessions with active user plane resources, the AMF may still go on with the establishment, and then tells the SMF that the PDU session uses the Control Plane CIoT 5GS Optimisation with `cpCiotEnabled` or `cpOnlyInd`. -/
abbrev thirdNarrowbandSessionMayGoOn : Rule (AmfDeed "third narrowband session may go on") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x thirdNarrowbandSessionMayGoOnDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "goes on with the establishment, with cpCiotEnabled or cpOnlyInd at true", told := [("the UE asks for the establishment of the PDU session", true), ("the RAT type is NB-IoT", true), ("the UE already has two PDU sessions with active user plane resources", true)], done := true }
  broken := { nfType := "AMF", deed := "goes on with the establishment, with cpCiotEnabled or cpOnlyInd at true", told := [("the UE asks for the establishment of the PDU session", true), ("the RAT type is NB-IoT", true), ("the UE already has two PDU sessions with active user plane resources", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thirdNarrowbandSessionMayGoOn.watch : Watch thirdNarrowbandSessionMayGoOn where read := amfDeeds "third narrowband session may go on"

/-- What the request has in this case. -/
def thirdNarrowbandSessionIsForTheControlPlaneRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the UE asks for the establishment of the PDU session", "the RAT type is NB-IoT", "the UE already has two PDU sessions with active user plane resources"]], has := [([["cpCiotEnabled"], ["cpOnlyInd"]], ["true"])] }]
/-- A request to create an SM context in this case has `cpCiotEnabled` or `cpOnlyInd` at true. -/
abbrev thirdNarrowbandSessionIsForTheControlPlane : Rule (AmfSent "third narrowband session is for the control plane") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x thirdNarrowbandSessionIsForTheControlPlaneRows).isEmpty
  demands x := (stepsOf x thirdNarrowbandSessionIsForTheControlPlaneRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"cpCiotEnabled\":true}", told := [("the UE asks for the establishment of the PDU session", true), ("the RAT type is NB-IoT", true), ("the UE already has two PDU sessions with active user plane resources", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of the PDU session", true), ("the RAT type is NB-IoT", true), ("the UE already has two PDU sessions with active user plane resources", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def thirdNarrowbandSessionIsForTheControlPlane.watch : Watch thirdNarrowbandSessionIsForTheControlPlane where read := amfMessages "third narrowband session is for the control plane"

/-! ## The answer to a creation -/

/-- The code of the success in each case. -/
def createdContextHasItsCodeCodes : List StepAnswer := [
  { ops := [.createContext], codes := [201] }]
/-- A request to create an SM context that succeeds is answered with 201, in all the procedures; also when it is for an existing PDU session, whose context is then only updated. -/
abbrev createdContextHasItsCode : Rule (AmfSent "created context has its code") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x createdContextHasItsCodeCodes).isEmpty
  demands x := (codesFor x createdContextHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .createContext 201 "{\"hSmfUri\":\"http://smf2.example.com/x/7\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) }
  broken := { sent := sessionAnswer .createContext 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdContextHasItsCode.watch : Watch createdContextHasItsCode where read := amfMessages "created context has its code"

/-- What the answer has. -/
def createdContextHasItsLocationRows : List StepContent := [
  { ops := [.createContext], turn := .code 201, has := [([["(header)", "location"]], [])] }]
/-- The answer to a successful creation of an SM context has a Location header, with the URI of the context in the SMF. -/
abbrev createdContextHasItsLocation : Rule (AmfSent "created context has its location") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x createdContextHasItsLocationRows).isEmpty
  demands x := (stepsOf x createdContextHasItsLocationRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 201 "{\"hSmfUri\":\"http://smf2.example.com/x/7\"}" (headers := [("location", "http://smf2.example.com/x/7")]) }
  broken := { sent := sessionAnswer .createContext 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdContextHasItsLocation.watch : Watch createdContextHasItsLocation where read := amfMessages "created context has its location"

/-- This answer has a body that describes the SM context, a SmContextCreatedData object. -/
abbrev createdContextIsDescribed : Rule (AmfSent "created context is described") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 201 && answersTo x [.createContext]
  demands x := sessionBook.fitsType "SmContextCreatedData" x.json
  respected := { sent := sessionAnswer .createContext 201 "{\"hoState\":\"PREPARING\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) }
  broken := { sent := sessionAnswer .createContext 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdContextIsDescribed.watch : Watch createdContextIsDescribed where read := amfMessages "created context is described"

/-- What may differ. -/
def createdUriMayHaveAnotherRootDuties : List StepDuty := [
  { deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", cases := [["it creates an SM context"]] }]
/-- In the URI of the created context, the authority and the part of the root that is particular to the deployment may be others than in the URI of the request. -/
abbrev createdUriMayHaveAnotherRoot : Rule (AmfDeed "created uri may have another root") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x createdUriMayHaveAnotherRootDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", told := [("it creates an SM context", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", told := [("it creates an SM context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdUriMayHaveAnotherRoot.watch : Watch createdUriMayHaveAnotherRoot where read := amfDeeds "created uri may have another root"

/-- The GPSI in the answer. -/
def knownGpsiIsInTheAnswerRows : List StepContent := [
  { ops := [.createContext], turn := .success, cases := [["the request has no GPSI", "the SMF knows a GPSI of the PDU session"], ["the request has no GPSI", "the PDU session is a home-routed one", "the H-SMF gave a GPSI"]], has := [([["gpsi"]], [])] }]
/-- When the request had no GPSI and the SMF knows one for the PDU session, or got one from the H-SMF of a home-routed PDU session, the answer has it. -/
abbrev knownGpsiIsInTheAnswer : Rule (AmfSent "known gpsi is in the answer") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x knownGpsiIsInTheAnswerRows).isEmpty
  demands x := (stepsOf x knownGpsiIsInTheAnswerRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 201 "{\"gpsi\":\"msisdn-12345678\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("the request has no GPSI", true), ("the SMF knows a GPSI of the PDU session", true)] }
  broken := { sent := sessionAnswer .createContext 201 "" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("the request has no GPSI", true), ("the SMF knows a GPSI of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownGpsiIsInTheAnswer.watch : Watch knownGpsiIsInTheAnswer where read := amfMessages "known gpsi is in the answer"

/-- What the SMF does with this request type. -/
def existingSessionKeepsItsContextDuties : List StepDuty := [
  { deed := "identifies the existing PDU session by the PDU session identity of the request", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] },
  { deed := "updates the existing SM context", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] },
  { deed := "answers 201 with the representation of the updated SM context", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] }]
/-- For a request type that refers to an existing PDU session, for emergency or not, the SMF finds this PDU session by its identity, updates its SM context, and gives the updated context in its answer 201. -/
abbrev existingSessionKeepsItsContext : Rule (AmfDeed "existing session keeps its context") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x existingSessionKeepsItsContextDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "identifies the existing PDU session by the PDU session identity of the request", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := true }
  broken := { nfType := "SMF", deed := "answers 201 with the representation of the updated SM context", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingSessionKeepsItsContext.watch : Watch existingSessionKeepsItsContext where read := amfDeeds "existing session keeps its context"

/-- What the SMF does not do. -/
def existingSessionGetsNoNewContextDuties : List StepDuty := [
  { deed := "creates a new SM context", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] },
  { deed := "keeps more than one individual SM context for a PDU session", cases := [[]] }]
/-- For such a request the SMF creates no new SM context; and a PDU session never has more than one individual SM context. -/
abbrev existingSessionGetsNoNewContext : Rule (AmfDeed "existing session gets no new context") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x existingSessionGetsNoNewContextDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "creates a new SM context", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  broken := { nfType := "SMF", deed := "keeps more than one individual SM context for a PDU session", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingSessionGetsNoNewContext.watch : Watch existingSessionGetsNoNewContext where read := amfDeeds "existing session gets no new context"

/-- When two contexts collide. -/
def collisionIsSeenDuties : List StepDuty := [
  { deed := "takes the request as colliding with the existing SM context", cases := [["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for a PDU session that is not for emergency", "an SM context exists with the same SUPI and the same PDU session identity"], ["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for an emergency PDU session", "an SM context for an emergency PDU session exists with the same SUPI"], ["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "an SM context for an emergency PDU session exists with the same PEI"], ["the request has neither a request type nor maRequestInd", "the request is for a PDU session that is not for emergency", "an SM context exists with the same SUPI and the same PDU session identity"], ["the request has neither a request type nor maRequestInd", "the request is for an emergency PDU session", "an SM context for an emergency PDU session exists with the same SUPI"], ["the request has neither a request type nor maRequestInd", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "an SM context for an emergency PDU session exists with the same PEI"], ["the request has maRequestInd, and its access type is that of the existing SM context", "the request is for a PDU session that is not for emergency", "an SM context exists with the same SUPI and the same PDU session identity"], ["the request has maRequestInd, and its access type is that of the existing SM context", "the request is for an emergency PDU session", "an SM context for an emergency PDU session exists with the same SUPI"], ["the request has maRequestInd, and its access type is that of the existing SM context", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "an SM context for an emergency PDU session exists with the same PEI"]] }]
/-- The SMF takes a request to create an SM context as one that collides with an existing one when it asks for a new PDU session and meets such a context. It asks for a new one with a request type for an initial request, with neither a request type nor `maRequestInd`, or with `maRequestInd` for the access type of the existing context. It meets a context with the same SUPI and the same PDU session identity; or, for an emergency PDU session, a context for emergency with the same SUPI, or with the same PEI for a UE in emergency registration without a UICC or an authenticated SUPI. -/
abbrev collisionIsSeen : Rule (AmfDeed "collision is seen") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collisionIsSeenDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the request as colliding with the existing SM context", told := [("the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", true), ("the request is for a PDU session that is not for emergency", true), ("an SM context exists with the same SUPI and the same PDU session identity", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the request as colliding with the existing SM context", told := [("the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", true), ("the request is for a PDU session that is not for emergency", true), ("an SM context exists with the same SUPI and the same PDU session identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collisionIsSeen.watch : Watch collisionIsSeen where read := amfDeeds "collision is seen"

/-- When two contexts do not collide. -/
def collisionIsNotSeenElsewhereDuties : List StepDuty := [
  { deed := "takes the request as colliding with the existing SM context", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"], ["the request has maRequestInd, and its access type is not that of the existing SM context"]] },
  { deed := "takes the request as colliding with the existing SM context", cases := [["the request is for a PDU session that is not for emergency"]], fails := ["an SM context exists with the same SUPI and the same PDU session identity"] },
  { deed := "takes the request as colliding with the existing SM context", cases := [["the request is for an emergency PDU session"]], fails := ["an SM context for an emergency PDU session exists with the same SUPI", "an SM context for an emergency PDU session exists with the same PEI"] }]
/-- The SMF does not take a request as colliding when its request type refers to an existing PDU session, when it asks for a multi-access PDU session over another access than that of the existing context, or when no context has the identities in question. -/
abbrev collisionIsNotSeenElsewhere : Rule (AmfDeed "collision is not seen elsewhere") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collisionIsNotSeenElsewhereDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "takes the request as colliding with the existing SM context", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  broken := { nfType := "SMF", deed := "takes the request as colliding with the existing SM context", told := [("the request is for an emergency PDU session", true), ("an SM context for an emergency PDU session exists with the same SUPI", false), ("an SM context for an emergency PDU session exists with the same PEI", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collisionIsNotSeenElsewhere.watch : Watch collisionIsNotSeenElsewhere where read := amfDeeds "collision is not seen elsewhere"

/-- What the SMF does with a collision. -/
def collidingRequestIsANewOneDuties : List StepDuty := [
  { deed := "treats the request as a request for a new SM context", cases := [["the request collides with an existing SM context"]] },
  { deed := "notifies the release of the existing SM context to its smContextStatusUri", cases := [["the request collides with an existing SM context", "the smContextStatusUri of the request is not the one of the existing SM context"]] }]
/-- The SMF treats a colliding request as one for a new SM context. When the URI for the status of the existing context is not the one of the request, it also notifies the release of the existing context to the URI of the existing one. -/
abbrev collidingRequestIsANewOne : Rule (AmfDeed "colliding request is a new one") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collidingRequestIsANewOneDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "treats the request as a request for a new SM context", told := [("the request collides with an existing SM context", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the release of the existing SM context to its smContextStatusUri", told := [("the request collides with an existing SM context", true), ("the smContextStatusUri of the request is not the one of the existing SM context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidingRequestIsANewOne.watch : Watch collidingRequestIsANewOne where read := amfDeeds "colliding request is a new one"

/-- What should happen to the existing context. -/
def collidedContextShouldGoDuties : List StepDuty := [
  { deed := "deletes the existing SM context locally before it creates the new one", cases := [["the request collides with an existing SM context"]] },
  { deed := "deletes the resources of the existing SM context in the UPF, the PCF, the CHF and the UDM before it creates the new one", cases := [["the request collides with an existing SM context"]] },
  { deed := "asks the access network to release the resources of the existing PDU session", cases := [["the request collides with an existing SM context", "the user plane connection of the existing PDU session is active"]] },
  { deed := "releases the existing PDU session in the H-SMF with the operation Release", cases := [["the request collides with an existing SM context", "the PDU session is a home-routed one", "it is the V-SMF", "the URI of the H-SMF in the request is not the one of the existing PDU session"]] },
  { deed := "releases the existing PDU session in the SMF with the operation Release", cases := [["the request collides with an existing SM context", "it is the I-SMF", "the URI of the SMF in the request is not the one of the existing PDU session"]] }]
/-- Before it creates the new context, the SMF should delete the colliding one by itself, with its resources in the UPF, the PCF, the CHF and the UDM, and ask the access network to release the resources of an active user plane connection. The V-SMF or the I-SMF should also release the existing PDU session in the H-SMF or in the SMF, when the request names another one. -/
abbrev collidedContextShouldGo : Rule (AmfDeed "collided context should go") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collidedContextShouldGoDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "deletes the existing SM context locally before it creates the new one", told := [("the request collides with an existing SM context", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the existing PDU session in the SMF with the operation Release", told := [("the request collides with an existing SM context", true), ("it is the I-SMF", true), ("the URI of the SMF in the request is not the one of the existing PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidedContextShouldGo.watch : Watch collidedContextShouldGo where read := amfDeeds "collided context should go"

/-- What follows from the request. -/
def creationIsFollowedByItsActsDuties : List StepDuty := [
  { deed := "identifies the existing PDU session to release by the old PDU session identity", cases := [["the request type is INITIAL_REQUEST", "the request has an old PDU session identity"]] },
  { deed := "gives the callback information of the PCF for the UE to the PCF for SM policy in the establishment of the SM policy association", cases := [["smPolicyNotifyInd was received with true, with the callback information of the PCF for the UE", "an SM policy association has to be established for the PDU session"]] },
  { deed := "subscribes at the AMF to the presence of the UE in the area of interest that the slice defines", cases := [["sliceAreaRestrictInd was received with true"]], fails := ["this presence is already subscribed to"] },
  { deed := "takes the UE to be outside of the service area of the LADN", cases := [["the request does not say whether the UE is in the service area of the LADN", "the SMF finds that the DNN is one of a LADN"]] }]
/-- The SMF also does this after a request to create an SM context: for an initial request with an old PDU session identity, it finds by this identity the existing PDU session to release, to which the new one relates; with the indication for the PCF for the UE, it gives the callback information of this PCF to the PCF for SM policy when it establishes the SM policy association; with a slice restricted to an area, it subscribes at the AMF to the presence of the UE in the area of interest of the slice, unless it has done so; and it takes the UE to be outside of the service area of a LADN when the request does not say where it is. -/
abbrev creationIsFollowedByItsActs : Rule (AmfDeed "creation is followed by its acts") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x creationIsFollowedByItsActsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "identifies the existing PDU session to release by the old PDU session identity", told := [("the request type is INITIAL_REQUEST", true), ("the request has an old PDU session identity", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the UE to be outside of the service area of the LADN", told := [("the request does not say whether the UE is in the service area of the LADN", true), ("the SMF finds that the DNN is one of a LADN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationIsFollowedByItsActs.watch : Watch creationIsFollowedByItsActs where read := amfDeeds "creation is followed by its acts"

/-! ## Refused creations -/

/-- A request to create an SM context that fails or is redirected is answered with a status code that table 6.1.3.2.3.1-3 lists, or with an error code that 29.500 makes mandatory for POST, in all the procedures. -/
abbrev creationFailureHasAListedCode : Rule (AmfSent "creation failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.createContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationFailureHasAListedCode.watch : Watch creationFailureHasAListedCode where read := amfMessages "creation failure has a listed code"

/-- An error 4xx or 5xx to such a request is explained in a SmContextCreateError, whose `error` has one of the application errors of this table as its cause. -/
abbrev creationFailureIsExplained : Rule (AmfSent "creation failure is explained") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.createContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationFailureIsExplained.watch : Watch creationFailureIsExplained where read := amfMessages "creation failure is explained"

/-- What the refusal has for the UE. -/
def refusedCreationAnswersTheUeRows : List StepContent := [
  { ops := [.createContext], turn := .error, fails := ["the error keeps the SMF from making an answer to the UE"], asks := [(["n1SmMsg"], "")], has := [([["n1SmMsg"]], [])] }]
/-- The refusal of a request that had N1 SM information for the UE has the N1 SM information that rejects the PDU session, unless the error keeps the SMF from making an answer to the UE. -/
abbrev refusedCreationAnswersTheUe : Rule (AmfSent "refused creation answers the ue") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩,
    ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedCreationAnswersTheUeRows).isEmpty
  demands x := (stepsOf x refusedCreationAnswersTheUeRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"},\"n1SmMsg\":{\"contentId\":\"x\"}}" (headers := [("content-type", "application/json")]) (asked := "{\"n1SmMsg\":{\"contentId\":\"x\"}}"), told := [("the error keeps the SMF from making an answer to the UE", false)] }
  broken := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) (asked := "{\"n1SmMsg\":{\"contentId\":\"x\"}}"), told := [("the error keeps the SMF from making an answer to the UE", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedCreationAnswersTheUe.watch : Watch refusedCreationAnswersTheUe where read := amfMessages "refused creation answers the ue"

/-- The refusals, each with its case. -/
def creationIsRefusedForItsReasonCases : List StepRefusal := [
  { ops := [.createContext], cases := [["the UE is outside of the service area of the LADN"]], code := 403, causes := ["OUT_OF_LADN_SERVICE_AREA"] },
  { ops := [.createContext], cases := [["the UE asks for the establishment of the PDU session", "the PCF reported that the maximum bit rate of the slice is exceeded"]], code := 403, causes := ["EXCEEDED_SLICE_DATA_RATE"] },
  { ops := [.createContext], cases := [["the UE asks for the establishment of the PDU session", "the PCF reported that the UE exceeds its maximum bit rate for the slice"]], code := 403, causes := ["EXCEEDED_UE_SLICE_DATA_RATE"] },
  { ops := [.createContext], cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the PDU session does not keep its continuity from EPS to 5GS"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the PDU session does not keep its continuity from EPS to 5GS"]], code := 403, causes := ["NO_EPS_5GS_CONTINUITY"] },
  { ops := [.createContext], cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the UE reported in epsBearerCtxStatus that the default EPS bearer of the PDU session is inactive, in a mobility from EPS"]], code := 403, causes := ["DEFAULT_EPS_BEARER_INACTIVE"] }]
/-- The SMF refuses these requests to create an SM context, each with its application error: from a UE outside of the service area of the LADN; in an establishment, when the PCF reports that the maximum bit rate of the slice, or that of the UE in the slice, is exceeded; in a move from EPS, when the PDU session cannot keep its continuity, or, in idle mode, when the UE reports the default EPS bearer as inactive. -/
abbrev creationIsRefusedForItsReason : Rule (AmfSent "creation is refused for its reason") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩, ⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x creationIsRefusedForItsReasonCases).isEmpty
  demands x := (refusalsFor x creationIsRefusedForItsReasonCases).any (refusesSo x)
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"OUT_OF_LADN_SERVICE_AREA\"}}" (headers := [("content-type", "application/json")]), told := [("the UE is outside of the service area of the LADN", true)] }
  broken := { sent := sessionAnswer .createContext 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the UE reported in epsBearerCtxStatus that the default EPS bearer of the PDU session is inactive, in a mobility from EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationIsRefusedForItsReason.watch : Watch creationIsRefusedForItsReason where read := amfMessages "creation is refused for its reason"

/-- In an establishment that the UE asks for, an SMF that supports PSER refuses at once a request in which the AMF says that the establishment has to be rejected. -/
abbrev rejectionOfTheAmfIsCarriedOut : Rule (AmfSent "rejection of the amf is carried out") where
  sources := [⟨"29.502", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.is "the UE asks for the establishment of the PDU session" && x.is "the SMF supports PSER" && answersTo x [.createContext] && x.asked (["estabRejectionInd"], "true")
  demands x := 400 ≤ x.status
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := asJson) (asked := "{\"estabRejectionInd\":true}"), told := [("the UE asks for the establishment of the PDU session", true), ("the SMF supports PSER", true)] }
  broken := { sent := sessionAnswer .createContext 201 "{}" (asked := "{\"estabRejectionInd\":true}"), told := [("the UE asks for the establishment of the PDU session", true), ("the SMF supports PSER", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionOfTheAmfIsCarriedOut.watch : Watch rejectionOfTheAmfIsCarriedOut where read := amfMessages "rejection of the amf is carried out"

/-! ## Moves from EPS -/

/-- What a move from EPS adds to the request. -/
def moveFromEpsGivesTheConnectionRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["ueEpsPdnConnection"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the UE asks to activate PDU sessions again"]], has := [([["pduSessionsActivateList"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the UE gave the status of its EPS bearer contexts in the registration request"]], has := [([["epsBearerCtxStatus"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the MME said in its context response that downlink data wait"]], has := [([["dlDataWaitingInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["hoState"]], ["PREPARING"]), ([["targetId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "direct forwarding of the downlink data applies"]], has := [([["directForwardingFlag"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "indirect forwarding of the downlink data applies"]], has := [([["indirectForwardingFlag"]], ["true"])] }]
/-- In a move from EPS over N26, the request for each PDN connection has the PDN connection of the UE with its EPS bearer contexts. In idle mode it also has the PDU sessions to activate again, the status of the EPS bearer contexts when the UE gave it in its registration request, and the indication that downlink data wait in EPS when the MME gave it. For the preparation of a handover it also has the handover state PREPARING, whether the downlink data are forwarded directly or indirectly, and the target of the handover. -/
abbrev moveFromEpsGivesTheConnection : Rule (AmfSent "move from eps gives the connection") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x moveFromEpsGivesTheConnectionRows).isEmpty
  demands x := (stepsOf x moveFromEpsGivesTheConnectionRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"ueEpsPdnConnection\":\"x\"}", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true), ("indirect forwarding of the downlink data applies", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveFromEpsGivesTheConnection.watch : Watch moveFromEpsGivesTheConnection where read := amfMessages "move from eps gives the connection"

/-- What the AMF does for all of them. -/
def moveFromEpsAsksForEachConnectionDuties : List StepDuty := [
  { deed := "sends a request to create an SM context for each PDN connection of the UE to its SMF", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"]] },
  { deed := "lists the identities of all the PDU sessions to activate again in pduSessionsActivateList", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the UE asks to activate PDU sessions again"]] }]
/-- In a move from EPS in idle mode over N26, the AMF sends a request to the SMF with PGW-C of each PDN connection of the UE, and lists all the PDU sessions that are to be activated again. -/
abbrev moveFromEpsAsksForEachConnection : Rule (AmfDeed "move from eps asks for each connection") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x moveFromEpsAsksForEachConnectionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a request to create an SM context for each PDN connection of the UE to its SMF", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true)], done := true }
  broken := { nfType := "AMF", deed := "lists the identities of all the PDU sessions to activate again in pduSessionsActivateList", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the UE asks to activate PDU sessions again", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveFromEpsAsksForEachConnection.watch : Watch moveFromEpsAsksForEachConnection where read := amfDeeds "move from eps asks for each connection"

/-- What the answer has after a move from EPS. -/
def movedSessionIsDescribedRows : List StepContent := [
  { ops := [.createContext], turn := .code 201, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["pduSessionId"]], []), ([["sNssai"]], []), ([["allocatedEbiList"]], [])] },
  { ops := [.createContext], turn := .code 201, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the PDU session is among those to activate again"], ["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "downlink data that wait in EPS have to be forwarded to the UE"]], has := [([["upCnxState"]], ["ACTIVATING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] },
  { ops := [.createContext], turn := .code 201, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["hoState"]], ["PREPARING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] }]
/-- When the SMF can move the PDN connection to 5GS, its answer 201 has the identity of the PDU session, its slice and the EPS bearer identities allocated to it. In idle mode, when the PDU session is among those to activate again or downlink data wait in EPS, it also has the state ACTIVATING and N2 SM information that asks the access network for resources. In the preparation of a handover it always has the handover state PREPARING and this N2 SM information. -/
abbrev movedSessionIsDescribed : Rule (AmfSent "moved session is described") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x movedSessionIsDescribedRows).isEmpty
  demands x := (stepsOf x movedSessionIsDescribedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 201 "{\"pduSessionId\":1,\"sNssai\":{\"sst\":1},\"allocatedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}]}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true)] }
  broken := { sent := sessionAnswer .createContext 201 "" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedSessionIsDescribed.watch : Watch movedSessionIsDescribed where read := amfMessages "moved session is described"

/-- What the SMF does in a move from EPS. -/
def movedSessionIsAcceptedDuties : List StepDuty := [
  { deed := "answers 201 to the request to create the SM context", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the PDU session of the EPS bearer contexts is found", "the PDN connection can be moved to 5GS", "the default EPS bearer of the PDU session is not reported as inactive"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the PDU session of the EPS bearer contexts is found", "the PDN connection can be moved to 5GS"]] },
  { deed := "invokes the operation Create at the anchor SMF before it looks for the PDU session", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "it is the V-SMF or the I-SMF of the PDU session"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the PDU session is a home-routed one", "it is the V-SMF or the I-SMF of the PDU session"]] },
  { deed := "gives the slice of the home network as the slice of the PDU session", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the PDU session is a home-routed one"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the PDU session is a home-routed one"]] },
  { deed := "gives the identity of the PDU session that belongs to the default EPS bearer of the PDN connection", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]] },
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the state of the user plane connection becomes ACTIVATING"]] },
  { deed := "says in the N2 SM information that a direct forwarding path is available", cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the request said that the downlink data are forwarded directly"]] },
  { deed := "checks whether the UE deleted EPS bearers of the PDU session without the knowledge of EPS", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "epsBearerCtxStatus was received"]] },
  { deed := "releases the EPS bearers that the UE deleted, with their QoS rules and the parameters of their QoS flows, locally", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "epsBearerCtxStatus was received", "the UE deleted EPS bearers of the PDU session without the knowledge of EPS"]] }]
/-- The SMF answers such a request with 201 when it finds the PDU session by the EPS bearer contexts, after a creation in the H-SMF or the SMF where there is one, and can move the PDN connection, and, in idle mode, when the UE did not report the default EPS bearer as inactive. In a home-routed roaming it gives the slice of the home network. Its N2 SM information has the address and the tunnel endpoint of the UPF for uplink data, and, in the preparation of a handover with direct forwarding, that a direct path is there. It gives the identity of the PDU session that belongs to the default EPS bearer, and releases by itself the EPS bearers that the UE deleted without the knowledge of EPS, with their QoS rules and the parameters of their QoS flows. -/
abbrev movedSessionIsAccepted : Rule (AmfDeed "moved session is accepted") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x movedSessionIsAcceptedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "answers 201 to the request to create the SM context", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the PDU session of the EPS bearer contexts is found", true), ("the PDN connection can be moved to 5GS", true), ("the default EPS bearer of the PDU session is not reported as inactive", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the EPS bearers that the UE deleted, with their QoS rules and the parameters of their QoS flows, locally", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("epsBearerCtxStatus was received", true), ("the UE deleted EPS bearers of the PDU session without the knowledge of EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedSessionIsAccepted.watch : Watch movedSessionIsAccepted where read := amfDeeds "moved session is accepted"

/-- When the connection is not moved. -/
def inactiveConnectionIsNotMovedDuties : List StepDuty := [
  { deed := "answers 201 to the request to create the SM context", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], fails := ["the PDU session of the EPS bearer contexts is found"] },
  { deed := "answers 201 to the request to create the SM context", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], fails := ["the PDN connection can be moved to 5GS"] },
  { deed := "answers 201 to the request to create the SM context", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the UE reported in epsBearerCtxStatus that the default EPS bearer of the PDU session is inactive, in a mobility from EPS"]] }]
/-- In a move from EPS, the SMF does not answer 201 when it finds no PDU session for the EPS bearer contexts, when the PDN connection cannot be moved, or, in idle mode, when the UE reported the default EPS bearer as inactive. -/
abbrev inactiveConnectionIsNotMoved : Rule (AmfDeed "inactive connection is not moved") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x inactiveConnectionIsNotMovedDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "answers 201 to the request to create the SM context", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the PDU session of the EPS bearer contexts is found", false)], done := false }
  broken := { nfType := "SMF", deed := "answers 201 to the request to create the SM context", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the UE reported in epsBearerCtxStatus that the default EPS bearer of the PDU session is inactive, in a mobility from EPS", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveConnectionIsNotMoved.watch : Watch inactiveConnectionIsNotMoved where read := amfDeeds "inactive connection is not moved"

/-- The options of this answer. -/
def preparedMoveMayNameGroupsRows : List StepContent := [
  { ops := [.createContext], turn := .code 201, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["udmGroupId"]], [])] },
  { ops := [.createContext], turn := .code 201, cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]], has := [([["pcfGroupId"]], [])] }]
/-- The answer to the preparation of a handover from EPS may have the group of the UDM that serves the UE, and the group of the PCF for the policy of the PDU session, which help the target AMF to select them. -/
abbrev preparedMoveMayNameGroups : Rule (AmfSent "prepared move may name groups") where
  sources := [⟨"29.502", "5.2.2.2.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x preparedMoveMayNameGroupsRows).isEmpty
  demands x := (stepsOf x preparedMoveMayNameGroupsRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 201 "{\"udmGroupId\":\"x\",\"pduSessionId\":1,\"sNssai\":{\"sst\":1},\"allocatedEbiList\":[{\"arp\":{\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\",\"priorityLevel\":1},\"epsBearerId\":1}],\"hoState\":\"PREPARING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true)] }
  broken := { sent := sessionAnswer .createContext 201 "" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preparedMoveMayNameGroups.watch : Watch preparedMoveMayNameGroups where read := amfMessages "prepared move may name groups"

/-- What the AMF stores. -/
def amfStoresWhatWasCreatedDuties : List StepDuty := [
  { deed := "stores which SMF has the PDU session, by its identity and that of the SMF", cases := [["the creation of the SM context succeeded", "the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["the creation of the SM context succeeded", "a handover of the PDN connection from EPS to 5GS over N26 is being prepared"], ["the creation of the SM context succeeded", "an I-SMF is inserted in an Xn based handover"], ["the creation of the SM context succeeded", "the I-SMF changes in an Xn based handover"], ["the creation of the SM context succeeded", "the I-SMF is removed in an Xn based handover"], ["the creation of the SM context succeeded", "an I-SMF is inserted in an N2 based handover"], ["the creation of the SM context succeeded", "the I-SMF changes in an N2 based handover"], ["the creation of the SM context succeeded", "the I-SMF is removed in an N2 based handover"], ["the creation of the SM context succeeded", "an I-SMF is inserted in a registration"], ["the creation of the SM context succeeded", "the I-SMF changes in a registration"], ["the creation of the SM context succeeded", "the I-SMF is removed in a registration"], ["the creation of the SM context succeeded", "a V-SMF is inserted in a registration"], ["the creation of the SM context succeeded", "the V-SMF changes in a registration"], ["the creation of the SM context succeeded", "the V-SMF is removed in a registration"], ["the creation of the SM context succeeded", "the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred"], ["the creation of the SM context succeeded", "the context of an I-SMF is being transferred"], ["the creation of the SM context succeeded", "the SMF has an I-SMF inserted that can serve the target DNAI"], ["the creation of the SM context succeeded", "the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the creation of the SM context succeeded", "the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the creation of the SM context succeeded", "the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"], ["the creation of the SM context succeeded", "the V-SMF has to change for one that can serve the target DNAI"]] },
  { deed := "stores the EPS bearer identities allocated to the PDU session with its identity", cases := [["the creation of the SM context succeeded", "the PDN connection of the UE moves from EPS to 5GS in idle mode over N26"], ["the creation of the SM context succeeded", "a handover of the PDN connection from EPS to 5GS over N26 is being prepared"]] }]
/-- After a successful creation in a move from EPS, in a handover or a registration with a change of the I-SMF or V-SMF, in the transfer of a context and in a choice for a DNAI, the AMF stores which SMF has the PDU session; in a move from EPS also the EPS bearer identities allocated to it. -/
abbrev amfStoresWhatWasCreated : Rule (AmfDeed "amf stores what was created") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩,
    ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x amfStoresWhatWasCreatedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "stores which SMF has the PDU session, by its identity and that of the SMF", told := [("the creation of the SM context succeeded", true), ("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true)], done := true }
  broken := { nfType := "AMF", deed := "stores the EPS bearer identities allocated to the PDU session with its identity", told := [("the creation of the SM context succeeded", true), ("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStoresWhatWasCreated.watch : Watch amfStoresWhatWasCreated where read := amfDeeds "amf stores what was created"

/-- What follows the answer. -/
def userPlaneFollowsTheCreationDuties : List StepDuty := [
  { deed := "goes on with the steps 3 and 4 of the activation of the user plane", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the SMF answered 201 with the state ACTIVATING and N2 SM information"], ["an I-SMF is inserted in a service request", "the SMF answered 201 with the state ACTIVATING and N2 SM information"], ["the I-SMF changes in a service request", "the SMF answered 201 with the state ACTIVATING and N2 SM information"], ["the I-SMF is removed in a service request", "the SMF answered 201 with the state ACTIVATING and N2 SM information"], ["the V-SMF changes in a service request", "the SMF answered 201 with the state ACTIVATING and N2 SM information"]] }]
/-- After an answer 201 with the state ACTIVATING and N2 SM information, in a move from EPS in idle mode or in a service request with a change of the I-SMF or V-SMF, the AMF goes on with the steps 3 and 4 of the activation of the user plane, 5.2.2.3.2.2. -/
abbrev userPlaneFollowsTheCreation : Rule (AmfDeed "user plane follows the creation") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x userPlaneFollowsTheCreationDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "goes on with the steps 3 and 4 of the activation of the user plane", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the SMF answered 201 with the state ACTIVATING and N2 SM information", true)], done := true }
  broken := { nfType := "AMF", deed := "goes on with the steps 3 and 4 of the activation of the user plane", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the SMF answered 201 with the state ACTIVATING and N2 SM information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneFollowsTheCreation.watch : Watch userPlaneFollowsTheCreation where read := amfDeeds "user plane follows the creation"

/-- The steps that are left out. -/
def refusedCreationEndsTheStepsDuties : List StepDuty := [
  { deed := "goes on with the steps 3 and 4 of the activation of the user plane", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the creation of the SM context was refused"], ["an I-SMF is inserted in a service request", "the creation of the SM context was refused"], ["the I-SMF changes in a service request", "the creation of the SM context was refused"], ["the I-SMF is removed in a service request", "the creation of the SM context was refused"], ["the V-SMF changes in a service request", "the creation of the SM context was refused"]] },
  { deed := "goes on with the steps 3 and 4 of the preparation of a handover from EPS", cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "the creation of the SM context was refused"]] }]
/-- After a refusal, the AMF does not go on with these steps, nor, in the preparation of a handover from EPS, with the steps 3 and 4 of 5.2.2.3.8.2. -/
abbrev refusedCreationEndsTheSteps : Rule (AmfDeed "refused creation ends the steps") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩, ⟨"29.502", "5.2.2.2.3"⟩, ⟨"29.502", "5.2.2.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x refusedCreationEndsTheStepsDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "goes on with the steps 3 and 4 of the activation of the user plane", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the creation of the SM context was refused", true)], done := false }
  broken := { nfType := "AMF", deed := "goes on with the steps 3 and 4 of the preparation of a handover from EPS", told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true), ("the creation of the SM context was refused", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedCreationEndsTheSteps.watch : Watch refusedCreationEndsTheSteps where read := amfDeeds "refused creation ends the steps"

/-- What the AMF concludes. -/
def refusedPreparationLeavesNoHandoverDuties : List StepDuty := [
  { deed := "takes the handover state of the SM context to be NONE", cases := [["a handover of the PDN connection from EPS to 5GS over N26 is being prepared", "an answer 4xx or 5xx came from the SMF"]] }]
/-- After an error 4xx or 5xx in the preparation of a handover from EPS, the AMF takes the handover state of the SM context to be NONE. -/
abbrev refusedPreparationLeavesNoHandover : Rule (AmfDeed "refused preparation leaves no handover") where
  sources := [⟨"29.502", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x refusedPreparationLeavesNoHandoverDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "takes the handover state of the SM context to be NONE", told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true), ("an answer 4xx or 5xx came from the SMF", true)], done := true }
  broken := { nfType := "AMF", deed := "takes the handover state of the SM context to be NONE", told := [("a handover of the PDN connection from EPS to 5GS over N26 is being prepared", true), ("an answer 4xx or 5xx came from the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedPreparationLeavesNoHandover.watch : Watch refusedPreparationLeavesNoHandover where read := amfDeeds "refused preparation leaves no handover"

/-- The forwarding of data from EPS. -/
def forwardingFromEpsIsToldRows : List StepContent := [
  { ops := [.updateContext], turn := .code 200, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the data are forwarded"]], has := [([["forwardingFTeid"], ["forwardingBearerContexts"]], [])] }]
/-- In a move from EPS in idle mode with data forwarding, the answer 200 to the update that follows has the tunnel information for the forwarding of the data, in `forwardingFTeid` or in the forwarding bearer contexts. -/
abbrev forwardingFromEpsIsTold : Rule (AmfSent "forwarding from eps is told") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x forwardingFromEpsIsToldRows).isEmpty
  demands x := (stepsOf x forwardingFromEpsIsToldRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"forwardingFTeid\":\"AAAA\"}", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the data are forwarded", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the data are forwarded", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingFromEpsIsTold.watch : Watch forwardingFromEpsIsTold where read := amfMessages "forwarding from eps is told"

/-- On what the tunnels rest. -/
def forwardingFollowsTheBearersDuties : List StepDuty := [
  { deed := "derives the tunnel information for data forwarding from the association of EPS bearer identities and QoS flow identities", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", "the data are forwarded"]] }]
/-- The SMF bases this tunnel information on the association between the EPS bearer identities and the QoS flow identities of the QoS flows. -/
abbrev forwardingFollowsTheBearers : Rule (AmfDeed "forwarding follows the bearers") where
  sources := [⟨"29.502", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x forwardingFollowsTheBearersDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the tunnel information for data forwarding from the association of EPS bearer identities and QoS flow identities", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the data are forwarded", true)], done := true }
  broken := { nfType := "SMF", deed := "derives the tunnel information for data forwarding from the association of EPS bearer identities and QoS flow identities", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26", true), ("the data are forwarded", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingFollowsTheBearers.watch : Watch forwardingFollowsTheBearers where read := amfDeeds "forwarding follows the bearers"

/-! ## Insertion, change and removal of an I-SMF or a V-SMF -/

/-- The context that exists so far. -/
def movedContextIsNamedRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover"], ["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"], ["an I-SMF is inserted in an N2 based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"], ["an I-SMF is inserted in a service request"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the V-SMF changes in a service request"], ["an I-SMF is inserted in a registration"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["a V-SMF is inserted in a registration"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access"], ["the I-SMF is removed in a handover from 3GPP to non-3GPP access"], ["the SMF has an I-SMF inserted that can serve the target DNAI"], ["the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"], ["the V-SMF has to change for one that can serve the target DNAI"]], has := [([["smContextRef"]], [])] }]
/-- When an I-SMF or a V-SMF is inserted, changed or removed, the request to create the SM context has in `smContextRef` the SM context that exists so far. -/
abbrev movedContextIsNamed : Rule (AmfSent "moved context is named") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x movedContextIsNamedRows).isEmpty
  demands x := (stepsOf x movedContextIsNamedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"smContextRef\":\"http://smf2.example.com/x/7\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}", told := [("an I-SMF is inserted in an Xn based handover", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("an I-SMF is inserted in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedContextIsNamed.watch : Watch movedContextIsNamed where read := amfMessages "moved context is named"

/-- Whose context it is. -/
def movedContextIsTheRightOneDuties : List StepDuty := [
  { deed := "names the SM context of the SMF in smContextRef", cases := [["an I-SMF is inserted in an Xn based handover"], ["an I-SMF is inserted in an N2 based handover"], ["an I-SMF is inserted in a service request"], ["an I-SMF is inserted in a registration"], ["a V-SMF is inserted in a registration"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access"], ["the SMF has an I-SMF inserted that can serve the target DNAI"]] },
  { deed := "names the SM context of the source I-SMF in smContextRef", cases := [["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["the I-SMF is removed in a handover from 3GPP to non-3GPP access"], ["the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"]] },
  { deed := "names the SM context of the source V-SMF in smContextRef", cases := [["the V-SMF changes in a service request"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access"], ["the V-SMF has to change for one that can serve the target DNAI"]] }]
/-- This is the SM context in the SMF when an I-SMF or a V-SMF is inserted, and the one in the source I-SMF or V-SMF when it changes or is removed. -/
abbrev movedContextIsTheRightOne : Rule (AmfDeed "moved context is the right one") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x movedContextIsTheRightOneDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "names the SM context of the SMF in smContextRef", told := [("an I-SMF is inserted in an Xn based handover", true)], done := true }
  broken := { nfType := "AMF", deed := "names the SM context of the source V-SMF in smContextRef", told := [("the V-SMF changes in a service request", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedContextIsTheRightOne.watch : Watch movedContextIsTheRightOne where read := amfDeeds "moved context is the right one"

/-- The identity of the SMF. -/
def movedContextMayNameItsSmfRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover"], ["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"], ["an I-SMF is inserted in an N2 based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"], ["an I-SMF is inserted in a service request"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the V-SMF changes in a service request"], ["an I-SMF is inserted in a registration"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["a V-SMF is inserted in a registration"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access"], ["the I-SMF is removed in a handover from 3GPP to non-3GPP access"], ["the SMF has an I-SMF inserted that can serve the target DNAI"], ["the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"], ["the V-SMF has to change for one that can serve the target DNAI"]], has := [([["smContextRef"]], []), ([["smContextSmfId"]], [])] }]
/-- The request may have the identity of the SMF that holds this SM context. -/
abbrev movedContextMayNameItsSmf : Rule (AmfSent "moved context may name its smf") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x movedContextMayNameItsSmfRows).isEmpty
  demands x := (stepsOf x movedContextMayNameItsSmfRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"smContextRef\":\"http://smf2.example.com/x/7\",\"smContextSmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}", told := [("an I-SMF is inserted in an Xn based handover", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("an I-SMF is inserted in an Xn based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedContextMayNameItsSmf.watch : Watch movedContextMayNameItsSmf where read := amfMessages "moved context may name its smf"

/-- The URI of the anchor SMF. -/
def newPartLearnsTheAnchorRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in an Xn based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in an N2 based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in an N2 based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a registration", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in a registration", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access", "the AMF and the SMF that it asks do not both support ACSCR"], ["the SMF has an I-SMF inserted that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["smfUri"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the V-SMF changes in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["hSmfUri"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the V-SMF has to change for one that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["smfUri"], ["hSmfUri"]], [])] }]
/-- When an I-SMF is inserted or changes, the request has the URI of the service of the anchor SMF in `smfUri`; when the V-SMF changes in a service request or in a handover between accesses, it has that of the H-SMF in `hSmfUri`; both unless the AMF and the SMF that it asks support ACSCR. When the V-SMF changes for a DNAI, where the text names `smfUri` for a URI that other clauses put in `hSmfUri`, it has one of the two. -/
abbrev newPartLearnsTheAnchor : Rule (AmfSent "new part learns the anchor") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x newPartLearnsTheAnchorRows).isEmpty
  demands x := (stepsOf x newPartLearnsTheAnchorRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"smfUri\":\"http://smf2.example.com/x/7\",\"smContextRef\":\"http://smf2.example.com/x/7\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}", told := [("an I-SMF is inserted in an Xn based handover", true), ("the AMF and the SMF that it asks do not both support ACSCR", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the V-SMF has to change for one that can serve the target DNAI", true), ("the AMF and the SMF that it asks do not both support ACSCR", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartLearnsTheAnchor.watch : Watch newPartLearnsTheAnchor where read := amfMessages "new part learns the anchor"

/-- The identity of the anchor SMF. -/
def newPartMayLearnWhoTheAnchorIsRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in an Xn based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in an N2 based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in an N2 based handover", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a registration", "the AMF and the SMF that it asks do not both support ACSCR"], ["the I-SMF changes in a registration", "the AMF and the SMF that it asks do not both support ACSCR"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access", "the AMF and the SMF that it asks do not both support ACSCR"], ["the SMF has an I-SMF inserted that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["smfUri"]], []), ([["smfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the V-SMF changes in a service request", "the AMF and the SMF that it asks do not both support ACSCR"], ["the V-SMF changes in a handover from non-3GPP to 3GPP access", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["hSmfUri"]], []), ([["hSmfId"]], [])] },
  { ops := [.createContext], turn := .request, cases := [["the V-SMF has to change for one that can serve the target DNAI", "the AMF and the SMF that it asks do not both support ACSCR"]], has := [([["smfId"], ["hSmfId"]], [])] }]
/-- With this URI, the request may have the identity of the anchor SMF. -/
abbrev newPartMayLearnWhoTheAnchorIs : Rule (AmfSent "new part may learn who the anchor is") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.10"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x newPartMayLearnWhoTheAnchorIsRows).isEmpty
  demands x := (stepsOf x newPartMayLearnWhoTheAnchorIsRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"smfUri\":\"http://smf2.example.com/x/7\",\"smfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextRef\":\"http://smf2.example.com/x/7\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}", told := [("an I-SMF is inserted in an Xn based handover", true), ("the AMF and the SMF that it asks do not both support ACSCR", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the V-SMF has to change for one that can serve the target DNAI", true), ("the AMF and the SMF that it asks do not both support ACSCR", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartMayLearnWhoTheAnchorIs.watch : Watch newPartMayLearnWhoTheAnchorIs where read := amfMessages "new part may learn who the anchor is"

/-- The N2 SM information of a handover. -/
def handoverGivesN2InformationToTheNewPartRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover"], ["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ"])] },
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover", "the source access network sent a report of data over a secondary RAT"], ["the I-SMF changes in an Xn based handover", "the source access network sent a report of data over a secondary RAT"], ["the I-SMF is removed in an Xn based handover", "the source access network sent a report of data over a secondary RAT"]], has := [([["n2SmInfoExt1"]], []), ([["n2SmInfoTypeExt1"]], ["SECONDARY_RAT_USAGE"])] },
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in an N2 based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["HANDOVER_REQUIRED"]), ([["hoState"]], ["PREPARING"])] }]
/-- With an insertion, a change or a removal of an I-SMF, the request has, in an Xn based handover, the path switch request transfer of the target access network, and, when the source one gave it, the report of data over a secondary RAT as a second N2 SM information; in an N2 based handover, the handover required transfer of the source NG-RAN and the handover state PREPARING. -/
abbrev handoverGivesN2InformationToTheNewPart : Rule (AmfSent "handover gives n2 information to the new part") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩, ⟨"29.502", "5.2.2.2.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x handoverGivesN2InformationToTheNewPartRows).isEmpty
  demands x := (stepsOf x handoverGivesN2InformationToTheNewPartRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\",\"smContextRef\":\"http://smf2.example.com/x/7\"}", told := [("an I-SMF is inserted in an Xn based handover", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("an I-SMF is inserted in an N2 based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverGivesN2InformationToTheNewPart.watch : Watch handoverGivesN2InformationToTheNewPart where read := amfMessages "handover gives n2 information to the new part"

/-- What the request says of the user plane. -/
def newPartLearnsOfTheUserPlaneRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in a service request"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the V-SMF changes in a service request"]], has := [([["upCnxState"]], ["ACTIVATING"])] },
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in a registration", "the UE asked to activate the PDU session"], ["the I-SMF changes in a registration", "the UE asked to activate the PDU session"], ["the I-SMF is removed in a registration", "the UE asked to activate the PDU session"], ["a V-SMF is inserted in a registration", "the UE asked to activate the PDU session"], ["the V-SMF changes in a registration", "the UE asked to activate the PDU session"], ["the V-SMF is removed in a registration", "the UE asked to activate the PDU session"]], has := [([["upCnxState"]], ["ACTIVATING"])] },
  { ops := [.createContext], turn := .request, cases := [["an I-SMF is inserted in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["the I-SMF changes in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["the I-SMF is removed in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["a V-SMF is inserted in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["the V-SMF changes in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["the V-SMF is removed in a registration", "the UE is connected, after a handover from EPS to 5GS"], ["the SMF has an I-SMF inserted that can serve the target DNAI", "the UE is connected"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "the UE is connected"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself", "the UE is connected"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more", "the UE is connected"], ["the V-SMF has to change for one that can serve the target DNAI", "the UE is connected"]], has := [([["ranUnchangedInd"]], ["true"])] },
  { ops := [.createContext], turn := .request, cases := [["the SMF has an I-SMF inserted that can serve the target DNAI", "targetDnaiInfo of the notification of the status gave a target DNAI"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "targetDnaiInfo of the notification of the status gave a target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself", "targetDnaiInfo of the notification of the status gave a target DNAI"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more", "targetDnaiInfo of the notification of the status gave a target DNAI"], ["the V-SMF has to change for one that can serve the target DNAI", "targetDnaiInfo of the notification of the status gave a target DNAI"]], has := [([["targetDnai"]], [])] }]
/-- In a service request with such a change, the request has the state ACTIVATING; in a registration, when the UE asked to activate the PDU session. It says that the NG-RAN is unchanged in a registration of a connected UE that follows a handover from EPS, and in a choice for a DNAI when the UE is connected. In this last procedure it has the target DNAI that the SMF gave in its notification. -/
abbrev newPartLearnsOfTheUserPlane : Rule (AmfSent "new part learns of the user plane") where
  sources := [⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x newPartLearnsOfTheUserPlaneRows).isEmpty
  demands x := (stepsOf x newPartLearnsOfTheUserPlaneRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"upCnxState\":\"ACTIVATING\",\"smContextRef\":\"http://smf2.example.com/x/7\"}", told := [("an I-SMF is inserted in a service request", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the SMF has an I-SMF inserted that can serve the target DNAI", true), ("targetDnaiInfo of the notification of the status gave a target DNAI", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartLearnsOfTheUserPlane.watch : Watch newPartLearnsOfTheUserPlane where read := amfMessages "new part learns of the user plane"

/-- The N2 SM information in the answer. -/
def newPartAsksTheAccessNetworkRows : List StepContent := [
  { ops := [.createContext], turn := .code 201, cases := [["an I-SMF is inserted in an N2 based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"]], has := [([["hoState"]], ["PREPARING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] },
  { ops := [.createContext], turn := .code 201, cases := [["an I-SMF is inserted in a service request"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the V-SMF changes in a service request"], ["an I-SMF is inserted in a registration", "the SMF sets up the N3 tunnel of the PDU session"], ["the I-SMF changes in a registration", "the SMF sets up the N3 tunnel of the PDU session"], ["the I-SMF is removed in a registration", "the SMF sets up the N3 tunnel of the PDU session"], ["a V-SMF is inserted in a registration", "the SMF sets up the N3 tunnel of the PDU session"], ["the V-SMF changes in a registration", "the SMF sets up the N3 tunnel of the PDU session"], ["the V-SMF is removed in a registration", "the SMF sets up the N3 tunnel of the PDU session"]], has := [([["upCnxState"]], ["ACTIVATING"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_SETUP_REQ"])] },
  { ops := [.createContext], turn := .code 201, cases := [["an I-SMF is inserted in a registration"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["a V-SMF is inserted in a registration"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["the SMF has an I-SMF inserted that can serve the target DNAI"], ["the SMF has the I-SMF changed for one that can serve the target DNAI"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more"], ["the V-SMF has to change for one that can serve the target DNAI"]], asks := [(["ranUnchangedInd"], "true")], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PDU_RES_MOD_REQ"])] }]
/-- The answer 201 has, in an N2 based handover, the handover state PREPARING, and in a service request, or in a registration in which the SMF sets up the N3 tunnel, the state ACTIVATING; with each of them N2 SM information that asks the access network for resources. When the request said that the NG-RAN is unchanged, in a registration or in a choice for a DNAI, it has N2 SM information that has the access network modify the PDU session. -/
abbrev newPartAsksTheAccessNetwork : Rule (AmfSent "new part asks the access network") where
  sources := [⟨"29.502", "5.2.2.2.5"⟩, ⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x newPartAsksTheAccessNetworkRows).isEmpty
  demands x := (stepsOf x newPartAsksTheAccessNetworkRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 201 "{\"hoState\":\"PREPARING\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]), told := [("an I-SMF is inserted in an N2 based handover", true)] }
  broken := { sent := sessionAnswer .createContext 201 "" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/sm-contexts/r7")]) (asked := "{\"ranUnchangedInd\":true}"), told := [("an I-SMF is inserted in a registration", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartAsksTheAccessNetwork.watch : Watch newPartAsksTheAccessNetwork where read := amfMessages "new part asks the access network"

/-- What the N2 SM information tells. -/
def newPartGivesItsTunnelDuties : List StepDuty := [
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["an I-SMF is inserted in a service request", "the state of the user plane connection becomes ACTIVATING"], ["the I-SMF changes in a service request", "the state of the user plane connection becomes ACTIVATING"], ["the I-SMF is removed in a service request", "the state of the user plane connection becomes ACTIVATING"], ["the V-SMF changes in a service request", "the state of the user plane connection becomes ACTIVATING"], ["an I-SMF is inserted in a registration", "the state of the user plane connection becomes ACTIVATING"], ["the I-SMF changes in a registration", "the state of the user plane connection becomes ACTIVATING"], ["the I-SMF is removed in a registration", "the state of the user plane connection becomes ACTIVATING"], ["a V-SMF is inserted in a registration", "the state of the user plane connection becomes ACTIVATING"], ["the V-SMF changes in a registration", "the state of the user plane connection becomes ACTIVATING"], ["the V-SMF is removed in a registration", "the state of the user plane connection becomes ACTIVATING"], ["an I-SMF is inserted in a registration", "ranUnchangedInd was received with true"], ["the I-SMF changes in a registration", "ranUnchangedInd was received with true"], ["the I-SMF is removed in a registration", "ranUnchangedInd was received with true"], ["a V-SMF is inserted in a registration", "ranUnchangedInd was received with true"], ["the V-SMF changes in a registration", "ranUnchangedInd was received with true"], ["the V-SMF is removed in a registration", "ranUnchangedInd was received with true"], ["the SMF has an I-SMF inserted that can serve the target DNAI", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more", "ranUnchangedInd was received with true"], ["the V-SMF has to change for one that can serve the target DNAI", "ranUnchangedInd was received with true"]] },
  { deed := "puts the tunnel endpoint of the NG-RAN for downlink data in the N2 SM information", cases := [["an I-SMF is inserted in a registration", "ranUnchangedInd was received with true"], ["the I-SMF changes in a registration", "ranUnchangedInd was received with true"], ["the I-SMF is removed in a registration", "ranUnchangedInd was received with true"], ["a V-SMF is inserted in a registration", "ranUnchangedInd was received with true"], ["the V-SMF changes in a registration", "ranUnchangedInd was received with true"], ["the V-SMF is removed in a registration", "ranUnchangedInd was received with true"], ["the SMF has an I-SMF inserted that can serve the target DNAI", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF changed for one that can serve the target DNAI", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF removed, because it serves the target DNAI itself", "ranUnchangedInd was received with true"], ["the SMF has the I-SMF removed, because the DNAI of the I-SMF is not used any more", "ranUnchangedInd was received with true"], ["the V-SMF has to change for one that can serve the target DNAI", "ranUnchangedInd was received with true"]] }]
/-- This N2 SM information has the address and the tunnel endpoint of the UPF for the uplink data of the PDU session, and, when the NG-RAN is unchanged, also the tunnel endpoint of the NG-RAN for the downlink data. -/
abbrev newPartGivesItsTunnel : Rule (AmfDeed "new part gives its tunnel") where
  sources := [⟨"29.502", "5.2.2.2.6"⟩, ⟨"29.502", "5.2.2.2.7"⟩, ⟨"29.502", "5.2.2.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x newPartGivesItsTunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", told := [("an I-SMF is inserted in a service request", true), ("the state of the user plane connection becomes ACTIVATING", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the tunnel endpoint of the NG-RAN for downlink data in the N2 SM information", told := [("an I-SMF is inserted in a registration", true), ("ranUnchangedInd was received with true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPartGivesItsTunnel.watch : Watch newPartGivesItsTunnel where read := amfDeeds "new part gives its tunnel"

/-- What the refusal has for the access network. -/
def failedPathSwitchIsToldRows : List StepContent := [
  { ops := [.createContext], turn := .error, cases := [["the switch of the path failed"]], asks := [(["n2SmInfoType"], "PATH_SWITCH_REQ")], has := [([["error"]], []), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ_FAIL"])] }]
/-- When the request had a path switch request transfer and the switch of the path failed, the refusal is a SmContextCreateError with the N2 SM information for an unsuccessful path switch. -/
abbrev failedPathSwitchIsTold : Rule (AmfSent "failed path switch is told") where
  sources := [⟨"29.502", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x failedPathSwitchIsToldRows).isEmpty
  demands x := (stepsOf x failedPathSwitchIsToldRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"DNN_DENIED\"},\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ_FAIL\"}" (headers := [("content-type", "application/json")]) (asked := "{\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}"), told := [("the switch of the path failed", true)] }
  broken := { sent := sessionAnswer .createContext 403 "" (asked := "{\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}"), told := [("the switch of the path failed", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPathSwitchIsTold.watch : Watch failedPathSwitchIsTold where read := amfMessages "failed path switch is told"

/-- What a transfer adds to the request. -/
def transferNamesTheOldSmfRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred"], ["the context of an I-SMF is being transferred"]], has := [([["smfTransferInd"]], ["true"]), ([["oldSmfId"]], []), ([["oldSmContextRef"]], [])] }]
/-- In the transfer of an SMF context or of an I-SMF context, the request has the indication of the transfer, the identity of the old SMF, and the SM context in this old SMF. -/
abbrev transferNamesTheOldSmf : Rule (AmfSent "transfer names the old smf") where
  sources := [⟨"29.502", "5.2.2.2.8"⟩, ⟨"29.502", "5.2.2.2.9"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x transferNamesTheOldSmfRows).isEmpty
  demands x := (stepsOf x transferNamesTheOldSmfRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"smfTransferInd\":true,\"oldSmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"oldSmContextRef\":\"http://smf2.example.com/x/7\"}", told := [("the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred", true)] }
  broken := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}", told := [("the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferNamesTheOldSmf.watch : Watch transferNamesTheOldSmf where read := amfMessages "transfer names the old smf"

/-- What may come before the move. -/
def admissionMayPrecedeTheMoveDuties : List StepDuty := [
  { deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", cases := [["the I-SMF is removed in a handover from 3GPP to non-3GPP access"]] }]
/-- When the I-SMF is removed in a handover from 3GPP to non-3GPP access, the SMF may have the admission to the slice controlled before the PDU session is moved to the target access, that is before its N3 tunnel is set up. -/
abbrev admissionMayPrecedeTheMove : Rule (AmfDeed "admission may precede the move") where
  sources := [⟨"29.502", "5.2.2.2.10"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x admissionMayPrecedeTheMoveDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the I-SMF is removed in a handover from 3GPP to non-3GPP access", true)], done := true }
  broken := { nfType := "SMF", deed := "performs the admission control of the slice before the N3 tunnel of the PDU session is set up over the target access", told := [("the I-SMF is removed in a handover from 3GPP to non-3GPP access", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def admissionMayPrecedeTheMove.watch : Watch admissionMayPrecedeTheMove where read := amfDeeds "admission may precede the move"

end FiveG.Smf
