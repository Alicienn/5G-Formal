import FiveG.Smf.ProceduresServices

/-! How a V-SMF or an I-SMF has a PDU session created at its anchor: the H-SMF of a home-routed PDU session, or the SMF behind an I-SMF (29.502 5.2.2.7). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The request for a PDU session -/

/-- The procedures in which a PDU session is created at its anchor. -/
def sessionCreationHasItsOccasionDuties : List StepDuty := [
  { deed := "has the PDU session created at the anchor SMF with Create", cases := [["the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF"], ["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF"], ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"], ["a handover over N2 in which an I-SMF is inserted is being prepared"], ["an I-SMF is inserted in an Xn based handover"], ["an I-SMF is inserted in a service request"], ["an I-SMF or a V-SMF is inserted in a registration"], ["a V-SMF is inserted in an N2 based handover"], ["an I-SMF is inserted in a handover from non-3GPP to 3GPP access"], ["the UE moves from EPS to 5GS without N26"], ["the PDU session is handed over between 3GPP and non-3GPP access, and the target AMF does not know the SMF resource of the source AMF"], ["the PDN connection is handed over from EPS to the 5G core over an N3IWF"], ["the PDN connection is handed over from the EPC over an ePDG to 5GS"], ["the slice of the PDU session is replaced"], ["the PDU session is established with session breakout in the visited network"]] }]
/-- The V-SMF or the I-SMF has the PDU session created at its anchor SMF with the operation Create in each of these procedures: an establishment that the UE asks for, the insertion of an I-SMF or of a V-SMF, a move or a handover from EPS, with N26 or without, over an N3IWF or from an ePDG, a handover between accesses whose target AMF does not know the SMF resource, the replacement of a slice, and an establishment with session breakout. -/
abbrev sessionCreationHasItsOccasion : Rule (AmfDeed "session creation has its occasion") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionCreationHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "has the PDU session created at the anchor SMF with Create", told := [("the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "has the PDU session created at the anchor SMF with Create", told := [("the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationHasItsOccasion.watch : Watch sessionCreationHasItsOccasion where read := amfDeeds "session creation has its occasion"

/-- The procedures, each with its operation. -/
def sessionCreationGoesToTheCollectionPurposes : List (String × SmfOp) := [
  ("the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", .createSession),
  ("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", .createSession),
  ("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", .createSession),
  ("a handover over N2 in which an I-SMF is inserted is being prepared", .createSession),
  ("an I-SMF is inserted in an Xn based handover", .createSession),
  ("an I-SMF is inserted in a service request", .createSession),
  ("an I-SMF or a V-SMF is inserted in a registration", .createSession),
  ("a V-SMF is inserted in an N2 based handover", .createSession),
  ("an I-SMF is inserted in a handover from non-3GPP to 3GPP access", .createSession),
  ("the UE moves from EPS to 5GS without N26", .createSession),
  ("the PDU session is handed over between 3GPP and non-3GPP access, and the target AMF does not know the SMF resource of the source AMF", .createSession),
  ("the PDN connection is handed over from EPS to the 5G core over an N3IWF", .createSession),
  ("the PDN connection is handed over from the EPC over an ePDG to 5GS", .createSession),
  ("the slice of the PDU session is replaced", .createSession),
  ("the PDU session is established with session breakout in the visited network", .createSession)]
/-- The request is a POST on the collection of the PDU sessions of the anchor SMF. -/
abbrev sessionCreationGoesToTheCollection : Rule (AmfSent "session creation goes to the collection") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x sessionCreationGoesToTheCollectionPurposes).isEmpty
  demands x := (meantOps x sessionCreationGoesToTheCollectionPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", true)] }
  broken := { sent := { sessionAsk .createSession with request := { (sessionAsk .createSession).request with method := "PUT" } }, told := [("the PDU session is established with session breakout in the visited network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationGoesToTheCollection.watch : Watch sessionCreationGoesToTheCollection where read := amfMessages "session creation goes to the collection"

/-- What each request has. -/
def sessionCreationHasWhatItAlwaysNeedsRows : List StepContent := [
  { ops := [.createSession], turn := .request, has := [([["anType"]], []), ([["vsmfId"], ["ismfId"]], []), ([["vsmfPduSessionUri"], ["ismfPduSessionUri"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the V-SMF"]], has := [([["vsmfId"]], []), ([["vsmfPduSessionUri"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the I-SMF"]], has := [([["ismfId"]], []), ([["ismfPduSessionUri"]], [])] }]
/-- The request represents the PDU session to create. It has the access type, the identity of the V-SMF or that of the I-SMF, and the callback URI of the PDU session in this V-SMF or I-SMF. -/
abbrev sessionCreationHasWhatItAlwaysNeeds : Rule (AmfSent "session creation has what it always needs") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationHasWhatItAlwaysNeedsRows).isEmpty
  demands x := (stepsOf x sessionCreationHasWhatItAlwaysNeedsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}" }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("it is the I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationHasWhatItAlwaysNeeds.watch : Watch sessionCreationHasWhatItAlwaysNeeds where read := amfMessages "session creation has what it always needs"

/-- What the request has of the wishes of the UE. -/
def sessionCreationTellsTheWishesOfTheUeRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the UE gave a request type", "the request is for a PDU session with a single access", "the request refers to an existing PDU session, for emergency or not"]], has := [([["requestType"]], ["EXISTING_PDU_SESSION", "EXISTING_EMERGENCY_PDU_SESSION"])] },
  { ops := [.createSession], turn := .request, cases := [["the UE asks for a multi-access PDU session"]], has := [([["maRequestInd"]], ["true"])] },
  { ops := [.createSession], turn := .request, cases := [["the UE said that the PDU session may become a multi-access one"]], has := [([["maNwUpgradeInd"]], ["true"])] }]
/-- The request has the request type when the UE gave it for a PDU session with a single access and the request refers to an existing PDU session, for emergency or not; the request for a multi-access PDU session when the UE asks for one; and the permission to make it a multi-access one when the UE said so. -/
abbrev sessionCreationTellsTheWishesOfTheUe : Rule (AmfSent "session creation tells the wishes of the ue") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationTellsTheWishesOfTheUeRows).isEmpty
  demands x := (stepsOf x sessionCreationTellsTheWishesOfTheUeRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"requestType\":\"EXISTING_PDU_SESSION\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the UE gave a request type", true), ("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the UE said that the PDU session may become a multi-access one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationTellsTheWishesOfTheUe.watch : Watch sessionCreationTellsTheWishesOfTheUe where read := amfMessages "session creation tells the wishes of the ue"

/-- What this request leaves out. -/
def multiAccessCreationHasNoRequestTypeRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the UE asks for a multi-access PDU session"]], has := [([["requestType"]], [])] },
  { ops := [.createSession], turn := .request, shows := [(["maRequestInd"], "true")], has := [([["requestType"]], [])] }]
/-- A request for a multi-access PDU session has no request type. -/
abbrev multiAccessCreationHasNoRequestType : Rule (AmfSent "multi access creation has no request type") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x multiAccessCreationHasNoRequestTypeRows).isEmpty
  demands x := (stepsOf x multiAccessCreationHasNoRequestTypeRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\",\"maRequestInd\":true}", told := [("the UE asks for a multi-access PDU session", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"maRequestInd\":true,\"requestType\":\"INITIAL_REQUEST\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessCreationHasNoRequestType.watch : Watch multiAccessCreationHasNoRequestType where read := amfMessages "multi access creation has no request type"

/-- The cases that the text leaves open. -/
def sessionRequestTypeMayBeGivenOtherwiseRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the request is for a PDU session with a single access"]], fails := ["the request refers to an existing PDU session, for emergency or not"], has := [([["requestType"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the request is for a PDU session with a single access", "the request refers to an existing PDU session, for emergency or not"]], fails := ["the UE gave a request type"], has := [([["requestType"]], [])] }]
/-- In a case that neither asks for the request type nor excludes it, the request may have one. -/
abbrev sessionRequestTypeMayBeGivenOtherwise : Rule (AmfSent "session request type may be given otherwise") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x sessionRequestTypeMayBeGivenOtherwiseRows).isEmpty
  demands x := (stepsOf x sessionRequestTypeMayBeGivenOtherwiseRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"requestType\":\"INITIAL_REQUEST\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", false)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the request is for a PDU session with a single access", true), ("the request refers to an existing PDU session, for emergency or not", true), ("the UE gave a request type", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRequestTypeMayBeGivenOtherwise.watch : Watch sessionRequestTypeMayBeGivenOtherwise where read := amfMessages "session request type may be given otherwise"

/-- What the request has on the optimisation for CIoT. -/
def sessionCreationTellsOfCiotRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"]], has := [([["cpCiotEnabled"]], ["true"])] },
  { ops := [.createSession], turn := .request, cases := [["the PDU session uses only the Control Plane CIoT 5GS Optimisation"]], has := [([["cpOnlyInd"]], ["true"])] },
  { ops := [.createSession], turn := .request, cases := [["delivery of the data through the NEF is selected for the PDU session"]], shows := [(["cpCiotEnabled"], "true")], has := [([["invokeNef"]], ["true"])] }]
/-- The request says that the Control Plane CIoT 5GS Optimisation is enabled for the PDU session, or the only one that it uses, when that is so; and that the NEF has to be invoked, when it says that this optimisation is enabled and the data are delivered through the NEF. -/
abbrev sessionCreationTellsOfCiot : Rule (AmfSent "session creation tells of ciot") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationTellsOfCiotRows).isEmpty
  demands x := (stepsOf x sessionCreationTellsOfCiotRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"cpCiotEnabled\":true,\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the Control Plane CIoT 5GS Optimisation is enabled for the PDU session", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"cpCiotEnabled\":true}", told := [("delivery of the data through the NEF is selected for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationTellsOfCiot.watch : Watch sessionCreationTellsOfCiot where read := amfMessages "session creation tells of ciot"

/-- The tunnels of the request. -/
def sessionCreationHasItsTunnelsRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["it is the V-SMF"]], fails := ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["vcnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the V-SMF"]], fails := ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "delivery of the data through the NEF is selected for the PDU session"], has := [([["vcnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the I-SMF"]], fails := ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["icnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the I-SMF"]], fails := ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "delivery of the data through the NEF is selected for the PDU session"], has := [([["icnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the UE asks for a multi-access PDU session", "the UE is registered over both accesses"], ["the UE said that the PDU session may become a multi-access one", "the UE is registered over both accesses"]], has := [([["additionalCnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["an I-SMF is inserted", "downlink data are buffered at an I-UPF that the SMF controls"]], has := [([["n9ForwardingTunnelInfo"]], [])] }]
/-- The request has the downlink N9 tunnel of the UPF of the V-SMF or of the I-SMF, except in a handover from EPS over N26, and except when the data of a PDU session with the Control Plane CIoT 5GS Optimisation go through the NEF. For a UE registered over both accesses, it has an additional one when a multi-access PDU session is asked for or allowed. When an I-SMF is inserted and downlink data are buffered at an I-UPF of the SMF, it has the N9 tunnel that receives them. -/
abbrev sessionCreationHasItsTunnels : Rule (AmfSent "session creation has its tunnels") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationHasItsTunnelsRows).isEmpty
  demands x := (stepsOf x sessionCreationHasItsTunnelsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"vcnTunnelInfo\":{\"gtpTeid\":\"0000000a\"},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("it is the V-SMF", true), ("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", false), ("the Control Plane CIoT 5GS Optimisation is enabled for the PDU session", false)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("an I-SMF is inserted", true), ("downlink data are buffered at an I-UPF that the SMF controls", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationHasItsTunnels.watch : Watch sessionCreationHasItsTunnels where read := amfMessages "session creation has its tunnels"

/-- What the request has in certain cases. -/
def sessionCreationTellsWhatIsKnownRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the V-SMF or the I-SMF and the UE support the replacement of slices", "the slice has to be replaced by another one"]], has := [([["altSnssai"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the PDU session is a multi-access one", "the UE is registered over both accesses"]], has := [([["additionalAnType"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["it is the I-SMF", "the I-SMF supports DNAIs"]], has := [([["dnaiList"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the PDU session is a home-routed one", "the V-SMF supports VQOS", "the visited network has constraints on the QoS of the default flow or on the session AMBR"]], has := [([["vplmnQos"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the UE supports user plane integrity protection in EPS", "the AMF supports the functions for user plane integrity protection in EPS"]], has := [([["upipSupported"]], ["true"])] }]
/-- The request also has, each in its case: the slice that replaces the one asked for, when the consumer and the UE support this replacement; the additional access type of a multi-access PDU session of a UE registered over both accesses; the DNAIs of the I-SMF; the constraints of the visited network on the QoS of the default flow or on the session AMBR of a home-routed PDU session, when the V-SMF supports VQOS; and the support of user plane integrity protection in EPS by the UE and the AMF. -/
abbrev sessionCreationTellsWhatIsKnown : Rule (AmfSent "session creation tells what is known") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationTellsWhatIsKnownRows).isEmpty
  demands x := (stepsOf x sessionCreationTellsWhatIsKnownRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"altSnssai\":{\"sst\":1},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the V-SMF or the I-SMF and the UE support the replacement of slices", true), ("the slice has to be replaced by another one", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the UE supports user plane integrity protection in EPS", true), ("the AMF supports the functions for user plane integrity protection in EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationTellsWhatIsKnown.watch : Watch sessionCreationTellsWhatIsKnown where read := amfMessages "session creation tells what is known"

/-- The options of the request, with their cases. -/
def sessionCreationMayContainMoreRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the AMF told of a category of satellite backhaul"]], has := [([["satelliteBackhaulCat"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the AMF said that the UE is registered for disaster roaming", "the PDU session is being established or a V-SMF is being inserted"]], has := [([["disasterRoamingInd"]], ["true"])] },
  { ops := [.createSession], turn := .request, cases := [["the V-SMF asks for the authorization of session breakout"]], has := [([["hrsboInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the NEF gave address configuration information on the edge configuration server"]], has := [([["ecsAddrConfigInfos"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the I-SMF manages local offloading"]], has := [([["localOffloadMgtInfo"]], [])] }]
/-- The request may also have: the category of the satellite backhaul that the AMF gave; that the UE is registered for disaster roaming, in an establishment or in the insertion of a V-SMF; the information of the visited network on session breakout, when the V-SMF asks for its authorization; the address configuration of the edge configuration server that the NEF gave; and the information of the I-SMF on the management of local offloading. -/
abbrev sessionCreationMayContainMore : Rule (AmfSent "session creation may contain more") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationMayContainMoreRows).isEmpty
  demands x := (stepsOf x sessionCreationMayContainMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"satelliteBackhaulCat\":\"GEO\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the AMF told of a category of satellite backhaul", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the I-SMF manages local offloading", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationMayContainMore.watch : Watch sessionCreationMayContainMore where read := amfMessages "session creation may contain more"

/-- What the request does not have without its case. -/
def sessionCreationOptionsNeedTheirCaseRows : List StepContent := [
  { ops := [.createSession], turn := .request, fails := ["the AMF told of a category of satellite backhaul"], has := [([["satelliteBackhaulCat"]], [])] },
  { ops := [.createSession], turn := .request, fails := ["the AMF said that the UE is registered for disaster roaming"], has := [([["disasterRoamingInd"]], ["true"])] },
  { ops := [.createSession], turn := .request, fails := ["the PDU session is being established or a V-SMF is being inserted"], has := [([["disasterRoamingInd"]], ["true"])] },
  { ops := [.createSession], turn := .request, fails := ["the NEF gave address configuration information on the edge configuration server"], has := [([["ecsAddrConfigInfos"]], [])] }]
/-- These options are not given without their case. -/
abbrev sessionCreationOptionsNeedTheirCase : Rule (AmfSent "session creation options need their case") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionCreationOptionsNeedTheirCaseRows).isEmpty
  demands x := (stepsOf x sessionCreationOptionsNeedTheirCaseRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the AMF told of a category of satellite backhaul", false)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"ecsAddrConfigInfos\":[{\"ecsServerAddr\":{\"ecsFqdnList\":[\"x\"]}}]}", told := [("the NEF gave address configuration information on the edge configuration server", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationOptionsNeedTheirCase.watch : Watch sessionCreationOptionsNeedTheirCase where read := amfMessages "session creation options need their case"

/-! ## What certain procedures add to the request -/

/-- What the request has in a move from EPS. -/
def moveFromEpsNamesItsConnectionRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF"], ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"]], has := [([["epsBearerId"]], []), ([["pgwS8cFteid"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "the request of the AMF had the status of the EPS bearer contexts in the UE"]], has := [([["epsBearerCtxStatus"]], [])] }]
/-- In a move from EPS in idle mode and in the preparation of a handover from EPS, the request has the EPS bearer identities and the S8 tunnel endpoint of the PGW that the MME gave. In idle mode it also has the status of the EPS bearer contexts in the UE, if the request of the AMF to create the SM context had it. -/
abbrev moveFromEpsNamesItsConnection : Rule (AmfSent "move from eps names its connection") where
  sources := [⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x moveFromEpsNamesItsConnectionRows).isEmpty
  demands x := (stepsOf x moveFromEpsNamesItsConnectionRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"epsBearerId\":[1],\"pgwS8cFteid\":\"AAAA\",\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\"}", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true), ("the request of the AMF had the status of the EPS bearer contexts in the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveFromEpsNamesItsConnection.watch : Watch moveFromEpsNamesItsConnection where read := amfMessages "move from eps names its connection"

/-- What the request has in each procedure. -/
def creationFitsTheHandoverRows : List StepContent := [
  { ops := [.createSession], turn := .request, cases := [["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"], ["a handover over N2 in which an I-SMF is inserted is being prepared"]], has := [([["hoPreparationIndication"]], ["true"])] },
  { ops := [.createSession], turn := .request, cases := [["an I-SMF is inserted in an Xn based handover", "the AMF gave the security information of the user plane"]], has := [([["upSecurityInfo"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["an I-SMF is inserted in a service request"]], has := [([["upCnxState"]], ["ACTIVATING"])] }]
/-- In the preparation of a handover from EPS, and of an N2 based one with the insertion of an I-SMF, the request has `hoPreparationIndication` at true. In an Xn based one with this insertion, it has the security information of the user plane that the AMF gave. In a service request with this insertion, it has the state ACTIVATING of the user plane connection. -/
abbrev creationFitsTheHandover : Rule (AmfSent "creation fits the handover") where
  sources := [⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x creationFitsTheHandoverRows).isEmpty
  demands x := (stepsOf x creationFitsTheHandoverRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"hoPreparationIndication\":true,\"vsmfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"vsmfPduSessionUri\":\"http://smf2.example.com/x/7\",\"epsBearerId\":[1],\"pgwS8cFteid\":\"AAAA\"}", told := [("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("an I-SMF is inserted in a service request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationFitsTheHandover.watch : Watch creationFitsTheHandover where read := amfMessages "creation fits the handover"

/-- What the SMF does not do. -/
def downlinkStaysWhileAHandoverIsPreparedDuties : List StepDuty := [
  { deed := "switches the downlink user plane of the PDU session", cases := [["hoPreparationIndication was received with true in the creation", "the handover is still being prepared"]] }]
/-- While a handover is being prepared, as `hoPreparationIndication` at true says, the anchor SMF does not switch the downlink user plane of the PDU session. -/
abbrev downlinkStaysWhileAHandoverIsPrepared : Rule (AmfDeed "downlink stays while a handover is prepared") where
  sources := [⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x downlinkStaysWhileAHandoverIsPreparedDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "switches the downlink user plane of the PDU session", told := [("hoPreparationIndication was received with true in the creation", true), ("the handover is still being prepared", true)], done := false }
  broken := { nfType := "SMF", deed := "switches the downlink user plane of the PDU session", told := [("hoPreparationIndication was received with true in the creation", true), ("the handover is still being prepared", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkStaysWhileAHandoverIsPrepared.watch : Watch downlinkStaysWhileAHandoverIsPrepared where read := amfDeeds "downlink stays while a handover is prepared"

/-- What the SMF does. -/
def securityPolicyIsComparedDuties : List StepDuty := [
  { deed := "compares the received user plane security policy with the one that it stores", cases := [["an I-SMF is inserted in an Xn based handover", "upSecurityInfo was received with the creation"]] },
  { deed := "sends its stored user plane security policy to the NG-RAN in upSecurity", cases := [["an I-SMF is inserted in an Xn based handover", "upSecurityInfo was received with the creation", "the received user plane security policy is not the stored one"]] }]
/-- In an Xn based handover with the insertion of an I-SMF, the anchor SMF compares the user plane security policy received with the one that it stores. When they differ, it sends its own to the NG-RAN. -/
abbrev securityPolicyIsCompared : Rule (AmfDeed "security policy is compared") where
  sources := [⟨"29.502", "5.2.2.7.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x securityPolicyIsComparedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "compares the received user plane security policy with the one that it stores", told := [("an I-SMF is inserted in an Xn based handover", true), ("upSecurityInfo was received with the creation", true)], done := true }
  broken := { nfType := "SMF", deed := "sends its stored user plane security policy to the NG-RAN in upSecurity", told := [("an I-SMF is inserted in an Xn based handover", true), ("upSecurityInfo was received with the creation", true), ("the received user plane security policy is not the stored one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityPolicyIsCompared.watch : Watch securityPolicyIsCompared where read := amfDeeds "security policy is compared"

/-- What the answer has. -/
def differentPolicyIsAnsweredRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, cases := [["an I-SMF is inserted in an Xn based handover", "upSecurityInfo was received with the creation", "the received user plane security policy is not the stored one"]], has := [([["upSecurity"]], [])] }]
/-- In the case of such a difference, the answer has the stored policy in `upSecurity`. -/
abbrev differentPolicyIsAnswered : Rule (AmfSent "different policy is answered") where
  sources := [⟨"29.502", "5.2.2.7.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x differentPolicyIsAnsweredRows).isEmpty
  demands x := (stepsOf x differentPolicyIsAnsweredRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\",\"upSecurity\":{\"upConfid\":\"REQUIRED\",\"upIntegr\":\"REQUIRED\"}}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("an I-SMF is inserted in an Xn based handover", true), ("upSecurityInfo was received with the creation", true), ("the received user plane security policy is not the stored one", true)] }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("an I-SMF is inserted in an Xn based handover", true), ("upSecurityInfo was received with the creation", true), ("the received user plane security policy is not the stored one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def differentPolicyIsAnswered.watch : Watch differentPolicyIsAnswered where read := amfMessages "different policy is answered"

/-- What the SMF does. -/
def activationAtCreationFollows23502Duties : List StepDuty := [
  { deed := "behaves as step 8a of 23.502 4.23.4.3 says", cases := [["an I-SMF is inserted in a service request", "it is the SMF behind the I-SMF"]] }]
/-- In a service request with the insertion of an I-SMF, the SMF behaves as step 8a of 23.502 4.23.4.3 says. -/
abbrev activationAtCreationFollows23502 : Rule (AmfDeed "activation at creation follows23502") where
  sources := [⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x activationAtCreationFollows23502Duties
  demands x := x.done
  respected := { nfType := "SMF", deed := "behaves as step 8a of 23.502 4.23.4.3 says", told := [("an I-SMF is inserted in a service request", true), ("it is the SMF behind the I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "behaves as step 8a of 23.502 4.23.4.3 says", told := [("an I-SMF is inserted in a service request", true), ("it is the SMF behind the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationAtCreationFollows23502.watch : Watch activationAtCreationFollows23502 where read := amfDeeds "activation at creation follows23502"

/-! ## The answer to the creation of a PDU session -/

/-- The code of the success in each case. -/
def createdSessionHasItsCodeCodes : List StepAnswer := [
  { ops := [.createSession], codes := [201] }]
/-- A creation that succeeds is answered with 201, also when it is for an existing PDU session, which is then only updated. -/
abbrev createdSessionHasItsCode : Rule (AmfSent "created session has its code") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x createdSessionHasItsCodeCodes).isEmpty
  demands x := (codesFor x createdSessionHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]) }
  broken := { sent := sessionAnswer .createSession 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionHasItsCode.watch : Watch createdSessionHasItsCode where read := amfMessages "created session has its code"

/-- What the answer has. -/
def createdSessionHasItsLocationRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, has := [([["(header)", "location"]], [])] }]
/-- This answer has a Location header with the URI of the PDU session. -/
abbrev createdSessionHasItsLocation : Rule (AmfSent "created session has its location") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x createdSessionHasItsLocationRows).isEmpty
  demands x := (stepsOf x createdSessionHasItsLocationRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf2.example.com/x/7")]) }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionHasItsLocation.watch : Watch createdSessionHasItsLocation where read := amfMessages "created session has its location"

/-- This answer has a body that describes the PDU session, a PduSessionCreatedData object. -/
abbrev createdSessionIsDescribed : Rule (AmfSent "created session is described") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 201 && answersTo x [.createSession]
  demands x := sessionBook.fitsType "PduSessionCreatedData" x.json
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]) }
  broken := { sent := sessionAnswer .createSession 201 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionIsDescribed.watch : Watch createdSessionIsDescribed where read := amfMessages "created session is described"

/-- What the answer has. -/
def createdSessionHasItsParametersRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, fails := ["the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["qosFlowsSetupList"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session is associated with 3GPP access or handed over to it", "the PDU session may move to EPS during its life"]], has := [([["epsPdnCnxInfo"]], []), ([["epsBearerInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session is a multi-access one"]], has := [([["maAcceptedInd"]], ["true"])] },
  { ops := [.createSession], turn := .code 201, cases := [["small data rate control applies to the PDU session"]], has := [([["smallDataRateControlEnabled"]], ["true"])] },
  { ops := [.createSession], turn := .code 201, cases := [["it is the H-SMF"]], fails := ["the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["hcnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["it is the H-SMF"]], fails := ["delivery of the data through the NEF is selected for the PDU session"], has := [([["hcnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["it is the SMF behind the I-SMF"]], fails := ["the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["cnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["it is the SMF behind the I-SMF"]], fails := ["delivery of the data through the NEF is selected for the PDU session"], has := [([["cnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session is a multi-access one", "the UE is registered over both accesses"]], has := [([["additionalCnTunnelInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the request has no GPSI", "the SMF knows a GPSI of the PDU session"]], has := [([["gpsi"]], [])] }]
/-- The answer has the QoS flows to set up, unless the Control Plane CIoT 5GS Optimisation is enabled for the PDU session; the information on the PDN connection and on each EPS bearer, when the PDU session is over 3GPP access and may move to EPS; the acceptance of a multi-access PDU session; the indication that small data rate control applies, when it does; the uplink N9 tunnel of the UPF of the anchor SMF, unless the data of a PDU session with this optimisation go through the NEF; an additional one for a multi-access PDU session of a UE registered over both accesses; and the GPSI that the SMF knows, when the request had none. -/
abbrev createdSessionHasItsParameters : Rule (AmfSent "created session has its parameters") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x createdSessionHasItsParametersRows).isEmpty
  demands x := (stepsOf x createdSessionHasItsParametersRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\",\"qosFlowsSetupList\":[{\"qfi\":1,\"qosRules\":\"AAAA\"}]}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("the Control Plane CIoT 5GS Optimisation is enabled for the PDU session", false)] }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("the request has no GPSI", true), ("the SMF knows a GPSI of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionHasItsParameters.watch : Watch createdSessionHasItsParameters where read := amfMessages "created session has its parameters"

/-- The options of the answer. -/
def createdSessionMayHaveMoreRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, has := [([["pendingUpdateInfoList"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session has an I-SMF"]], has := [([["localOffloadMgtInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, fails := ["the answer has UE_LOCATION in pendingUpdateInfoList"], has := [([["uliChangeGranularity"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session is a home-routed one with session breakout"]], has := [([["hrsboInfo"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDU session is associated with 3GPP access or handed over to it"]], has := [([["upSecurity"], ["maxIntegrityProtectedDataRate"], ["maxIntegrityProtectedDataRateDl"]], [])] }]
/-- The answer may also have the changes that need not be told at once, the information on the management of local offloading, the granularity of the location changes to report at once, the information of the home network on session breakout, and, for a PDU session over 3GPP access, the user plane security policy with the maximum integrity protected data rates. -/
abbrev createdSessionMayHaveMore : Rule (AmfSent "created session may have more") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x createdSessionMayHaveMoreRows).isEmpty
  demands x := (stepsOf x createdSessionMayHaveMoreRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\",\"pendingUpdateInfoList\":[\"UE_LOCATION\"]}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]) }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("the PDU session is associated with 3GPP access or handed over to it", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSessionMayHaveMore.watch : Watch createdSessionMayHaveMore where read := amfMessages "created session may have more"

/-- What the SMF may give. -/
def alternativeProfilesMayBeGivenDuties : List StepDuty := [
  { deed := "gives alternative QoS profiles for a QoS flow", cases := [["the QoS flow is a GBR one", "notification control is enabled for the QoS flow"]] }]
/-- The SMF may give alternative QoS profiles for each GBR QoS flow with notification control, so that the NG-RAN can accept the flow when one of them can be fulfilled. -/
abbrev alternativeProfilesMayBeGiven : Rule (AmfDeed "alternative profiles may be given") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x alternativeProfilesMayBeGivenDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives alternative QoS profiles for a QoS flow", told := [("the QoS flow is a GBR one", true), ("notification control is enabled for the QoS flow", true)], done := true }
  broken := { nfType := "SMF", deed := "gives alternative QoS profiles for a QoS flow", told := [("the QoS flow is a GBR one", true), ("notification control is enabled for the QoS flow", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeProfilesMayBeGiven.watch : Watch alternativeProfilesMayBeGiven where read := amfDeeds "alternative profiles may be given"

/-- What may differ. -/
def sessionUriMayHaveAnotherRootDuties : List StepDuty := [
  { deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", cases := [["it creates a PDU session for a V-SMF or an I-SMF"]] }]
/-- In the URI of the created PDU session, the authority and the part of the root that is particular to the deployment may be others than in the URI of the request. -/
abbrev sessionUriMayHaveAnotherRoot : Rule (AmfDeed "session uri may have another root") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionUriMayHaveAnotherRootDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", told := [("it creates a PDU session for a V-SMF or an I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the created resource a URI with another authority or deployment-specific string than the URI of the request", told := [("it creates a PDU session for a V-SMF or an I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionUriMayHaveAnotherRoot.watch : Watch sessionUriMayHaveAnotherRoot where read := amfDeeds "session uri may have another root"

/-- What the answer has in a move from EPS. -/
def movedSessionHasItsIdentityRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF"], ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"]], has := [([["pduSessionId"]], []), ([["pduSessionType"]], []), ([["sessionAmbr"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF"], ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"]], fails := ["the Control Plane CIoT 5GS Optimisation is enabled for the PDU session"], has := [([["qosFlowsSetupList"]], [])] }]
/-- In a move from EPS in idle mode and in the preparation of a handover from EPS, the answer has the PDU session identity of the PDN connection, with its type, its session AMBR and, unless the Control Plane CIoT 5GS Optimisation is enabled for it, its QoS flows. -/
abbrev movedSessionHasItsIdentity : Rule (AmfSent "moved session has its identity") where
  sources := [⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x movedSessionHasItsIdentityRows).isEmpty
  demands x := (stepsOf x movedSessionHasItsIdentityRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\",\"pduSessionId\":1,\"sessionAmbr\":{\"downlink\":\"10 Mbps\",\"uplink\":\"10 Mbps\"}}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true)] }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true), ("the Control Plane CIoT 5GS Optimisation is enabled for the PDU session", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedSessionHasItsIdentity.watch : Watch movedSessionHasItsIdentity where read := amfMessages "moved session has its identity"

/-- The options of this answer. -/
def groupsMayHelpTheTargetAmfRows : List StepContent := [
  { ops := [.createSession], turn := .code 201, cases := [["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"]], has := [([["udmGroupId"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF"]], has := [([["pcfGroupId"]], [])] }]
/-- In the preparation of a handover from EPS, the answer may have the group of the UDM and that of the PCF, which help the target AMF with its choices. -/
abbrev groupsMayHelpTheTargetAmf : Rule (AmfSent "groups may help the target amf") where
  sources := [⟨"29.502", "5.2.2.7.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x groupsMayHelpTheTargetAmfRows).isEmpty
  demands x := (stepsOf x groupsMayHelpTheTargetAmfRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\",\"udmGroupId\":\"x\",\"pduSessionId\":1,\"sessionAmbr\":{\"downlink\":\"10 Mbps\",\"uplink\":\"10 Mbps\"}}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", true)] }
  broken := { sent := sessionAnswer .createSession 201 "{\"pduSessionType\":\"IPV4\",\"sscMode\":\"1\"}" (headers := [("location", "http://smf1.example.com/nsmf-pdusession/v1/pdu-sessions/r7")]), told := [("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupsMayHelpTheTargetAmf.watch : Watch groupsMayHelpTheTargetAmf where read := amfMessages "groups may help the target amf"

/-! ## What both sides do around a creation -/

/-- What the consumer does. -/
def consumerUsesTheCreatedSessionDuties : List StepDuty := [
  { deed := "accepts an Update of the anchor SMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the answer to its creation of the PDU session has not come yet"]] },
  { deed := "stores the information on the PDN connection and on the EPS bearers", cases := [["it is the V-SMF or the I-SMF of the PDU session", "its creation of the PDU session succeeded", "the answer has epsPdnCnxInfo or epsBearerInfo"]] },
  { deed := "determines by its local policy whether the PDU session can be always on", cases := [["it is the V-SMF or the I-SMF of the PDU session", "its creation of the PDU session succeeded", "alwaysOnGranted was received with true"]] },
  { deed := "reports the failed QoS flows to the anchor SMF with an Update that has qosFlowsRelNotifyList", cases := [["it is the V-SMF or the I-SMF of the PDU session", "its creation of the PDU session succeeded", "one or more QoS flows could not be established, and others could"]] },
  { deed := "asks the anchor SMF to release the PDU session with Release", cases := [["it is the V-SMF or the I-SMF of the PDU session", "its creation of the PDU session succeeded", "no QoS flow can be established"]] },
  { deed := "forwards udmGroupId to the target AMF in SmContextCreatedData", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the answer has udmGroupId"]] },
  { deed := "forwards pcfGroupId to the target AMF in SmContextCreatedData", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the answer has pcfGroupId"]] }]
/-- The V-SMF or the I-SMF can receive an Update before the answer to its creation. It stores the information on the PDN connection and on the EPS bearers that it gets, checks by its local policy whether the PDU session can be always on when `alwaysOnGranted` is true, and reports each QoS flow that could not be set up with an Update, or has the PDU session released when none could. It passes on to the target AMF the group of the UDM and that of the PCF, when it got them in the preparation of a handover from EPS. -/
abbrev consumerUsesTheCreatedSession : Rule (AmfDeed "consumer uses the created session") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x consumerUsesTheCreatedSessionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts an Update of the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the answer to its creation of the PDU session has not come yet", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards pcfGroupId to the target AMF in SmContextCreatedData", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", true), ("the answer has pcfGroupId", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerUsesTheCreatedSession.watch : Watch consumerUsesTheCreatedSession where read := amfDeeds "consumer uses the created session"

/-- What the anchor SMF does. -/
def callbackUrisAreBuiltDuties : List StepDuty := [
  { deed := "constructs its callback URIs from the URI of the PDU session in the V-SMF or the I-SMF", cases := [["it has a request to send to the V-SMF or the I-SMF"]] }]
/-- The anchor SMF builds the callback URIs from the URI of the PDU session in the V-SMF or the I-SMF, as with `/modify` after it for an Update. -/
abbrev callbackUrisAreBuilt : Rule (AmfDeed "callback uris are built") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x callbackUrisAreBuiltDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "constructs its callback URIs from the URI of the PDU session in the V-SMF or the I-SMF", told := [("it has a request to send to the V-SMF or the I-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "constructs its callback URIs from the URI of the PDU session in the V-SMF or the I-SMF", told := [("it has a request to send to the V-SMF or the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackUrisAreBuilt.watch : Watch callbackUrisAreBuilt where read := amfDeeds "callback uris are built"

/-- The URI of the PDU session. -/
def earlyUpdateNamesTheSameSessionDuties : List StepDuty := [
  { deed := "gives in Location the URI that it gave in hsmfPduSessionUri of its Update", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it sent an Update before its answer to the creation", "it answers the creation with 201"]] }]
/-- When the anchor SMF sends an Update before its answer to the creation, the Location header of the answer has the URI that `hsmfPduSessionUri` had in the Update. -/
abbrev earlyUpdateNamesTheSameSession : Rule (AmfDeed "early update names the same session") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x earlyUpdateNamesTheSameSessionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives in Location the URI that it gave in hsmfPduSessionUri of its Update", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it sent an Update before its answer to the creation", true), ("it answers the creation with 201", true)], done := true }
  broken := { nfType := "SMF", deed := "gives in Location the URI that it gave in hsmfPduSessionUri of its Update", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it sent an Update before its answer to the creation", true), ("it answers the creation with 201", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlyUpdateNamesTheSameSession.watch : Watch earlyUpdateNamesTheSameSession where read := amfDeeds "early update names the same session"

/-- What the SMF does with this request type. -/
def existingSessionIsUpdatedDuties : List StepDuty := [
  { deed := "identifies the existing PDU session at the anchor by the PDU session identity", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] },
  { deed := "updates the existing PDU session", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] },
  { deed := "answers with the representation of the updated PDU session", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] }]
/-- For a request type that refers to an existing PDU session, for emergency or not, the SMF finds this PDU session by its identity, updates it, and gives its updated representation in the answer. -/
abbrev existingSessionIsUpdated : Rule (AmfDeed "existing session is updated") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x existingSessionIsUpdatedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "identifies the existing PDU session at the anchor by the PDU session identity", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := true }
  broken := { nfType := "SMF", deed := "answers with the representation of the updated PDU session", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingSessionIsUpdated.watch : Watch existingSessionIsUpdated where read := amfDeeds "existing session is updated"

/-- What the SMF does not do. -/
def existingSessionIsNotDoubledDuties : List StepDuty := [
  { deed := "creates a new PDU session", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"]] }]
/-- For such a request the SMF creates no new PDU session. -/
abbrev existingSessionIsNotDoubled : Rule (AmfDeed "existing session is not doubled") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x existingSessionIsNotDoubledDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "creates a new PDU session", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  broken := { nfType := "SMF", deed := "creates a new PDU session", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingSessionIsNotDoubled.watch : Watch existingSessionIsNotDoubled where read := amfDeeds "existing session is not doubled"

/-- When two contexts collide. -/
def sessionCollisionIsSeenDuties : List StepDuty := [
  { deed := "takes the request as colliding with the existing PDU session context", cases := [["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for a PDU session that is not for emergency", "a PDU session context exists with the same SUPI and the same PDU session identity"], ["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for an emergency PDU session", "a PDU session context for emergency exists with the same SUPI"], ["the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "a PDU session context for emergency exists with the same PEI"], ["the request has neither a request type nor maRequestInd", "the request is for a PDU session that is not for emergency", "a PDU session context exists with the same SUPI and the same PDU session identity"], ["the request has neither a request type nor maRequestInd", "the request is for an emergency PDU session", "a PDU session context for emergency exists with the same SUPI"], ["the request has neither a request type nor maRequestInd", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "a PDU session context for emergency exists with the same PEI"], ["the request has maRequestInd, and its access type is that of the existing PDU session context", "the request is for a PDU session that is not for emergency", "a PDU session context exists with the same SUPI and the same PDU session identity"], ["the request has maRequestInd, and its access type is that of the existing PDU session context", "the request is for an emergency PDU session", "a PDU session context for emergency exists with the same SUPI"], ["the request has maRequestInd, and its access type is that of the existing PDU session context", "the request is for an emergency PDU session", "the UE is registered for emergency without a UICC or without an authenticated SUPI", "a PDU session context for emergency exists with the same PEI"]] }]
/-- The SMF takes a creation as one that collides with an existing PDU session context when it asks for a new PDU session and meets such a context. It asks for a new one with a request type for an initial request, with neither a request type nor `maRequestInd`, or with `maRequestInd` for the access type of the existing context. It meets a context with the same SUPI and the same PDU session identity; or, for an emergency PDU session, a context for emergency with the same SUPI, or with the same PEI for a UE in emergency registration without a UICC or an authenticated SUPI. -/
abbrev sessionCollisionIsSeen : Rule (AmfDeed "session collision is seen") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionCollisionIsSeenDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the request as colliding with the existing PDU session context", told := [("the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", true), ("the request is for a PDU session that is not for emergency", true), ("a PDU session context exists with the same SUPI and the same PDU session identity", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the request as colliding with the existing PDU session context", told := [("the request type is INITIAL_REQUEST or INITIAL_EMERGENCY_REQUEST", true), ("the request is for a PDU session that is not for emergency", true), ("a PDU session context exists with the same SUPI and the same PDU session identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCollisionIsSeen.watch : Watch sessionCollisionIsSeen where read := amfDeeds "session collision is seen"

/-- When two contexts do not collide. -/
def sessionCollisionIsNotSeenElsewhereDuties : List StepDuty := [
  { deed := "takes the request as colliding with the existing PDU session context", cases := [["the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION"], ["the request has maRequestInd, and its access type is not that of the existing PDU session context"]] },
  { deed := "takes the request as colliding with the existing PDU session context", cases := [["the request is for a PDU session that is not for emergency"]], fails := ["a PDU session context exists with the same SUPI and the same PDU session identity"] },
  { deed := "takes the request as colliding with the existing PDU session context", cases := [["the request is for an emergency PDU session"]], fails := ["a PDU session context for emergency exists with the same SUPI", "a PDU session context for emergency exists with the same PEI"] }]
/-- The SMF does not take a creation as colliding when its request type refers to an existing PDU session, when it asks for a multi-access PDU session over another access than that of the existing context, or when no context has the identities in question. -/
abbrev sessionCollisionIsNotSeenElsewhere : Rule (AmfDeed "session collision is not seen elsewhere") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionCollisionIsNotSeenElsewhereDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "takes the request as colliding with the existing PDU session context", told := [("the request type is EXISTING_PDU_SESSION or EXISTING_EMERGENCY_PDU_SESSION", true)], done := false }
  broken := { nfType := "SMF", deed := "takes the request as colliding with the existing PDU session context", told := [("the request is for an emergency PDU session", true), ("a PDU session context for emergency exists with the same SUPI", false), ("a PDU session context for emergency exists with the same PEI", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCollisionIsNotSeenElsewhere.watch : Watch sessionCollisionIsNotSeenElsewhere where read := amfDeeds "session collision is not seen elsewhere"

/-- What the SMF does with a collision. -/
def collidingCreationIsANewOneDuties : List StepDuty := [
  { deed := "treats the request as a request for a new PDU session context", cases := [["the creation collides with an existing PDU session context"]] },
  { deed := "assigns a new PDU session reference that is not the one of the existing context", cases := [["the creation collides with an existing PDU session context"]] },
  { deed := "notifies the release of the existing PDU session context to its V-SMF or I-SMF with Notify Status", cases := [["the creation collides with an existing PDU session context", "the callback URI of the PDU session in the request is not the one of the existing context"]] }]
/-- The SMF treats a colliding creation as one for a new PDU session context and gives it a reference that the existing one has not. When the URI of the V-SMF or the I-SMF for the existing context is not the one of the request, it also notifies the release of the existing context there. -/
abbrev collidingCreationIsANewOne : Rule (AmfDeed "colliding creation is a new one") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collidingCreationIsANewOneDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "treats the request as a request for a new PDU session context", told := [("the creation collides with an existing PDU session context", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the release of the existing PDU session context to its V-SMF or I-SMF with Notify Status", told := [("the creation collides with an existing PDU session context", true), ("the callback URI of the PDU session in the request is not the one of the existing context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidingCreationIsANewOne.watch : Watch collidingCreationIsANewOne where read := amfDeeds "colliding creation is a new one"

/-- What should happen to the existing context. -/
def collidedSessionShouldGoDuties : List StepDuty := [
  { deed := "deletes the existing PDU session context locally before it creates the new one", cases := [["the creation collides with an existing PDU session context"]] },
  { deed := "deletes the resources of the existing PDU session context in the UPF, the PCF, the CHF and the UDM before it creates the new one", cases := [["the creation collides with an existing PDU session context"]] },
  { deed := "gives the cause REL_DUE_TO_DUPLICATE_SESSION_ID in the notification of the release", cases := [["the creation collides with an existing PDU session context", "the callback URI of the PDU session in the request is not the one of the existing context"]] }]
/-- Before it creates the new context, the SMF should delete the existing one by itself, with its resources in the UPF, the PCF, the CHF and the UDM. Its notification should have the cause REL_DUE_TO_DUPLICATE_SESSION_ID. -/
abbrev collidedSessionShouldGo : Rule (AmfDeed "collided session should go") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x collidedSessionShouldGoDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "deletes the existing PDU session context locally before it creates the new one", told := [("the creation collides with an existing PDU session context", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the cause REL_DUE_TO_DUPLICATE_SESSION_ID in the notification of the release", told := [("the creation collides with an existing PDU session context", true), ("the callback URI of the PDU session in the request is not the one of the existing context", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collidedSessionShouldGo.watch : Watch collidedSessionShouldGo where read := amfDeeds "collided session should go"

/-- What the consumer does not do. -/
def duplicateIsNotToldToTheAmfDuties : List StepDuty := [
  { deed := "notifies the status of the SM context to the AMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it was notified that the PDU session context was released because of a duplicated PDU session identity"]] }]
/-- The V-SMF or the I-SMF that gets this notification does not notify the AMF of the status of the SM context. -/
abbrev duplicateIsNotToldToTheAmf : Rule (AmfDeed "duplicate is not told to the amf") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x duplicateIsNotToldToTheAmfDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "notifies the status of the SM context to the AMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it was notified that the PDU session context was released because of a duplicated PDU session identity", true)], done := false }
  broken := { nfType := "SMF", deed := "notifies the status of the SM context to the AMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it was notified that the PDU session context was released because of a duplicated PDU session identity", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicateIsNotToldToTheAmf.watch : Watch duplicateIsNotToldToTheAmf where read := amfDeeds "duplicate is not told to the amf"

/-- What follows from the request. -/
def creationIsFollowedAtTheAnchorDuties : List StepDuty := [
  { deed := "identifies the existing PDU session to release at the anchor by the old PDU session identity", cases := [["the request type is INITIAL_REQUEST", "the request has an old PDU session identity"]] },
  { deed := "checks whether the UE deleted EPS bearers of the PDU session without notice to EPS", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "epsBearerCtxStatus was received with the creation"]] },
  { deed := "releases locally the EPS bearers that the UE deleted, with their QoS rules and QoS flow level parameters", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "epsBearerCtxStatus was received with the creation", "the UE deleted EPS bearers of the PDU session without notice to EPS"]] }]
/-- For an initial request with an old PDU session identity, the SMF finds by this identity the existing PDU session to release, to which the new one relates. With the status of the EPS bearer contexts, it checks whether the UE deleted bearers of the PDU session that EPS does not know to be deleted, and releases these bearers itself, with their QoS rules and parameters. -/
abbrev creationIsFollowedAtTheAnchor : Rule (AmfDeed "creation is followed at the anchor") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x creationIsFollowedAtTheAnchorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "identifies the existing PDU session to release at the anchor by the old PDU session identity", told := [("the request type is INITIAL_REQUEST", true), ("the request has an old PDU session identity", true)], done := true }
  broken := { nfType := "SMF", deed := "releases locally the EPS bearers that the UE deleted, with their QoS rules and QoS flow level parameters", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true), ("epsBearerCtxStatus was received with the creation", true), ("the UE deleted EPS bearers of the PDU session without notice to EPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationIsFollowedAtTheAnchor.watch : Watch creationIsFollowedAtTheAnchor where read := amfDeeds "creation is followed at the anchor"

/-- What the SMF does. -/
def unsupportedSessionEndsAfterTheMoveDuties : List StepDuty := [
  { deed := "accepts the creation of the PDU session", cases := [["an I-SMF or a V-SMF is inserted for the mobility of the UE", "a function asked for is not supported for a PDU session with an I-SMF or a V-SMF"]] },
  { deed := "releases the PDU session", cases := [["an I-SMF or a V-SMF was inserted for the mobility of the UE", "a function asked for is not supported for a PDU session with an I-SMF or a V-SMF", "the mobility procedure has ended"]] }]
/-- When an I-SMF or a V-SMF is inserted for the mobility of the UE and a function that is needed is not supported for a PDU session with one, the SMF accepts the creation, and releases the PDU session after the mobility. -/
abbrev unsupportedSessionEndsAfterTheMove : Rule (AmfDeed "unsupported session ends after the move") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x unsupportedSessionEndsAfterTheMoveDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "accepts the creation of the PDU session", told := [("an I-SMF or a V-SMF is inserted for the mobility of the UE", true), ("a function asked for is not supported for a PDU session with an I-SMF or a V-SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the PDU session", told := [("an I-SMF or a V-SMF was inserted for the mobility of the UE", true), ("a function asked for is not supported for a PDU session with an I-SMF or a V-SMF", true), ("the mobility procedure has ended", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedSessionEndsAfterTheMove.watch : Watch unsupportedSessionEndsAfterTheMove where read := amfDeeds "unsupported session ends after the move"

/-- When the SMF answers with 201. -/
def foundSessionIsCreatedDuties : List StepDuty := [
  { deed := "answers the creation of the PDU session with 201", cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "the SMF finds a PDU session for the EPS bearer identities and the S8 tunnel endpoint of the PGW", "the SMF can go on with the move"]], fails := ["the UE reported in epsBearerCtxStatus that the default EPS bearer is inactive"] },
  { deed := "answers the creation of the PDU session with 201", cases := [["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the SMF finds a PDU session for the EPS bearer identities and the S8 tunnel endpoint of the PGW", "the SMF can go on with the move"]] }]
/-- In a move from EPS in idle mode, the SMF answers with 201 when it finds a PDU session for the EPS bearer identities and the tunnel endpoint of the request, the UE does not report its default EPS bearer as inactive, and the move can go on. In the preparation of a handover from EPS, it does so when it finds the PDU session and can go on. -/
abbrev foundSessionIsCreated : Rule (AmfDeed "found session is created") where
  sources := [⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x foundSessionIsCreatedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "answers the creation of the PDU session with 201", told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true), ("the SMF finds a PDU session for the EPS bearer identities and the S8 tunnel endpoint of the PGW", true), ("the SMF can go on with the move", true), ("the UE reported in epsBearerCtxStatus that the default EPS bearer is inactive", false)], done := true }
  broken := { nfType := "SMF", deed := "answers the creation of the PDU session with 201", told := [("a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", true), ("the SMF finds a PDU session for the EPS bearer identities and the S8 tunnel endpoint of the PGW", true), ("the SMF can go on with the move", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foundSessionIsCreated.watch : Watch foundSessionIsCreated where read := amfDeeds "found session is created"

/-! ## Refused creations of a PDU session -/

/-- A creation that fails or is redirected is answered with a status code that table 6.1.3.5.3.1-3 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev sessionCreationFailureHasAListedCode : Rule (AmfSent "session creation failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.createSession]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createSession 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationFailureHasAListedCode.watch : Watch sessionCreationFailureHasAListedCode where read := amfMessages "session creation failure has a listed code"

/-- An error 4xx or 5xx to a creation is explained in a PduSessionCreateError, whose `error` has one of the application errors of this table, or one that this clause names, as its cause. -/
abbrev sessionCreationFailureIsExplained : Rule (AmfSent "session creation failure is explained") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩, ⟨"29.502", "5.2.2.7.4"⟩, ⟨"29.502", "5.2.2.7.5"⟩, ⟨"29.502", "5.2.2.7.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.createSession] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .createSession 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationFailureIsExplained.watch : Watch sessionCreationFailureIsExplained where read := amfMessages "session creation failure is explained"

/-- What the refusal has for the UE. -/
def refusedSessionAnswersTheUeRows : List StepContent := [
  { ops := [.createSession], turn := .error, asks := [(["n1SmInfoFromUe"], "")], has := [([["n1smCause"]], [])] },
  { ops := [.createSession], turn := .error, cases := [["there is information for the UE to put in the PDU Session Establishment Reject"]], has := [([["n1SmInfoToUe"]], [])] }]
/-- The refusal of a creation that had N1 SM information of the UE has the cause of the 5GSM layer that the V-SMF or the I-SMF should give to the UE. The N1 SM information that has to go to the UE in the rejection is in the refusal too. -/
abbrev refusedSessionAnswersTheUe : Rule (AmfSent "refused session answers the ue") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedSessionAnswersTheUeRows).isEmpty
  demands x := (stepsOf x refusedSessionAnswersTheUeRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"},\"n1smCause\":\"1A\"}" (headers := [("content-type", "application/json")]) (asked := "{\"n1SmInfoFromUe\":{\"contentId\":\"x\"}}") }
  broken := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"DNN_DENIED\"}}" (headers := [("content-type", "application/json")]), told := [("there is information for the UE to put in the PDU Session Establishment Reject", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedSessionAnswersTheUe.watch : Watch refusedSessionAnswersTheUe where read := amfMessages "refused session answers the ue"

/-- The refusals, each with its case. -/
def sessionCreationIsRefusedForItsReasonCases : List StepRefusal := [
  { ops := [.createSession], cases := [["the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", "a function asked for is not supported for a PDU session with an I-SMF or a V-SMF"]], code := 403, causes := ["NOT_SUPPORTED_WITH_ISMF"] },
  { ops := [.createSession], cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "the PDU session does not keep its continuity from EPS to 5GS"], ["a handover from EPS to 5GS over N26 is being prepared, and the PDU session is created at the anchor SMF", "the PDU session does not keep its continuity from EPS to 5GS"]], code := 403, causes := ["NO_EPS_5GS_CONTINUITY"] },
  { ops := [.createSession], cases := [["the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", "the UE reported in epsBearerCtxStatus that the default EPS bearer is inactive"]], code := 403, causes := ["DEFAULT_EPS_BEARER_INACTIVE"] }]
/-- The SMF gives these refusals their application error: NOT_SUPPORTED_WITH_ISMF in an establishment that the UE asks for, when a function that is asked for is not supported for a PDU session with an I-SMF or a V-SMF; NO_EPS_5GS_CONTINUITY in a move from EPS, when the PDU session cannot keep its continuity; and DEFAULT_EPS_BEARER_INACTIVE in idle mode, when the UE reports the default EPS bearer as inactive. -/
abbrev sessionCreationIsRefusedForItsReason : Rule (AmfSent "session creation is refused for its reason") where
  sources := [⟨"29.502", "5.2.2.7.1"⟩, ⟨"29.502", "5.2.2.7.2"⟩, ⟨"29.502", "5.2.2.7.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x sessionCreationIsRefusedForItsReasonCases).isEmpty
  demands x := (refusalsFor x sessionCreationIsRefusedForItsReasonCases).any (refusesSo x)
  respected := { sent := sessionAnswer .createSession 403 "{\"error\":{\"cause\":\"NOT_SUPPORTED_WITH_ISMF\"}}" (headers := [("content-type", "application/json")]), told := [("the UE asks for the establishment of a PDU session that is home-routed or has an I-SMF", true), ("a function asked for is not supported for a PDU session with an I-SMF or a V-SMF", true)] }
  broken := { sent := sessionAnswer .createSession 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the PDN connection of the UE moves from EPS to 5GS in idle mode over N26, and the PDU session is created at the anchor SMF", true), ("the UE reported in epsBearerCtxStatus that the default EPS bearer is inactive", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCreationIsRefusedForItsReason.watch : Watch sessionCreationIsRefusedForItsReason where read := amfMessages "session creation is refused for its reason"

end FiveG.Smf
