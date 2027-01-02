import FiveG.Smf.ProceduresServices

/-! How the AMF releases an SM context, and how the SMF tells the AMF of the status of one (29.502 5.2.2.4 and 5.2.2.5). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Release of an SM context -/

/-- The procedures in which an SM context is released. -/
def contextReleaseHasItsOccasionDuties : List StepDuty := [
  { deed := "releases the SM context with Release SM Context", cases := [["the I-SMF or the V-SMF changes or is removed in a registration"], ["the I-SMF changes or is removed, or the V-SMF changes, in a service request"], ["the UE deregisters"], ["the network deregisters the UE"], ["the UE and the AMF have different states for the PDU session"], ["a slice instance is no longer available for the UE and the PDU session is not activated"], ["the new AMF told the old AMF that it rejected the PDU session in a registration"], ["restrictions of mobility or of access end the PDU session"], ["an AF asked to modify the network slices of the UE"], ["the authorization of an uncrewed aerial vehicle was revoked"], ["a PDU session with an I-SMF or a V-SMF is transferred to EPS"], ["a PDU session is not transferred to EPS in a move over N26"], ["the I-SMF or the V-SMF changes or is removed in an Xn based or an N2 based handover"], ["a voice call moves from NG-RAN to UTRAN by SRVCC"], ["a residential gateway, or a device behind it, deregisters over wireline access"], ["a PDU session over wireline access is released"], ["the target AMF of a change of the AMF does not support multi-access PDU sessions, and the PDU session is one"], ["the V-SMF of a PDU session with session breakout changes or is removed"]] }]
/-- The AMF has the SM context of a PDU session released with the operation Release SM Context in each of the procedures that the clause lists. -/
abbrev contextReleaseHasItsOccasion : Rule (AmfDeed "context release has its occasion") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x contextReleaseHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases the SM context with Release SM Context", told := [("the I-SMF or the V-SMF changes or is removed in a registration", true)], done := true }
  broken := { nfType := "AMF", deed := "releases the SM context with Release SM Context", told := [("the I-SMF or the V-SMF changes or is removed in a registration", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseHasItsOccasion.watch : Watch contextReleaseHasItsOccasion where read := amfDeeds "context release has its occasion"

/-- The procedures, each with its operation. -/
def contextReleaseGoesToItsContextPurposes : List (String × SmfOp) := [
  ("the AMF releases the SM context", .releaseContext)]
/-- The release is a POST on the custom operation `release` of the SM context to delete. -/
abbrev contextReleaseGoesToItsContext : Rule (AmfSent "context release goes to its context") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantOps x contextReleaseGoesToItsContextPurposes).isEmpty
  demands x := (meantOps x contextReleaseGoesToItsContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .releaseContext "{\"cause\":\"REL_DUE_TO_HO\"}", told := [("the AMF releases the SM context", true)] }
  broken := { sent := { sessionAsk .releaseContext with request := { (sessionAsk .releaseContext).request with method := "PUT" } }, told := [("the AMF releases the SM context", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseGoesToItsContext.watch : Watch contextReleaseGoesToItsContext where read := amfMessages "context release goes to its context"

/-- What the SMF does not send. -/
def contextReleaseIsSilentDuties : List StepDuty := [
  { deed := "sends signalling towards the access network for the release of the SM context", cases := [["it releases the SM context that the AMF asked to release"]] },
  { deed := "sends signalling towards the UE for the release of the SM context", cases := [["it releases the SM context that the AMF asked to release"]] }]
/-- The SMF releases the SM context without any signalling towards the access network and the UE. -/
abbrev contextReleaseIsSilent : Rule (AmfDeed "context release is silent") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x contextReleaseIsSilentDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends signalling towards the access network for the release of the SM context", told := [("it releases the SM context that the AMF asked to release", true)], done := false }
  broken := { nfType := "SMF", deed := "sends signalling towards the UE for the release of the SM context", told := [("it releases the SM context that the AMF asked to release", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseIsSilent.watch : Watch contextReleaseIsSilent where read := amfDeeds "context release is silent"

/-- The indication of a local release. -/
def localReleaseIsIndicatedRows : List StepContent := [
  { ops := [.releaseContext], turn := .request, cases := [["the UE moves from 5GS to EPS, in idle mode or in a handover", "the PDU session is a home-routed one", "the PDU session is associated with 3GPP access", "EPS bearer identities are assigned to the PDU session"], ["the V-SMF changes in a registration"], ["the V-SMF is removed in a registration"], ["the V-SMF changes in a service request"], ["the V-SMF changes or is removed in an Xn based handover"], ["the V-SMF changes or is removed in an N2 based handover"]], has := [([["vsmfReleaseOnly"]], ["true"])] },
  { ops := [.releaseContext], turn := .request, cases := [["the UE moves from 5GS to EPS, in idle mode or in a handover", "the PDU session has an I-SMF", "EPS bearer identities are assigned to the PDU session"], ["the I-SMF changes in a registration"], ["the I-SMF is removed in a registration"], ["the I-SMF changes in a service request"], ["the I-SMF is removed in a service request"], ["the I-SMF changes in an Xn based handover"], ["the I-SMF is removed in an Xn based handover"], ["the I-SMF changes in an N2 based handover"], ["the I-SMF is removed in an N2 based handover"]], has := [([["ismfReleaseOnly"]], ["true"])] }]
/-- The release has `vsmfReleaseOnly` when the UE moves to EPS and the PDU session is a home-routed one over 3GPP access with EPS bearer identities, and when the V-SMF changes or is removed in a registration, a service request or a handover. It has `ismfReleaseOnly` when the UE moves to EPS and the PDU session has an I-SMF and EPS bearer identities, and when the I-SMF changes or is removed in one of these procedures. -/
abbrev localReleaseIsIndicated : Rule (AmfSent "local release is indicated") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x localReleaseIsIndicatedRows).isEmpty
  demands x := (stepsOf x localReleaseIsIndicatedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .releaseContext "{\"vsmfReleaseOnly\":true}", told := [("the UE moves from 5GS to EPS, in idle mode or in a handover", true), ("the PDU session is a home-routed one", true), ("the PDU session is associated with 3GPP access", true), ("EPS bearer identities are assigned to the PDU session", true)] }
  broken := { sent := sessionAsk .releaseContext, told := [("the UE moves from 5GS to EPS, in idle mode or in a handover", true), ("the PDU session has an I-SMF", true), ("EPS bearer identities are assigned to the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localReleaseIsIndicated.watch : Watch localReleaseIsIndicated where read := amfMessages "local release is indicated"

/-- The indication that is left out. -/
def wholeReleaseHasNoIndicationRows : List StepContent := [
  { ops := [.releaseContext], turn := .request, cases := [["the UE moves from 5GS to EPS, in idle mode or in a handover", "the PDU session is a home-routed one", "the PDU session is associated with 3GPP access", "no EPS bearer identity is assigned to the PDU session"]], has := [([["vsmfReleaseOnly"]], [])] },
  { ops := [.releaseContext], turn := .request, cases := [["the UE moves from 5GS to EPS, in idle mode or in a handover", "the PDU session has an I-SMF", "no EPS bearer identity is assigned to the PDU session"]], has := [([["ismfReleaseOnly"]], [])] }]
/-- When the UE moves to EPS and no EPS bearer identity is assigned to the PDU session, the release leaves the indication out, so that the PDU session is released at the anchor SMF too: `vsmfReleaseOnly` for a home-routed PDU session over 3GPP access, `ismfReleaseOnly` for one with an I-SMF. -/
abbrev wholeReleaseHasNoIndication : Rule (AmfSent "whole release has no indication") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x wholeReleaseHasNoIndicationRows).isEmpty
  demands x := (stepsOf x wholeReleaseHasNoIndicationRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .releaseContext "{\"cause\":\"REL_DUE_TO_HO\"}", told := [("the UE moves from 5GS to EPS, in idle mode or in a handover", true), ("the PDU session is a home-routed one", true), ("the PDU session is associated with 3GPP access", true), ("no EPS bearer identity is assigned to the PDU session", true)] }
  broken := { sent := sessionAsk .releaseContext "{\"ismfReleaseOnly\":true}", told := [("the UE moves from 5GS to EPS, in idle mode or in a handover", true), ("the PDU session has an I-SMF", true), ("no EPS bearer identity is assigned to the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeReleaseHasNoIndication.watch : Watch wholeReleaseHasNoIndication where read := amfMessages "whole release has no indication"

/-- What the release has. -/
def contextReleaseGivesItsCauseRows : List StepContent := [
  { ops := [.releaseContext], turn := .request, cases := [["a voice call moves from NG-RAN to UTRAN by SRVCC"]], has := [([["cause"]], ["REL_DUE_TO_PS_TO_CS_HO"])] },
  { ops := [.releaseContext], turn := .request, cases := [["the slice of the PDU session was removed from the allowed NSSAI", "the user plane connection of the PDU session is not active"]], has := [([["cause"]], ["REL_DUE_TO_SLICE_NOT_AVAILABLE"])] },
  { ops := [.releaseContext], turn := .request, cases := [["an AF asked to modify the network slices of the UE"]], has := [([["cause"]], ["REL_DUE_TO_AF_REQUESTED_SLICE_REPLACEMENT"])] },
  { ops := [.releaseContext], turn := .request, cases := [["the AMF releases the SM context", "data over a secondary RAT have to be reported"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["SECONDARY_RAT_USAGE"])] }]
/-- The release has the cause REL_DUE_TO_PS_TO_CS_HO for a call that moves from NG-RAN to UTRAN, REL_DUE_TO_SLICE_NOT_AVAILABLE for a slice that was removed from the allowed NSSAI while the user plane connection is not active, and REL_DUE_TO_AF_REQUESTED_SLICE_REPLACEMENT for a modification of the slices that an AF asked for. It has N2 SM information when the use of a secondary RAT has to be reported. -/
abbrev contextReleaseGivesItsCause : Rule (AmfSent "context release gives its cause") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x contextReleaseGivesItsCauseRows).isEmpty
  demands x := (stepsOf x contextReleaseGivesItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .releaseContext "{\"cause\":\"REL_DUE_TO_PS_TO_CS_HO\"}", told := [("a voice call moves from NG-RAN to UTRAN by SRVCC", true)] }
  broken := { sent := sessionAsk .releaseContext, told := [("the AMF releases the SM context", true), ("data over a secondary RAT have to be reported", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseGivesItsCause.watch : Watch contextReleaseGivesItsCause where read := amfMessages "context release gives its cause"

/-- What else the release has. -/
def contextReleasePassesTheDataDuties : List StepDuty := [
  { deed := "puts the data that have to go to the SMF in the release of the SM context", cases := [["the AMF releases the SM context", "there are data to pass on to the SMF"]] }]
/-- The release has every data that the AMF has to pass on to the SMF. -/
abbrev contextReleasePassesTheData : Rule (AmfDeed "context release passes the data") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x contextReleasePassesTheDataDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "puts the data that have to go to the SMF in the release of the SM context", told := [("the AMF releases the SM context", true), ("there are data to pass on to the SMF", true)], done := true }
  broken := { nfType := "AMF", deed := "puts the data that have to go to the SMF in the release of the SM context", told := [("the AMF releases the SM context", true), ("there are data to pass on to the SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleasePassesTheData.watch : Watch contextReleasePassesTheData where read := amfDeeds "context release passes the data"

/-- The code of the success in each case. -/
def releasedContextHasItsCodeCodes : List StepAnswer := [
  { ops := [.releaseContext], cases := [["there is information to return"]], codes := [200] },
  { ops := [.releaseContext], cases := [["there is no information to return"]], codes := [204] }]
/-- A release that succeeds is answered with 200 when there is information to return to the AMF, and with 204 when there is none. -/
abbrev releasedContextHasItsCode : Rule (AmfSent "released context has its code") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x releasedContextHasItsCodeCodes).isEmpty
  demands x := (codesFor x releasedContextHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .releaseContext 200 "{\"smallDataRateStatus\":{\"remainPacketsUl\":1}}", told := [("there is information to return", true)] }
  broken := { sent := sessionAnswer .releaseContext 202, told := [("there is no information to return", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedContextHasItsCode.watch : Watch releasedContextHasItsCode where read := amfMessages "released context has its code"

/-- The answer 200 has a SmContextReleasedData object. -/
abbrev releasedContextIsDescribed : Rule (AmfSent "released context is described") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 200 && answersTo x [.releaseContext]
  demands x := sessionBook.fitsType "SmContextReleasedData" x.json
  respected := { sent := sessionAnswer .releaseContext 200 "{\"smallDataRateStatus\":{}}", told := [("there is information to return", true)] }
  broken := { sent := sessionAnswer .releaseContext 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedContextIsDescribed.watch : Watch releasedContextIsDescribed where read := amfMessages "released context is described"

/-- The answer 204 has no content. -/
abbrev releaseWithoutContentIsEmpty : Rule (AmfSent "release without content is empty") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 204 && answersTo x [.releaseContext]
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .releaseContext 204 }
  broken := { sent := sessionAnswer .releaseContext 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseWithoutContentIsEmpty.watch : Watch releaseWithoutContentIsEmpty where read := amfMessages "release without content is empty"

/-- What the SMF does. -/
def localReleaseStaysLocalDuties : List StepDuty := [
  { deed := "releases its SM context and the resources of the PDU session locally", cases := [["it is the V-SMF", "vsmfReleaseOnly was received with true"], ["it is the I-SMF", "ismfReleaseOnly was received with true"]] },
  { deed := "tells the PCF in the termination of the SM policy association that the PDU session is released because of 5G-SRVCC", cases := [["the cause REL_DUE_TO_PS_TO_CS_HO was received in the release", "it has an SM policy association for the PDU session"]] },
  { deed := "passes the cause REL_DUE_TO_PS_TO_CS_HO on to the anchor SMF in the operation Release", cases := [["the cause REL_DUE_TO_PS_TO_CS_HO was received in the release", "it is the V-SMF or the I-SMF of the PDU session"]] }]
/-- The SMF releases the SM context and the resources of the PDU session. With `vsmfReleaseOnly` or `ismfReleaseOnly` at true, the V-SMF or the I-SMF does so locally. For a PDU session that ends because of a call that moves to UTRAN, the SMF tells the PCF so when it ends the SM policy association, or the V-SMF or the I-SMF passes this cause on to the anchor SMF in the operation Release. -/
abbrev localReleaseStaysLocal : Rule (AmfDeed "local release stays local") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x localReleaseStaysLocalDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases its SM context and the resources of the PDU session locally", told := [("it is the V-SMF", true), ("vsmfReleaseOnly was received with true", true)], done := true }
  broken := { nfType := "SMF", deed := "passes the cause REL_DUE_TO_PS_TO_CS_HO on to the anchor SMF in the operation Release", told := [("the cause REL_DUE_TO_PS_TO_CS_HO was received in the release", true), ("it is the V-SMF or the I-SMF of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localReleaseStaysLocal.watch : Watch localReleaseStaysLocal where read := amfDeeds "local release stays local"

/-- What is not sent. -/
def localReleaseIsNotToldToTheAnchorDuties : List StepDuty := [
  { deed := "sends signalling towards the anchor SMF for the release", cases := [["it is the V-SMF", "vsmfReleaseOnly was received with true"], ["it is the I-SMF", "ismfReleaseOnly was received with true"]] }]
/-- In this local release, the V-SMF or the I-SMF sends nothing to the anchor SMF. -/
abbrev localReleaseIsNotToldToTheAnchor : Rule (AmfDeed "local release is not told to the anchor") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x localReleaseIsNotToldToTheAnchorDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "sends signalling towards the anchor SMF for the release", told := [("it is the V-SMF", true), ("vsmfReleaseOnly was received with true", true)], done := false }
  broken := { nfType := "SMF", deed := "sends signalling towards the anchor SMF for the release", told := [("it is the V-SMF", true), ("vsmfReleaseOnly was received with true", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localReleaseIsNotToldToTheAnchor.watch : Watch localReleaseIsNotToldToTheAnchor where read := amfDeeds "local release is not told to the anchor"

/-- A release that fails or is redirected is answered with a status code that table 6.1.3.3.4.3.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev contextReleaseFailureHasAListedCode : Rule (AmfSent "context release failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.releaseContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .releaseContext 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .releaseContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseFailureHasAListedCode.watch : Watch contextReleaseFailureHasAListedCode where read := amfMessages "context release failure has a listed code"

/-- An error 4xx or 5xx to a release has problem details, with an application error that this table lists, directly or by its reference to 29.500, as its cause. -/
abbrev contextReleaseFailureIsExplained : Rule (AmfSent "context release failure is explained") where
  sources := [⟨"29.502", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.releaseContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .releaseContext 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .releaseContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextReleaseFailureIsExplained.watch : Watch contextReleaseFailureIsExplained where read := amfMessages "context release failure is explained"

/-! ## When the SMF tells of the status -/

/-- When the SMF has to tell. -/
def statusIsNotifiedDuties : List StepDuty := [
  { deed := "notifies the status of the SM context with Notify SM Context Status", cases := [["the SM context is released and no Release SM Context asked for it"], ["the SM context is moved to another system"], ["the PDU session was handed over, and its resources in the source access are released"], ["the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"], ["a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released"], ["the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred"], ["the context of an I-SMF is being transferred"], ["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"], ["the PDU session is released because its slice was inactive"], ["the establishment of the PDU session is rejected because the resources of the SMF for the slice, or for the slice and the DNN, do not suffice"], ["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed"], ["the establishment of the PDU session failed after the answer to Create SM Context"]] }]
/-- The SMF tells the AMF of the status of an SM context with Notify SM Context Status when it is released without a request to release it, when it is moved to another system, and when the PDU session changes its access or its context is transferred. -/
abbrev statusIsNotified : Rule (AmfDeed "status is notified") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x statusIsNotifiedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("the SM context is released and no Release SM Context asked for it", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("the SM context is released and no Release SM Context asked for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusIsNotified.watch : Watch statusIsNotified where read := amfDeeds "status is notified"

/-- When the SMF may tell. -/
def statusMayBeNotifiedDuties : List StepDuty := [
  { deed := "notifies the status of the SM context with Notify SM Context Status", cases := [["the SMF gives the tuning of the RAN parameters that it derived with the help of the core", "the AMF supports CARPT"], ["the SMF reports a failure of a downlink data notification"], ["an alternative anchor SMF was used in the establishment of the PDU session", "the AMF supports AASN"], ["a new SMF of the same set has taken over the control of the PDU session"]] }]
/-- The SMF may use the same operation to give the AMF the tuning of the RAN parameters that it derived, when the AMF supports CARPT; to tell of a failure of a downlink data notification; to tell that an alternative anchor SMF was used in the establishment; and, as a new SMF of the same set, to tell of the change of the SMF. -/
abbrev statusMayBeNotified : Rule (AmfDeed "status may be notified") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x statusMayBeNotifiedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("the SMF gives the tuning of the RAN parameters that it derived with the help of the core", true), ("the AMF supports CARPT", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("the SMF gives the tuning of the RAN parameters that it derived with the help of the core", true), ("the AMF supports CARPT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusMayBeNotified.watch : Watch statusMayBeNotified where read := amfDeeds "status may be notified"

/-- When the SMF does not tell. -/
def someStatusesNeedAFeatureDuties : List StepDuty := [
  { deed := "notifies the status of the SM context with Notify SM Context Status", cases := [["the SMF gives the tuning of the RAN parameters that it derived with the help of the core"]], fails := ["the AMF supports CARPT"] },
  { deed := "notifies the status of the SM context with Notify SM Context Status", cases := [["an alternative anchor SMF was used in the establishment of the PDU session"]], fails := ["the AMF supports AASN"] }]
/-- The SMF does not send the tuning of RAN parameters to an AMF that does not support CARPT, nor the notification of an alternative anchor SMF to one that does not support AASN. -/
abbrev someStatusesNeedAFeature : Rule (AmfDeed "some statuses need a feature") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x someStatusesNeedAFeatureDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("the SMF gives the tuning of the RAN parameters that it derived with the help of the core", true), ("the AMF supports CARPT", false)], done := false }
  broken := { nfType := "SMF", deed := "notifies the status of the SM context with Notify SM Context Status", told := [("an alternative anchor SMF was used in the establishment of the PDU session", true), ("the AMF supports AASN", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someStatusesNeedAFeature.watch : Watch someStatusesNeedAFeature where read := amfDeeds "some statuses need a feature"

/-- The occasions of a notification. -/
def statusGoesToTheGivenUriPurposes : List (String × SmfOp) := [
  ("the PDU session was handed over, and its resources in the source access are released", .notifyContextStatus),
  ("the PDU session was handed over, and only its SM context in the I-SMF of the source access is released", .notifyContextStatus),
  ("a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released", .notifyContextStatus),
  ("a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", .notifyContextStatus),
  ("the SMF gives the tuning of the RAN parameters that it derived with the help of the core", .notifyContextStatus),
  ("the SMF reports a failure of a downlink data notification", .notifyContextStatus),
  ("an alternative anchor SMF was used in the establishment of the PDU session", .notifyContextStatus),
  ("the anchor SMF of a PDU session without I-SMF or V-SMF changed, and the new one tells it", .notifyContextStatus),
  ("the I-SMF or the V-SMF changed, and the new one tells it", .notifyContextStatus),
  ("the anchor SMF of a PDU session with an I-SMF or a V-SMF changed", .notifyContextStatus),
  ("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", .notifyContextStatus),
  ("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", .notifyContextStatus),
  ("the PDU session is released because its slice was inactive", .notifyContextStatus),
  ("the establishment of the PDU session is rejected because the resources of the SMF for the slice, or for the slice and the DNN, do not suffice", .notifyContextStatus),
  ("the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred", .notifyContextStatus),
  ("the context of an I-SMF is being transferred", .notifyContextStatus)]
/-- The notification is a POST on the URI that the AMF gave for the status of this SM context when it subscribed. -/
abbrev statusGoesToTheGivenUri : Rule (AmfSent "status goes to the given uri") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x statusGoesToTheGivenUriPurposes).isEmpty
  demands x := (meantOps x statusGoesToTheGivenUriPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\",\"cause\":\"PDU_SESSION_HANDED_OVER\"}}", told := [("the PDU session was handed over, and its resources in the source access are released", true)] }
  broken := { sent := { sessionAsk .notifyContextStatus with request := { (sessionAsk .notifyContextStatus).request with method := "PUT" } }, told := [("the context of an I-SMF is being transferred", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusGoesToTheGivenUri.watch : Watch statusGoesToTheGivenUri where read := amfMessages "status goes to the given uri"

/-! ## What a notification says -/

/-- The status and the cause of each occasion. -/
def statusFitsItsOccasionRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["the PDU session was handed over, and its resources in the source access are released"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HANDED_OVER"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HANDED_OVER"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HAND_OVER_FAILURE"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", "the AMF supports HOFAIL"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HAND_OVER_FAILURE"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF gives the tuning of the RAN parameters that it derived with the help of the core"]], has := [([["statusInfo", "resourceStatus"]], ["UNCHANGED"]), ([["statusInfo", "cause"]], ["CN_ASSISTED_RAN_PARAMETER_TUNING"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF reports a failure of a downlink data notification"]], has := [([["statusInfo", "resourceStatus"]], ["UNCHANGED"]), ([["statusInfo", "cause"]], ["DDN_FAILURE_STATUS"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["an alternative anchor SMF was used in the establishment of the PDU session"]], has := [([["statusInfo", "resourceStatus"]], ["ALT_ANCHOR_SMF"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the anchor SMF of a PDU session without I-SMF or V-SMF changed, and the new one tells it"], ["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["CHANGED_ANCHOR_SMF"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the I-SMF or the V-SMF changed, and the new one tells it"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["CHANGED_INTERMEDIATE_SMF"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"]], has := [([["statusInfo", "resourceStatus"]], ["UNCHANGED"]), ([["statusInfo", "cause"]], ["TARGET_DNAI_NOTIFICATION"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the PDU session is released because its slice was inactive"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["REL_DUE_TO_SLICE_INACTIVITY"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the establishment of the PDU session is rejected because the resources of the SMF for the slice, or for the slice and the DNN, do not suffice"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE", "REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE_DNN"])] }]
/-- The notification has the status and the cause of its occasion. RELEASED: after a handover for the source access, after a failed handover between accesses for the target access, for a slice that was inactive, and for an establishment that lacks resources for the slice or for the slice and the DNN. UPDATED: after a handover that releases only the context in the I-SMF, after a failed handover between accesses for an AMF with HOFAIL, and when the anchor, the I-SMF or the V-SMF changed. UNCHANGED: for the tuning of RAN parameters, a failure of a downlink data notification, and a selection or removal for a DNAI. ALT_ANCHOR_SMF: for an alternative anchor SMF. -/
abbrev statusFitsItsOccasion : Rule (AmfSent "status fits its occasion") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x statusFitsItsOccasionRows).isEmpty
  demands x := (stepsOf x statusFitsItsOccasionRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\",\"cause\":\"PDU_SESSION_HANDED_OVER\"}}", told := [("the PDU session was handed over, and its resources in the source access are released", true)] }
  broken := { sent := sessionAsk .notifyContextStatus, told := [("the establishment of the PDU session is rejected because the resources of the SMF for the slice, or for the slice and the DNN, do not suffice", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusFitsItsOccasion.watch : Watch statusFitsItsOccasion where read := amfMessages "status fits its occasion"

/-- The cause of a transfer. -/
def transferTellsItsCauseRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["the context of an I-SMF is being transferred"], ["the SMF context of a PDU session without I-SMF, in the home network or in a local breakout, is being transferred"]], has := [([["statusInfo", "cause"]], ["ISMF_CONTEXT_TRANSFER", "SMF_CONTEXT_TRANSFER"])] }]
/-- In the transfer of a context, the notification has the cause ISMF_CONTEXT_TRANSFER or SMF_CONTEXT_TRANSFER. -/
abbrev transferTellsItsCause : Rule (AmfSent "transfer tells its cause") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x transferTellsItsCauseRows).isEmpty
  demands x := (stepsOf x transferTellsItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\",\"cause\":\"ISMF_CONTEXT_TRANSFER\"}}", told := [("the context of an I-SMF is being transferred", true)] }
  broken := { sent := sessionAsk .notifyContextStatus, told := [("the context of an I-SMF is being transferred", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferTellsItsCause.watch : Watch transferTellsItsCause where read := amfMessages "transfer tells its cause"

/-- What goes with the status. -/
def statusHasItsDetailsRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", "the AMF supports HOFAIL"]], has := [([["statusInfo", "anType"]], ["3GPP_ACCESS", "NON_3GPP_ACCESS"])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["an alternative anchor SMF was used in the establishment of the PDU session"]], has := [([["altAnchorSmfUri"]], [])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["an alternative anchor SMF was used in the establishment of the PDU session", "the identity of the alternative anchor SMF is available"]], has := [([["altAnchorSmfId"]], [])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the anchor SMF of a PDU session without I-SMF or V-SMF changed, and the new one tells it"]], has := [([["newSmfId"], ["(header)", "3gpp-sbi-binding"]], [])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the I-SMF or the V-SMF changed, and the new one tells it"]], has := [([["newIntermediateSmfId"], ["(header)", "3gpp-sbi-binding"]], [])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed"]], has := [([["newSmfId"]], [])] },
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"]], has := [([["targetDnaiInfo"]], [])] }]
/-- The notification also has: the access type of the PDU session after a failed handover between accesses, for an AMF with HOFAIL; the URI of the alternative anchor SMF, and its identity when it is available; the identity of the new anchor SMF, or a binding indication in a header when there is no I-SMF or V-SMF; the identity of the new I-SMF or V-SMF, or such a header; and the information on the target DNAI. -/
abbrev statusHasItsDetails : Rule (AmfSent "status has its details") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x statusHasItsDetailsRows).isEmpty
  demands x := (stepsOf x statusHasItsDetailsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"UPDATED\",\"anType\":\"3GPP_ACCESS\",\"cause\":\"PDU_SESSION_HAND_OVER_FAILURE\"}}", told := [("a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", true), ("the AMF supports HOFAIL", true)] }
  broken := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusHasItsDetails.watch : Watch statusHasItsDetails where read := amfMessages "status has its details"

/-- What is left out. -/
def unusedDnaiHasNoTargetRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", "the I-SMF is to be removed because its DNAI is not used for the PDU session any more"]], has := [([["targetDnaiInfo", "targetDnai"]], [])] }]
/-- When the I-SMF is to be removed because the PDU session no longer uses the DNAI that it serves, the information on the target DNAI has no target DNAI. -/
abbrev unusedDnaiHasNoTarget : Rule (AmfSent "unused dnai has no target") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x unusedDnaiHasNoTargetRows).isEmpty
  demands x := (stepsOf x unusedDnaiHasNoTargetRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"UNCHANGED\",\"cause\":\"TARGET_DNAI_NOTIFICATION\"},\"targetDnaiInfo\":{\"smfSelectionType\":\"CURRENT_PDU_SESSION\"}}", told := [("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", true), ("the I-SMF is to be removed because its DNAI is not used for the PDU session any more", true)] }
  broken := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"},\"targetDnaiInfo\":{\"targetDnai\":\"x\"}}", told := [("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", true), ("the I-SMF is to be removed because its DNAI is not used for the PDU session any more", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedDnaiHasNoTarget.watch : Watch unusedDnaiHasNoTarget where read := amfMessages "unused dnai has no target"

/-- An option of the notification. -/
def oldSessionMayBeNamedRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", "the PDU session is of SSC mode 3"]], has := [([["oldPduSessionRef"], ["oldSmContextRef"]], [])] }]
/-- When another SMF is to be selected for a PDU session of SSC mode 3, the notification may have the old PDU session that the anchor SMF named, or the SM context in the old SMF. -/
abbrev oldSessionMayBeNamed : Rule (AmfSent "old session may be named") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x oldSessionMayBeNamedRows).isEmpty
  demands x := (stepsOf x oldSessionMayBeNamedRows).any (hasAllOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"UNCHANGED\",\"cause\":\"TARGET_DNAI_NOTIFICATION\"},\"oldPduSessionRef\":\"http://smf2.example.com/x/7\",\"targetDnaiInfo\":{\"smfSelectionType\":\"CURRENT_PDU_SESSION\"}}", told := [("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", true), ("the PDU session is of SSC mode 3", true)] }
  broken := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", true), ("the PDU session is of SSC mode 3", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSessionMayBeNamed.watch : Watch oldSessionMayBeNamed where read := amfMessages "old session may be named"

/-- What the notification should have. -/
def oldGuamiShouldBeNamedRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .request, cases := [["the original AMF is unavailable", "the notification goes to a reselected AMF of the same set"]], has := [([["oldGuami"]], [])] }]
/-- A notification that goes to another AMF of the same set because the original one is not available should have the old GUAMI of the original AMF. -/
abbrev oldGuamiShouldBeNamed : Rule (AmfSent "old guami should be named") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := !(stepsOf x oldGuamiShouldBeNamedRows).isEmpty
  demands x := (stepsOf x oldGuamiShouldBeNamedRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"},\"oldGuami\":{\"amfId\":\"x\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}}}", told := [("the original AMF is unavailable", true), ("the notification goes to a reselected AMF of the same set", true)] }
  broken := { sent := sessionAsk .notifyContextStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the original AMF is unavailable", true), ("the notification goes to a reselected AMF of the same set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldGuamiShouldBeNamed.watch : Watch oldGuamiShouldBeNamed where read := amfMessages "old guami should be named"

/-! ## What the AMF does with a notification -/

/-- The code of the success in each case. -/
def notifiedStatusHasItsCodeCodes : List StepAnswer := [
  { ops := [.notifyContextStatus], codes := [204] }]
/-- A notification that succeeds is answered with 204. -/
abbrev notifiedStatusHasItsCode : Rule (AmfSent "notified status has its code") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(codesFor x notifiedStatusHasItsCodeCodes).isEmpty
  demands x := (codesFor x notifiedStatusHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .notifyContextStatus 204 }
  broken := { sent := sessionAnswer .notifyContextStatus 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedStatusHasItsCode.watch : Watch notifiedStatusHasItsCode where read := amfMessages "notified status has its code"

/-- This answer has no content. -/
abbrev notifiedStatusHasAnEmptyAnswer : Rule (AmfSent "notified status has an empty answer") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byNf && x.status == 204 && answersTo x [.notifyContextStatus]
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .notifyContextStatus 204 }
  broken := { sent := sessionAnswer .notifyContextStatus 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedStatusHasAnEmptyAnswer.watch : Watch notifiedStatusHasAnEmptyAnswer where read := amfMessages "notified status has an empty answer"

/-- What each side does. -/
def amfFollowsTheStatusDuties : List StepDuty := [
  { deed := "releases its association with the SMF for the PDU session", cases := [["it is the AMF", "the SMF notified the status RELEASED"]] },
  { deed := "releases the EPS bearer identities assigned to the PDU session", cases := [["it is the AMF", "the SMF notified the status RELEASED"]] },
  { deed := "changes the access type of the PDU session to the anType of the notification", cases := [["it is the AMF", "the SMF notified the status UPDATED with anType"]] },
  { deed := "removes its resources associated with the SM context in the I-SMF", cases := [["it is the AMF", "the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"]] },
  { deed := "removes its resources associated with the PDU session", cases := [["it is the I-SMF", "the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"]] }]
/-- When the notification says that the SM context is released, the AMF releases its association with the SMF for the PDU session and the EPS bearer identities assigned to it. When it says that the context is updated, with an access type, the AMF changes the access type of the PDU session to this one. When only the context in the I-SMF of the source access is released, the AMF removes its resources for this context, and the I-SMF its own for the PDU session. -/
abbrev amfFollowsTheStatus : Rule (AmfDeed "amf follows the status") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x amfFollowsTheStatusDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "releases its association with the SMF for the PDU session", told := [("it is the AMF", true), ("the SMF notified the status RELEASED", true)], done := true }
  broken := { nfType := "AMF", deed := "removes its resources associated with the PDU session", told := [("it is the I-SMF", true), ("the PDU session was handed over, and only its SM context in the I-SMF of the source access is released", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFollowsTheStatus.watch : Watch amfFollowsTheStatus where read := amfDeeds "amf follows the status"

/-- What the AMF does not do. -/
def handedOverSessionStaysInTheAmfDuties : List StepDuty := [
  { deed := "releases the PDU session in the AMF", cases := [["it is the AMF", "the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"]] }]
/-- In this last case the AMF does not release the PDU session. -/
abbrev handedOverSessionStaysInTheAmf : Rule (AmfDeed "handed over session stays in the amf") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x handedOverSessionStaysInTheAmfDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "releases the PDU session in the AMF", told := [("it is the AMF", true), ("the PDU session was handed over, and only its SM context in the I-SMF of the source access is released", true)], done := false }
  broken := { nfType := "AMF", deed := "releases the PDU session in the AMF", told := [("it is the AMF", true), ("the PDU session was handed over, and only its SM context in the I-SMF of the source access is released", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverSessionStaysInTheAmf.watch : Watch handedOverSessionStaysInTheAmf where read := amfDeeds "handed over session stays in the amf"

/-- What the AMF should do. -/
def exhaustedSmfShouldWaitDuties : List StepDuty := [
  { deed := "gives the SMF instance a lower priority for a short time in the selection for the same slice, DNN or both", cases := [["the SMF notified a release for lack of resources for the slice, or for the slice and the DNN"]] }]
/-- After a notification that the resources of the SMF for the slice, or for the slice and the DNN, do not suffice, the AMF should give this SMF instance a lower priority for a short time when it selects an SMF for later PDU sessions to the same slice, DNN or both. -/
abbrev exhaustedSmfShouldWait : Rule (AmfDeed "exhausted smf should wait") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x exhaustedSmfShouldWaitDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "gives the SMF instance a lower priority for a short time in the selection for the same slice, DNN or both", told := [("the SMF notified a release for lack of resources for the slice, or for the slice and the DNN", true)], done := true }
  broken := { nfType := "AMF", deed := "gives the SMF instance a lower priority for a short time in the selection for the same slice, DNN or both", told := [("the SMF notified a release for lack of resources for the slice, or for the slice and the DNN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exhaustedSmfShouldWait.watch : Watch exhaustedSmfShouldWait where read := amfDeeds "exhausted smf should wait"

/-- A notification that fails or is redirected is answered with a status code that the table of this notification lists, or with an error code that 29.500 makes mandatory for POST. The clause names table 6.1.3.7.3.1-2, which is that of the status of a PDU session; the one of this operation stands in 6.1.5.2.2. -/
abbrev contextStatusFailureHasAListedCode : Rule (AmfSent "context status failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := failsIn x [.notifyContextStatus]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .notifyContextStatus 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .notifyContextStatus 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextStatusFailureHasAListedCode.watch : Watch contextStatusFailureHasAListedCode where read := amfMessages "context status failure has a listed code"

/-- An error 4xx or 5xx to a notification has problem details with an application error as its cause. -/
abbrev contextStatusFailureIsExplained : Rule (AmfSent "context status failure is explained") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := failsIn x [.notifyContextStatus] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .notifyContextStatus 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .notifyContextStatus 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextStatusFailureIsExplained.watch : Watch contextStatusFailureIsExplained where read := amfMessages "context status failure is explained"

/-- The answers that redirect. -/
def notificationMayBeRedirectedRows : List StepContent := [
  { ops := [.notifyContextStatus], turn := .code 307, cases := [["another consumer can handle the notification"]], has := [([["(header)", "location"]], [])] },
  { ops := [.notifyContextStatus], turn := .code 308, cases := [["another consumer can handle the notification"]], has := [([["(header)", "location"]], [])] }]
/-- The AMF may answer with 307 or 308 and the URI of another consumer that can handle the notification. -/
abbrev notificationMayBeRedirected : Rule (AmfSent "notification may be redirected") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x notificationMayBeRedirectedRows).isEmpty
  demands x := (stepsOf x notificationMayBeRedirectedRows).any (hasAllOf x)
  respected := { sent := sessionAnswer .notifyContextStatus 307 "" (headers := [("location", "http://smf2.example.com/x/7")]), told := [("another consumer can handle the notification", true)] }
  broken := { sent := sessionAnswer .notifyContextStatus 308, told := [("another consumer can handle the notification", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationMayBeRedirected.watch : Watch notificationMayBeRedirected where read := amfMessages "notification may be redirected"

/-- What the SMF does. -/
def redirectedNotificationIsSentAgainDuties : List StepDuty := [
  { deed := "uses the URI of the redirection for its later notifications", cases := [["the AMF answered the notification with 307 or 308"]] },
  { deed := "sends the notification again to the URI of the redirection", cases := [["the AMF answered the notification with 307 or 308"]] },
  { deed := "replaces the authority of the notification URI by an alternate or backup address of the AMF", cases := [["a new AMF requires the notifications, as the SMF has learnt from an error, a notice of the AMF or the failure of a link", "it knows an alternate or backup address for notifications"]] },
  { deed := "uses the notification URI with the new authority for its later notifications", cases := [["a new AMF requires the notifications, as the SMF has learnt from an error, a notice of the AMF or the failure of a link", "it knows an alternate or backup address for notifications"]] },
  { deed := "sends the notification again to the URI with the new authority", cases := [["a new AMF requires the notifications, as the SMF has learnt from an error, a notice of the AMF or the failure of a link", "it knows an alternate or backup address for notifications"]] }]
/-- After a 307 or a 308, the SMF takes the URI of the answer for its later notifications and sends this one again to it. When it learns that a new AMF needs the notifications, and knows another or a backup address, it puts this address in the place of the authority of the URI, uses the result from then on, and sends the notification again to it. -/
abbrev redirectedNotificationIsSentAgain : Rule (AmfDeed "redirected notification is sent again") where
  sources := [⟨"29.502", "5.2.2.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x redirectedNotificationIsSentAgainDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the URI of the redirection for its later notifications", told := [("the AMF answered the notification with 307 or 308", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the notification again to the URI with the new authority", told := [("a new AMF requires the notifications, as the SMF has learnt from an error, a notice of the AMF or the failure of a link", true), ("it knows an alternate or backup address for notifications", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedNotificationIsSentAgain.watch : Watch redirectedNotificationIsSentAgain where read := amfDeeds "redirected notification is sent again"

end FiveG.Smf
