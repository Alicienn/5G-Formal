import FiveG.Smf.ProceduresServices

/-! What else an SM context is updated for: the release of the PDU session that the AMF asks for, the tunnels for forwarding, the suspension and the resumption of the user plane connection, and what the AMF has to tell (29.502 5.2.2.3.10 to 5.2.2.3.29). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The requests of these procedures -/

/-- The procedures, each with its operation. -/
def otherUpdatesGoToTheirContextPurposes : List (String × SmfOp) := [
  ("the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration", .updateContext),
  ("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", .updateContext),
  ("the AMF asks to release the PDU session because its slice is not available", .updateContext),
  ("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", .updateContext),
  ("the target I-SMF or SMF asks the source one to remove the indirect data forwarding tunnels of a cancelled N2 based handover", .updateContext),
  ("the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data", .updateContext),
  ("the AMF asks to suspend the user plane connection of the PDU session", .updateContext),
  ("the AMF asks to resume the user plane connection of a suspended PDU session", .updateContext),
  ("the AMF asks to release the PDU session because the authentication for its slice failed or was revoked", .updateContext),
  ("the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", .updateContext),
  ("the AMF asks to release the PDU session because its indication for the control plane only does not apply any more", .updateContext),
  ("the AMF asks to release the PDU session because the operator determined barring changed", .updateContext),
  ("the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers", .updateContext),
  ("the AMF passes on a remote UE report of a UE that relays others", .updateContext),
  ("the AMF asks to release the PDU session at another V-SMF or I-SMF of the set because the first one failed", .updateContext),
  ("the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core", .updateContext),
  ("the AMF asks to resume the user plane connection of an inactive UE that can be reached again", .updateContext),
  ("the AMF asks to release the PDU session because its network slice instance is not available", .updateContext),
  ("the AMF asks to release the PDU session because the mobile base station relay is not authorized", .updateContext),
  ("the AMF has found another UDM group for the UE whose subscription data were moved", .updateContext),
  ("the AMF tells that the resynchronization of its restored data started for the UE", .updateContext)]
/-- The requests of these procedures update an SM context that exists: each is a POST on the custom operation `modify` of this context. -/
abbrev otherUpdatesGoToTheirContext : Rule (AmfSent "other updates go to their context") where
  sources := [⟨"29.502", "5.2.2.3.10"⟩, ⟨"29.502", "5.2.2.3.11"⟩, ⟨"29.502", "5.2.2.3.12"⟩, ⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.15"⟩,
    ⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.17"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.19"⟩, ⟨"29.502", "5.2.2.3.20"⟩, ⟨"29.502", "5.2.2.3.21"⟩, ⟨"29.502", "5.2.2.3.22"⟩,
    ⟨"29.502", "5.2.2.3.23"⟩, ⟨"29.502", "5.2.2.3.24"⟩, ⟨"29.502", "5.2.2.3.25"⟩, ⟨"29.502", "5.2.2.3.26"⟩, ⟨"29.502", "5.2.2.3.27"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantOps x otherUpdatesGoToTheirContextPurposes).isEmpty
  demands x := (meantOps x otherUpdatesGoToTheirContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .updateContext "{\"pei\":\"imei-123456789012345\",\"release\":true,\"cause\":\"REL_DUE_TO_REACTIVATION\"}", told := [("the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration", true)] }
  broken := { sent := { sessionAsk .updateContext with request := { (sessionAsk .updateContext).request with method := "PUT" } }, told := [("the AMF tells that the resynchronization of its restored data started for the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUpdatesGoToTheirContext.watch : Watch otherUpdatesGoToTheirContext where read := amfMessages "other updates go to their context"

/-- The code of the success in each case. -/
def otherUpdatesHaveTheirCodeCodes : List StepAnswer := [
  { ops := [.updateContext], cases := [["the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration"], ["the AMF asks to release the PDU session because an initial request came with the same PDU session identity"], ["the AMF asks to release the PDU session because its slice is not available"], ["the AMF asks to release the PDU session because the authentication for its slice failed or was revoked"], ["the AMF asks to release the PDU session because its indication for the control plane only does not apply any more"], ["the AMF asks to release the PDU session because the operator determined barring changed"], ["the AMF asks to release the PDU session at another V-SMF or I-SMF of the set because the first one failed"], ["the AMF asks to release the PDU session because its network slice instance is not available"], ["the AMF asks to release the PDU session because the mobile base station relay is not authorized"], ["the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode"], ["the AMF has found another UDM group for the UE whose subscription data were moved"], ["the AMF tells that the resynchronization of its restored data started for the UE"]], codes := [200, 204] },
  { ops := [.updateContext], cases := [["the target I-SMF or SMF asks the source one to remove the indirect data forwarding tunnels of a cancelled N2 based handover"], ["the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data"]], codes := [204] },
  { ops := [.updateContext], cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover"], ["the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers"], ["the AMF asks to suspend the user plane connection of the PDU session"], ["the AMF asks to resume the user plane connection of a suspended PDU session"], ["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again"], ["the AMF passes on a remote UE report of a UE that relays others"]], codes := [200] }]
/-- These requests are answered with 200 or 204 when they succeed: with 204 alone for the removal of indirect tunnels and for the forwarding of data that are buffered at the I-UPF; with 200 alone for tunnels to set up, for a suspension or a resumption, and for a remote UE report. -/
abbrev otherUpdatesHaveTheirCode : Rule (AmfSent "other updates have their code") where
  sources := [⟨"29.502", "5.2.2.3.10"⟩, ⟨"29.502", "5.2.2.3.11"⟩, ⟨"29.502", "5.2.2.3.12"⟩, ⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.15"⟩,
    ⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.17"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.19"⟩, ⟨"29.502", "5.2.2.3.20"⟩, ⟨"29.502", "5.2.2.3.21"⟩, ⟨"29.502", "5.2.2.3.22"⟩,
    ⟨"29.502", "5.2.2.3.23"⟩, ⟨"29.502", "5.2.2.3.24"⟩, ⟨"29.502", "5.2.2.3.25"⟩, ⟨"29.502", "5.2.2.3.26"⟩, ⟨"29.502", "5.2.2.3.27"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x otherUpdatesHaveTheirCodeCodes).isEmpty
  demands x := (codesFor x otherUpdatesHaveTheirCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATED\"}", told := [("the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration", true)] }
  broken := { sent := sessionAnswer .updateContext 202, told := [("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUpdatesHaveTheirCode.watch : Watch otherUpdatesHaveTheirCode where read := amfMessages "other updates have their code"

/-- When one of these updates fails or is redirected, it is answered with a status code that table 6.1.3.3.4.2.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev otherUpdateFailureHasAListedCode : Rule (AmfSent "other update failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.3.10"⟩, ⟨"29.502", "5.2.2.3.11"⟩, ⟨"29.502", "5.2.2.3.12"⟩, ⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.15"⟩,
    ⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.17"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.19"⟩, ⟨"29.502", "5.2.2.3.20"⟩, ⟨"29.502", "5.2.2.3.21"⟩, ⟨"29.502", "5.2.2.3.22"⟩,
    ⟨"29.502", "5.2.2.3.23"⟩, ⟨"29.502", "5.2.2.3.24"⟩, ⟨"29.502", "5.2.2.3.25"⟩, ⟨"29.502", "5.2.2.3.26"⟩, ⟨"29.502", "5.2.2.3.27"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUpdateFailureHasAListedCode.watch : Watch otherUpdateFailureHasAListedCode where read := amfMessages "other update failure has a listed code"

/-- An error 4xx or 5xx to such an update is explained in a SmContextUpdateError, with an application error of this table as its cause. -/
abbrev otherUpdateFailureIsExplained : Rule (AmfSent "other update failure is explained") where
  sources := [⟨"29.502", "5.2.2.3.10"⟩, ⟨"29.502", "5.2.2.3.11"⟩, ⟨"29.502", "5.2.2.3.12"⟩, ⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.15"⟩,
    ⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.17"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.19"⟩, ⟨"29.502", "5.2.2.3.20"⟩, ⟨"29.502", "5.2.2.3.21"⟩, ⟨"29.502", "5.2.2.3.22"⟩,
    ⟨"29.502", "5.2.2.3.23"⟩, ⟨"29.502", "5.2.2.3.24"⟩, ⟨"29.502", "5.2.2.3.25"⟩, ⟨"29.502", "5.2.2.3.26"⟩, ⟨"29.502", "5.2.2.3.27"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.updateContext] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]) }
  broken := { sent := sessionAnswer .updateContext 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUpdateFailureIsExplained.watch : Watch otherUpdateFailureIsExplained where read := amfMessages "other update failure is explained"

/-- When the answer is an error. -/
def whatCannotBeDoneIsAnErrorDuties : List StepDuty := [
  { deed := "answers with an error 4xx or 5xx", cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", "the source SMF cannot set up the tunnels"], ["the target I-SMF or SMF asks the source one to remove the indirect data forwarding tunnels of a cancelled N2 based handover", "the SMF cannot remove the tunnels"], ["the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data", "the old I-SMF cannot have the buffered data forwarded"], ["the AMF asks to resume the user plane connection of a suspended PDU session", "the SMF cannot resume the user plane connection"], ["the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", "the SMF cannot forward the buffered data"], ["the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers", "the source I-SMF cannot set up the tunnels"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the SMF cannot resume the user plane connection"]] }]
/-- When the SMF cannot go on with a request for tunnels, for the forwarding of data or for the resumption of the user plane connection, it answers with an error. -/
abbrev whatCannotBeDoneIsAnError : Rule (AmfDeed "what cannot be done is an error") where
  sources := [⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.21"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x whatCannotBeDoneIsAnErrorDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", true), ("the source SMF cannot set up the tunnels", true)], done := true }
  broken := { nfType := "SMF", deed := "answers with an error 4xx or 5xx", told := [("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", true), ("the source SMF cannot set up the tunnels", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whatCannotBeDoneIsAnError.watch : Watch whatCannotBeDoneIsAnError where read := amfDeeds "what cannot be done is an error"

/-! ## Releases that the AMF asks for -/

/-- The cause in each case. -/
def releaseIsAskedForWithItsCauseRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_REACTIVATION"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because an initial request came with the same PDU session identity"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_DUPLICATE_SESSION_ID"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because its slice is not available"]], has := [([["release"]], ["true"]), ([["cause"]], ["S_NSSAI_CONGESTION", "REL_DUE_TO_SLICE_NOT_AVAILABLE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because the authentication for its slice failed or was revoked"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_SLICE_NOT_AUTHORIZED"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because its indication for the control plane only does not apply any more"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_CP_ONLY_NOT_APPLICABLE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because the operator determined barring changed"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_SUBSCRIPTION_CHANGE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session at another V-SMF or I-SMF of the set because the first one failed"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_SMF_NOT_SUPPORT_PSETR"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because its network slice instance is not available"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_NSI_NOT_AVAILABLE"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because the mobile base station relay is not authorized"]], has := [([["release"]], ["true"]), ([["cause"]], ["REL_DUE_TO_MBSR_NOT_AUTHORIZED"])] }]
/-- An update with which the AMF asks for the release of a PDU session has `release` at true and the cause of its case: a P-CSCF restoration, an identity that came again in an initial request, a slice that is congested or not available, a slice for which the UE is not authorized, an indication for the control plane only that does not apply any more, a change of the operator determined barring, a V-SMF or I-SMF that failed, a network slice instance that is not available, or a mobile base station relay that is not authorized. -/
abbrev releaseIsAskedForWithItsCause : Rule (AmfSent "release is asked for with its cause") where
  sources := [⟨"29.502", "5.2.2.3.10"⟩, ⟨"29.502", "5.2.2.3.11"⟩, ⟨"29.502", "5.2.2.3.12"⟩, ⟨"29.502", "5.2.2.3.17"⟩, ⟨"29.502", "5.2.2.3.19"⟩, ⟨"29.502", "5.2.2.3.20"⟩, ⟨"29.502", "5.2.2.3.23"⟩,
    ⟨"29.502", "5.2.2.3.26"⟩, ⟨"29.502", "5.2.2.3.27"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x releaseIsAskedForWithItsCauseRows).isEmpty
  demands x := (stepsOf x releaseIsAskedForWithItsCauseRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"release\":true,\"cause\":\"REL_DUE_TO_REACTIVATION\"}", told := [("the AMF asks to release the PDU session for its reactivation in a P-CSCF restoration", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to release the PDU session because the mobile base station relay is not authorized", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseIsAskedForWithItsCause.watch : Watch releaseIsAskedForWithItsCause where read := amfMessages "release is asked for with its cause"

/-- What each side does. -/
def duplicatedSessionIsReleasedDuties : List StepDuty := [
  { deed := "asks the SMF to release the existing PDU session", cases := [["it is the AMF", "an initial request came with the identity of a PDU session that the AMF already has for the UE"]] },
  { deed := "releases its stored context of the PDU session", cases := [["it is the AMF", "the AMF asks to release the PDU session because an initial request came with the same PDU session identity", "the SMF notified that the SM context was deleted"]] },
  { deed := "goes on with the initial request", cases := [["it is the AMF", "the AMF asks to release the PDU session because an initial request came with the same PDU session identity", "the SMF notified that the SM context was deleted"]] },
  { deed := "starts the release of the PDU session, with its resources in the UPF, the PCF, the CHF and the UDM", cases := [["it is the SMF", "the AMF asks to release the PDU session because an initial request came with the same PDU session identity"]] }]
/-- When an initial request comes with the identity of a PDU session that the AMF already has for the UE, the AMF asks the SMF to release this PDU session. Once the SMF has notified that the SM context is deleted, the AMF releases its own context of the PDU session and goes on with the initial request. The SMF starts the release of the PDU session, with its resources in the UPF, the PCF, the CHF and the UDM. -/
abbrev duplicatedSessionIsReleased : Rule (AmfDeed "duplicated session is released") where
  sources := [⟨"29.502", "5.2.2.3.11"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x duplicatedSessionIsReleasedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to release the existing PDU session", told := [("it is the AMF", true), ("an initial request came with the identity of a PDU session that the AMF already has for the UE", true)], done := true }
  broken := { nfType := "AMF", deed := "starts the release of the PDU session, with its resources in the UPF, the PCF, the CHF and the UDM", told := [("it is the SMF", true), ("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicatedSessionIsReleased.watch : Watch duplicatedSessionIsReleased where read := amfDeeds "duplicated session is released"

/-- What has to wait. -/
def initialRequestWaitsForTheReleaseDuties : List StepDuty := [
  { deed := "releases its stored context of the PDU session", cases := [["it is the AMF", "the AMF asks to release the PDU session because an initial request came with the same PDU session identity"]], fails := ["the SMF notified that the SM context was deleted"] },
  { deed := "goes on with the initial request", cases := [["it is the AMF", "the AMF asks to release the PDU session because an initial request came with the same PDU session identity"]], fails := ["the SMF notified that the SM context was deleted"] }]
/-- Before this notification, the AMF neither releases its context of the PDU session nor goes on with the initial request. -/
abbrev initialRequestWaitsForTheRelease : Rule (AmfDeed "initial request waits for the release") where
  sources := [⟨"29.502", "5.2.2.3.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x initialRequestWaitsForTheReleaseDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "releases its stored context of the PDU session", told := [("it is the AMF", true), ("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", true), ("the SMF notified that the SM context was deleted", false)], done := false }
  broken := { nfType := "AMF", deed := "goes on with the initial request", told := [("it is the AMF", true), ("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", true), ("the SMF notified that the SM context was deleted", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialRequestWaitsForTheRelease.watch : Watch initialRequestWaitsForTheRelease where read := amfDeeds "initial request waits for the release"

/-- What the SMF should do. -/
def duplicatedSessionShouldLeaveTheRanDuties : List StepDuty := [
  { deed := "asks the access network to release the resources of the existing PDU session", cases := [["the AMF asks to release the PDU session because an initial request came with the same PDU session identity", "the user plane connection of the existing PDU session is active"]] }]
/-- When the user plane connection of this PDU session is active, the SMF should also ask the access network to release its resources. -/
abbrev duplicatedSessionShouldLeaveTheRan : Rule (AmfDeed "duplicated session should leave the ran") where
  sources := [⟨"29.502", "5.2.2.3.11"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x duplicatedSessionShouldLeaveTheRanDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the access network to release the resources of the existing PDU session", told := [("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", true), ("the user plane connection of the existing PDU session is active", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the access network to release the resources of the existing PDU session", told := [("the AMF asks to release the PDU session because an initial request came with the same PDU session identity", true), ("the user plane connection of the existing PDU session is active", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicatedSessionShouldLeaveTheRan.watch : Watch duplicatedSessionShouldLeaveTheRan where read := amfDeeds "duplicated session should leave the ran"

/-- What the AMF does. -/
def unavailableSliceEndsItsSessionsDuties : List StepDuty := [
  { deed := "asks the SMF to release the PDU session", cases := [["it is the AMF", "the slice of the PDU session was detected as not available"]] }]
/-- When the AMF finds that a slice is not available, as when it is congested or put out of operation, it asks the SMF to release each PDU session of this slice. -/
abbrev unavailableSliceEndsItsSessions : Rule (AmfDeed "unavailable slice ends its sessions") where
  sources := [⟨"29.502", "5.2.2.3.12"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x unavailableSliceEndsItsSessionsDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to release the PDU session", told := [("it is the AMF", true), ("the slice of the PDU session was detected as not available", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to release the PDU session", told := [("it is the AMF", true), ("the slice of the PDU session was detected as not available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailableSliceEndsItsSessions.watch : Watch unavailableSliceEndsItsSessions where read := amfDeeds "unavailable slice ends its sessions"

/-- What the AMF may do. -/
def replacedSliceMayEndASessionDuties : List StepDuty := [
  { deed := "asks the SMF to release the PDU session because its slice is not available", cases := [["it is the AMF", "the slice of the PDU session is being replaced", "the PDU session cannot be kept with the other slice"]] }]
/-- The AMF may ask for such a release also when a slice is being replaced and it finds that the PDU session cannot be kept with the other slice. -/
abbrev replacedSliceMayEndASession : Rule (AmfDeed "replaced slice may end a session") where
  sources := [⟨"29.502", "5.2.2.3.12"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x replacedSliceMayEndASessionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to release the PDU session because its slice is not available", told := [("it is the AMF", true), ("the slice of the PDU session is being replaced", true), ("the PDU session cannot be kept with the other slice", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to release the PDU session because its slice is not available", told := [("it is the AMF", true), ("the slice of the PDU session is being replaced", true), ("the PDU session cannot be kept with the other slice", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacedSliceMayEndASession.watch : Watch replacedSliceMayEndASession where read := amfDeeds "replaced slice may end a session"

/-- An option of the request. -/
def ranReleaseMayBeSkippedRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to release the PDU session because its slice is not available"]], has := [([["skipN2PduSessionResRelInd"]], ["true"])] }]
/-- In a release for a slice that is not available, the AMF may tell the SMF to leave out the release of the resources in the NG-RAN. -/
abbrev ranReleaseMayBeSkipped : Rule (AmfSent "ran release may be skipped") where
  sources := [⟨"29.502", "5.2.2.3.12"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x ranReleaseMayBeSkippedRows).isEmpty
  demands x := (stepsOf x ranReleaseMayBeSkippedRows).any (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"skipN2PduSessionResRelInd\":true,\"release\":true,\"cause\":\"S_NSSAI_CONGESTION\"}", told := [("the AMF asks to release the PDU session because its slice is not available", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to release the PDU session because its slice is not available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranReleaseMayBeSkipped.watch : Watch ranReleaseMayBeSkipped where read := amfMessages "ran release may be skipped"

/-- What the AMF may do. -/
def failedPartMayEndTheSessionDuties : List StepDuty := [
  { deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", cases := [["the V-SMF or the I-SMF has failed", "the V-SMF or the I-SMF supports DLSET", "the anchor SMF does not support PSETR"]] }]
/-- When the AMF detects that the V-SMF or the I-SMF failed, while this one supports DLSET and the anchor SMF does not support PSETR, it may ask another V-SMF or I-SMF of the same set to release the PDU session. -/
abbrev failedPartMayEndTheSession : Rule (AmfDeed "failed part may end the session") where
  sources := [⟨"29.502", "5.2.2.3.23"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x failedPartMayEndTheSessionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", told := [("the V-SMF or the I-SMF has failed", true), ("the V-SMF or the I-SMF supports DLSET", true), ("the anchor SMF does not support PSETR", true)], done := true }
  broken := { nfType := "AMF", deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", told := [("the V-SMF or the I-SMF has failed", true), ("the V-SMF or the I-SMF supports DLSET", true), ("the anchor SMF does not support PSETR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPartMayEndTheSession.watch : Watch failedPartMayEndTheSession where read := amfDeeds "failed part may end the session"

/-- When it is not asked. -/
def otherPartIsAskedOnlyAfterAFailureDuties : List StepDuty := [
  { deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", cases := [[]], fails := ["the V-SMF or the I-SMF has failed"] },
  { deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", cases := [[]], fails := ["the V-SMF or the I-SMF supports DLSET"] },
  { deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", cases := [[]], fails := ["the anchor SMF does not support PSETR"] }]
/-- The AMF does not ask for this release when the V-SMF or the I-SMF has not failed or does not support DLSET, or when the anchor SMF supports PSETR. -/
abbrev otherPartIsAskedOnlyAfterAFailure : Rule (AmfDeed "other part is asked only after a failure") where
  sources := [⟨"29.502", "5.2.2.3.23"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x otherPartIsAskedOnlyAfterAFailureDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", told := [("the V-SMF or the I-SMF has failed", false)], done := false }
  broken := { nfType := "AMF", deed := "asks another V-SMF or I-SMF of the same set to release the PDU session", told := [("the anchor SMF does not support PSETR", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPartIsAskedOnlyAfterAFailure.watch : Watch otherPartIsAskedOnlyAfterAFailure where read := amfDeeds "other part is asked only after a failure"

/-! ## Tunnels for forwarding -/

/-- What the request has. -/
def forwardingTunnelsAreAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover"]], has := [([["dataForwarding"]], ["true"])] },
  { ops := [.updateContext], turn := .request, cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", "downlink tunnels for indirect forwarding between the I-UPFs are asked for"]], has := [([["n9DlForwardingTnlList"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", "uplink tunnels for indirect forwarding between the I-UPFs are asked for"]], has := [([["n9UlForwardingTnlList"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the target I-SMF or SMF asks the source one to remove the indirect data forwarding tunnels of a cancelled N2 based handover"]], has := [([["dataForwarding"]], ["false"])] },
  { ops := [.updateContext], turn := .request, cases := [["the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data"]], has := [([["n9ForwardingTunnel"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers"]], has := [([["dataForwarding"]], ["true"]), ([["n9DlForwardingTunnel"]], [])] }]
/-- The new I-SMF or SMF asks the one that served the PDU session before. To set up indirect tunnels in an N2 based handover, it sends `dataForwarding` at true with the downlink and the uplink N9 tunnels of the target I-UPF, for each direction that it asks for; to remove them, `dataForwarding` at false. To get the buffered downlink data, it sends the tunnel endpoint that receives them. To set up N9 tunnels between branching points or uplink classifiers, it sends `dataForwarding` at true with the downlink tunnel of the target one. -/
abbrev forwardingTunnelsAreAskedFor : Rule (AmfSent "forwarding tunnels are asked for") where
  sources := [⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.18"⟩, ⟨"29.502", "5.2.2.3.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x forwardingTunnelsAreAskedForRows).isEmpty
  demands x := (stepsOf x forwardingTunnelsAreAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"dataForwarding\":true}", told := [("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingTunnelsAreAskedFor.watch : Watch forwardingTunnelsAreAskedFor where read := amfMessages "forwarding tunnels are asked for"

/-- What the request has. -/
def bufferedDataGoToEpsRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", "the MME gave a forwarding F-TEID in its context acknowledge"]], has := [([["forwardingFTeid"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", "the MME gave forwarding bearer contexts in its context acknowledge"]], has := [([["forwardingBearerContexts"]], [])] }]
/-- In a move to EPS in idle mode with data forwarding, the AMF sends the SMF the tunnel endpoint for forwarding, or the forwarding bearer contexts, that the MME gave in its context acknowledge. -/
abbrev bufferedDataGoToEps : Rule (AmfSent "buffered data go to eps") where
  sources := [⟨"29.502", "5.2.2.3.18"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x bufferedDataGoToEpsRows).isEmpty
  demands x := (stepsOf x bufferedDataGoToEpsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"forwardingFTeid\":\"AAAA\"}", told := [("the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", true), ("the MME gave a forwarding F-TEID in its context acknowledge", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", true), ("the MME gave forwarding bearer contexts in its context acknowledge", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedDataGoToEps.watch : Watch bufferedDataGoToEps where read := amfMessages "buffered data go to eps"

/-- What the answer has. -/
def forwardingTunnelsAreGivenRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover"]], asks := [(["n9DlForwardingTnlList"], "")], has := [([["n3DlForwardingTnlList"]], [])] },
  { ops := [.updateContext], turn := .success, cases := [["the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover"]], asks := [(["n9UlForwardingTnlList"], "")], has := [([["n3UlForwardingTnlList"]], [])] },
  { ops := [.updateContext], turn := .success, cases := [["the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers"]], has := [([["n9UlForwardingTunnel"]], [])] }]
/-- The answer has the N3 tunnels of the source I-UPF or UPF for indirect forwarding, downlink and uplink as they were asked for, or the N9 uplink tunnel of the source branching point or uplink classifier. -/
abbrev forwardingTunnelsAreGiven : Rule (AmfSent "forwarding tunnels are given") where
  sources := [⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x forwardingTunnelsAreGivenRows).isEmpty
  demands x := (stepsOf x forwardingTunnelsAreGivenRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"n3DlForwardingTnlList\":[{\"gtpTeid\":\"0000000a\"}]}" (asked := "{\"n9DlForwardingTnlList\":[{\"gtpTeid\":\"0000000a\"}]}"), told := [("the target I-SMF or SMF asks the source one to set up indirect data forwarding tunnels in an N2 based handover", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the target I-SMF asks the source I-SMF to set up N9 forwarding tunnels between their branching points or uplink classifiers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingTunnelsAreGiven.watch : Watch forwardingTunnelsAreGiven where read := amfMessages "forwarding tunnels are given"

/-- When the source side is asked. -/
def forwardingFollowsTheHandoverDuties : List StepDuty := [
  { deed := "asks the source SMF to set up the indirect data forwarding tunnels", cases := [["an N2 based handover is going on", "an I-SMF is inserted", "indirect data forwarding is asked for"], ["an N2 based handover is going on", "the I-SMF changes", "indirect data forwarding is asked for"], ["an N2 based handover is going on", "the I-SMF is removed", "indirect data forwarding is asked for"]] },
  { deed := "asks the source SMF to remove the indirect data forwarding tunnels", cases := [["an N2 based handover is cancelled", "an I-SMF is inserted", "indirect data forwarding tunnels were set up"], ["an N2 based handover is cancelled", "the I-SMF changes", "indirect data forwarding tunnels were set up"], ["an N2 based handover is cancelled", "the I-SMF is removed", "indirect data forwarding tunnels were set up"]] },
  { deed := "asks the old I-SMF to forward the buffered downlink data", cases := [["the I-SMF changes", "downlink data are buffered at the I-UPF"], ["the I-SMF is removed", "downlink data are buffered at the I-UPF"]] },
  { deed := "asks the source I-SMF to set up the N9 forwarding tunnels between the branching points or uplink classifiers", cases := [["branching points or uplink classifiers of different I-SMFs change at the same time"]] }]
/-- The new I-SMF, or the SMF when the I-SMF is removed, turns to the source side: for the tunnels of an N2 based handover with data forwarding in which the I-SMF is inserted, changed or removed, and for their removal when this handover is cancelled; for the downlink data that are buffered at the I-UPF when the I-SMF changes or is removed; and for the N9 tunnels when branching points or uplink classifiers of different I-SMFs change at the same time. -/
abbrev forwardingFollowsTheHandover : Rule (AmfDeed "forwarding follows the handover") where
  sources := [⟨"29.502", "5.2.2.3.13"⟩, ⟨"29.502", "5.2.2.3.13A"⟩, ⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x forwardingFollowsTheHandoverDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "asks the source SMF to set up the indirect data forwarding tunnels", told := [("an N2 based handover is going on", true), ("an I-SMF is inserted", true), ("indirect data forwarding is asked for", true)], done := true }
  broken := { nfType := "SMF", deed := "asks the source I-SMF to set up the N9 forwarding tunnels between the branching points or uplink classifiers", told := [("branching points or uplink classifiers of different I-SMFs change at the same time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingFollowsTheHandover.watch : Watch forwardingFollowsTheHandover where read := amfDeeds "forwarding follows the handover"

/-- What the SMF does. -/
def forwardingIsCarriedOutDuties : List StepDuty := [
  { deed := "modifies the N4 session so that the I-UPF sends the buffered downlink data to the tunnel endpoint received", cases := [["the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data"]] },
  { deed := "forwards the buffered downlink data on the forwarding tunnels of EPS", cases := [["the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode"]] }]
/-- The old I-SMF has the I-UPF send the buffered downlink data to the tunnel endpoint that it got, with a modification of the N4 session; in a move to EPS, the SMF forwards the buffered downlink data on the forwarding tunnels. -/
abbrev forwardingIsCarriedOut : Rule (AmfDeed "forwarding is carried out") where
  sources := [⟨"29.502", "5.2.2.3.14"⟩, ⟨"29.502", "5.2.2.3.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x forwardingIsCarriedOutDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "modifies the N4 session so that the I-UPF sends the buffered downlink data to the tunnel endpoint received", told := [("the new I-SMF or the SMF asks the old I-SMF to forward the buffered downlink data", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards the buffered downlink data on the forwarding tunnels of EPS", told := [("the AMF asks to forward buffered downlink data to EPS in a move to EPS in idle mode", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingIsCarriedOut.watch : Watch forwardingIsCarriedOut where read := amfDeeds "forwarding is carried out"

/-- When the AMF asks. -/
def bufferedDataGoToEpsInIdleModeDuties : List StepDuty := [
  { deed := "asks the SMF to forward the buffered downlink data to EPS", cases := [["the UE moves from 5GS to EPS in idle mode over N26", "the data are forwarded"]] }]
/-- The AMF asks the SMF to forward the buffered downlink data to EPS in a move from 5GS to EPS in idle mode over N26 with data forwarding. -/
abbrev bufferedDataGoToEpsInIdleMode : Rule (AmfDeed "buffered data go to eps in idle mode") where
  sources := [⟨"29.502", "5.2.2.3.18"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x bufferedDataGoToEpsInIdleModeDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to forward the buffered downlink data to EPS", told := [("the UE moves from 5GS to EPS in idle mode over N26", true), ("the data are forwarded", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to forward the buffered downlink data to EPS", told := [("the UE moves from 5GS to EPS in idle mode over N26", true), ("the data are forwarded", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferedDataGoToEpsInIdleMode.watch : Watch bufferedDataGoToEpsInIdleMode where read := amfDeeds "buffered data go to eps in idle mode"

/-! ## Suspension and resumption of the user plane connection -/

/-- What the request has. -/
def suspensionIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to suspend the user plane connection of the PDU session"], ["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]], has := [([["upCnxState"]], ["SUSPENDED"]), ([["ueLocation", "eutraLocation", "ueLocationTimestamp"], ["ueLocation", "nrLocation", "ueLocationTimestamp"], ["ueLocation", "n3gaLocation", "ueLocationTimestamp"], ["ueLocation", "utraLocation", "ueLocationTimestamp"], ["ueLocation", "geraLocation", "ueLocationTimestamp"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to suspend the user plane connection of the PDU session", "the access network sent a UE context suspend request transfer"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["UE_CONTEXT_SUSPEND_REQ"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]], has := [([["cnBasedMt"]], ["true"])] }]
/-- To suspend the user plane connection, the AMF sends the state SUSPENDED and the location of the UE with its time stamp, and, when the connection of the UE is suspended in idle mode, the N2 SM information of the access network if there is some, with the transfer of its suspend request. For an inactive UE whose data the core handles, it also sends `cnBasedMt` at true. -/
abbrev suspensionIsAskedFor : Rule (AmfSent "suspension is asked for") where
  sources := [⟨"29.502", "5.2.2.3.15"⟩, ⟨"29.502", "5.2.2.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x suspensionIsAskedForRows).isEmpty
  demands x := (stepsOf x suspensionIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"SUSPENDED\",\"ueLocation\":{\"eutraLocation\":{\"ueLocationTimestamp\":\"2026-12-01T10:00:00Z\"}}}", told := [("the AMF asks to suspend the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionIsAskedFor.watch : Watch suspensionIsAskedFor where read := amfMessages "suspension is asked for"

/-- When the AMF asks. -/
def suspensionHasItsOccasionDuties : List StepDuty := [
  { deed := "asks the SMF to suspend the user plane connection", cases := [["the connection of the UE in the access network is suspended", "the SMF supports UPCSMT"]] },
  { deed := "asks the SMF to apply the handling of mobile terminated data in the core", cases := [["the NG-RAN told that it moved a UE with extended DRX to the inactive state", "the SMF supports UPCSMT"]] }]
/-- The AMF asks an SMF that supports UPCSMT to suspend the user plane connection when the connection of the UE is suspended, and to have the core handle mobile terminated data when the NG-RAN tells that it made a UE with extended DRX inactive. -/
abbrev suspensionHasItsOccasion : Rule (AmfDeed "suspension has its occasion") where
  sources := [⟨"29.502", "5.2.2.3.15"⟩, ⟨"29.502", "5.2.2.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x suspensionHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to suspend the user plane connection", told := [("the connection of the UE in the access network is suspended", true), ("the SMF supports UPCSMT", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to apply the handling of mobile terminated data in the core", told := [("the NG-RAN told that it moved a UE with extended DRX to the inactive state", true), ("the SMF supports UPCSMT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionHasItsOccasion.watch : Watch suspensionHasItsOccasion where read := amfDeeds "suspension has its occasion"

/-- When it does not ask. -/
def suspensionNeedsItsFeatureDuties : List StepDuty := [
  { deed := "asks the SMF to suspend the user plane connection", cases := [[]], fails := ["the SMF supports UPCSMT"] },
  { deed := "asks the SMF to apply the handling of mobile terminated data in the core", cases := [[]], fails := ["the SMF supports UPCSMT"] }]
/-- The AMF does not ask for it from an SMF that does not support UPCSMT. -/
abbrev suspensionNeedsItsFeature : Rule (AmfDeed "suspension needs its feature") where
  sources := [⟨"29.502", "5.2.2.3.15"⟩, ⟨"29.502", "5.2.2.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x suspensionNeedsItsFeatureDuties
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "asks the SMF to suspend the user plane connection", told := [("the SMF supports UPCSMT", false)], done := false }
  broken := { nfType := "AMF", deed := "asks the SMF to apply the handling of mobile terminated data in the core", told := [("the SMF supports UPCSMT", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionNeedsItsFeature.watch : Watch suspensionNeedsItsFeature where read := amfDeeds "suspension needs its feature"

/-- What the answer has. -/
def suspensionIsConfirmedRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to suspend the user plane connection of the PDU session"], ["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]], has := [([["upCnxState"]], ["SUSPENDED"])] }]
/-- The answer has the state SUSPENDED. -/
abbrev suspensionIsConfirmed : Rule (AmfSent "suspension is confirmed") where
  sources := [⟨"29.502", "5.2.2.3.15"⟩, ⟨"29.502", "5.2.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x suspensionIsConfirmedRows).isEmpty
  demands x := (stepsOf x suspensionIsConfirmedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"SUSPENDED\"}", told := [("the AMF asks to suspend the user plane connection of the PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200, told := [("the AMF asks to suspend the user plane connection of the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionIsConfirmed.watch : Watch suspensionIsConfirmed where read := amfMessages "suspension is confirmed"

/-- What the SMF does. -/
def suspensionKeepsTheTunnelDuties : List StepDuty := [
  { deed := "sets the state of the user plane connection to SUSPENDED", cases := [["the AMF asks to suspend the user plane connection of the PDU session"], ["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]] },
  { deed := "deactivates the N3 tunnel of the PDU session", cases := [["the AMF asks to suspend the user plane connection of the PDU session"]] },
  { deed := "stores the N3 tunnel information of the access network and of the core network", cases := [["the AMF asks to suspend the user plane connection of the PDU session"]] },
  { deed := "keeps the tunnel endpoint of the NG-RAN for downlink data", cases := [["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]] },
  { deed := "asks the UPF to buffer later downlink data and to report them", cases := [["the AMF asks the SMF to handle the mobile terminated data of an inactive UE in the core"]] },
  { deed := "invokes EnableUEReachability of Namf_MT", cases := [["the state of the user plane connection is SUSPENDED", "the UPF reported downlink data"]] }]
/-- The SMF sets the state of the user plane connection to SUSPENDED. When the connection of the UE is suspended, it deactivates the N3 tunnel and stores its information, on the side of the access network and on that of the core. For an inactive UE, it keeps the tunnel endpoint of the NG-RAN for downlink data, and has the UPF buffer later downlink data and report them. When the UPF then reports downlink data, it asks the AMF with EnableUEReachability to reach the UE. -/
abbrev suspensionKeepsTheTunnel : Rule (AmfDeed "suspension keeps the tunnel") where
  sources := [⟨"29.502", "5.2.2.3.15"⟩, ⟨"29.502", "5.2.2.3.24"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x suspensionKeepsTheTunnelDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "sets the state of the user plane connection to SUSPENDED", told := [("the AMF asks to suspend the user plane connection of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes EnableUEReachability of Namf_MT", told := [("the state of the user plane connection is SUSPENDED", true), ("the UPF reported downlink data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspensionKeepsTheTunnel.watch : Watch suspensionKeepsTheTunnel where read := amfDeeds "suspension keeps the tunnel"

/-- What the request has. -/
def resumptionIsAskedForRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again"]], has := [([["upCnxState"]], ["ACTIVATING"]), ([["ueLocation", "eutraLocation", "ueLocationTimestamp"], ["ueLocation", "nrLocation", "ueLocationTimestamp"], ["ueLocation", "n3gaLocation", "ueLocationTimestamp"], ["ueLocation", "utraLocation", "ueLocationTimestamp"], ["ueLocation", "geraLocation", "ueLocationTimestamp"]], []), ([["cause"]], ["PDU_SESSION_RESUMED"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ", "UE_CONTEXT_RESUME_REQ"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the access network retrieved the context of the UE and started a switch of the path on N2"]], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ"])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session", "the access network gave more N2 SM information"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the access network gave more N2 SM information"]], has := [([["n2SmInfoExt1"]], []), ([["n2SmInfoTypeExt1"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session", "the UE accessed the network with the establishment cause for MO exception data"]], has := [([["moExpDataCounter"]], [])] }]
/-- To resume the user plane connection, the AMF sends the state ACTIVATING, the location of the UE with its time stamp, the cause PDU_SESSION_RESUMED, and the N2 SM information of the access network. After a suspension in idle mode, this is a path switch request transfer or the transfer of a UE context resume request; for an inactive UE, it is a path switch request transfer, when the access network found the context of the UE and started a switch of the path. Other N2 SM information that the access network gave is added, and, after a suspension in idle mode, the counter of MO exception data when the UE used this cause to access the network. -/
abbrev resumptionIsAskedFor : Rule (AmfSent "resumption is asked for") where
  sources := [⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x resumptionIsAskedForRows).isEmpty
  demands x := (stepsOf x resumptionIsAskedForRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"upCnxState\":\"ACTIVATING\",\"ueLocation\":{\"eutraLocation\":{\"ueLocationTimestamp\":\"2026-12-01T10:00:00Z\"}},\"cause\":\"PDU_SESSION_RESUMED\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PATH_SWITCH_REQ\"}", told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true), ("the UE accessed the network with the establishment cause for MO exception data", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumptionIsAskedFor.watch : Watch resumptionIsAskedFor where read := amfMessages "resumption is asked for"

/-- When the AMF asks. -/
def resumptionHasItsOccasionDuties : List StepDuty := [
  { deed := "asks the SMF to resume the user plane connection", cases := [["the suspended connection of the UE in idle mode is resumed"], ["the NG-RAN told that the inactive UE is connected again"], ["the NG-RAN told in a request on mobile terminated communication that the UE can be reached for downlink data or signalling"]] }]
/-- The AMF asks the SMF to resume the user plane connection when the suspended connection of the UE in idle mode is resumed; and for an inactive UE, when the NG-RAN tells that the UE is connected, or asks for the handling of mobile terminated data because the UE can be reached again. -/
abbrev resumptionHasItsOccasion : Rule (AmfDeed "resumption has its occasion") where
  sources := [⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ["AMF"].contains x.nfType && isStep x resumptionHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "asks the SMF to resume the user plane connection", told := [("the suspended connection of the UE in idle mode is resumed", true)], done := true }
  broken := { nfType := "AMF", deed := "asks the SMF to resume the user plane connection", told := [("the suspended connection of the UE in idle mode is resumed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumptionHasItsOccasion.watch : Watch resumptionHasItsOccasion where read := amfDeeds "resumption has its occasion"

/-- What the answer has. -/
def resumptionIsConfirmedRows : List StepContent := [
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again"]], has := [([["upCnxState"]], ["ACTIVATED"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again"]], asks := [(["n2SmInfoType"], "PATH_SWITCH_REQ")], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["PATH_SWITCH_REQ_ACK"])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"]], asks := [(["n2SmInfoType"], "UE_CONTEXT_RESUME_REQ")], has := [([["n2SmInfo"]], []), ([["n2SmInfoType"]], ["UE_CONTEXT_RESUME_RSP"])] }]
/-- When the SMF can resume the connection, the answer has the state ACTIVATED and N2 SM information for the access network: the acknowledgement of a path switch for a path switch request transfer, and the response to a UE context resume request for such a request. For an inactive UE it has this only when the request had a path switch request transfer. -/
abbrev resumptionIsConfirmed : Rule (AmfSent "resumption is confirmed") where
  sources := [⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x resumptionIsConfirmedRows).isEmpty
  demands x := (stepsOf x resumptionIsConfirmedRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 200 "{\"upCnxState\":\"ACTIVATED\"}", told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 200 "" (asked := "{\"n2SmInfoType\":\"UE_CONTEXT_RESUME_REQ\"}"), told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumptionIsConfirmed.watch : Watch resumptionIsConfirmed where read := amfMessages "resumption is confirmed"

/-- What the refusal has. -/
def refusedResumptionTellsTheStateRows : List StepContent := [
  { ops := [.updateContext], turn := .error, cases := [["the AMF asks to resume the user plane connection of a suspended PDU session"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again"]], has := [([["upCnxState"]], ["SUSPENDED", "DEACTIVATED"]), ([["n2SmInfo"]], []), ([["n2SmInfoType"]], [])] }]
/-- When the SMF cannot resume the connection, the refusal has the state in which the connection ends, such as SUSPENDED or DEACTIVATED, and N2 SM information. -/
abbrev refusedResumptionTellsTheState : Rule (AmfSent "refused resumption tells the state") where
  sources := [⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x refusedResumptionTellsTheStateRows).isEmpty
  demands x := (stepsOf x refusedResumptionTellsTheStateRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"},\"upCnxState\":\"SUSPENDED\",\"n2SmInfo\":{\"contentId\":\"x\"},\"n2SmInfoType\":\"PDU_RES_SETUP_REQ\"}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true)] }
  broken := { sent := sessionAnswer .updateContext 403 "{\"error\":{\"cause\":\"N1_SM_ERROR\"}}" (headers := [("content-type", "application/json")]), told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedResumptionTellsTheState.watch : Watch refusedResumptionTellsTheState where read := amfMessages "refused resumption tells the state"

/-- What the SMF does. -/
def resumptionIsCarriedOutDuties : List StepDuty := [
  { deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", cases := [["the AMF asks to resume the user plane connection of a suspended PDU session", "the SMF can resume the user plane connection", "the request has a path switch request transfer"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the SMF can resume the user plane connection", "the request has a path switch request transfer"]] },
  { deed := "asks the UPF to forward the downlink data to the stored tunnel endpoint of the NG-RAN", cases := [["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the SMF can resume the user plane connection"]] },
  { deed := "updates the anchor SMF with the counter of MO exception data", cases := [["the AMF asks to resume the user plane connection of a suspended PDU session", "it is the V-SMF or the I-SMF of the PDU session", "the request has the counter of MO exception data", "small data rate control is enabled for the PDU session"]] },
  { deed := "puts the cause of the failure in the N2 SM information", cases := [["the AMF asks to resume the user plane connection of a suspended PDU session", "the SMF cannot resume the user plane connection"], ["the AMF asks to resume the user plane connection of an inactive UE that can be reached again", "the SMF cannot resume the user plane connection"]] }]
/-- The acknowledgement of the path switch has the address and the tunnel endpoint of the UPF for uplink data. For an inactive UE, the SMF has the UPF forward the downlink data to the tunnel endpoint of the NG-RAN that it stored. After a suspension in idle mode, the V-SMF or the I-SMF tells the anchor SMF the counter of MO exception data when small data rate control is enabled for the PDU session. The N2 SM information of a refusal has the cause of the failure. -/
abbrev resumptionIsCarriedOut : Rule (AmfDeed "resumption is carried out") where
  sources := [⟨"29.502", "5.2.2.3.16"⟩, ⟨"29.502", "5.2.2.3.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x resumptionIsCarriedOutDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the address and the tunnel endpoint of the UPF for uplink data in the N2 SM information", told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true), ("the SMF can resume the user plane connection", true), ("the request has a path switch request transfer", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the cause of the failure in the N2 SM information", told := [("the AMF asks to resume the user plane connection of a suspended PDU session", true), ("the SMF cannot resume the user plane connection", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumptionIsCarriedOut.watch : Watch resumptionIsCarriedOut where read := amfDeeds "resumption is carried out"

/-! ## Other things that the AMF tells -/

/-- What the messages have. -/
def otherNewsHaveTheirContentRows : List StepContent := [
  { ops := [.updateContext], turn := .request, cases := [["the AMF passes on a remote UE report of a UE that relays others"]], has := [([["n1SmMsg"]], [])] },
  { ops := [.updateContext], turn := .success, cases := [["the AMF passes on a remote UE report of a UE that relays others"]], has := [([["n1SmMsg"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF has found another UDM group for the UE whose subscription data were moved"]], has := [([["udmGroupId"]], [])] },
  { ops := [.updateContext], turn := .request, cases := [["the AMF tells that the resynchronization of its restored data started for the UE"]], has := [([["amfResynchedInd"]], ["true"])] }]
/-- A remote UE report goes to the SMF as N1 SM information, and its response comes back in the same way. For a subscriber whose data were moved, the AMF sends the new group of the UDM. When it restores its data, it sends `amfResynchedInd` at true for the UE concerned. -/
abbrev otherNewsHaveTheirContent : Rule (AmfSent "other news have their content") where
  sources := [⟨"29.502", "5.2.2.3.22"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x otherNewsHaveTheirContentRows).isEmpty
  demands x := (stepsOf x otherNewsHaveTheirContentRows).all (hasAllOf x)
  respected := { sent := sessionAsk .updateContext "{\"n1SmMsg\":{\"contentId\":\"x\"}}", told := [("the AMF passes on a remote UE report of a UE that relays others", true)] }
  broken := { sent := sessionAsk .updateContext, told := [("the AMF tells that the resynchronization of its restored data started for the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNewsHaveTheirContent.watch : Watch otherNewsHaveTheirContent where read := amfMessages "other news have their content"

/-- What each side does. -/
def otherNewsAreUsedDuties : List StepDuty := [
  { deed := "puts the Remote UE Report message in n1SmMsg", cases := [["it is the AMF", "the AMF passes on a remote UE report of a UE that relays others"]] },
  { deed := "puts the Remote UE Report Response message in n1SmMsg", cases := [["it is the SMF", "the AMF passes on a remote UE report of a UE that relays others"]] },
  { deed := "passes the remote UE report on to the anchor SMF with the operation Update", cases := [["the AMF passes on a remote UE report of a UE that relays others", "it is the V-SMF or the I-SMF of the PDU session"]] },
  { deed := "replaces the UDM group that it stores by the one received", cases := [["it is the SMF", "the AMF has found another UDM group for the UE whose subscription data were moved", "the stored UDM group is not the one received"]] },
  { deed := "uses the UDM group received to select the UDM", cases := [["it is the SMF", "the AMF has found another UDM group for the UE whose subscription data were moved", "the stored UDM group is not the one received"]] },
  { deed := "checks whether a resynchronization of restored data is pending for the UE", cases := [["it is the SMF", "the AMF tells that the resynchronization of its restored data started for the UE"]] },
  { deed := "performs the resynchronization of the UE at once", cases := [["it is the SMF", "the AMF tells that the resynchronization of its restored data started for the UE", "a resynchronization of restored data is pending for the UE"]] },
  { deed := "ignores amfResynchedInd", cases := [["it is the SMF", "the AMF tells that the resynchronization of its restored data started for the UE", "no resynchronization of restored data is pending for the UE"]] }]
/-- The N1 SM information is the Remote UE Report message, and the Remote UE Report Response in the answer. The V-SMF or the I-SMF passes the report on to the anchor SMF with an Update, as 5.2.2.8.2.24 says. An SMF that stores another UDM group for the UE replaces it, and selects the UDM with the new one. An SMF that hears of the resynchronization checks whether one is pending for the UE; it then performs it at that moment, and ignores the indication otherwise. -/
abbrev otherNewsAreUsed : Rule (AmfDeed "other news are used") where
  sources := [⟨"29.502", "5.2.2.3.22"⟩, ⟨"29.502", "5.2.2.3.28"⟩, ⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x otherNewsAreUsedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "puts the Remote UE Report message in n1SmMsg", told := [("it is the AMF", true), ("the AMF passes on a remote UE report of a UE that relays others", true)], done := true }
  broken := { nfType := "AMF", deed := "ignores amfResynchedInd", told := [("it is the SMF", true), ("the AMF tells that the resynchronization of its restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNewsAreUsed.watch : Watch otherNewsAreUsed where read := amfDeeds "other news are used"

/-- What the SMF does not do. -/
def resynchronizationNeedsAPendingOneDuties : List StepDuty := [
  { deed := "performs the resynchronization of the UE at once", cases := [["it is the SMF", "the AMF tells that the resynchronization of its restored data started for the UE", "no resynchronization of restored data is pending for the UE"]] }]
/-- Without a pending resynchronization, the SMF performs none for this indication. -/
abbrev resynchronizationNeedsAPendingOne : Rule (AmfDeed "resynchronization needs a pending one") where
  sources := [⟨"29.502", "5.2.2.3.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x resynchronizationNeedsAPendingOneDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "performs the resynchronization of the UE at once", told := [("it is the SMF", true), ("the AMF tells that the resynchronization of its restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := false }
  broken := { nfType := "SMF", deed := "performs the resynchronization of the UE at once", told := [("it is the SMF", true), ("the AMF tells that the resynchronization of its restored data started for the UE", true), ("no resynchronization of restored data is pending for the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resynchronizationNeedsAPendingOne.watch : Watch resynchronizationNeedsAPendingOne where read := amfDeeds "resynchronization needs a pending one"

end FiveG.Smf
