import FiveG.Smf.ProceduresServices

/-! How a V-SMF or an I-SMF has a PDU session released at its anchor SMF and retrieves information from there, how the anchor SMF notifies its status, and how mobile originated and terminated data are passed on (29.502 5.2.2.9 to 5.2.2.14). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## Release of a PDU session at its anchor -/

/-- The procedures in which a PDU session is released at its anchor. -/
def sessionReleaseHasItsOccasionDuties : List StepDuty := [
  { deed := "has the PDU session deleted at the anchor SMF with Release", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the UE deregisters"], ["it is the V-SMF or the I-SMF of the PDU session", "the network deregisters the UE"], ["it is the V-SMF or the I-SMF of the PDU session", "the UE and the AMF have different states for the PDU session"], ["it is the V-SMF or the I-SMF of the PDU session", "the slice of the PDU session is no longer available"], ["it is the V-SMF or the I-SMF of the PDU session", "the new AMF told the old AMF that it rejected the PDU session in a registration"], ["it is the V-SMF or the I-SMF of the PDU session", "restrictions of mobility or of access end the PDU session"], ["it is the V-SMF or the I-SMF of the PDU session", "the visited network wants the PDU session released for another reason"], ["it is the V-SMF or the I-SMF of the PDU session", "a PDU session is not transferred to EPS in a move over N26"], ["it is the V-SMF or the I-SMF of the PDU session", "a PDU session with an I-SMF is released"], ["it is the V-SMF or the I-SMF of the PDU session", "a voice call moves from NG-RAN to UTRAN by SRVCC"]] }]
/-- The V-SMF or the I-SMF has a PDU session deleted at once and without condition at its anchor SMF with the operation Release, in each of these procedures. -/
abbrev sessionReleaseHasItsOccasion : Rule (AmfDeed "session release has its occasion") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionReleaseHasItsOccasionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "has the PDU session deleted at the anchor SMF with Release", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE deregisters", true)], done := true }
  broken := { nfType := "SMF", deed := "has the PDU session deleted at the anchor SMF with Release", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE deregisters", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseHasItsOccasion.watch : Watch sessionReleaseHasItsOccasion where read := amfDeeds "session release has its occasion"

/-- The procedures, each with its operation. -/
def sessionReleaseGoesToItsSessionPurposes : List (String × SmfOp) := [
  ("the V-SMF or the I-SMF has the PDU session released at its anchor SMF", .releaseSession)]
/-- The release is a POST on the custom operation `release` of the PDU session. -/
abbrev sessionReleaseGoesToItsSession : Rule (AmfSent "session release goes to its session") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x sessionReleaseGoesToItsSessionPurposes).isEmpty
  demands x := (meantOps x sessionReleaseGoesToItsSessionPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .releaseSession "{\"cause\":\"REL_DUE_TO_HO\"}", told := [("the V-SMF or the I-SMF has the PDU session released at its anchor SMF", true)] }
  broken := { sent := { sessionAsk .releaseSession with request := { (sessionAsk .releaseSession).request with method := "PUT" } }, told := [("the V-SMF or the I-SMF has the PDU session released at its anchor SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseGoesToItsSession.watch : Watch sessionReleaseGoesToItsSession where read := amfMessages "session release goes to its session"

/-- What the anchor SMF does not start. -/
def sessionReleaseIsSilentDuties : List StepDuty := [
  { deed := "starts signalling towards the access network for the release of the PDU session", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it releases the PDU session that the V-SMF or the I-SMF asked to release"]] },
  { deed := "starts signalling towards the UE for the release of the PDU session", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it releases the PDU session that the V-SMF or the I-SMF asked to release"]] }]
/-- The anchor SMF releases the PDU session context without any signalling towards the access network and the UE. -/
abbrev sessionReleaseIsSilent : Rule (AmfDeed "session release is silent") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionReleaseIsSilentDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "starts signalling towards the access network for the release of the PDU session", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it releases the PDU session that the V-SMF or the I-SMF asked to release", true)], done := false }
  broken := { nfType := "SMF", deed := "starts signalling towards the UE for the release of the PDU session", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it releases the PDU session that the V-SMF or the I-SMF asked to release", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseIsSilent.watch : Watch sessionReleaseIsSilent where read := amfDeeds "session release is silent"

/-- What the messages have. -/
def sessionReleaseReportsTheUsageRows : List StepContent := [
  { ops := [.releaseSession], turn := .request, cases := [["the V-SMF or the I-SMF has the PDU session released at its anchor SMF", "a branching point or an uplink classifier was inserted in the data path", "the usage of the traffic has to be reported to the anchor SMF"]], has := [([["n4Info"]], [])] },
  { ops := [.releaseSession], turn := .request, cases := [["the V-SMF or the I-SMF has the PDU session released at its anchor SMF", "a branching point or an uplink classifier was inserted in the data path", "the usage of the traffic has to be reported to the anchor SMF", "the N4 information relates to a local anchor"]], has := [([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"]], [])] },
  { ops := [.releaseSession], turn := .success, asks := [(["n4Info"], "")], has := [([["n4Info"]], [])] },
  { ops := [.releaseSession], turn := .success, cases := [["the N4 information relates to a local anchor"]], asks := [(["n4Info"], "")], has := [([["n4Info", "n4DnaiInfo"], ["n4InfoExt1", "n4DnaiInfo"], ["n4InfoExt2", "n4DnaiInfo"]], [])] }]
/-- When a branching point or an uplink classifier was inserted and the usage of the traffic has to be reported, the release has N4 information, with the DNAI of the local anchor that it relates to. The answer to a release with N4 information has N4 information that responds, with this DNAI too. -/
abbrev sessionReleaseReportsTheUsage : Rule (AmfSent "session release reports the usage") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionReleaseReportsTheUsageRows).isEmpty
  demands x := (stepsOf x sessionReleaseReportsTheUsageRows).all (hasAllOf x)
  respected := { sent := sessionAsk .releaseSession "{\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\"}}", told := [("the V-SMF or the I-SMF has the PDU session released at its anchor SMF", true), ("a branching point or an uplink classifier was inserted in the data path", true), ("the usage of the traffic has to be reported to the anchor SMF", true)] }
  broken := { sent := sessionAnswer .releaseSession 200 "" (asked := "{\"n4Info\":{\"n4MessagePayload\":{\"contentId\":\"x\"},\"n4MessageType\":\"PFCP_SES_EST_REQ\"}}"), told := [("the N4 information relates to a local anchor", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseReportsTheUsage.watch : Watch sessionReleaseReportsTheUsage where read := amfMessages "session release reports the usage"

/-- What each side does. -/
def sessionReleasePassesTheDataDuties : List StepDuty := [
  { deed := "puts the data that have to go to the anchor SMF in the release of the PDU session", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the V-SMF or the I-SMF has the PDU session released at its anchor SMF", "there are data to pass on to the anchor SMF"]] },
  { deed := "puts a PFCP Session Report Request in the N4 information of the release", cases := [["it is the I-SMF", "the V-SMF or the I-SMF has the PDU session released at its anchor SMF", "a branching point or an uplink classifier was inserted in the data path", "the usage of the traffic has to be reported to the anchor SMF"]] },
  { deed := "puts a PFCP Session Report Response in the N4 information of the answer to the release", cases := [["it is the SMF behind the I-SMF", "the release has N4 information"]] }]
/-- The release has every data that has to go to the anchor SMF. The N4 information is a PFCP Session Report Request, and a PFCP Session Report Response in the answer. -/
abbrev sessionReleasePassesTheData : Rule (AmfDeed "session release passes the data") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionReleasePassesTheDataDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the data that have to go to the anchor SMF in the release of the PDU session", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the V-SMF or the I-SMF has the PDU session released at its anchor SMF", true), ("there are data to pass on to the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "puts a PFCP Session Report Response in the N4 information of the answer to the release", told := [("it is the SMF behind the I-SMF", true), ("the release has N4 information", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleasePassesTheData.watch : Watch sessionReleasePassesTheData where read := amfDeeds "session release passes the data"

/-- What the V-SMF may do. -/
def unfitQosMayEndTheSessionDuties : List StepDuty := [
  { deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", cases := [["it is the V-SMF", "constraints of the visited network on the QoS are required for the PDU session", "the H-SMF gave QoS parameters that do not fit the QoS that the V-SMF requires"]] }]
/-- When constraints of the visited network on the QoS are required and the H-SMF gives QoS parameters that do not fit them, the V-SMF may release the PDU session with the cause REL_DUE_TO_VPLMN_QOS_FAILURE. -/
abbrev unfitQosMayEndTheSession : Rule (AmfDeed "unfit qos may end the session") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x unfitQosMayEndTheSessionDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", told := [("it is the V-SMF", true), ("constraints of the visited network on the QoS are required for the PDU session", true), ("the H-SMF gave QoS parameters that do not fit the QoS that the V-SMF requires", true)], done := true }
  broken := { nfType := "SMF", deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", told := [("it is the V-SMF", true), ("constraints of the visited network on the QoS are required for the PDU session", true), ("the H-SMF gave QoS parameters that do not fit the QoS that the V-SMF requires", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unfitQosMayEndTheSession.watch : Watch unfitQosMayEndTheSession where read := amfDeeds "unfit qos may end the session"

/-- What the V-SMF does not do. -/
def fitQosIsNoReasonToEndItDuties : List StepDuty := [
  { deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", cases := [[]], fails := ["constraints of the visited network on the QoS are required for the PDU session"] },
  { deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", cases := [[]], fails := ["the H-SMF gave QoS parameters that do not fit the QoS that the V-SMF requires"] }]
/-- The V-SMF does not release a PDU session with this cause when no constraint is required, or when the QoS parameters fit. -/
abbrev fitQosIsNoReasonToEndIt : Rule (AmfDeed "fit qos is no reason to end it") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x fitQosIsNoReasonToEndItDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", told := [("constraints of the visited network on the QoS are required for the PDU session", false)], done := false }
  broken := { nfType := "SMF", deed := "releases the PDU session at the H-SMF with the cause REL_DUE_TO_VPLMN_QOS_FAILURE", told := [("the H-SMF gave QoS parameters that do not fit the QoS that the V-SMF requires", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fitQosIsNoReasonToEndIt.watch : Watch fitQosIsNoReasonToEndIt where read := amfDeeds "fit qos is no reason to end it"

/-- The code of the success in each case. -/
def releasedSessionHasItsCodeCodes : List StepAnswer := [
  { ops := [.releaseSession], cases := [["there is information to return"]], codes := [200] },
  { ops := [.releaseSession], cases := [["there is no information to return"]], codes := [204] }]
/-- A release that succeeds is answered with 200 when there is information to return, and with 204 when there is none. -/
abbrev releasedSessionHasItsCode : Rule (AmfSent "released session has its code") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x releasedSessionHasItsCodeCodes).isEmpty
  demands x := (codesFor x releasedSessionHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .releaseSession 200 "{\"smallDataRateStatus\":{\"remainPacketsUl\":1}}", told := [("there is information to return", true)] }
  broken := { sent := sessionAnswer .releaseSession 202, told := [("there is no information to return", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedSessionHasItsCode.watch : Watch releasedSessionHasItsCode where read := amfMessages "released session has its code"

/-- The answer 200 has a ReleasedData object. -/
abbrev releasedSessionIsDescribed : Rule (AmfSent "released session is described") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 200 && answersTo x [.releaseSession]
  demands x := sessionBook.fitsType "ReleasedData" x.json
  respected := { sent := sessionAnswer .releaseSession 200 "{\"smallDataRateStatus\":{}}", told := [("there is information to return", true)] }
  broken := { sent := sessionAnswer .releaseSession 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasedSessionIsDescribed.watch : Watch releasedSessionIsDescribed where read := amfMessages "released session is described"

/-- The answer 204 has no content. -/
abbrev sessionReleaseWithoutContentIsEmpty : Rule (AmfSent "session release without content is empty") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 204 && answersTo x [.releaseSession]
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .releaseSession 204 }
  broken := { sent := sessionAnswer .releaseSession 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseWithoutContentIsEmpty.watch : Watch sessionReleaseWithoutContentIsEmpty where read := amfMessages "session release without content is empty"

/-- What the anchor SMF does. -/
def srvccIsToldToThePcfDuties : List StepDuty := [
  { deed := "tells the PCF in the termination of the SM policy association that the PDU session is released because of 5G-SRVCC", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the cause REL_DUE_TO_PS_TO_CS_HO was received in the release of the PDU session"]] }]
/-- When the release has the cause REL_DUE_TO_PS_TO_CS_HO, the anchor SMF tells the PCF, as it ends the SM policy association, that 5G-SRVCC is the reason. -/
abbrev srvccIsToldToThePcf : Rule (AmfDeed "srvcc is told to the pcf") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x srvccIsToldToThePcfDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "tells the PCF in the termination of the SM policy association that the PDU session is released because of 5G-SRVCC", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the cause REL_DUE_TO_PS_TO_CS_HO was received in the release of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "tells the PCF in the termination of the SM policy association that the PDU session is released because of 5G-SRVCC", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the cause REL_DUE_TO_PS_TO_CS_HO was received in the release of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srvccIsToldToThePcf.watch : Watch srvccIsToldToThePcf where read := amfDeeds "srvcc is told to the pcf"

/-- A release that fails or is redirected is answered with a status code that table 6.1.3.6.4.3.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev sessionReleaseFailureHasAListedCode : Rule (AmfSent "session release failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.releaseSession]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .releaseSession 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .releaseSession 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseFailureHasAListedCode.watch : Watch sessionReleaseFailureHasAListedCode where read := amfMessages "session release failure has a listed code"

/-- An error 4xx or 5xx to a release has problem details, with an application error that this table lists, directly or by its reference to 29.500, as its cause. -/
abbrev sessionReleaseFailureIsExplained : Rule (AmfSent "session release failure is explained") where
  sources := [⟨"29.502", "5.2.2.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.releaseSession] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .releaseSession 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .releaseSession 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionReleaseFailureIsExplained.watch : Watch sessionReleaseFailureIsExplained where read := amfMessages "session release failure is explained"

/-! ## The status of a PDU session -/

/-- When the anchor SMF has to tell. -/
def sessionStatusIsNotifiedDuties : List StepDuty := [
  { deed := "notifies the status of the PDU session with Notify Status", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is released and no Release asked for it"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is moved to another system"], ["it is the H-SMF, or the SMF behind an I-SMF", "the home network has the PDU session released, as the H-SMF or the SMF behind an I-SMF has to notify"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session was handed over, and its resources in the source access are released"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"], ["it is the H-SMF, or the SMF behind an I-SMF", "a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released"], ["it is the H-SMF, or the SMF behind an I-SMF", "the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["it is the H-SMF, or the SMF behind an I-SMF", "the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is released because its slice was inactive"], ["it is the H-SMF, or the SMF behind an I-SMF", "the PDU session is released because of a duplicated PDU session, found in a creation or told by the UDM"], ["it is the H-SMF, or the SMF behind an I-SMF", "the UDM deregistered the SMF because another anchor SMF set up a PDU session with the same identity over an ePDG"]] }]
/-- The anchor SMF tells the V-SMF or the I-SMF with Notify Status that the PDU session is released without a request to release it, or moves to another system, and what becomes of it in a handover between accesses, in the selection or the removal of an I-SMF for a DNAI, and in a change of the anchor for SSC mode 2 or 3. -/
abbrev sessionStatusIsNotified : Rule (AmfDeed "session status is notified") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionStatusIsNotifiedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the status of the PDU session with Notify Status", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the PDU session is released and no Release asked for it", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the status of the PDU session with Notify Status", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the PDU session is released and no Release asked for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusIsNotified.watch : Watch sessionStatusIsNotified where read := amfDeeds "session status is notified"

/-- When the anchor SMF may tell. -/
def newAnchorMayTellItselfDuties : List StepDuty := [
  { deed := "notifies the status of the PDU session with Notify Status", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "a new SMF of the same set has taken over the control of the PDU session"]] }]
/-- A new anchor SMF of the same set that takes the PDU session over may decide to notify the change. -/
abbrev newAnchorMayTellItself : Rule (AmfDeed "new anchor may tell itself") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x newAnchorMayTellItselfDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "notifies the status of the PDU session with Notify Status", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("a new SMF of the same set has taken over the control of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "notifies the status of the PDU session with Notify Status", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("a new SMF of the same set has taken over the control of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAnchorMayTellItself.watch : Watch newAnchorMayTellItself where read := amfDeeds "new anchor may tell itself"

/-- The occasions of a notification. -/
def sessionStatusGoesToItsConsumerPurposes : List (String × SmfOp) := [
  ("the home network has the PDU session released, as the H-SMF or the SMF behind an I-SMF has to notify", .notifyStatus),
  ("the PDU session was handed over, and its resources in the source access are released", .notifyStatus),
  ("the PDU session was handed over, and only its SM context in the I-SMF of the source access is released", .notifyStatus),
  ("a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released", .notifyStatus),
  ("a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", .notifyStatus),
  ("the anchor SMF of a PDU session with an I-SMF or a V-SMF changed", .notifyStatus),
  ("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", .notifyStatus),
  ("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", .notifyStatus),
  ("the PDU session is released because its slice was inactive", .notifyStatus),
  ("the PDU session is released because of a duplicated PDU session, found in a creation or told by the UDM", .notifyStatus),
  ("the UDM deregistered the SMF because another anchor SMF set up a PDU session with the same identity over an ePDG", .notifyStatus)]
/-- The notification is a POST on the resource of the PDU session in the V-SMF or the I-SMF. -/
abbrev sessionStatusGoesToItsConsumer : Rule (AmfSent "session status goes to its consumer") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x sessionStatusGoesToItsConsumerPurposes).isEmpty
  demands x := (meantOps x sessionStatusGoesToItsConsumerPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the home network has the PDU session released, as the H-SMF or the SMF behind an I-SMF has to notify", true)] }
  broken := { sent := { sessionAsk .notifyStatus with request := { (sessionAsk .notifyStatus).request with method := "PUT" } }, told := [("the UDM deregistered the SMF because another anchor SMF set up a PDU session with the same identity over an ePDG", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusGoesToItsConsumer.watch : Watch sessionStatusGoesToItsConsumer where read := amfMessages "session status goes to its consumer"

/-- The status and the cause of each occasion. -/
def sessionStatusFitsItsOccasionRows : List StepContent := [
  { ops := [.notifyStatus], turn := .request, cases := [["the PDU session was handed over, and its resources in the source access are released"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HANDED_OVER"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the PDU session was handed over, and only its SM context in the I-SMF of the source access is released"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HANDED_OVER"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the resources of the PDU session in the target access are released"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HAND_OVER_FAILURE"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", "the V-SMF or the I-SMF supports HOFAIL"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["PDU_SESSION_HAND_OVER_FAILURE"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed"]], has := [([["statusInfo", "resourceStatus"]], ["UPDATED"]), ([["statusInfo", "cause"]], ["CHANGED_ANCHOR_SMF"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"]], has := [([["statusInfo", "resourceStatus"]], ["UNCHANGED"]), ([["statusInfo", "cause"]], ["TARGET_DNAI_NOTIFICATION"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the PDU session is released because its slice was inactive"]], has := [([["statusInfo", "resourceStatus"]], ["RELEASED"]), ([["statusInfo", "cause"]], ["REL_DUE_TO_SLICE_INACTIVITY"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the PDU session is released because of a duplicated PDU session, found in a creation or told by the UDM"]], has := [([["statusInfo", "cause"]], ["REL_DUE_TO_DUPLICATE_SESSION_ID"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the UDM deregistered the SMF because another anchor SMF set up a PDU session with the same identity over an ePDG"]], has := [([["statusInfo", "cause"]], ["REL_DUE_TO_DUPLICATE_SESSION_EPDG"])] }]
/-- The notification has the status and the cause of its occasion. RELEASED: after a handover for the source access, after a failed handover between accesses for the target access, and for a slice that was inactive. UPDATED: after a handover that releases only the SM context in the I-SMF, after a failed handover between accesses for a consumer with HOFAIL, and when the anchor SMF changed. UNCHANGED: for a selection or a removal for a DNAI. A duplicated PDU session has its own cause, and so has one that was set up over an ePDG. -/
abbrev sessionStatusFitsItsOccasion : Rule (AmfSent "session status fits its occasion") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionStatusFitsItsOccasionRows).isEmpty
  demands x := (stepsOf x sessionStatusFitsItsOccasionRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\",\"cause\":\"PDU_SESSION_HANDED_OVER\"}}", told := [("the PDU session was handed over, and its resources in the source access are released", true)] }
  broken := { sent := sessionAsk .notifyStatus, told := [("the UDM deregistered the SMF because another anchor SMF set up a PDU session with the same identity over an ePDG", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusFitsItsOccasion.watch : Watch sessionStatusFitsItsOccasion where read := amfMessages "session status fits its occasion"

/-- What goes with the status. -/
def sessionStatusHasItsDetailsRows : List StepContent := [
  { ops := [.notifyStatus], turn := .request, cases := [["a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", "the V-SMF or the I-SMF supports HOFAIL"]], has := [([["statusInfo", "anType"]], ["3GPP_ACCESS", "NON_3GPP_ACCESS"])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session"], ["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3"]], has := [([["targetDnaiInfo"]], [])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed"]], has := [([["newSmfId"], ["(header)", "3gpp-sbi-binding"]], [])] },
  { ops := [.notifyStatus], turn := .request, cases := [["the anchor SMF of a PDU session with an I-SMF or a V-SMF changed", "the PDU session may move to EPS over N26", "the information on the PDN connection is not the same at the new anchor SMF"]], has := [([["epsPdnCnxInfo"]], [])] }]
/-- The notification also has: the access type of the PDU session after a failed handover between accesses, for a consumer with HOFAIL; the information on the target DNAI; the identity of the new anchor SMF, or a binding indication in a header; and the information on the PDN connection in EPS, when the new anchor SMF has another one and the PDU session may move to EPS over N26. -/
abbrev sessionStatusHasItsDetails : Rule (AmfSent "session status has its details") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionStatusHasItsDetailsRows).isEmpty
  demands x := (stepsOf x sessionStatusHasItsDetailsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"UPDATED\",\"anType\":\"3GPP_ACCESS\",\"cause\":\"PDU_SESSION_HAND_OVER_FAILURE\"}}", told := [("a handover between 3GPP and non-3GPP access failed, and the access type of the PDU session is updated", true), ("the V-SMF or the I-SMF supports HOFAIL", true)] }
  broken := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the anchor SMF of a PDU session with an I-SMF or a V-SMF changed", true), ("the PDU session may move to EPS over N26", true), ("the information on the PDN connection is not the same at the new anchor SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusHasItsDetails.watch : Watch sessionStatusHasItsDetails where read := amfMessages "session status has its details"

/-- What is left out. -/
def unusedDnaiIsNotNamedRows : List StepContent := [
  { ops := [.notifyStatus], turn := .request, cases := [["the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", "the I-SMF is to be removed because its DNAI is not used for the PDU session any more"]], has := [([["targetDnaiInfo", "targetDnai"]], [])] }]
/-- When the I-SMF is to be removed because the PDU session no longer uses the DNAI that it serves, the information on the target DNAI has no target DNAI. -/
abbrev unusedDnaiIsNotNamed : Rule (AmfSent "unused dnai is not named") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x unusedDnaiIsNotNamedRows).isEmpty
  demands x := (stepsOf x unusedDnaiIsNotNamedRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"UNCHANGED\",\"cause\":\"TARGET_DNAI_NOTIFICATION\"},\"targetDnaiInfo\":{\"smfSelectionType\":\"CURRENT_PDU_SESSION\"}}", told := [("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", true), ("the I-SMF is to be removed because its DNAI is not used for the PDU session any more", true)] }
  broken := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"},\"targetDnaiInfo\":{\"targetDnai\":\"x\"}}", told := [("the SMF wants an I-SMF or a V-SMF to be selected or an I-SMF to be removed for the PDU session", true), ("the I-SMF is to be removed because its DNAI is not used for the PDU session any more", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedDnaiIsNotNamed.watch : Watch unusedDnaiIsNotNamed where read := amfMessages "unused dnai is not named"

/-- An option of the notification. -/
def oldSessionMayBeNamedToTheVisitedSideRows : List StepContent := [
  { ops := [.notifyStatus], turn := .request, cases := [["the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", "the PDU session is of SSC mode 3"]], has := [([["oldPduSessionRef"]], [])] }]
/-- When another SMF is to be selected for a PDU session of SSC mode 3, the notification may have the URI of the old PDU session. -/
abbrev oldSessionMayBeNamedToTheVisitedSide : Rule (AmfSent "old session may be named to the visited side") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x oldSessionMayBeNamedToTheVisitedSideRows).isEmpty
  demands x := (stepsOf x oldSessionMayBeNamedToTheVisitedSideRows).any (hasAllOf x)
  respected := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"UNCHANGED\",\"cause\":\"TARGET_DNAI_NOTIFICATION\"},\"oldPduSessionRef\":\"http://smf2.example.com/x/7\",\"targetDnaiInfo\":{\"smfSelectionType\":\"CURRENT_PDU_SESSION\"}}", told := [("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", true), ("the PDU session is of SSC mode 3", true)] }
  broken := { sent := sessionAsk .notifyStatus "{\"statusInfo\":{\"resourceStatus\":\"RELEASED\"}}", told := [("the SMF wants another SMF to be selected for the new establishment of a PDU session of SSC mode 2 or 3", true), ("the PDU session is of SSC mode 3", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSessionMayBeNamedToTheVisitedSide.watch : Watch oldSessionMayBeNamedToTheVisitedSide where read := amfMessages "old session may be named to the visited side"

/-! ## What a V-SMF or an I-SMF does with a notification -/

/-- The code of the success in each case. -/
def notifiedSessionStatusHasItsCodeCodes : List StepAnswer := [
  { ops := [.notifyStatus], codes := [204] }]
/-- A notification that succeeds is answered with 204. -/
abbrev notifiedSessionStatusHasItsCode : Rule (AmfSent "notified session status has its code") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x notifiedSessionStatusHasItsCodeCodes).isEmpty
  demands x := (codesFor x notifiedSessionStatusHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .notifyStatus 204 }
  broken := { sent := sessionAnswer .notifyStatus 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedSessionStatusHasItsCode.watch : Watch notifiedSessionStatusHasItsCode where read := amfMessages "notified session status has its code"

/-- This answer has no content. -/
abbrev notifiedSessionStatusHasAnEmptyAnswer : Rule (AmfSent "notified session status has an empty answer") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && x.status == 204 && answersTo x [.notifyStatus]
  demands x := x.sent.body.isEmpty
  respected := { sent := sessionAnswer .notifyStatus 204 }
  broken := { sent := sessionAnswer .notifyStatus 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedSessionStatusHasAnEmptyAnswer.watch : Watch notifiedSessionStatusHasAnEmptyAnswer where read := amfMessages "notified session status has an empty answer"

/-- What the V-SMF or the I-SMF does. -/
def visitedSideFollowsTheStatusDuties : List StepDuty := [
  { deed := "releases the SM context of the PDU session", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the anchor SMF notified the status RELEASED"]] },
  { deed := "changes the access type of the PDU session to the anType of the notification", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the anchor SMF notified the status UPDATED with anType"]] },
  { deed := "overwrites the stored information on the PDN connection with the one received", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has epsPdnCnxInfo"]] },
  { deed := "releases the PDU session", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG"]] },
  { deed := "cleans up the resources of the PDU session in the AMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG"]] },
  { deed := "cleans up the resources of the PDU session in the NG-RAN", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG", "resources of the PDU session in the NG-RAN have to be cleaned up"]] }]
/-- When the notification says that the PDU session is released, the V-SMF or the I-SMF releases its SM context. When it says that it is updated, with an access type, this becomes the access type of the PDU session. New information on the PDN connection takes the place of the stored one. For a PDU session that was set up over an ePDG, the V-SMF or the I-SMF releases the PDU session and cleans up its resources in the AMF and, if needed, in the NG-RAN. -/
abbrev visitedSideFollowsTheStatus : Rule (AmfDeed "visited side follows the status") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSideFollowsTheStatusDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "releases the SM context of the PDU session", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the anchor SMF notified the status RELEASED", true)], done := true }
  broken := { nfType := "SMF", deed := "cleans up the resources of the PDU session in the NG-RAN", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG", true), ("resources of the PDU session in the NG-RAN have to be cleaned up", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSideFollowsTheStatus.watch : Watch visitedSideFollowsTheStatus where read := amfDeeds "visited side follows the status"

/-- What the V-SMF or the I-SMF does not do. -/
def duplicateReleaseStaysInsideDuties : List StepDuty := [
  { deed := "notifies the status of the SM context to the AMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_ID"]] },
  { deed := "releases the PDU session in the UE", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG"]] }]
/-- For a duplicated PDU session, the V-SMF or the I-SMF does not notify the AMF of the status of the SM context. For one that was set up over an ePDG, it does not release the PDU session in the UE. -/
abbrev duplicateReleaseStaysInside : Rule (AmfDeed "duplicate release stays inside") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x duplicateReleaseStaysInsideDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "notifies the status of the SM context to the AMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_ID", true)], done := false }
  broken := { nfType := "SMF", deed := "releases the PDU session in the UE", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the notification has the cause REL_DUE_TO_DUPLICATE_SESSION_EPDG", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def duplicateReleaseStaysInside.watch : Watch duplicateReleaseStaysInside where read := amfDeeds "duplicate release stays inside"

/-- A notification that fails or is redirected is answered with a status code that table 6.1.3.7.3.1-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev sessionStatusFailureHasAListedCode : Rule (AmfSent "session status failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.notifyStatus]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .notifyStatus 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .notifyStatus 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusFailureHasAListedCode.watch : Watch sessionStatusFailureHasAListedCode where read := amfMessages "session status failure has a listed code"

/-- An error 4xx or 5xx to a notification has problem details with an application error as its cause. -/
abbrev sessionStatusFailureIsExplained : Rule (AmfSent "session status failure is explained") where
  sources := [⟨"29.502", "5.2.2.10.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.notifyStatus] && 400 ≤ x.status
  demands x := explainsItself x
  respected := { sent := sessionAnswer .notifyStatus 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .notifyStatus 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStatusFailureIsExplained.watch : Watch sessionStatusFailureIsExplained where read := amfMessages "session status failure is explained"

/-! ## Mobile originated and terminated data -/

/-- The operation of each transfer. -/
def dataTravelWithTheirOperationDuties : List StepDuty := [
  { deed := "sends the mobile originated data with Send MO Data", cases := [["it is the AMF", "the AMF has mobile originated data of a PDU session for the SMF", "the data are anchored in the UPF"], ["it is the AMF", "the AMF has mobile originated data of a PDU session for the SMF", "the data are anchored in the NEF"]] },
  { deed := "transfers the mobile originated data to the anchor SMF with Transfer MO Data", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the V-SMF or the I-SMF got from the AMF mobile originated data that go over the NEF"]] },
  { deed := "transfers the mobile terminated data to the V-SMF or the I-SMF with Transfer MT Data", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "the anchor SMF got from the NEF mobile terminated data for a PDU session with a V-SMF or an I-SMF"]] }]
/-- Mobile originated data that came over NAS go from the AMF to the SMF, the V-SMF or the I-SMF with Send MO Data, when they are anchored in the UPF or in the NEF. Those that are anchored in the NEF go on to the anchor SMF with Transfer MO Data. Mobile terminated data that the anchor SMF got from the NEF go to the V-SMF or the I-SMF with Transfer MT Data. -/
abbrev dataTravelWithTheirOperation : Rule (AmfDeed "data travel with their operation") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x dataTravelWithTheirOperationDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends the mobile originated data with Send MO Data", told := [("it is the AMF", true), ("the AMF has mobile originated data of a PDU session for the SMF", true), ("the data are anchored in the UPF", true)], done := true }
  broken := { nfType := "AMF", deed := "transfers the mobile terminated data to the V-SMF or the I-SMF with Transfer MT Data", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("the anchor SMF got from the NEF mobile terminated data for a PDU session with a V-SMF or an I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataTravelWithTheirOperation.watch : Watch dataTravelWithTheirOperation where read := amfDeeds "data travel with their operation"

/-- The procedures, each with its operation. -/
def dataGoToTheirResourcePurposes : List (String × SmfOp) := [
  ("the AMF has mobile originated data of a PDU session for the SMF", .sendMoData),
  ("the V-SMF or the I-SMF got from the AMF mobile originated data that go over the NEF", .transferMoData),
  ("the anchor SMF got from the NEF mobile terminated data for a PDU session with a V-SMF or an I-SMF", .transferMtData)]
/-- Each of these requests is a POST on its custom operation: `send-mo-data` of the SM context, `transfer-mo-data` of the PDU session in the anchor SMF, `transfer-mt-data` of the PDU session in the V-SMF or the I-SMF. -/
abbrev dataGoToTheirResource : Rule (AmfSent "data go to their resource") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(meantOps x dataGoToTheirResourcePurposes).isEmpty
  demands x := (meantOps x dataGoToTheirResourcePurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"}}", told := [("the AMF has mobile originated data of a PDU session for the SMF", true)] }
  broken := { sent := { sessionAsk .transferMtData with request := { (sessionAsk .transferMtData).request with method := "PUT" } }, told := [("the anchor SMF got from the NEF mobile terminated data for a PDU session with a V-SMF or an I-SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataGoToTheirResource.watch : Watch dataGoToTheirResource where read := amfMessages "data go to their resource"

/-- What each request has. -/
def dataAreInTheRequestRows : List StepContent := [
  { ops := [.sendMoData], turn := .request, has := [([["moData"]], [])] },
  { ops := [.transferMoData], turn := .request, has := [([["moData"]], [])] },
  { ops := [.transferMtData], turn := .request, has := [([["mtData"]], [])] },
  { ops := [.transferMoData], turn := .request, cases := [["the V-SMF or the I-SMF got from the AMF mobile originated data that go over the NEF", "the AMF gave a counter of MO exception data"]], has := [([["moExpDataCounter"]], [])] }]
/-- The request has the data to send or to transfer. A Transfer MO Data also has the counter of MO exception data, when the AMF gave one. -/
abbrev dataAreInTheRequest : Rule (AmfSent "data are in the request") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x dataAreInTheRequestRows).isEmpty
  demands x := (stepsOf x dataAreInTheRequestRows).all (hasAllOf x)
  respected := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"}}" }
  broken := { sent := sessionAsk .transferMoData "{\"moData\":{\"contentId\":\"x\"}}", told := [("the V-SMF or the I-SMF got from the AMF mobile originated data that go over the NEF", true), ("the AMF gave a counter of MO exception data", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataAreInTheRequest.watch : Watch dataAreInTheRequest where read := amfMessages "data are in the request"

/-- An option of the request. -/
def exceptionCounterMayBeSentRows : List StepContent := [
  { ops := [.sendMoData], turn := .request, cases := [["the AMF has mobile originated data of a PDU session for the SMF", "small data rate control is enabled for the PDU session", "the UE accesses the network over NB-IoT", "the UE accessed the network with the establishment cause for MO exception data"]], has := [([["moExpDataCounter"]], [])] }]
/-- A Send MO Data may have the counter of MO exception data when small data rate control is enabled for the PDU session and the UE, which used this cause to access the network, does so over NB-IoT. -/
abbrev exceptionCounterMayBeSent : Rule (AmfSent "exception counter may be sent") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := !(stepsOf x exceptionCounterMayBeSentRows).isEmpty
  demands x := (stepsOf x exceptionCounterMayBeSentRows).any (hasAllOf x)
  respected := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"},\"moExpDataCounter\":{\"counter\":1}}", told := [("the AMF has mobile originated data of a PDU session for the SMF", true), ("small data rate control is enabled for the PDU session", true), ("the UE accesses the network over NB-IoT", true), ("the UE accessed the network with the establishment cause for MO exception data", true)] }
  broken := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"}}", told := [("the AMF has mobile originated data of a PDU session for the SMF", true), ("small data rate control is enabled for the PDU session", true), ("the UE accesses the network over NB-IoT", true), ("the UE accessed the network with the establishment cause for MO exception data", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exceptionCounterMayBeSent.watch : Watch exceptionCounterMayBeSent where read := amfMessages "exception counter may be sent"

/-- What the request leaves out. -/
def exceptionCounterNeedsItsCaseRows : List StepContent := [
  { ops := [.sendMoData], turn := .request, fails := ["small data rate control is enabled for the PDU session"], has := [([["moExpDataCounter"]], [])] },
  { ops := [.sendMoData], turn := .request, fails := ["the UE accesses the network over NB-IoT"], has := [([["moExpDataCounter"]], [])] },
  { ops := [.sendMoData], turn := .request, fails := ["the UE accessed the network with the establishment cause for MO exception data"], has := [([["moExpDataCounter"]], [])] }]
/-- This counter is not in the request in another case. -/
abbrev exceptionCounterNeedsItsCase : Rule (AmfSent "exception counter needs its case") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(stepsOf x exceptionCounterNeedsItsCaseRows).isEmpty
  demands x := (stepsOf x exceptionCounterNeedsItsCaseRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"}}", told := [("small data rate control is enabled for the PDU session", false)] }
  broken := { sent := sessionAsk .sendMoData "{\"moData\":{\"contentId\":\"x\"},\"moExpDataCounter\":{\"counter\":1}}", told := [("the UE accessed the network with the establishment cause for MO exception data", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exceptionCounterNeedsItsCase.watch : Watch exceptionCounterNeedsItsCase where read := amfMessages "exception counter needs its case"

/-- The code of the success in each case. -/
def dataAreAnsweredWithoutContentCodes : List StepAnswer := [
  { ops := [.sendMoData, .transferMoData, .transferMtData], codes := [204] }]
/-- A transfer of data that succeeds is answered with 204. -/
abbrev dataAreAnsweredWithoutContent : Rule (AmfSent "data are answered without content") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x dataAreAnsweredWithoutContentCodes).isEmpty
  demands x := (codesFor x dataAreAnsweredWithoutContentCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .sendMoData 204 }
  broken := { sent := sessionAnswer .sendMoData 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataAreAnsweredWithoutContent.watch : Watch dataAreAnsweredWithoutContent where read := amfMessages "data are answered without content"

/-- What the SMF does. -/
def dataAreFollowedByTheirActsDuties : List StepDuty := [
  { deed := "updates the anchor SMF with the counter of MO exception data", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the request has the counter of MO exception data", "the data are anchored in the UPF"]] },
  { deed := "forwards the mobile terminated data to the AMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received a Transfer MT Data"]] },
  { deed := "tells the AMF that extended buffering is supported", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received a Transfer MT Data", "its local policy allows extended buffering", "the NEF supports extended buffering"]] },
  { deed := "waits for a notification of failure of the AMF before it answers", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received a Transfer MT Data", "the AMF answered that it tries to reach the UE"]] }]
/-- After a Send MO Data with the counter of MO exception data, for data that are anchored in the UPF, the V-SMF or the I-SMF updates the anchor SMF, as 5.2.2.8.2.2 says. After a Transfer MT Data, the SMF forwards the data to the AMF, and tells it that extended buffering is supported, when its local policy allows it and the NEF supports it. When the AMF answers that it tries to reach the UE, the SMF waits for a notice of failure before it answers. -/
abbrev dataAreFollowedByTheirActs : Rule (AmfDeed "data are followed by their acts") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x dataAreFollowedByTheirActsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "updates the anchor SMF with the counter of MO exception data", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the request has the counter of MO exception data", true), ("the data are anchored in the UPF", true)], done := true }
  broken := { nfType := "SMF", deed := "waits for a notification of failure of the AMF before it answers", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it received a Transfer MT Data", true), ("the AMF answered that it tries to reach the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataAreFollowedByTheirActs.watch : Watch dataAreFollowedByTheirActs where read := amfDeeds "data are followed by their acts"

/-- A transfer of data that fails or is redirected is answered with a status code that the table of its operation lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev dataTransferFailureHasAListedCode : Rule (AmfSent "data transfer failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩, ⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.sendMoData, .transferMoData, .transferMtData]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .sendMoData 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .transferMtData 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataTransferFailureHasAListedCode.watch : Watch dataTransferFailureHasAListedCode where read := amfMessages "data transfer failure has a listed code"

/-- An error 4xx or 5xx to a Send MO Data has problem details with a cause that tells why it failed. -/
abbrev failedSendingIsExplained : Rule (AmfSent "failed sending is explained") where
  sources := [⟨"29.502", "5.2.2.11.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.byNf && 400 ≤ x.status && answersTo x [.sendMoData]
  demands x := x.json.isObject && (errorGiven x).isSome
  respected := { sent := sessionAnswer .sendMoData 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .sendMoData 500 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedSendingIsExplained.watch : Watch failedSendingIsExplained where read := amfMessages "failed sending is explained"

/-- An error 4xx or 5xx to a Transfer MO Data or to a Transfer MT Data may have an object that explains it, with a cause. -/
abbrev failedTransferMayBeExplained : Rule (AmfSent "failed transfer may be explained") where
  sources := [⟨"29.502", "5.2.2.12.1"⟩, ⟨"29.502", "5.2.2.13.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.byNf && 400 ≤ x.status && answersTo x [.transferMoData, .transferMtData]
  demands x := x.json.isObject && (errorGiven x).isSome
  respected := { sent := sessionAnswer .transferMoData 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .transferMtData 500 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedTransferMayBeExplained.watch : Watch failedTransferMayBeExplained where read := amfMessages "failed transfer may be explained"

/-- What the refusal has. -/
def waitingTimeIsPassedOnRows : List StepContent := [
  { ops := [.transferMtData], turn := .code 504, cases := [["the AMF gave an estimated maximum waiting time"]], has := [([["maxWaitingTime"]], [])] }]
/-- The refusal of a Transfer MT Data has the estimated maximum waiting time that the AMF gave. -/
abbrev waitingTimeIsPassedOn : Rule (AmfSent "waiting time is passed on") where
  sources := [⟨"29.502", "5.2.2.13.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x waitingTimeIsPassedOnRows).isEmpty
  demands x := (stepsOf x waitingTimeIsPassedOnRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .transferMtData 504 "{\"maxWaitingTime\":1}" (headers := [("content-type", "application/json")]), told := [("the AMF gave an estimated maximum waiting time", true)] }
  broken := { sent := sessionAnswer .transferMtData 504, told := [("the AMF gave an estimated maximum waiting time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitingTimeIsPassedOn.watch : Watch waitingTimeIsPassedOn where read := amfMessages "waiting time is passed on"

/-! ## Information of a PDU session context -/

/-- When information is retrieved. -/
def sessionInformationIsRetrievedDuties : List StepDuty := [
  { deed := "gets information of the PDU session context with Retrieve", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the UE is handed over from 5GS to EPS over N26", "the PDU session is associated with 3GPP access", "small data rate control applies to the PDU session"], ["it is the V-SMF or the I-SMF of the PDU session", "the UE moves from 5GS to EPS in idle mode over N26", "the PDU session is associated with 3GPP access", "small data rate control applies to the PDU session"], ["it is the V-SMF or the I-SMF of the PDU session", "the anchor of a PDU session of SSC mode 3 changes with several PDU sessions", "the old SMF and the AF coordinate at run time"]] }]
/-- The V-SMF or the I-SMF gets information of the PDU session context from the anchor SMF with the operation Retrieve: in a move to EPS over N26, for a PDU session over 3GPP access with small data rate control; and when the anchor of a PDU session of SSC mode 3 changes with several PDU sessions. -/
abbrev sessionInformationIsRetrieved : Rule (AmfDeed "session information is retrieved") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionInformationIsRetrievedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "gets information of the PDU session context with Retrieve", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE is handed over from 5GS to EPS over N26", true), ("the PDU session is associated with 3GPP access", true), ("small data rate control applies to the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "gets information of the PDU session context with Retrieve", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE is handed over from 5GS to EPS over N26", true), ("the PDU session is associated with 3GPP access", true), ("small data rate control applies to the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionInformationIsRetrieved.watch : Watch sessionInformationIsRetrieved where read := amfDeeds "session information is retrieved"

/-- The procedures, each with its operation. -/
def sessionRetrievalGoesToItsContextPurposes : List (String × SmfOp) := [
  ("the V-SMF or the I-SMF needs information of the PDU session context of the anchor SMF", .retrieveSession)]
/-- The request is a POST on the custom operation `retrieve` of the PDU session. -/
abbrev sessionRetrievalGoesToItsContext : Rule (AmfSent "session retrieval goes to its context") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantOps x sessionRetrievalGoesToItsContextPurposes).isEmpty
  demands x := (meantOps x sessionRetrievalGoesToItsContextPurposes).any (fitsSmfOp x)
  respected := { sent := sessionAsk .retrieveSession "{\"smallDataRateStatusReq\":true}", told := [("the V-SMF or the I-SMF needs information of the PDU session context of the anchor SMF", true)] }
  broken := { sent := { sessionAsk .retrieveSession with request := { (sessionAsk .retrieveSession).request with method := "PUT" } }, told := [("the V-SMF or the I-SMF needs information of the PDU session context of the anchor SMF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRetrievalGoesToItsContext.watch : Watch sessionRetrievalGoesToItsContext where read := amfMessages "session retrieval goes to its context"

/-- The options of the request. -/
def sessionRetrievalMaySayWhatItNeedsRows : List StepContent := [
  { ops := [.retrieveSession], turn := .request, cases := [["small data rate control applies to the PDU session"]], has := [([["smallDataRateStatusReq"]], ["true"])] },
  { ops := [.retrieveSession], turn := .request, cases := [["the anchor of a PDU session of SSC mode 3 changes with several PDU sessions", "the old SMF and the AF coordinate at run time"]], has := [([["pduSessionContextType"]], ["AF_COORDINATION_INFO"])] }]
/-- The request may ask for the status of the small data rate control, when this control applies to the PDU session, and for the coordination information of the AF, when the anchor of a PDU session of SSC mode 3 changes with several PDU sessions and the old SMF and the AF coordinate at run time. -/
abbrev sessionRetrievalMaySayWhatItNeeds : Rule (AmfSent "session retrieval may say what it needs") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := !(stepsOf x sessionRetrievalMaySayWhatItNeedsRows).isEmpty
  demands x := (stepsOf x sessionRetrievalMaySayWhatItNeedsRows).any (hasAllOf x)
  respected := { sent := sessionAsk .retrieveSession "{\"smallDataRateStatusReq\":true}", told := [("small data rate control applies to the PDU session", true)] }
  broken := { sent := sessionAsk .retrieveSession, told := [("the anchor of a PDU session of SSC mode 3 changes with several PDU sessions", true), ("the old SMF and the AF coordinate at run time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRetrievalMaySayWhatItNeeds.watch : Watch sessionRetrievalMaySayWhatItNeeds where read := amfMessages "session retrieval may say what it needs"

/-- What the request leaves out. -/
def sessionRetrievalNeedsItsCaseRows : List StepContent := [
  { ops := [.retrieveSession], turn := .request, fails := ["small data rate control applies to the PDU session"], has := [([["smallDataRateStatusReq"]], ["true"])] },
  { ops := [.retrieveSession], turn := .request, fails := ["the anchor of a PDU session of SSC mode 3 changes with several PDU sessions"], has := [([["pduSessionContextType"]], ["AF_COORDINATION_INFO"])] },
  { ops := [.retrieveSession], turn := .request, fails := ["the old SMF and the AF coordinate at run time"], has := [([["pduSessionContextType"]], ["AF_COORDINATION_INFO"])] }]
/-- The request asks for neither of them without its case. -/
abbrev sessionRetrievalNeedsItsCase : Rule (AmfSent "session retrieval needs its case") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x sessionRetrievalNeedsItsCaseRows).isEmpty
  demands x := (stepsOf x sessionRetrievalNeedsItsCaseRows).all (hasNoneOf x)
  respected := { sent := sessionAsk .retrieveSession, told := [("small data rate control applies to the PDU session", false)] }
  broken := { sent := sessionAsk .retrieveSession "{\"pduSessionContextType\":\"AF_COORDINATION_INFO\"}", told := [("the old SMF and the AF coordinate at run time", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRetrievalNeedsItsCase.watch : Watch sessionRetrievalNeedsItsCase where read := amfMessages "session retrieval needs its case"

/-- The code of the success in each case. -/
def retrievedSessionHasItsCodeCodes : List StepAnswer := [
  { ops := [.retrieveSession], codes := [200] }]
/-- A retrieval that succeeds is answered with 200. -/
abbrev retrievedSessionHasItsCode : Rule (AmfSent "retrieved session has its code") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(codesFor x retrievedSessionHasItsCodeCodes).isEmpty
  demands x := (codesFor x retrievedSessionHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := sessionAnswer .retrieveSession 200 "{\"smallDataRateStatus\":{\"remainPacketsUl\":1}}" }
  broken := { sent := sessionAnswer .retrieveSession 202 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedSessionHasItsCode.watch : Watch retrievedSessionHasItsCode where read := amfMessages "retrieved session has its code"

/-- What the answer has. -/
def retrievedSessionHasItsRateStatusRows : List StepContent := [
  { ops := [.retrieveSession], turn := .code 200, asks := [(["smallDataRateStatusReq"], "true")], has := [([["smallDataRateStatus"]], [])] }]
/-- The answer has the status of the small data rate control when it was asked for. -/
abbrev retrievedSessionHasItsRateStatus : Rule (AmfSent "retrieved session has its rate status") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x retrievedSessionHasItsRateStatusRows).isEmpty
  demands x := (stepsOf x retrievedSessionHasItsRateStatusRows).all (hasAllOf x)
  respected := { sent := sessionAnswer .retrieveSession 200 "{\"smallDataRateStatus\":{\"remainPacketsUl\":1}}" (asked := "{\"smallDataRateStatusReq\":true}") }
  broken := { sent := sessionAnswer .retrieveSession 200 "" (asked := "{\"smallDataRateStatusReq\":true}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retrievedSessionHasItsRateStatus.watch : Watch retrievedSessionHasItsRateStatus where read := amfMessages "retrieved session has its rate status"

/-- A retrieval that fails or is redirected is answered with a status code that table 6.1.3.6.4.5.2-2 lists, or with an error code that 29.500 makes mandatory for POST. -/
abbrev sessionRetrievalFailureHasAListedCode : Rule (AmfSent "session retrieval failure has a listed code") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := failsIn x [.retrieveSession]
  demands x := failsWithAListedCode x
  respected := { sent := sessionAnswer .retrieveSession 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .retrieveSession 405 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRetrievalFailureHasAListedCode.watch : Watch sessionRetrievalFailureHasAListedCode where read := amfMessages "session retrieval failure has a listed code"

/-- An error 4xx or 5xx to a retrieval may have problem details with an application error of this table as its cause. -/
abbrev failedRetrievalMayBeExplained : Rule (AmfSent "failed retrieval may be explained") where
  sources := [⟨"29.502", "5.2.2.14.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.byNf && 400 ≤ x.status && answersTo x [.retrieveSession]
  demands x := explainsItself x && (errorGiven x).isSome
  respected := { sent := sessionAnswer .retrieveSession 500 "{\"cause\":\"SYSTEM_FAILURE\"}" }
  broken := { sent := sessionAnswer .retrieveSession 500 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRetrievalMayBeExplained.watch : Watch failedRetrievalMayBeExplained where read := amfMessages "failed retrieval may be explained"

end FiveG.Smf
