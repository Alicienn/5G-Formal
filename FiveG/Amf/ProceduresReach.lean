import FiveG.Amf.ProceduresServices

/-! How a network function has the AMF make a UE or a group of UEs reachable, and how it learns in which domain a voice call ends (29.518 5.4). -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData

/-! ## To make a UE reachable -/

/-- The occasions. -/
def reachabilityHasItsOccasionsCases : List CommonDuty := [
  ⟨"invokes EnableUEReachability", [["a short message has to be sent to the UE over NAS"], ["mobile terminated data have to be sent to the UE in the control plane, with the UPF as anchor"], ["the network triggers the connection resume of a UE in RRC inactive with CN based MT communication handling"]]⟩]
/-- A network function such as an SMSF or an SMF has the AMF make a UE reachable with EnableUEReachability: to send it a short message over NAS, when it is idle or connected; to carry its data in the control plane, as the optimization for the Internet of Things does with the UPF as anchor; and to resume the connection of a UE with RRC inactive, when the core network handles the data for it. -/
abbrev reachabilityHasItsOccasions : Rule (AmfDeed "reachability has its occasions") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue reachabilityHasItsOccasionsCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes EnableUEReachability", told := [("a short message has to be sent to the UE over NAS", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes EnableUEReachability", told := [("a short message has to be sent to the UE over NAS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityHasItsOccasions.watch : Watch reachabilityHasItsOccasions where read := amfDeeds "reachability has its occasions"

/-- The occasions. -/
def domainSelectionAndGroupsHaveTheirOperationsCases : List CommonDuty := [
  ⟨"invokes ProvideDomainSelectionInfo", [["it needs the information about the UE for the terminating domain selection of IMS voice"]]⟩,
  ⟨"invokes EnableGroupReachability", [["the UEs involved in an MBS session have to become reachable for its activation"]]⟩]
/-- A network function such as a UDM gets with ProvideDomainSelectionInfo what it needs to choose the domain where a voice call of IMS ends. One such as an SMF has the AMF make the UEs of an MBS session reachable, when this is activated, with EnableGroupReachability. -/
abbrev domainSelectionAndGroupsHaveTheirOperations : Rule (AmfDeed "domain selection and groups have their operations") where
  sources := [⟨"29.518", "5.4.2.3.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue domainSelectionAndGroupsHaveTheirOperationsCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes ProvideDomainSelectionInfo", told := [("it needs the information about the UE for the terminating domain selection of IMS voice", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes EnableGroupReachability", told := [("the UEs involved in an MBS session have to become reachable for its activation", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainSelectionAndGroupsHaveTheirOperations.watch : Watch domainSelectionAndGroupsHaveTheirOperations where read := amfDeeds "domain selection and groups have their operations"

/-- The operations of this rule. -/
def reachabilityRequestsHaveTheirMethodAndUriOperations : List String := ["EnableUEReachability", "ProvideDomainSelectionInfo", "EnableGroupReachability", "UEReachabilityInfoNotify"]
/-- A request of this service has the method and the URI of its operation (`reachProcedures`): a PUT on `ue-reachind` of the UE; a GET on the context of the UE; a POST on the custom operation `enable-group-reachability` of the contexts; a notification is a POST on the URI that the request for the group gave. -/
abbrev reachabilityRequestsHaveTheirMethodAndUri : Rule (AmfSent "reachability requests have their method and uri") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩, ⟨"29.518", "5.4.2.3.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "AMF"]
  applies x := x.isRequest && x.byNf && x.intent.any reachabilityRequestsHaveTheirMethodAndUriOperations.contains
  demands x := x.intent.any x.asksAs
  respected := { sent := procedureAsk "EnableUEReachability" "{\"reachability\":\"REACHABLE\"}", intent := some "EnableUEReachability" }
  broken := { sent := { procedureAsk "UEReachabilityInfoNotify" with request := { (procedureAsk "UEReachabilityInfoNotify").request with method := "HEAD" } }, intent := some "UEReachabilityInfoNotify" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityRequestsHaveTheirMethodAndUri.watch : Watch reachabilityRequestsHaveTheirMethodAndUri where read := amfMessages "reachability requests have their method and uri"

/-- What each has. -/
def reachabilityRequestsHaveTheirContentContents : List ProcedureContent := [
  ⟨"EnableUEReachability", 0, [[]], [], [], ["reachability"], []⟩,
  ⟨"EnableGroupReachability", 0, [[]], [], [], ["ueInfoList"], []⟩,
  ⟨"EnableGroupReachability", 0, [[]], [], [], ["tmgi"], []⟩]
/-- The request for one UE has the reachability to reach (EnableUeReachabilityReqData), and that for a group has the UEs and the TMGI of the MBS session (EnableGroupReachabilityReqData). -/
abbrev reachabilityRequestsHaveTheirContent : Rule (AmfSent "reachability requests have their content") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents reachabilityRequestsHaveTheirContentContents).isEmpty
  demands x := (x.contents reachabilityRequestsHaveTheirContentContents).all x.contains
  respected := { sent := procedureAsk "EnableUEReachability" "{\"reachability\":\"REACHABLE\"}" }
  broken := { sent := procedureAsk "EnableGroupReachability" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityRequestsHaveTheirContent.watch : Watch reachabilityRequestsHaveTheirContent where read := amfMessages "reachability requests have their content"

/-- The request for the choice of the domain has the query parameter `info-class` with the value `TADS`. -/
abbrev domainSelectionAsksForItsClass : Rule (AmfSent "domain selection asks for its class") where
  sources := [⟨"29.518", "5.4.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.invokes ["ProvideDomainSelectionInfo"]
  demands x := x.request.query.any fun q => (Http.pieces '&' q.toList []).contains "info-class=TADS"
  respected := { sent := { procedureAsk "ProvideDomainSelectionInfo" with request := { (procedureAsk "ProvideDomainSelectionInfo").request with query := some "info-class=TADS" } } }
  broken := { sent := procedureAsk "ProvideDomainSelectionInfo" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainSelectionAsksForItsClass.watch : Watch domainSelectionAsksForItsClass where read := amfMessages "domain selection asks for its class"

/-- What it then lacks. -/
def otherRequestsDescribeNoFlowsContents : List ProcedureContent := [
  ⟨"EnableUEReachability", 0, [["the network does not trigger the connection resume of a UE in RRC inactive with CN based MT communication handling"]], [], [], ["qosFlowInfoList"], []⟩,
  ⟨"EnableUEReachability", 0, [["the network does not trigger the connection resume of a UE in RRC inactive with CN based MT communication handling"]], [], [], ["pduSessionId"], []⟩]
/-- Outside such a resume, the request has neither these flows nor the PDU session. -/
abbrev otherRequestsDescribeNoFlows : Rule (AmfSent "other requests describe no flows") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.byNf && !(x.contents otherRequestsDescribeNoFlowsContents).isEmpty
  demands x := (x.contents otherRequestsDescribeNoFlowsContents).all fun r => !x.contains r
  respected := { sent := procedureAsk "EnableUEReachability" "{\"reachability\":\"REACHABLE\"}", told := [("the network does not trigger the connection resume of a UE in RRC inactive with CN based MT communication handling", true)] }
  broken := { sent := procedureAsk "EnableUEReachability" "{\"pduSessionId\":{\"x\":1}}", told := [("the network does not trigger the connection resume of a UE in RRC inactive with CN based MT communication handling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRequestsDescribeNoFlows.watch : Watch otherRequestsDescribeNoFlows where read := amfMessages "other requests describe no flows"

/-- What it may give. -/
def resumeMayDescribeItsFlowsContents : List ProcedureContent := [
  ⟨"EnableUEReachability", 0, [["the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling"]], [(["pduSessionId"], "")], [], ["qosFlowInfoList", "*", "ppi"], []⟩,
  ⟨"EnableUEReachability", 0, [["the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling"]], [(["pduSessionId"], "")], [], ["qosFlowInfoList", "*", "arp"], []⟩,
  ⟨"EnableUEReachability", 0, [["the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling"]], [(["pduSessionId"], "")], [], ["qosFlowInfoList", "*", "qfi"], []⟩,
  ⟨"EnableUEReachability", 0, [["the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling"]], [(["pduSessionId"], "")], [], ["qosFlowInfoList", "*", "5qi"], []⟩,
  ⟨"EnableUEReachability", 0, [["the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling"]], [(["pduSessionId"], "")], [], ["qosFlowInfoList", "*", "dlDataSize"], []⟩]
/-- When such a connection is to be resumed, the SMF may give for each QoS flow with packets the paging policy, the ARP, the flow identity, the 5QI and the size of the data, with the identity of the PDU session, for the NG-RAN to consider when it pages. -/
abbrev resumeMayDescribeItsFlows : Rule (AmfSent "resume may describe its flows") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.byNf && !(x.contents resumeMayDescribeItsFlowsContents).isEmpty
  demands x := (x.contents resumeMayDescribeItsFlowsContents).any x.contains
  respected := { sent := procedureAsk "EnableUEReachability" "{\"reachability\":\"REACHABLE\",\"pduSessionId\":{\"x\":1},\"qosFlowInfoList\":[{\"ppi\":{\"x\":1},\"arp\":{\"x\":1},\"qfi\":{\"x\":1},\"5qi\":{\"x\":1},\"dlDataSize\":{\"x\":1}}]}", told := [("the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling", true)] }
  broken := { sent := procedureAsk "EnableUEReachability" "{\"pduSessionId\":{\"x\":1}}", told := [("the network triggers the connection resume of the UE in RRC inactive with CN based MT communication handling", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeMayDescribeItsFlows.watch : Watch resumeMayDescribeItsFlows where read := amfMessages "resume may describe its flows"

/-- When it asks again. -/
def urgentDataAreAskedForAgainCases : List CommonDuty := [
  ⟨"sends a new EnableUEReachability request with the higher priority or the different Paging Policy Indicator", [["it waits for the response for the UE connection resume from the AMF", "it receives a Data Notification of the UPF for another QoS flow with a higher priority than indicated to the AMF"], ["it waits for the response for the UE connection resume from the AMF", "it receives downlink data packets of another QoS flow with a higher priority than indicated to the AMF"], ["it waits for the response for the UE connection resume from the AMF", "it derives a different Paging Policy Indicator from the additional data or Data Notification"], ["it received a reject response with the Estimated Maximum Wait time from the AMF", "it receives a Data Notification of the UPF for another QoS flow with a higher priority than indicated to the AMF"], ["it received a reject response with the Estimated Maximum Wait time from the AMF", "it receives downlink data packets of another QoS flow with a higher priority than indicated to the AMF"], ["it received a reject response with the Estimated Maximum Wait time from the AMF", "it derives a different Paging Policy Indicator from the additional data or Data Notification"]]⟩]
/-- While it waits for the answer, or after a refusal with the longest time to wait, the SMF asks again, with a higher priority or another paging policy, when data or a notification of data come for another QoS flow with a higher priority than it had told the AMF, or when they lead to another paging policy. -/
abbrev urgentDataAreAskedForAgain : Rule (AmfDeed "urgent data are asked for again") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue urgentDataAreAskedForAgainCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a new EnableUEReachability request with the higher priority or the different Paging Policy Indicator", told := [("it waits for the response for the UE connection resume from the AMF", true), ("it receives a Data Notification of the UPF for another QoS flow with a higher priority than indicated to the AMF", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a new EnableUEReachability request with the higher priority or the different Paging Policy Indicator", told := [("it waits for the response for the UE connection resume from the AMF", true), ("it receives a Data Notification of the UPF for another QoS flow with a higher priority than indicated to the AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urgentDataAreAskedForAgain.watch : Watch urgentDataAreAskedForAgain where read := amfDeeds "urgent data are asked for again"

/-- When it may ask again. -/
def otherDataMayBeAskedForAgainCases : List CommonDuty := [
  ⟨"sends a new EnableUEReachability request for the other QoS flow", [["it waits for the response for the UE connection resume from the AMF", "it receives a Data Notification of the UPF for another QoS flow with the same or a lower priority than indicated to the AMF", "its local configuration allows it"], ["it waits for the response for the UE connection resume from the AMF", "it receives downlink data packets of another QoS flow with the same or a lower priority than indicated to the AMF", "its local configuration allows it"], ["it received a reject response with the Estimated Maximum Wait time from the AMF", "it receives a Data Notification of the UPF for another QoS flow with the same or a lower priority than indicated to the AMF", "its local configuration allows it"], ["it received a reject response with the Estimated Maximum Wait time from the AMF", "it receives downlink data packets of another QoS flow with the same or a lower priority than indicated to the AMF", "its local configuration allows it"]]⟩]
/-- By its configuration, the SMF may also ask again when such data come for a QoS flow with the same or a lower priority. -/
abbrev otherDataMayBeAskedForAgain : Rule (AmfDeed "other data may be asked for again") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf && ["SMF"].contains x.nfType && x.isDue otherDataMayBeAskedForAgainCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends a new EnableUEReachability request for the other QoS flow", told := [("it waits for the response for the UE connection resume from the AMF", true), ("it receives a Data Notification of the UPF for another QoS flow with the same or a lower priority than indicated to the AMF", true), ("its local configuration allows it", true)], done := true }
  broken := { nfType := "SMF", deed := "sends a new EnableUEReachability request for the other QoS flow", told := [("it waits for the response for the UE connection resume from the AMF", true), ("it receives a Data Notification of the UPF for another QoS flow with the same or a lower priority than indicated to the AMF", true), ("its local configuration allows it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherDataMayBeAskedForAgain.watch : Watch otherDataMayBeAskedForAgain where read := amfDeeds "other data may be asked for again"

/-- What is kept. -/
def flowsAreKeptForPagingCases : List CommonDuty := [
  ⟨"stores or updates the information of each QoS flow in the request", [["it received an EnableUEReachability request", "the UE is not reachable yet", "the request has information about QoS flows"]]⟩]
/-- Until the UE is reachable, the AMF stores or updates what each request says about a QoS flow: its paging policy, its ARP, its identity, its 5QI and the size of its data. -/
abbrev flowsAreKeptForPaging : Rule (AmfDeed "flows are kept for paging") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue flowsAreKeptForPagingCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "stores or updates the information of each QoS flow in the request", told := [("it received an EnableUEReachability request", true), ("the UE is not reachable yet", true), ("the request has information about QoS flows", true)], done := true }
  broken := { nfType := "AMF", deed := "stores or updates the information of each QoS flow in the request", told := [("it received an EnableUEReachability request", true), ("the UE is not reachable yet", true), ("the request has information about QoS flows", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsAreKeptForPaging.watch : Watch flowsAreKeptForPaging where read := amfDeeds "flows are kept for paging"

/-- When it is given. -/
def flowsMayBeGivenToTheRanCases : List CommonDuty := [
  ⟨"provides the information of each QoS flow to the NG-RAN", [["it pages the UE", "it has received information about QoS flows of the UE", "its local configuration allows it"]]⟩]
/-- When it pages the UE, the AMF may give this information for each QoS flow to the NG-RAN, by its configuration. -/
abbrev flowsMayBeGivenToTheRan : Rule (AmfDeed "flows may be given to the ran") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue flowsMayBeGivenToTheRanCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "provides the information of each QoS flow to the NG-RAN", told := [("it pages the UE", true), ("it has received information about QoS flows of the UE", true), ("its local configuration allows it", true)], done := true }
  broken := { nfType := "AMF", deed := "provides the information of each QoS flow to the NG-RAN", told := [("it pages the UE", true), ("it has received information about QoS flows of the UE", true), ("its local configuration allows it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsMayBeGivenToTheRan.watch : Watch flowsMayBeGivenToTheRan where read := amfDeeds "flows may be given to the ran"

/-- What is done when. -/
def ueIsMadeReachableCases : List CommonDuty := [
  ⟨"answers 200 immediately", [["it received an EnableUEReachability request", "the UE is in CM-CONNECTED", "the UE is not in extended DRX for RRC inactive"]]⟩,
  ⟨"pages the UE", [["it received an EnableUEReachability request", "the UE is in CM-IDLE", "the NAS message is to be sent over 3GPP access", "paging is not restricted for the UE", "the UE is not in extended DRX"]]⟩,
  ⟨"answers 200", [["it received an EnableUEReachability request", "the UE became CM-CONNECTED after the page", "the UE has not rejected the page", "it has not answered the request yet"], ["it received an EnableUEReachability request", "the UE is in extended DRX for RRC inactive with CN based MT communication handling", "an N2 notification tells that the UE is in RRC-CONNECTED or reachable for downlink data or signalling", "it has not answered the request yet"]]⟩,
  ⟨"sends an N2 RAN paging request to the NG-RAN to resume the RRC connection of the UE", [["it received an EnableUEReachability request", "the UE is in extended DRX for RRC inactive with CN based MT communication handling", "it determines that the UE is reachable"]]⟩]
/-- What the AMF does to make the UE reachable. It answers a connected UE at once. It pages an idle one when the message goes over 3GPP access and the paging is not restricted, and answers with success once the UE is connected, if it has not rejected the page. For a UE in extended DRX with RRC inactive whose data the core network handles, it asks the NG-RAN to page and resume the connection as soon as it takes the UE as reachable, and answers with success when the NG-RAN tells that the UE is connected or can be reached. -/
abbrev ueIsMadeReachable : Rule (AmfDeed "ue is made reachable") where
  sources := [⟨"29.518", "5.4.1"⟩, ⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue ueIsMadeReachableCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "answers 200 immediately", told := [("it received an EnableUEReachability request", true), ("the UE is in CM-CONNECTED", true), ("the UE is not in extended DRX for RRC inactive", true)], done := true }
  broken := { nfType := "AMF", deed := "sends an N2 RAN paging request to the NG-RAN to resume the RRC connection of the UE", told := [("it received an EnableUEReachability request", true), ("the UE is in extended DRX for RRC inactive with CN based MT communication handling", true), ("it determines that the UE is reachable", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsMadeReachable.watch : Watch ueIsMadeReachable where read := amfDeeds "ue is made reachable"

/-- When it does not page. -/
def restrictedUeIsNotPagedCases : List CommonDuty := [
  ⟨"pages the UE", [["it received an EnableUEReachability request", "the UE is in CM-IDLE", "paging is restricted for the UE by its Paging Restriction Information"]]⟩]
/-- The AMF does not page an idle UE for such a request when its paging restriction does not allow it. -/
abbrev restrictedUeIsNotPaged : Rule (AmfDeed "restricted ue is not paged") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue restrictedUeIsNotPagedCases
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "pages the UE", told := [("it received an EnableUEReachability request", true), ("the UE is in CM-IDLE", true), ("paging is restricted for the UE by its Paging Restriction Information", true)], done := false }
  broken := { nfType := "AMF", deed := "pages the UE", told := [("it received an EnableUEReachability request", true), ("the UE is in CM-IDLE", true), ("paging is restricted for the UE by its Paging Restriction Information", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedUeIsNotPaged.watch : Watch restrictedUeIsNotPaged where read := amfDeeds "restricted ue is not paged"

/-- The codes of success. -/
def reachabilitySuccessHasItsCodeCodes : List ProcedureAnswer := [
  ⟨"EnableUEReachability", [[]], [], [200]⟩,
  ⟨"ProvideDomainSelectionInfo", [[]], [], [200]⟩,
  ⟨"EnableGroupReachability", [[]], [], [200]⟩]
/-- A request of this service that succeeds is answered 200. -/
abbrev reachabilitySuccessHasItsCode : Rule (AmfSent "reachability success has its code") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩, ⟨"29.518", "5.4.2.3.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.isSuccess && !(x.answers reachabilitySuccessHasItsCodeCodes).isEmpty
  demands x := (x.answers reachabilitySuccessHasItsCodeCodes).all fun r => r.codes.contains x.status
  respected := { sent := procedureAnswer "EnableUEReachability" 200 "{\"reachability\":\"REACHABLE\"}" }
  broken := { sent := procedureAnswer "EnableGroupReachability" 204 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilitySuccessHasItsCode.watch : Watch reachabilitySuccessHasItsCode where read := amfMessages "reachability success has its code"

/-- What it has. -/
def reachabilityAnswerHasItsContentContents : List ProcedureContent := [
  ⟨"EnableUEReachability", 200, [[]], [], [], ["reachability"], []⟩]
/-- The answer 200 for one UE has the reachability (EnableUeReachabilityRspData). -/
abbrev reachabilityAnswerHasItsContent : Rule (AmfSent "reachability answer has its content") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents reachabilityAnswerHasItsContentContents).isEmpty
  demands x := (x.contents reachabilityAnswerHasItsContentContents).all x.contains
  respected := { sent := procedureAnswer "EnableUEReachability" 200 "{\"reachability\":\"REACHABLE\"}" }
  broken := { sent := procedureAnswer "EnableUEReachability" 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reachabilityAnswerHasItsContent.watch : Watch reachabilityAnswerHasItsContent where read := amfMessages "reachability answer has its content"

/-- The refusals. -/
def unreachableUeIsRefusedCases : List ProcedureRefusal := [
  ⟨"EnableUEReachability", [["the UE is in a Non-Allowed Area", "the request is not for a regulatory prioritized service"]], [], 403, "UE_IN_NON_ALLOWED_AREA"⟩,
  ⟨"EnableUEReachability", [["paging is restricted for the UE by its Paging Restriction Information"], ["the UE rejects the paging"]], [], 409, "REJECTION_DUE_TO_PAGING_RESTRICTION"⟩,
  ⟨"EnableUEReachability", [["the AMF determines that the UE is unreachable"]], [], 504, "UE_NOT_REACHABLE"⟩]
/-- How the AMF refuses to make a UE reachable. It answers 403 with `UE_IN_NON_ALLOWED_AREA` when the UE is in an area that is not allowed and the service has no regulatory priority; 409 with `REJECTION_DUE_TO_PAGING_RESTRICTION` when the paging restriction does not allow the page, or the UE rejects it; 504 with `UE_NOT_REACHABLE` when it takes the UE as unreachable, as in MICO mode or in extended DRX. -/
abbrev unreachableUeIsRefused : Rule (AmfSent "unreachable ue is refused") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals unreachableUeIsRefusedCases).isEmpty
  demands x := (x.refusals unreachableUeIsRefusedCases).any x.refusesAs
  respected := { sent := procedureAnswer "EnableUEReachability" 403 "{\"cause\":\"UE_IN_NON_ALLOWED_AREA\"}", told := [("the UE is in a Non-Allowed Area", true), ("the request is not for a regulatory prioritized service", true)] }
  broken := { sent := procedureAnswer "EnableUEReachability" 400, told := [("the AMF determines that the UE is unreachable", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unreachableUeIsRefused.watch : Watch unreachableUeIsRefused where read := amfMessages "unreachable ue is refused"

/-- A request for a service of regulatory priority is not refused with `UE_IN_NON_ALLOWED_AREA`. -/
abbrev priorityServiceIsNotRefusedForItsArea : Rule (AmfSent "priority service is not refused for its area") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && x.is "the request is for a regulatory prioritized service" && x.procedureIn ["EnableUEReachability"]
  demands x := (x.errorGiven == some "UE_IN_NON_ALLOWED_AREA") == false
  respected := { sent := procedureAnswer "EnableUEReachability" 504 "{\"cause\":\"UE_NOT_RESPONDING\"}", told := [("the request is for a regulatory prioritized service", true)] }
  broken := { sent := procedureAnswer "EnableUEReachability" 403 "{\"cause\":\"UE_IN_NON_ALLOWED_AREA\"}", told := [("the request is for a regulatory prioritized service", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityServiceIsNotRefusedForItsArea.watch : Watch priorityServiceIsNotRefusedForItsArea where read := amfMessages "priority service is not refused for its area"

/-- The answer 504 with `UE_NOT_REACHABLE` has the longest time to wait, as the AMF estimates it, in `maxWaitingTime`. -/
abbrev unreachableUeHasItsWaitingTime : Rule (AmfSent "unreachable ue has its waiting time") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && x.status == 504 && x.errorGiven == some "UE_NOT_REACHABLE" && x.procedureIn ["EnableUEReachability"]
  demands x := x.shows (["maxWaitingTime"], "")
  respected := { sent := procedureAnswer "EnableUEReachability" 504 "{\"cause\":\"UE_NOT_REACHABLE\",\"maxWaitingTime\":60}" }
  broken := { sent := procedureAnswer "EnableUEReachability" 504 "{\"cause\":\"UE_NOT_REACHABLE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unreachableUeHasItsWaitingTime.watch : Watch unreachableUeHasItsWaitingTime where read := amfMessages "unreachable ue has its waiting time"

/-- How it is reached. -/
def refusedUeIsReachedLaterCases : List CommonDuty := [
  ⟨"sends an N2 RAN paging request to the NG-RAN to resume the RRC connection, with the information of the request", [["it answered an EnableUEReachability request with 504 and UE_NOT_REACHABLE", "it determines that the UE is reachable", "the UE is in extended DRX for RRC inactive with CN based MT communication handling"]]⟩,
  ⟨"pages the UE with CN paging", [["it answered an EnableUEReachability request with 504 and UE_NOT_REACHABLE", "it determines that the UE is reachable", "the UE is in extended DRX in CM-IDLE"]]⟩]
/-- After such an answer 504, as soon as the AMF takes the UE as reachable, it pages it: through the NG-RAN, with what the request said about the PDU session and its QoS flows, to resume the connection of a UE in extended DRX with RRC inactive whose data the core network handles; and with a page of the core network, for an idle UE in extended DRX. -/
abbrev refusedUeIsReachedLater : Rule (AmfDeed "refused ue is reached later") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue refusedUeIsReachedLaterCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends an N2 RAN paging request to the NG-RAN to resume the RRC connection, with the information of the request", told := [("it answered an EnableUEReachability request with 504 and UE_NOT_REACHABLE", true), ("it determines that the UE is reachable", true), ("the UE is in extended DRX for RRC inactive with CN based MT communication handling", true)], done := true }
  broken := { nfType := "AMF", deed := "pages the UE with CN paging", told := [("it answered an EnableUEReachability request with 504 and UE_NOT_REACHABLE", true), ("it determines that the UE is reachable", true), ("the UE is in extended DRX in CM-IDLE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedUeIsReachedLater.watch : Watch refusedUeIsReachedLater where read := amfDeeds "refused ue is reached later"

/-! ## The domain where a call ends -/

/-- What the answer has. -/
def domainSelectionAnswerHasItsInformationContents : List ProcedureContent := [
  ⟨"ProvideDomainSelectionInfo", 200, [["the AMF knows whether IMS voice over PS session is supported"]], [], [], ["supportVoPS"], []⟩,
  ⟨"ProvideDomainSelectionInfo", 200, [["the AMF knows the time of the last radio contact with the UE"]], [], [], ["lastActTime"], []⟩,
  ⟨"ProvideDomainSelectionInfo", 200, [["the AMF knows the current access type of the UE"]], [], [], ["accessType"], []⟩,
  ⟨"ProvideDomainSelectionInfo", 200, [["the AMF knows the current RAT type of the UE"]], [], [], ["ratType"], []⟩]
/-- The answer about the domain has what the AMF knows of the UE: whether it supports IMS voice over a PS session, the time of its last radio contact, its present type of access and of RAT. -/
abbrev domainSelectionAnswerHasItsInformation : Rule (AmfSent "domain selection answer has its information") where
  sources := [⟨"29.518", "5.4.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents domainSelectionAnswerHasItsInformationContents).isEmpty
  demands x := (x.contents domainSelectionAnswerHasItsInformationContents).all x.contains
  respected := { sent := procedureAnswer "ProvideDomainSelectionInfo" 200 "{\"supportVoPS\":{\"x\":1}}", told := [("the AMF knows whether IMS voice over PS session is supported", true)] }
  broken := { sent := procedureAnswer "ProvideDomainSelectionInfo" 200, told := [("the AMF knows the current RAT type of the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainSelectionAnswerHasItsInformation.watch : Watch domainSelectionAnswerHasItsInformation where read := amfMessages "domain selection answer has its information"

/-- The refusals. -/
def domainSelectionIsRefusedCases : List ProcedureRefusal := [
  ⟨"ProvideDomainSelectionInfo", [["the request cannot be completed", "a registration procedure is ongoing for the UE"]], [], 409, "TEMPORARY_REJECT_REGISTRATION_ONGOING"⟩,
  ⟨"ProvideDomainSelectionInfo", [["the request cannot be completed", "the UE is in RM-DEREGISTERED"]], [], 403, "UE_DEREGISTERED"⟩]
/-- The AMF refuses this information with 409 and `TEMPORARY_REJECT_REGISTRATION_ONGOING` when the UE is registering, and with 403 and `UE_DEREGISTERED` when it is deregistered. -/
abbrev domainSelectionIsRefused : Rule (AmfSent "domain selection is refused") where
  sources := [⟨"29.518", "5.4.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.refusals domainSelectionIsRefusedCases).isEmpty
  demands x := (x.refusals domainSelectionIsRefusedCases).any x.refusesAs
  respected := { sent := procedureAnswer "ProvideDomainSelectionInfo" 409 "{\"cause\":\"TEMPORARY_REJECT_REGISTRATION_ONGOING\"}", told := [("the request cannot be completed", true), ("a registration procedure is ongoing for the UE", true)] }
  broken := { sent := procedureAnswer "ProvideDomainSelectionInfo" 400, told := [("the request cannot be completed", true), ("the UE is in RM-DEREGISTERED", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainSelectionIsRefused.watch : Watch domainSelectionIsRefused where read := amfMessages "domain selection is refused"

/-- What it should do. -/
def domainSelectionShouldBeAskedAgainCases : List CommonDuty := [
  ⟨"repeats the request after a suitable delay", [["its ProvideDomainSelectionInfo request was rejected with 409 and TEMPORARY_REJECT_REGISTRATION_ONGOING"]]⟩]
/-- After an answer 409 with `TEMPORARY_REJECT_REGISTRATION_ONGOING`, the consumer should ask again after a suitable time. -/
abbrev domainSelectionShouldBeAskedAgain : Rule (AmfDeed "domain selection should be asked again") where
  sources := [⟨"29.518", "5.4.2.3.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNf && x.isDue domainSelectionShouldBeAskedAgainCases
  demands x := x.done
  respected := { nfType := "SMF", deed := "repeats the request after a suitable delay", told := [("its ProvideDomainSelectionInfo request was rejected with 409 and TEMPORARY_REJECT_REGISTRATION_ONGOING", true)], done := true }
  broken := { nfType := "SMF", deed := "repeats the request after a suitable delay", told := [("its ProvideDomainSelectionInfo request was rejected with 409 and TEMPORARY_REJECT_REGISTRATION_ONGOING", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainSelectionShouldBeAskedAgain.watch : Watch domainSelectionShouldBeAskedAgain where read := amfDeeds "domain selection should be asked again"

/-! ## A group of UEs -/

/-- When the list is there. -/
def connectedUesAreListedContents : List ProcedureContent := [
  ⟨"EnableGroupReachability", 200, [["a UE of the request is in CM-CONNECTED"]], [], [], ["ueConnectedList"], []⟩]
/-- When at least one UE of the group is connected, the answer 200 lists the connected ones. -/
abbrev connectedUesAreListed : Rule (AmfSent "connected ues are listed") where
  sources := [⟨"29.518", "5.4.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents connectedUesAreListedContents).isEmpty
  demands x := (x.contents connectedUesAreListedContents).all x.contains
  respected := { sent := procedureAnswer "EnableGroupReachability" 200 "{\"ueConnectedList\":{\"x\":1}}", told := [("a UE of the request is in CM-CONNECTED", true)] }
  broken := { sent := procedureAnswer "EnableGroupReachability" 200, told := [("a UE of the request is in CM-CONNECTED", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedUesAreListed.watch : Watch connectedUesAreListed where read := amfMessages "connected ues are listed"

/-- Which UEs are paged. -/
def idleUesOfTheGroupArePagedCases : List CommonDuty := [
  ⟨"pages the UE", [["it accepted an EnableGroupReachability request", "the UE is in the list of UEs of the request", "the UE is in CM-IDLE"]]⟩]
/-- The AMF pages the UEs of the group that are idle. -/
abbrev idleUesOfTheGroupArePaged : Rule (AmfDeed "idle ues of the group are paged") where
  sources := [⟨"29.518", "5.4.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue idleUesOfTheGroupArePagedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "pages the UE", told := [("it accepted an EnableGroupReachability request", true), ("the UE is in the list of UEs of the request", true), ("the UE is in CM-IDLE", true)], done := true }
  broken := { nfType := "AMF", deed := "pages the UE", told := [("it accepted an EnableGroupReachability request", true), ("the UE is in the list of UEs of the request", true), ("the UE is in CM-IDLE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleUesOfTheGroupArePaged.watch : Watch idleUesOfTheGroupArePaged where read := amfDeeds "idle ues of the group are paged"

/-- When it tells this. -/
def groupReachabilityIsNotifiedCases : List CommonDuty := [
  ⟨"sends a notification with UEReachabilityInfoNotify", [["it paged UEs for an EnableGroupReachability request", "UEs became reachable"], ["it paged UEs for an EnableGroupReachability request", "UEs do not respond to the paging"]]⟩]
/-- In the activation of an MBS session, the AMF tells with UEReachabilityInfoNotify which UEs of the group are reachable and which do not respond to the page. -/
abbrev groupReachabilityIsNotified : Rule (AmfDeed "group reachability is notified") where
  sources := [⟨"29.518", "5.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue groupReachabilityIsNotifiedCases
  demands x := x.done
  respected := { nfType := "AMF", deed := "sends a notification with UEReachabilityInfoNotify", told := [("it paged UEs for an EnableGroupReachability request", true), ("UEs became reachable", true)], done := true }
  broken := { nfType := "AMF", deed := "sends a notification with UEReachabilityInfoNotify", told := [("it paged UEs for an EnableGroupReachability request", true), ("UEs became reachable", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupReachabilityIsNotified.watch : Watch groupReachabilityIsNotified where read := amfDeeds "group reachability is notified"

/-- What it lists. -/
def groupReachabilityNoticeHasItsUesContents : List ProcedureContent := [
  ⟨"UEReachabilityInfoNotify", 0, [["the notification reports reachable UEs"]], [], [], ["reachableUeList"], []⟩,
  ⟨"UEReachabilityInfoNotify", 0, [["the notification reports reachable UEs", "the AMF has the user location of reachable UEs"]], [], [], ["reachableUeList", "*", "userLocation"], []⟩,
  ⟨"UEReachabilityInfoNotify", 0, [["the notification reports UEs that do not respond to paging"]], [], [], ["unreachableUeList"], []⟩]
/-- The notification lists the reachable UEs, with their location where the AMF has it, and the UEs that did not respond. -/
abbrev groupReachabilityNoticeHasItsUes : Rule (AmfSent "group reachability notice has its ues") where
  sources := [⟨"29.518", "5.4.1"⟩, ⟨"29.518", "5.4.2.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents groupReachabilityNoticeHasItsUesContents).isEmpty
  demands x := (x.contents groupReachabilityNoticeHasItsUesContents).all x.contains
  respected := { sent := procedureAsk "UEReachabilityInfoNotify" "{\"unreachableUeList\":[{\"x\":1}],\"reachableUeList\":[{\"x\":1}]}", told := [("the notification reports reachable UEs", true)] }
  broken := { sent := procedureAsk "UEReachabilityInfoNotify", told := [("the notification reports UEs that do not respond to paging", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupReachabilityNoticeHasItsUes.watch : Watch groupReachabilityNoticeHasItsUes where read := amfMessages "group reachability notice has its ues"

/-! ## Failures -/

/-- The codes and the application errors, from the tables of 6.3.3. -/
def reachabilityFailures : List ProcedureFailure := [
  ⟨"EnableUEReachability", [(307, []), (308, []), (403, ["UNABLE_TO_PAGE_UE", "UNSPECIFIED", "UE_IN_NON_ALLOWED_AREA"]), (404, ["CONTEXT_NOT_FOUND"]), (409, ["REJECTION_DUE_TO_PAGING_RESTRICTION"]), (503, []), (504, ["UE_NOT_RESPONDING", "UE_NOT_REACHABLE"])], ""⟩,
  ⟨"ProvideDomainSelectionInfo", [(307, []), (308, []), (403, ["UNABLE_TO_PAGE_UE", "UE_DEREGISTERED", "UNSPECIFIED"]), (404, ["CONTEXT_NOT_FOUND"]), (409, ["TEMPORARY_REJECT_REGISTRATION_ONGOING"])], ""⟩,
  ⟨"EnableGroupReachability", [(307, []), (308, []), (404, ["CONTEXT_NOT_FOUND"]), (503, [])], ""⟩]
/-- A request of this service that fails or is redirected is answered with a code that the table of its operation lists (`reachabilityFailures`), or with an error code that 29.500 makes mandatory for the method. -/
abbrev failedReachabilityRequestHasAListedCode : Rule (AmfSent "failed reachability request has alisted code") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩, ⟨"29.518", "5.4.2.3.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.failures reachabilityFailures).isEmpty
  demands x := (x.failures reachabilityFailures).all x.failsAsListed
  respected := { sent := procedureAnswer "EnableUEReachability" 504 "{\"cause\":\"UE_NOT_RESPONDING\"}" }
  broken := { sent := procedureAnswer "EnableGroupReachability" 302 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedReachabilityRequestHasAListedCode.watch : Watch failedReachabilityRequestHasAListedCode where read := amfMessages "failed reachability request has alisted code"

/-- An answer 4xx or 5xx has problem details. With a code for which the table has application errors, their cause is one of these, or one that 29.500 has for the code. -/
abbrev failedReachabilityRequestIsExplained : Rule (AmfSent "failed reachability request is explained") where
  sources := [⟨"29.518", "5.4.2.2.1"⟩, ⟨"29.518", "5.4.2.3.1"⟩, ⟨"29.518", "5.4.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && 400 ≤ x.status && !(x.failures reachabilityFailures).isEmpty
  demands x := (x.failures reachabilityFailures).all x.explainsFailure
  respected := { sent := procedureAnswer "EnableUEReachability" 504 "{\"cause\":\"UE_NOT_RESPONDING\"}" }
  broken := { sent := procedureAnswer "EnableGroupReachability" 400 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedReachabilityRequestIsExplained.watch : Watch failedReachabilityRequestIsExplained where read := amfMessages "failed reachability request is explained"

end FiveG.Amf
