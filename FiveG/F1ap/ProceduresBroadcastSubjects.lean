import FiveG.F1ap.ProceduresBroadcast

/-! F1AP, the contexts of the MBS sessions of broadcast: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def broadcastContextSetupProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]] },
  finds 2 2 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], num "Broadcast Area Scope" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], num "RAN Sharing Assistance Information" 7] },
  does 5 5 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "stores it, and uses it to decide whether to set up shared F1-U tunnel resources", ie := ["RAN Sharing Assistance Information"] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 31, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]] },
  does 7 7 "gNB-CU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]] },
  finds 9 9 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "it can establish the context of the MBS session for at least one MRB in at least one of its cells", yes := false },
  sends 10 10 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "Cause" 7] },
  knows 11 11 "gNB-CU1" 1 "BROADCAST CONTEXT SETUP REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
  sends 12 12 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]] },
  sends 13 13 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "MBS CU to DU RRC Information" 7, num "S-NSSAI" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]]] },
  knows 14 14 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "the broadcast context is set up" },
  knows 15 15 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
  knows 16 16 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "the gNB-DU has established the resources of the MBS session in all the cells that it serves", yes := false, ie := ["Broadcast Area Scope"] },
  knows 17 17 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] },
  knows 18 18 "gNB-DU1" 1 "BROADCAST CONTEXT SETUP RESPONSE" { what := "it tells the cells where the gNB-DU has established the resources of the MBS session", ie := ["Broadcast Area Scope"] },
  sends 19 19 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]], num "Broadcast Area Scope" 7] }]
def broadcastContextSetupProcedureSubject : Subject where
  title := "F1AP: Broadcast Context Setup"
  members := [⟨broadcastContextSetupRequestSignallingInGeneral.watch⟩, ⟨broadcastContextSetupRequestPasses.watch⟩, ⟨broadcastContextSetupRequestHandling.watch⟩, ⟨broadcastContextSetupRequestHandlingAllowed.watch⟩, ⟨broadcastContextSetupResponseAccounts.watch⟩, ⟨broadcastContextSetupResponseTells.watch⟩, ⟨broadcastContextSetupResponseHandling.watch⟩, ⟨broadcastContextSetupResponseIncludes.watch⟩, ⟨broadcastContextSetupRequestHandlingUnsuccessfully.watch⟩]
  scenario := broadcastContextSetupProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def broadcastContextReleaseProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  does 2 2 "gNB-DU1" 1 "BROADCAST CONTEXT RELEASE COMMAND" { what := "releases all the resources of signalling and of user data transport that belong to the context" },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def broadcastContextReleaseProcedureSubject : Subject where
  title := "F1AP: Broadcast Context Release"
  members := [⟨broadcastContextReleaseCommandSignallingInGeneral.watch⟩, ⟨broadcastContextReleaseCommandPasses.watch⟩, ⟨broadcastContextReleaseCommandHandling.watch⟩]
  scenario := broadcastContextReleaseProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def broadcastContextReleaseRequestProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT RELEASE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  does 2 2 "gNB-CU1" 1 "BROADCAST CONTEXT RELEASE REQUEST" { what := "starts the Broadcast Context Release procedure" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT RELEASE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def broadcastContextReleaseRequestProcedureSubject : Subject where
  title := "F1AP: Broadcast Context Release Request"
  members := [⟨broadcastContextReleaseRequestSignallingInGeneral.watch⟩, ⟨broadcastContextReleaseRequestPasses.watch⟩, ⟨broadcastContextReleaseRequestHandlingAdvised.watch⟩]
  scenario := broadcastContextReleaseRequestProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def broadcastContextModificationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7] },
  does 2 2 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "performs the modifications that are asked for" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]]] },
  does 4 4 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7] },
  finds 6 6 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "it can perform at least one of the modifications that are asked for", yes := false },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT MODIFICATION FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  knows 8 8 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Setup List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
  knows 9 9 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these are endpoints of the gNB-CU for the F1 transport bearers, for the delivery of F1-U PDU Type 1", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
  knows 10 10 "gNB-CU1" 1 "BROADCAST CONTEXT MODIFICATION REQUEST" { what := "these endpoints are updated", ie := ["Broadcast MRB To Be Modified List", "BC Bearer Context F1-U TNL Info at CU"], place := [1] },
  sends 11 11 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Service Area" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at CU" 7]]] },
  sends 12 12 "gNB-CU1" "gNB-DU1" 1 { name := "BROADCAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS CU to DU RRC Information" 7, list "Broadcast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], num "BC Bearer Context F1-U TNL Info at CU" 7]], list "Broadcast MRB To Be Modified List" [[num "MRB ID" 21]]] },
  knows 13 13 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "the broadcast context is modified" },
  knows 14 14 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Setup List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
  knows 15 15 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
  knows 16 16 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "these endpoints are updated", ie := ["Broadcast MRB Modified List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
  knows 17 17 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "the gNB-DU has released or established resources of the MBS session in at least one cell", ie := ["Broadcast Area Scope"] },
  knows 18 18 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it has done for it what the request asks", ie := ["Broadcast MRB Setup List", "MRB ID"], place := [1] },
  knows 19 19 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  knows 20 20 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it has done for it what the request asks", ie := ["Broadcast MRB Modified List", "MRB ID"], place := [1] },
  knows 21 21 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it could not do for it what the request asks", ie := ["Broadcast MRB Failed To Be Modified List", "MRB ID"], place := [1] },
  knows 22 22 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION RESPONSE" { what := "it tells the cells where the resources of the MBS session are established now in the gNB-DU", ie := ["Broadcast Area Scope"] },
  sends 23 23 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Setup List" [[num "MRB ID" 21, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Setup List" [[num "MRB ID" 7]], list "Broadcast MRB Modified List" [[num "MRB ID" 21, num "BC Bearer Context F1-U TNL Info at DU" 7]], list "Broadcast MRB Failed To Be Modified List" [[num "MRB ID" 7]], num "Broadcast Area Scope" 7] },
  knows 24 24 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION FAILURE" { what := "the modification of the broadcast context has failed" },
  knows 25 25 "gNB-DU1" 1 "BROADCAST CONTEXT MODIFICATION FAILURE" { what := "it tells why no modification is performed", ie := ["Cause"] },
  sends 26 26 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST CONTEXT MODIFICATION FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def broadcastContextModificationProcedureSubject : Subject where
  title := "F1AP: Broadcast Context Modification"
  members := [⟨broadcastContextModificationRequestSignallingInGeneral.watch⟩, ⟨broadcastContextModificationRequestPasses.watch⟩, ⟨broadcastContextModificationRequestHandling.watch⟩, ⟨broadcastContextModificationResponseAccounts.watch⟩, ⟨broadcastContextModificationResponseTells.watch⟩, ⟨broadcastContextModificationResponseHandling.watch⟩, ⟨broadcastContextModificationResponseIncludes.watch⟩, ⟨broadcastContextModificationRequestHandlingUnsuccessfully.watch⟩, ⟨broadcastContextModificationFailureTellsUnsuccessfully.watch⟩]
  scenario := broadcastContextModificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def broadcastTransportResourceRequestProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST TRANSPORT RESOURCE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  does 2 2 "gNB-CU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "starts the Broadcast Context Modification procedure to establish the F1-U resources of the broadcast session" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST TRANSPORT RESOURCE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, word "F1-U Path Failure" "true"] },
  finds 4 4 "gNB-CU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "supports it", ie := ["F1-U Path Failure"] },
  does 5 5 "gNB-CU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "considers that the gNB-DU has released the shared F1-U resources that were established before, and acts as TS 38.401 says", ie := ["F1-U Path Failure"] },
  knows 6 6 "gNB-DU1" 1 "BROADCAST TRANSPORT RESOURCE REQUEST" { what := "these are endpoints of the gNB-DU for the F1-U transport bearers, for the delivery of DL PDUs", ie := ["Broadcast MRB Transport Request List", "BC Bearer Context F1-U TNL Info at DU"], place := [1] },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "BROADCAST TRANSPORT RESOURCE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Broadcast MRB Transport Request List" [[num "MRB ID" 7, num "BC Bearer Context F1-U TNL Info at DU" 7]]] }]
def broadcastTransportResourceRequestProcedureSubject : Subject where
  title := "F1AP: Broadcast Transport Resource Request"
  members := [⟨broadcastTransportResourceRequestSignallingInGeneral.watch⟩, ⟨broadcastTransportResourceRequestPasses.watch⟩, ⟨broadcastTransportResourceRequestHandlingAdvised.watch⟩, ⟨broadcastTransportResourceRequestHandling.watch⟩]
  scenario := broadcastTransportResourceRequestProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem broadcastContextSetupRequestHandlingOrBroadcastContextSetupRequestHandlingAllowed : Apart broadcastContextSetupRequestHandling broadcastContextSetupRequestHandlingAllowed := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem broadcastContextSetupRequestHandlingOrBroadcastContextSetupRequestHandlingUnsuccessfully : Apart broadcastContextSetupRequestHandling broadcastContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem broadcastContextSetupRequestHandlingAllowedOrBroadcastContextSetupRequestHandlingUnsuccessfully : Apart broadcastContextSetupRequestHandlingAllowed broadcastContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem broadcastContextModificationRequestHandlingOrBroadcastContextModificationRequestHandlingUnsuccessfully : Apart broadcastContextModificationRequestHandling broadcastContextModificationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem broadcastTransportResourceRequestHandlingAdvisedOrBroadcastTransportResourceRequestHandling : Apart broadcastTransportResourceRequestHandlingAdvised broadcastTransportResourceRequestHandling := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
