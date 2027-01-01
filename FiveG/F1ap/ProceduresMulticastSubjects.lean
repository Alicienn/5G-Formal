import FiveG.F1ap.ProceduresMulticast

/-! F1AP, the contexts of the MBS sessions of multicast: the rules by procedure, each with a course where all of them are at work, and the pairs of rules that never speak of the same thing. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-- What the two nodes send, know and do in the procedure. -/
def multicastGroupPagingProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "MULTICAST GROUP PAGING", ies := [num "MBS Session ID" 7] },
  does 2 2 "gNB-DU1" 0 "MULTICAST GROUP PAGING" { what := "pages for this MBS session", ie := ["MBS Session ID"] },
  knows 3 3 "gNB-CU1" 0 "MULTICAST GROUP PAGING" { what := "it says what the inactiveReceptionAllowed of TS 38.331 says", ie := ["Indication for Multicast RRC_INACTIVE Reception"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "MULTICAST GROUP PAGING", ies := [num "MBS Session ID" 7, word "Indication for Multicast RRC_INACTIVE Reception" "true"] }]
def multicastGroupPagingProcedureSubject : Subject where
  title := "F1AP: Multicast Group Paging"
  members := [⟨multicastGroupPagingSignallingInGeneral.watch⟩, ⟨multicastGroupPagingPasses.watch⟩, ⟨multicastGroupPagingHandling.watch⟩]
  scenario := multicastGroupPagingProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastContextSetupProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]] },
  finds 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP REQUEST" { what := "it can establish the context of the MBS session" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 31]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]] },
  does 5 5 "gNB-CU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  sends 6 6 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]] },
  finds 7 7 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP REQUEST" { what := "it can establish the context of the MBS session", yes := false },
  sends 8 8 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "Cause" 7] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]]] },
  sends 10 10 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Session ID" 7, num "S-NSSAI" 7, list "Multicast MRBs To Be Setup List" [[num "MRB ID" 7, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]] },
  knows 11 11 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "the multicast context is set up" },
  knows 12 12 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] },
  knows 13 13 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] },
  knows 14 14 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information"] },
  knows 15 15 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] },
  knows 16 16 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] },
  knows 17 17 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] },
  knows 18 18 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] },
  knows 19 19 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] },
  knows 20 20 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information"] },
  knows 21 21 "gNB-DU1" 1 "MULTICAST CONTEXT SETUP RESPONSE" { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] },
  sends 22 22 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT SETUP RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]]] }]
def multicastContextSetupProcedureSubject : Subject where
  title := "F1AP: Multicast Context Setup"
  members := [⟨multicastContextSetupRequestSignallingInGeneral.watch⟩, ⟨multicastContextSetupRequestPasses.watch⟩, ⟨multicastContextSetupRequestHandling.watch⟩, ⟨multicastContextSetupResponseAccounts.watch⟩, ⟨multicastContextSetupResponseTells.watch⟩, ⟨multicastContextSetupResponseHandling.watch⟩, ⟨multicastContextSetupResponseIncludes.watch⟩, ⟨multicastContextSetupRequestHandlingUnsuccessfully.watch⟩]
  scenario := multicastContextSetupProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastContextReleaseProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  does 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT RELEASE COMMAND" { what := "releases all the resources of signalling and of user data transport that belong to the context" },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def multicastContextReleaseProcedureSubject : Subject where
  title := "F1AP: Multicast Context Release"
  members := [⟨multicastContextReleaseCommandSignallingInGeneral.watch⟩, ⟨multicastContextReleaseCommandPasses.watch⟩, ⟨multicastContextReleaseCommandHandling.watch⟩]
  scenario := multicastContextReleaseProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastContextReleaseRequestProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT RELEASE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  does 2 2 "gNB-CU1" 1 "MULTICAST CONTEXT RELEASE REQUEST" { what := "starts the Multicast Context Release procedure" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT RELEASE REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def multicastContextReleaseRequestProcedureSubject : Subject where
  title := "F1AP: Multicast Context Release Request"
  members := [⟨multicastContextReleaseRequestSignallingInGeneral.watch⟩, ⟨multicastContextReleaseRequestPasses.watch⟩, ⟨multicastContextReleaseRequestHandlingAdvised.watch⟩]
  scenario := multicastContextReleaseRequestProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastContextModificationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  does 2 2 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "performs the modifications that are asked for" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]]] },
  does 4 4 "gNB-CU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "considers that what was asked for this MRB has failed, for the cause that goes with it", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  finds 6 6 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION REQUEST" { what := "it can perform at least one of the modifications that are asked for", yes := false },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT MODIFICATION FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  sends 8 8 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  sends 9 9 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB To Be Setup List" [[num "MRB ID" 21, num "MRB QoS Information" 7, list "MBS QoS Flows Mapped to MRB Item" [[num "MBS QoS Flow Identifier" 7, num "MBS QoS Flow Level QoS Parameters" 7]], word "DL PDCP SN Length" "12bits"]], list "Multicast MRB To Be Modified List" [[num "MRB ID" 21]], group "Multicast CU to DU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, word "MBS Multicast Configuration Request" "query"]]]] },
  knows 10 10 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the multicast context is modified" },
  knows 11 11 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the gNB-DU can give information on the requested resources", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"], place := [1] },
  knows 12 12 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available", "MBS Multicast Configuration"] },
  knows 13 13 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information"] },
  knows 14 14 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information"] },
  knows 15 15 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration available"] },
  knows 16 16 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"], place := [1] },
  knows 17 17 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Response Information", "MBS Multicast Configuration not available"] },
  knows 18 18 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "the gNB-DU can give information on the requested resources", yes := false, ie := ["Multicast DU to CU RRC Information"] },
  knows 19 19 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "supports it", ie := ["Multicast DU to CU RRC Information"] },
  knows 20 20 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "it has done for it what the request asks", ie := ["Multicast MRB Setup List", "MRB ID"], place := [1] },
  knows 21 21 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Setup List", "MRB ID"], place := [1] },
  knows 22 22 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "it has done for it what the request asks", ie := ["Multicast MRB Modified List", "MRB ID"], place := [1] },
  knows 23 23 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION RESPONSE" { what := "it could not do for it what the request asks", ie := ["Multicast MRB Failed To Be Modified List", "MRB ID"], place := [1] },
  sends 24 24 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, list "Multicast MRB Setup List" [[num "MRB ID" 21]], list "Multicast MRB Failed To Be Setup List" [[num "MRB ID" 7]], list "Multicast MRB Modified List" [[num "MRB ID" 21]], list "Multicast MRB Failed To Be Modified List" [[num "MRB ID" 7]], group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, group "MBS Multicast Configuration Response Information" [word "MBS Multicast Configuration not available" "not available"]]]]] },
  knows 25 25 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION FAILURE" { what := "the modification of the multicast context has failed" },
  knows 26 26 "gNB-DU1" 1 "MULTICAST CONTEXT MODIFICATION FAILURE" { what := "it tells why no modification is performed", ie := ["Cause"] },
  sends 27 27 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT MODIFICATION FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] }]
def multicastContextModificationProcedureSubject : Subject where
  title := "F1AP: Multicast Context Modification"
  members := [⟨multicastContextModificationRequestSignallingInGeneral.watch⟩, ⟨multicastContextModificationRequestPasses.watch⟩, ⟨multicastContextModificationRequestHandling.watch⟩, ⟨multicastContextModificationResponseAccounts.watch⟩, ⟨multicastContextModificationResponseTells.watch⟩, ⟨multicastContextModificationResponseHandling.watch⟩, ⟨multicastContextModificationResponseIncludes.watch⟩, ⟨multicastContextModificationRequestHandlingUnsuccessfully.watch⟩, ⟨multicastContextModificationFailureTellsUnsuccessfully.watch⟩]
  scenario := multicastContextModificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastDistributionSetupProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST DISTRIBUTION SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]] },
  finds 2 2 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it can provide the requested resources" },
  does 3 3 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "allocates the F1-U resources" },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST DISTRIBUTION SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7]]] },
  finds 5 5 "gNB-CU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it can provide the requested resources", yes := false },
  sends 6 6 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST DISTRIBUTION SETUP FAILURE", ies := [num "gNB-CU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7] },
  knows 7 7 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it is the endpoint of the gNB-DU for the F1-U transport bearer", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] },
  knows 8 8 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it is an MRB that the gNB-DU has accepted for the MBS session", ie := ["Multicast F1-U Context To Be Setup List", "MRB ID"], place := [1] },
  knows 9 9 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it is the F1-U TNL information of this MRB", ie := ["Multicast F1-U Context To Be Setup List", "MRB F1-U TNL Info at DU"], place := [1] },
  knows 10 10 "gNB-DU1" 1 "MULTICAST DISTRIBUTION SETUP REQUEST" { what := "it tells whether the shared F1-U tunnels of the MRBs are for an NR CGI, for an MBS Area Session ID or for a point-to-point leg of an MRB", ie := ["MBS Multicast F1-U Context Descriptor"] },
  sends 11 11 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST DISTRIBUTION SETUP REQUEST", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "MBS Multicast F1-U Context Descriptor" [word "MC F1-U Context usage" "ptp forwarding"], list "Multicast F1-U Context To Be Setup List" [[num "MRB ID" 7, num "MRB F1-U TNL Info at DU" 7, num "MRB Progress Information" 7]]] }]
def multicastDistributionSetupProcedureSubject : Subject where
  title := "F1AP: Multicast Distribution Setup"
  members := [⟨multicastDistributionSetupRequestSignallingInGeneral.watch⟩, ⟨multicastDistributionSetupRequestPasses.watch⟩, ⟨multicastDistributionSetupRequestTells.watch⟩, ⟨multicastDistributionSetupRequestHandling.watch⟩, ⟨multicastDistributionSetupRequestHandlingUnsuccessfully.watch⟩]
  scenario := multicastDistributionSetupProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastDistributionReleaseProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST DISTRIBUTION RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7] },
  does 2 2 "gNB-CU1" 1 "MULTICAST DISTRIBUTION RELEASE COMMAND" { what := "releases all the resources of signalling and of user data transport that belong to the context" },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST DISTRIBUTION RELEASE COMMAND", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "MBS Multicast F1-U Context Descriptor" 7, num "Cause" 7] }]
def multicastDistributionReleaseProcedureSubject : Subject where
  title := "F1AP: Multicast Distribution Release"
  members := [⟨multicastDistributionReleaseCommandSignallingInGeneral.watch⟩, ⟨multicastDistributionReleaseCommandPasses.watch⟩, ⟨multicastDistributionReleaseCommandHandling.watch⟩]
  scenario := multicastDistributionReleaseProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastContextNotificationProcedureCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT NOTIFICATION INDICATION", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, group "Multicast DU to CU RRC Information" [list "MBS Multicast Cell List" [[num "NR CGI" 7, num "MBS Multicast Configuration Notification" 7]]]] },
  does 2 2 "gNB-CU1" 1 "MULTICAST CONTEXT NOTIFICATION INDICATION" { what := "puts it, for this cell, in the place of the multicast configuration information that it had received before", ie := ["Multicast DU to CU RRC Information", "MBS Multicast Cell List", "MBS Multicast Configuration Notification"], place := [1] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT NOTIFICATION INDICATION", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] },
  finds 4 4 "gNB-CU1" 1 "MULTICAST CONTEXT NOTIFICATION INDICATION" { what := "it can execute the requested functions", yes := false },
  sends 5 5 "gNB-CU1" "gNB-DU1" 1 { name := "MULTICAST CONTEXT NOTIFICATION REFUSE", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7, num "Cause" 7] },
  knows 6 6 "gNB-DU1" 1 "MULTICAST CONTEXT NOTIFICATION INDICATION" { what := "the multicast context has changed" },
  sends 7 7 "gNB-DU1" "gNB-CU1" 1 { name := "MULTICAST CONTEXT NOTIFICATION INDICATION", ies := [num "gNB-CU MBS F1AP ID" 7, num "gNB-DU MBS F1AP ID" 7] }]
def multicastContextNotificationProcedureSubject : Subject where
  title := "F1AP: Multicast Context Notification"
  members := [⟨multicastContextNotificationIndicationSignallingInGeneral.watch⟩, ⟨multicastContextNotificationIndicationPasses.watch⟩, ⟨multicastContextNotificationIndicationHandling.watch⟩, ⟨multicastContextNotificationIndicationHandlingUnsuccessfully.watch⟩]
  scenario := multicastContextNotificationProcedureCourse
  together := Or.inr (by decide +kernel)

/-- What the two nodes send, know and do in the procedure. -/
def multicastCommonConfigurationProcedureCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 0 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [group "Multicast CU to DU Common RRC Information" [list "Multicast Common CU2DU Cell List" [[num "NR CGI" 7, group "Multicast Common CU2DU Cell Information" []]]]] },
  finds 2 2 "gNB-DU1" 0 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "supports it", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] },
  does 3 3 "gNB-DU1" 0 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "configures by it the resources of the MBS sessions", ie := ["Multicast CU to DU Common RRC Information", "Multicast Common CU2DU Cell List"] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [] },
  finds 5 5 "gNB-DU1" 0 "MULTICAST COMMON CONFIGURATION REQUEST" { what := "it can execute the requested functions", yes := false },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "MULTICAST COMMON CONFIGURATION REFUSE", ies := [num "Transaction ID" 7, num "Cause" 7] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "MULTICAST COMMON CONFIGURATION REQUEST", ies := [num "Transaction ID" 7] }]
def multicastCommonConfigurationProcedureSubject : Subject where
  title := "F1AP: Multicast Common Configuration"
  members := [⟨multicastCommonConfigurationRequestSignallingInGeneral.watch⟩, ⟨multicastCommonConfigurationRequestPasses.watch⟩, ⟨multicastCommonConfigurationRequestHandling.watch⟩, ⟨multicastCommonConfigurationRequestHandlingUnsuccessfully.watch⟩]
  scenario := multicastCommonConfigurationProcedureCourse
  together := Or.inr (by decide +kernel)

/-! ## Rules that never speak of the same deed, or of the same moment -/

theorem multicastContextSetupRequestHandlingOrMulticastContextSetupRequestHandlingUnsuccessfully : Apart multicastContextSetupRequestHandling multicastContextSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem multicastContextModificationRequestHandlingOrMulticastContextModificationRequestHandlingUnsuccessfully : Apart multicastContextModificationRequestHandling multicastContextModificationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem multicastDistributionSetupRequestHandlingOrMulticastDistributionSetupRequestHandlingUnsuccessfully : Apart multicastDistributionSetupRequestHandling multicastDistributionSetupRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem multicastContextNotificationIndicationHandlingOrMulticastContextNotificationIndicationHandlingUnsuccessfully : Apart multicastContextNotificationIndicationHandling multicastContextNotificationIndicationHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

theorem multicastCommonConfigurationRequestHandlingOrMulticastCommonConfigurationRequestHandlingUnsuccessfully : Apart multicastCommonConfigurationRequestHandling multicastCommonConfigurationRequestHandlingUnsuccessfully := ⟨fun x h k => asked_apart (by decide +kernel) x h k⟩

end FiveG.F1ap
