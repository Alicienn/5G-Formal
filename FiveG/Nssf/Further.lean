import FiveG.Nssf.SelectionAnswers

/-! What the first readings of 29.531 found missing: the home PLMN in two procedures, and two attributes of the answer that belong to one parameter of the query. -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue)

/-- At the establishment of a PDU session, and in a UE configuration update, the request to an NSSF of the serving PLMN has the PLMN of the SUPI, whether the UE is roaming or not: the two clauses on these procedures set no condition. The table of 6.1.3.2.3.1 only asks for it in the case of roaming or of Indirect Network Sharing, which `procedureDecidesTheParameters` states for all the procedures (problem 29.531/21). -/
abbrev homePlmnIsGivenInTheProcedure : Rule (NssfSent "home PLMN in a session establishment or a configuration update") where
  sources := [⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ x.is .toServingNssf = true ∧ (x.is .duringPduSession = true ∨ x.is .duringConfigurationUpdate = true)
  demands x := x.query.has "home-plmn-id" = true
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}"), ("home-plmn-id", "{\"mcc\":\"123\",\"mnc\":\"45\"}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}")], told := [(.duringPduSession, true), (.toServingNssf, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}")], told := [(.duringPduSession, true), (.toServingNssf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homePlmnIsGivenInTheProcedure.watch : Watch homePlmnIsGivenInTheProcedure where read := nssfMessages "home PLMN in a session establishment or a configuration update"

/-- The attributes of the answer that depend on one parameter of the query, with this parameter. -/
def attributesOfOneParameter : List (String × String) := [("mappingOfNssai", "slice-info-request-for-pdn-connection"), ("snssaiInfoRspData", "slice-info-request-for-other-purpose")]

/-- The NSSF gives `mappingOfNssai` only to a request about a PDN connection, and `snssaiInfoRspData` only to a request for another purpose: each holds what was asked in this parameter. -/
abbrev attributesAnswerTheirParameter : Rule (NssfSent "attributes that depend on one parameter") where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := givesSlices x = true
  demands x := ∀ a ∈ attributesOfOneParameter, x.json.has a.1 = true → x.query.has a.2 = true
  respected := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-pdn-connection", "[{\"sst\":2}]")]) 200 "{\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}" }
  broken := { sent := nssfAnswer (sliceAsk [("slice-info-request-for-other-purpose", "[{\"sst\":2}]")]) 200 "{\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesAnswerTheirParameter.watch : Watch attributesAnswerTheirParameter where read := nssfMessages "attributes that depend on one parameter"

def furtherSelectionSubject : Subject where
  title := "5G NSSF: home PLMN of a request and attributes for one parameter"
  members := [⟨homePlmnIsGivenInTheProcedure.watch⟩, ⟨attributesAnswerTheirParameter.watch⟩]
  scenario := nssfCourseOfMessage 1 homePlmnIsGivenInTheProcedure.respected ++ nssfCourseOfMessage 2 attributesAnswerTheirParameter.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nssf
