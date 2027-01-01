import FiveG.F1ap.Statements

/-! F1AP, SRS for positioning: the tables of 38.473 9.2.12.13 to 9.2.12.19, and what their semantics columns and their conditions say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.2.12.13 POSITIONING INFORMATION REQUEST -/

/-- The table of 9.2.12.13. -/
def positioningInformationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "Requested SRS Transmission Characteristics" (.elsewhere "38.473 9.3.1.175") (some .ignore),
  may_ "UE Reporting Information" (.elsewhere "38.473 9.3.1.255") (some .ignore),
  may_ "SRS Positioning INACTIVE Query Indication" (.words ["true"]) (some .ignore),
  may_ "Time Window Information SRS List" (.elsewhere "38.473 9.3.1.333") (some .ignore),
  may_ "Requested SRS Preconfiguration Characteristics List" (.elsewhere "38.473 9.3.1.340") (some .ignore)]⟩

/-- When these IEs of 9.2.12.13 are there. -/
def positioningInformationRequestConditions : List PresenceCondition := [
    { ie := ["SRS Positioning INACTIVE Query Indication"], when := (.has "Requested SRS Transmission Characteristics"), whenever := false }]

/-- An example of this message, with what its sender knows. -/
def positioningInformationRequestExample : MessageSent "POSITIONING INFORMATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Requested SRS Transmission Characteristics" 7, word "SRS Positioning INACTIVE Query Indication" "true"]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.12.14 POSITIONING INFORMATION RESPONSE -/

/-- The table of 9.2.12.14. -/
def positioningInformationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "SRS Configuration" (.elsewhere "38.473 9.3.1.192") (some .ignore),
  may_ "SFN Initialisation Time" (.elsewhere "38.473 9.3.1.183") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore),
  may_ "SRS-PosRRC-InactiveConfig" (.octets none) (some .ignore),
  may_ "SRS-PosRRC-InactiveValidityAreaConfig" (.octets none) (some .ignore),
  may_ "SRS Preconfiguration List" (.elsewhere "38.473 9.3.1.341") (some .ignore)]⟩

/-- What these IEs of 9.2.12.14 have in them. -/
def positioningInformationResponseContents : List Content := [
    { ie := ["SRS-PosRRC-InactiveConfig"], held := (.holds ["SRS-PosRRC-InactiveConfig"]) },
    { ie := ["SRS-PosRRC-InactiveValidityAreaConfig"], held := (.holds ["SRS-PosRRC-InactiveValidityAreaConfig"]) }]

/-- An example of this message, with what its sender knows. -/
def positioningInformationResponseExample : MessageSent "POSITIONING INFORMATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "SRS-PosRRC-InactiveConfig" [group "SRS-PosRRC-InactiveConfig" []], group "SRS-PosRRC-InactiveValidityAreaConfig" [group "SRS-PosRRC-InactiveValidityAreaConfig" []]]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

/-! ## 9.2.12.15 POSITIONING INFORMATION FAILURE -/

/-- The table of 9.2.12.15.
Differs: FiveG.F1ap.measurementPreconfigurationRefuseTable, FiveG.F1ap.ueContextModificationRefuseTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def positioningInformationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.15 says. -/
def positioningInformationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "no SRS transmission could be configured for the UE" }]

/-- An example of this message, with what its sender knows. -/
def positioningInformationFailureExample : MessageSent "POSITIONING INFORMATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "no SRS transmission could be configured for the UE" }]

/-! ## 9.2.12.16 POSITIONING ACTIVATION REQUEST -/

/-- The table of 9.2.12.16. -/
def positioningActivationRequestTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .choice "SRS type" .mandatory (some .reject) [
    .group "Semi-persistent" .alternative none [
      must_ "SRS Resource Set ID" (.elsewhere "38.473 9.3.1.180"),
      may_ "SRS Spatial Relation" (.elsewhere "38.473 9.3.1.181"),
      may_ "Spatial Relation Information per SRS Resource" (.elsewhere "38.473 9.3.1.210") (some .ignore),
      may_ "Aggregated Positioning SRS Resource Set List" (.elsewhere "38.473 9.3.1.337") (some .ignore)],
    .group "Aperiodic" .alternative none [
      must_ "Aperiodic" (.words ["true"]),
      may_ "SRS Resource Trigger" (.elsewhere "38.473 9.3.1.182"),
      may_ "Aggregated Positioning SRS Resource Set List" (.elsewhere "38.473 9.3.1.337") (some .ignore)]],
  may_ "Activation Time" (.elsewhere "38.473 9.3.1.183") (some .ignore)]⟩

/-- What the sender of 9.2.12.16 says. -/
def positioningActivationRequestMeanings : List MessageMeaning := [
    { ie := ["Activation Time"], written := .any, fact := "the SRS activation is asked to start at this time" }]

/-- What the receiver of 9.2.12.16 does with these IEs. -/
def positioningActivationRequestDuties : List ReceiverDuty := [
    { ie := ["Semi-persistent", "SRS Resource Set ID"], deed := "uses the IE", when := (.has "Aggregated Positioning SRS Resource Set List"), yes := false },
    { ie := ["Semi-persistent", "SRS Spatial Relation"], deed := "uses the IE", when := (.has "Spatial Relation Information per SRS Resource"), yes := false }]

/-- An example of this message, with what its sender knows. -/
def positioningActivationRequestExample : MessageSent "POSITIONING ACTIVATION REQUEST" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "Semi-persistent" [num "SRS Resource Set ID" 7, num "SRS Spatial Relation" 7, num "Spatial Relation Information per SRS Resource" 7, num "Aggregated Positioning SRS Resource Set List" 7], num "Activation Time" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the SRS activation is asked to start at this time", ie := ["Activation Time"] }]

/-! ## 9.2.12.17 POSITIONING ACTIVATION RESPONSE -/

/-- The table of 9.2.12.17. -/
def positioningActivationResponseTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  may_ "System Frame Number" (.integer [(0, 1023)]) (some .ignore),
  may_ "Slot Number" (.integer [(0, 79)]) (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.17 says. -/
def positioningActivationResponseMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the UL SRS is activated in the UE" }]

/-- An example of this message, with what its sender knows. -/
def positioningActivationResponseExample : MessageSent "POSITIONING ACTIVATION RESPONSE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the UL SRS is activated in the UE" }]

/-! ## 9.2.12.18 POSITIONING ACTIVATION FAILURE -/

/-- The table of 9.2.12.18.
Differs: FiveG.F1ap.measurementPreconfigurationRefuseTable, FiveG.F1ap.ueContextModificationRefuseTable, FiveG.F1ap.positioningInformationFailureTable, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def positioningActivationFailureTable : Table := ⟨.reject, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  must_ "Cause" (.elsewhere "38.473 9.3.1.2") (some .ignore),
  may_ "Criticality Diagnostics" (.elsewhere "38.473 9.3.1.3") (some .ignore)]⟩

/-- What the sender of 9.2.12.18 says. -/
def positioningActivationFailureMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the activation of the UL SRS transmission in the UE was unsuccessful" }]

/-- An example of this message, with what its sender knows. -/
def positioningActivationFailureExample : MessageSent "POSITIONING ACTIVATION FAILURE" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, num "Cause" 7]
  criticality := [("Message Type", .reject), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]
  facts := [
    { what := "the activation of the UL SRS transmission in the UE was unsuccessful" }]

/-! ## 9.2.12.19 POSITIONING DEACTIVATION -/

/-- The table of 9.2.12.19. -/
def positioningDeactivationTable : Table := ⟨.ignore, [
  must_ "gNB-CU UE F1AP ID" (.elsewhere "38.473 9.3.1.4") (some .reject),
  must_ "gNB-DU UE F1AP ID" (.elsewhere "38.473 9.3.1.5") (some .reject),
  .choice "Abort Transmission" .mandatory (some .ignore) [
    .group "SRS Resource Set ID deactivation" .alternative none [
      must_ "SRS Resource Set ID" (.elsewhere "38.473 9.3.1.180")],
    or_ "Release ALL" .parts,
    .group "Deactivate aggregated SRS Resource Set" .alternative none [
      must_ "Aggregated Positioning SRS Resource Set List" (.elsewhere "38.473 9.3.1.337") (some .ignore)]]]⟩

/-- An example of this message, with what its sender knows. -/
def positioningDeactivationExample : MessageSent "POSITIONING DEACTIVATION" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "gNB-CU UE F1AP ID" 7, num "gNB-DU UE F1AP ID" 7, group "SRS Resource Set ID deactivation" [num "SRS Resource Set ID" 7]]
  criticality := [("Message Type", .ignore), ("gNB-CU UE F1AP ID", .reject), ("gNB-DU UE F1AP ID", .reject)]

end FiveG.F1ap
