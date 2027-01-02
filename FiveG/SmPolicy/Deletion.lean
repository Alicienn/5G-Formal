import FiveG.SmPolicy.Procedures

/-! How the SMF deletes the policy association at the end of a PDU session, and what it reports then (29.512 4.2.5). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## The deletion -/

/-- The procedures of Npcf_SMPolicyControl_Delete. -/
def deletionProcedures : List String := [
  "deletion of the policies of a PDU session", "report of accumulated usage", "report of access network information", "data rate control of a slice", "data rate control of a group"]

/-- The SMF and the PCF use the operation Delete for each of its procedures (`deletionProcedures`), as far as they support the features that the procedure needs. `about`: the procedure. -/
abbrev deletionServesItsProcedures : Rule (PolicyDeed "deletion serves its procedures") where
  sources := [⟨"29.512", "4.2.5.1"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "supports the procedure with Npcf_SMPolicyControl_Delete" && deletionProcedures.contains x.about && x.holds ["it supports the features that the procedure needs"]
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the procedure with Npcf_SMPolicyControl_Delete", about := "data rate control of a group", told := [("it supports the features that the procedure needs", true)], done := true }
  broken := { nfType := "PCF", deed := "supports the procedure with Npcf_SMPolicyControl_Delete", about := "deletion of the policies of a PDU session", told := [("it supports the features that the procedure needs", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionServesItsProcedures.watch : Watch deletionServesItsProcedures where read := policyDeeds "deletion serves its procedures"

/-- What the SMF does, and when. -/
def endedPolicyIsDeletedTable : List CommonDuty := [
  ⟨"invokes Npcf_SMPolicyControl_Delete towards the PCF", [["the Individual SM Policy has to be deleted"]]⟩]
/-- When an Individual SM Policy has to be deleted, the SMF invokes the operation Delete towards the PCF. (`endedPolicyIsDeletedTable`) -/
abbrev endedPolicyIsDeleted : Rule (PolicyDeed "ended policy is deleted") where
  sources := [⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled endedPolicyIsDeletedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "invokes Npcf_SMPolicyControl_Delete towards the PCF", told := [("the Individual SM Policy has to be deleted", true)], done := true }
  broken := { nfType := "SMF", deed := "invokes Npcf_SMPolicyControl_Delete towards the PCF", told := [("the Individual SM Policy has to be deleted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedPolicyIsDeleted.watch : Watch endedPolicyIsDeleted where read := policyDeeds "ended policy is deleted"

/-- The SMF asks for the deletion of the policy association with a POST on `/delete` of the Individual SM Policy, under `sm-policies` of the service. -/
abbrev deletionIsAPostOnDelete : Rule (PolicySent "deletion is a post on delete") where
  sources := [⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isRequest && x.byNf && x.intent == some .delete
  demands x := fitsPolicyOp x .delete
  respected := { sent := policyAsk .delete "{}", intent := some .delete }
  broken := { sent := policyAsk .read, intent := some .delete }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionIsAPostOnDelete.watch : Watch deletionIsAPostOnDelete where read := policyMessages "deletion is a post on delete"

/-- What the SMF reports with the deletion is in a SmPolicyDeleteData, the body of the request. -/
abbrev reportsOfTheDeletionAreTyped : Rule (PolicySent "reports of the deletion are typed") where
  sources := [⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.delete] && x.byNf && !x.sent.body.isEmpty
  demands x := hasItsBody x
  respected := { sent := policyAsk .delete "{\"ueTimeZone\":\"+01:00\"}" }
  broken := { sent := policyAsk .delete "{\"ueTimeZone\":7}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsOfTheDeletionAreTyped.watch : Watch reportsOfTheDeletionAreTyped where read := policyMessages "reports of the deletion are typed"

/-- What a value has, and when. -/
def deletionContents : List PolicyContent := [
  ⟨"SmPolicyDeleteData", [(feature "UMC"), "the SMF has the accumulated usage"], [(["accuUsageReports"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "RAN-NAS-Cause"), "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "RAN-NAS-Cause"), "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "RAN-NAS-Cause"), "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "NetLoc"), "the SMF has the location of the UE"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "NetLoc"), "the SMF has the time of the last known location of the UE"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "NetLoc"), "the SMF has the time zone of the UE"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "RAN-NAS-Cause"), (feature "UeSatUeComm"), "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "NetLoc"), (feature "UeSatUeComm"), "the SMF has the identity of the serving satellite"], [(["servSatId"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "NetLoc"), (notSo "the SMF has the location of the UE")], [(["servingNetwork"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "RAN-NAS-Cause"), "the access network gave causes of the release"], [(["ranNasRelCauses"], "")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "PDUSessionRelCause"), "the PDU session is released because of a handover from PS to CS"], [(["pduSessRelCause"], "PS_TO_CS_HO")]⟩,
  ⟨"SmPolicyDeleteData", [(feature "ImmediateTermination"), "the PDU session is released because a session rule could not be enforced"], [(["pduSessRelCause"], "RULE_ERROR")]⟩]
example : contentsExist deletionContents = true := by decide +kernel

/-- What the request to delete the policy association has, when it is available: the accumulated usage, with UMC; with RAN-NAS-Cause or NetLoc, the location of the UE, its time and the time zone, and with UeSatUeComm the serving satellite; with NetLoc, the serving network when it has no location; with RAN-NAS-Cause, the causes that the access network gave; with PDUSessionRelCause, PS_TO_CS_HO in `pduSessRelCause` after a handover from PS to CS; with ImmediateTermination, RULE_ERROR there when a session rule could not be enforced. (`deletionContents`) -/
abbrev deletionSaysWhatIsKnown : Rule (CommonValue "deletion says what is known") where
  sources := [⟨"29.512", "4.2.5.2"⟩, ⟨"29.512", "4.2.5.3"⟩, ⟨"29.512", "4.2.5.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn deletionContents x).isEmpty
  demands x := hasContents deletionContents x
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"accuUsageReports\":[{\"refUmIds\":\"u1\",\"volUsage\":1000}]}", told := [(feature "UMC", true), ("the SMF has the accumulated usage", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{\"pduSessRelCause\":\"PS_TO_CS_HO\"}", told := [(feature "ImmediateTermination", true), ("the PDU session is released because a session rule could not be enforced", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionSaysWhatIsKnown.watch : Watch deletionSaysWhatIsKnown where read := valuesInMessages policyBook "deletion says what is known"

/-- When the PCF accepts the deletion of the policy association, it answers 204. -/
abbrev acceptedDeletionIsAnswered : Rule (PolicySent "accepted deletion is answered") where
  sources := [⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.delete] && x.byPcf && x.is "the PCF processed and accepted the deletion"
  demands x := x.status == 204
  respected := { sent := policyAnswer .delete 204, told := [("the PCF processed and accepted the deletion", true)] }
  broken := { sent := policyAnswer .delete 200 "{}", told := [("the PCF processed and accepted the deletion", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedDeletionIsAnswered.watch : Watch acceptedDeletionIsAnswered where read := policyMessages "accepted deletion is answered"

/-- What the PCF does, and when. -/
def deletedPolicyIsRemovedTable : List CommonDuty := [
  ⟨"removes the Individual SM Policy", [["the PCF processed and accepted the deletion"]]⟩]
/-- After it accepted the deletion, the PCF removes the Individual SM Policy. (`deletedPolicyIsRemovedTable`) -/
abbrev deletedPolicyIsRemoved : Rule (PolicyDeed "deleted policy is removed") where
  sources := [⟨"29.512", "4.2.5.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled deletedPolicyIsRemovedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the Individual SM Policy", told := [("the PCF processed and accepted the deletion", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the Individual SM Policy", told := [("the PCF processed and accepted the deletion", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletedPolicyIsRemoved.watch : Watch deletedPolicyIsRemoved where read := policyDeeds "deleted policy is removed"

/-! ## Reports with the deletion -/

/-- What the SMF does, and when. -/
def usageOfEveryKeyIsReportedTable : List CommonDuty := [
  ⟨"sends the accumulated usage for all the monitoring keys with usage monitoring in the deletion", [[(feature "UMC"), "the PDU session is terminated", "usage monitoring was enabled for a monitoring key"]]⟩]
/-- With UMC, at the end of the PDU session the SMF sends the accumulated usage for all monitoring keys for which usage monitoring was enabled. (`usageOfEveryKeyIsReportedTable`) -/
abbrev usageOfEveryKeyIsReported : Rule (PolicyDeed "usage of every key is reported") where
  sources := [⟨"29.512", "4.2.5.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled usageOfEveryKeyIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the accumulated usage for all the monitoring keys with usage monitoring in the deletion", told := [(feature "UMC", true), ("the PDU session is terminated", true), ("usage monitoring was enabled for a monitoring key", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the accumulated usage for all the monitoring keys with usage monitoring in the deletion", told := [(feature "UMC", true), ("the PDU session is terminated", true), ("usage monitoring was enabled for a monitoring key", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageOfEveryKeyIsReported.watch : Watch usageOfEveryKeyIsReported where read := policyDeeds "usage of every key is reported"

/-- What the sender passes on when it knows it, and where. -/
def reportedUsageIsInTheDeletionTable : List PolicyGift := [
  ⟨"SmPolicyDeleteData", [(feature "UMC")], "the monitoring control for which the UPF reported the usage", [["accuUsageReports", "refUmIds"]]⟩]
example : giftsExist reportedUsageIsInTheDeletionTable = true := by decide +kernel

/-- With UMC, the SMF gives the usage that the UPF reported, as 29.244 7.5.7.2 says, in `accuUsageReports` of the SmPolicyDeleteData. (`reportedUsageIsInTheDeletionTable`) -/
abbrev reportedUsageIsInTheDeletion : Rule (CommonValue "reported usage is in the deletion") where
  sources := [⟨"29.512", "4.2.5.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn reportedUsageIsInTheDeletionTable x).isEmpty
  demands x := passesOn reportedUsageIsInTheDeletionTable x
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"accuUsageReports\":[{\"refUmIds\":\"u1\",\"volUsage\":1000}]}", told := [(feature "UMC", true)], known := [("the monitoring control for which the UPF reported the usage", "\"u1\"")] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{}", told := [(feature "UMC", true)], known := [("the monitoring control for which the UPF reported the usage", "\"u1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportedUsageIsInTheDeletion.watch : Watch reportedUsageIsInTheDeletion where read := valuesInMessages policyBook "reported usage is in the deletion"

/-- What the PCF does, and when. -/
def remainingUsageIsStoredTable : List CommonDuty := [
  ⟨"stores the remaining allowed usage in the UDR as 29.519 says", [["all the PDU sessions of the user for the same DNN and S-NSSAI are terminated"]]⟩]
/-- When all PDU sessions of a user for the same DNN and S-NSSAI have ended, the PCF stores the usage that is still allowed in the UDR, as 29.519 says. (`remainingUsageIsStoredTable`) -/
abbrev remainingUsageIsStored : Rule (PolicyDeed "remaining usage is stored") where
  sources := [⟨"29.512", "4.2.5.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled remainingUsageIsStoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "stores the remaining allowed usage in the UDR as 29.519 says", told := [("all the PDU sessions of the user for the same DNN and S-NSSAI are terminated", true)], done := true }
  broken := { nfType := "PCF", deed := "stores the remaining allowed usage in the UDR as 29.519 says", told := [("all the PDU sessions of the user for the same DNN and S-NSSAI are terminated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remainingUsageIsStored.watch : Watch remainingUsageIsStored where read := policyDeeds "remaining usage is stored"

end FiveG.SmPolicy
