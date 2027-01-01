import FiveG.F1ap.ProceduresSetup
import FiveG.F1ap.ProceduresUeSetup
import FiveG.F1ap.ProceduresUeModification
import FiveG.F1ap.ProceduresPositioning
import FiveG.F1ap.Context
import FiveG.F1ap.Modification
import FiveG.F1ap.Interface
import FiveG.F1ap.Positioning

/-! F1AP, messages that respect together a rule on a procedure of 38.473 clause 8 and one on the message, of 9.2, where the examples of the two rules do not show it. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

def errorIndicationIncludesInGeneralWithErrorIndicationTells : Agree errorIndicationIncludesInGeneral errorIndicationTells := ⟨{ source := "gNB-DU", target := "gNB-CU", ies := [num "Transaction ID" 7, num "Cause" 7], facts := [{ what := "the error is in a message with UE associated signalling", yes := false }, { what := "its sender is the node that received the faulty message" }] }, by decide +kernel⟩
def positioningMeasurementResponseIncludesWithPositioningMeasurementResponseSaysWhatIsSo : Agree positioningMeasurementResponseIncludes positioningMeasurementResponseSaysWhatIsSo := ⟨{ positioningMeasurementResponseExample with ies := positioningMeasurementResponseExample.ies ++ [group "POSITIONING MEASUREMENT REQUEST" [word "Positioning Report Characteristics" "OnDemand"]] }, by decide +kernel⟩
def ueContextModificationRequestAtMostEightDrbsWithUeContextModificationRequestIncludes : Agree ueContextModificationRequestAtMostEightDrbs ueContextModificationRequestIncludes := ⟨{ ueContextModificationRequestExample with facts := [{ what := "the interface is one of the NG-RAN, not of an en-gNB" }] }, by decide +kernel⟩
def ueContextModificationRequestAtMostEightDrbsWithUeContextModificationRequestTells : Agree ueContextModificationRequestAtMostEightDrbs ueContextModificationRequestTells := ⟨{ ueContextModificationRequestExample with facts := [{ what := "it names SRB0", yes := false, ie := ["SRB to Be Setup List", "SRB ID"], place := [1] }] }, by decide +kernel⟩
def ueContextModificationRequestIesInTheirCaseWithUeContextModificationRequestIncludes : Agree ueContextModificationRequestIesInTheirCase ueContextModificationRequestIncludes := ⟨ueContextModificationRequestAtWork, by decide +kernel⟩
def ueContextModificationRequestIesInTheirCaseWithUeContextModificationRequestPasses : Agree ueContextModificationRequestIesInTheirCase ueContextModificationRequestPasses := ⟨ueContextModificationRequestAtWork, by decide +kernel⟩
def ueContextModificationRequestIesInTheirCaseWithUeContextModificationRequestTells : Agree ueContextModificationRequestIesInTheirCase ueContextModificationRequestTells := ⟨ueContextModificationRequestAtWork, by decide +kernel⟩
def ueContextModificationResponseAccountsWithUeContextModificationResponseIesInTheirCase : Agree ueContextModificationResponseAccounts ueContextModificationResponseIesInTheirCase := ⟨{ ueContextModificationResponseAtWork with facts := ueContextModificationResponseAtWork.facts ++ [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB", yes := false }] }, by decide +kernel⟩
def ueContextModificationResponseIesInTheirCaseWithUeContextModificationResponseIncludes : Agree ueContextModificationResponseIesInTheirCase ueContextModificationResponseIncludes := ⟨{ ueContextModificationResponseAtWork with facts := ueContextModificationResponseAtWork.facts ++ [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB", yes := false }] }, by decide +kernel⟩
def ueContextModificationResponseIesInTheirCaseWithUeContextModificationResponseMayInclude : Agree ueContextModificationResponseIesInTheirCase ueContextModificationResponseMayInclude := ⟨{ ueContextModificationResponseAtWork with facts := ueContextModificationResponseAtWork.facts ++ [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB", yes := false }] }, by decide +kernel⟩
def ueContextModificationResponseIesInTheirCaseWithUeContextModificationResponseShouldTell : Agree ueContextModificationResponseIesInTheirCase ueContextModificationResponseShouldTell := ⟨{ ueContextModificationResponseAtWork with facts := ueContextModificationResponseAtWork.facts ++ [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB", yes := false }] }, by decide +kernel⟩
def ueContextModificationResponseIesInTheirCaseWithUeContextModificationResponseTells : Agree ueContextModificationResponseIesInTheirCase ueContextModificationResponseTells := ⟨{ ueContextModificationResponseAtWork with facts := ueContextModificationResponseAtWork.facts ++ [{ what := "the gNB-DU configures a BWP with an NCD-SSB or without SSB", yes := false }] }, by decide +kernel⟩
def ueContextSetupRequestAtMostEightDrbsWithUeContextSetupRequestIncludes : Agree ueContextSetupRequestAtMostEightDrbs ueContextSetupRequestIncludes := ⟨{ ueContextSetupRequestExample with facts := [{ what := "the interface is one of the NG-RAN, not of an en-gNB" }] }, by decide +kernel⟩
def ueContextSetupRequestAtMostEightDrbsWithUeContextSetupRequestTells : Agree ueContextSetupRequestAtMostEightDrbs ueContextSetupRequestTells := ⟨{ ueContextSetupRequestExample with facts := [{ what := "it names SRB0", yes := false, ie := ["SRB to Be Setup List", "SRB ID"], place := [1] }] }, by decide +kernel⟩
def ueContextSetupRequestIesInTheirCaseWithUeContextSetupRequestIncludes : Agree ueContextSetupRequestIesInTheirCase ueContextSetupRequestIncludes := ⟨ueContextSetupRequestAtWork, by decide +kernel⟩
def ueContextSetupRequestIesInTheirCaseWithUeContextSetupRequestPasses : Agree ueContextSetupRequestIesInTheirCase ueContextSetupRequestPasses := ⟨ueContextSetupRequestAtWork, by decide +kernel⟩
def ueContextSetupRequestIesInTheirCaseWithUeContextSetupRequestTells : Agree ueContextSetupRequestIesInTheirCase ueContextSetupRequestTells := ⟨ueContextSetupRequestAtWork, by decide +kernel⟩

end FiveG.F1ap
