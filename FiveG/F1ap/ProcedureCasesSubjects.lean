import FiveG.F1ap.ProcedureCases

/-! F1AP, which message answers which one, what comes first and the answer to a RESET: one course where these rules are at work. -/
namespace FiveG.F1ap

open FiveG.Ngap (num list group)

/-- The interface comes up, is set up, and is reset in part from both sides. -/
def interfaceStartCourse : List Event := [
  connects 1 1 "gNB-DU1" "gNB-CU1",
  sends 2 2 "gNB-DU1" "gNB-CU1" 0 { name := "F1 SETUP REQUEST", ies := [num "Transaction ID" 7] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 0 { name := "F1 SETUP RESPONSE", ies := [num "Transaction ID" 7] },
  sends 4 4 "gNB-CU1" "gNB-DU1" 0 { name := "RESET", ies := [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]]]] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 0 { name := "RESET ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]]] },
  sends 6 6 "gNB-DU1" "gNB-CU1" 0 { name := "RESET", ies := [num "Transaction ID" 7, num "Cause" 7, group "Part of F1 interface" [list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]]]] },
  sends 7 7 "gNB-CU1" "gNB-DU1" 0 { name := "RESET ACKNOWLEDGE", ies := [num "Transaction ID" 7, list "UE-associated logical F1-connection list" [[num "gNB-CU UE F1AP ID" 7], [num "gNB-CU UE F1AP ID" 8, num "gNB-DU UE F1AP ID" 3]]] }]
def interfaceStartSubject : Subject where
  title := "F1AP: answers, first procedure and the answer to a Reset"
  members := [⟨answersTheInitiatingMessage.watch⟩, ⟨setupComesFirst.watch⟩, ⟨acknowledgesEachConnection.watch⟩, ⟨omitsEmptyConnections.watch⟩]
  scenario := interfaceStartCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
