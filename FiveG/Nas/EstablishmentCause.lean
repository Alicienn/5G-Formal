import FiveG.Nas.CommonReading

/-! Unified access control: the RRC establishment cause (24.501 4.5.3, 4.5.6). -/
namespace FiveG.Nas

/-! ## RRC establishment cause -/

def causeByTableCases : List StepCase :=
  [([withIdentity 1], [viaEutra], [setsRrcCause "mps-PriorityAccess"]),
   ([withIdentity 1, viaEutra], [], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 2], [withIdentity 1, viaEutra], [setsRrcCause "mcs-PriorityAccess"]),
   ([withIdentity 2, viaEutra], [withIdentity 1], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 11], [withIdentity 1, withIdentity 2], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 12], [withIdentity 1, withIdentity 2], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 13], [withIdentity 1, withIdentity 2], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 14], [withIdentity 1, withIdentity 2], [setsRrcCause "highPriorityAccess"]),
   ([withIdentity 15], [withIdentity 1, withIdentity 2], [setsRrcCause "highPriorityAccess"]),
   ([ordinaryIdentities, causeCategory 0], [viaEutra], [setsRrcCause "mt-Access"]),
   ([ordinaryIdentities, causeCategory 2], [viaEutra], [setsRrcCause "emergency"]),
   ([ordinaryIdentities, causeCategory 3], [viaEutra], [setsRrcCause "mo-Signalling"]),
   ([ordinaryIdentities, causeCategory 4], [viaEutra], [setsRrcCause "mo-VoiceCall"]),
   ([ordinaryIdentities, causeCategory 5], [viaEutra], [setsRrcCause "mo-VideoCall"]),
   ([ordinaryIdentities, causeCategory 6], [viaEutra], [setsRrcCause "mo-SMS"]),
   ([ordinaryIdentities, causeCategory 7], [viaEutra], [setsRrcCause "mo-Data"]),
   ([ordinaryIdentities, causeCategory 9], [viaEutra], [setsRrcCause "mo-Data"]),
   ([ordinaryIdentities, causeCategory 0, viaEutra], [], [setsRrcCause "mt-Access"]),
   ([ordinaryIdentities, causeCategory 2, viaEutra], [], [setsRrcCause "emergency"]),
   ([ordinaryIdentities, causeCategory 3, viaEutra], [], [setsRrcCause "mo-Signalling"]),
   ([ordinaryIdentities, causeCategory 4, viaEutra], [], [setsRrcCause "mo-VoiceCall"]),
   ([ordinaryIdentities, causeCategory 5, viaEutra], [], [setsRrcCause "mo-VoiceCall"]),
   ([ordinaryIdentities, causeCategory 6, viaEutra], [], [setsRrcCause "mo-Data"]),
   ([ordinaryIdentities, causeCategory 7, viaEutra], [], [setsRrcCause "mo-Data"]),
   ([ordinaryIdentities, causeCategory 9, viaEutra], [], [setsRrcCause "mo-Data"]),
   ([ordinaryIdentities, causeCategory 10, viaEutra], [], [setsRrcCause "mo-ExceptionData"])]
/-- The RRC establishment cause follows the first matching rule of table 4.5.6.1 (via NR) or 4.5.6.2 (via E-UTRA): identity 1 gives mps-PriorityAccess on NR and highPriorityAccess on E-UTRA; identity 2, mcs-PriorityAccess and highPriorityAccess; identities 11 to 15, highPriorityAccess; with identity 0 or 3 only, the category gives it: 0 mt-Access, 2 emergency, 3 mo-Signalling, 4 mo-VoiceCall, 5 mo-VideoCall on NR and mo-VoiceCall on E-UTRA, 6 mo-SMS on NR and mo-Data on E-UTRA, 7 and 9 mo-Data, 10 mo-ExceptionData on E-UTRA. -/
abbrev causeByTable : Rule (Step requestsSignalling) where
  sources := [⟨"24.501", "4.5.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase causeByTableCases
  demands x := x.done = true
  respected := { facts := [(withIdentity 1, true), (viaEutra, false)], deed := setsRrcCause "mps-PriorityAccess", done := true }
  broken := { facts := [(withIdentity 1, true), (viaEutra, false)], deed := setsRrcCause "mps-PriorityAccess", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeByTable.watch : Watch causeByTable where read := ueSteps requestsSignalling

def categoryForCauseCases : List StepCase :=
  [([], [operatorCategoryUsed, accessCategory 1], [usesDeterminedCategory]),
   ([operatorCategoryUsed, standardizedKnown], [], [usesDefinitionCategory]),
   ([operatorCategoryUsed], [standardizedKnown], [usesCategoryForCause 7]),
   ([accessCategory 1], [], [usesSecondCategory])]
/-- The cause is set from the category determined; for an operator-defined category, from the standardized category of its definition, or from 7 (MO_data) when the definition gives none, one that is not standardized, or one the UE does not know; for category 1, from the second category only. -/
abbrev categoryForCause : Rule (Step requestsSignalling) where
  sources := [⟨"24.501", "4.5.6"⟩, ⟨"24.501", "4.5.3"⟩, ⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase categoryForCauseCases
  demands x := x.done = true
  respected := { facts := [(operatorCategoryUsed, false), (accessCategory 1, false)], deed := usesDeterminedCategory, done := true }
  broken := { facts := [(operatorCategoryUsed, false), (accessCategory 1, false)], deed := usesDeterminedCategory, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def categoryForCause.watch : Watch categoryForCause where read := ueSteps requestsSignalling

end FiveG.Nas
