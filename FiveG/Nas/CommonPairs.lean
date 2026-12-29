import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.SecurityMode
import FiveG.Nas.SecurityModeUe
import FiveG.Nas.CommonProcedures
import FiveG.Nas.Identification
import FiveG.Nas.SliceAuthentication
import FiveG.Nas.ErroneousData
import FiveG.Nas.CommonMessages

/-! Pairs of rules of the security mode control, the identification, the 5GMM status, the network slice-specific authentication and authorization, the erroneous messages, and their messages, among them and with the other rules of NAS, that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). Where the text contradicts itself: `Clash`. -/
namespace FiveG.Nas

/-- A plain message that has a table here has one of these types. -/
theorem tableOf.type {m : Message} (h : (tableOf m).isSome = true) : ∃ t ∈ commonTables.map (·.type), m.type = some t := by
  unfold tableOf at h
  split at h
  · cases e : m.type with
    | none => simp [e] at h
    | some t =>
      simp only [e, Option.bind_some, List.find?_isSome] at h
      obtain ⟨r, i, j⟩ := h
      exact ⟨t, List.mem_map.mpr ⟨r, i, by simpa using j⟩, rfl⟩
  · simp at h
theorem commonOptional.table {x : WrittenMessage} (h : commonOptional.applies x) : (tableOf x.octets).isSome = true := by
  cases e : tableOf x.octets with
  | none => simp [e] at h
  | some t => rfl

/-- What a rule asks without a list of cases, as a list of one case. -/
theorem Step.asCase {c : Act} {p : Part} {x : Step c p} {a b d : List Act} (h : (∀ y ∈ a, x.is y) ∧ (∀ y ∈ b, x.isNot y) ∧ x.concerns d) : x.inCase [(a, b, d)] := ⟨_, List.mem_singleton.mpr rfl, h⟩
/-- A REGISTRATION REQUEST that has both the start of the unavailability period and the request type "NAS signalling connection release": 5.4.7.2.3 e) has the network abort the NSSAA for one, and progress it for the other. -/
def abandonsCommon_against_doesNotAbandonCommon : Clash abandonsCommon doesNotAbandonCommon where
  situation := { facts := [(ongoing nssaaProcedure, true), (collidesWith updateRegistration, true), (givesUnavailability, true), (givesItsStart, true), (wantsRelease, true)], deed := aborts nssaaProcedure, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all
theorem abandonsCommon_or_leavesSameRequest : Apart abandonsCommon leavesSameRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem abandonsCommon_or_mayAuthenticateAgain : Apart abandonsCommon mayAuthenticateAgain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem abandonsCommon_or_proceedsWithInitial : Apart abandonsCommon proceedsWithInitial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def abandonsCommon_with_progressesBoth : Agree abandonsCommon progressesBoth := ⟨{ facts := [(ongoing securityModeControl, true), (collidesWith anyRegistration, true), (ongoing identificationProcedure, true), (collidesWith updateRegistration, true)], deed := continues registrationProcedure, done := true }, by decide +kernel⟩
theorem activatesOverOther_or_keepsCountsOfOther : Apart activatesOverOther keepsCountsOfOther := ⟨fun x h k => by
  exact Step.casesApart (by decide +kernel) h (Step.asCase (a := [bringsNew, samePlmnOnBoth]) (b := [connectedElsewhere, commandGives derivationBit, authenticatedBefore]) ⟨by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨k.1, k.2.1⟩, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩, k.2.2.2.2.2⟩)⟩
theorem activatesOverOther_or_sendsCommandOverOther : Apart activatesOverOther sendsCommandOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem answersCommand_or_answersCommandOnlySo : Apart answersCommand answersCommandOnlySo := ⟨fun x h k => by
  obtain ⟨c, r, hr, p, q, d⟩ := h
  obtain ⟨_, s, hs, p', q', d'⟩ := k
  simp only [answersCommandCases, answersCommandOnlySoCases, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Step.notBoth (by decide +kernel) d d'
    | exact c.elim (fun c => c (p _ (.head _))) fun c => c.2.2 ⟨p' _ (.head _), q'⟩
    | exact c.elim (fun c => c (p _ (.head _))) fun c => c.1 (q' _ (.head _))
    | exact c.elim (fun c => c (p _ (.head _))) fun c => c.2.1 (p' _ (.head _))
    | exact c.elim (fun c => c (p' _ (.head _))) fun c => c.1 (q _ (.head _))
    | exact c.elim (fun c => c (p' _ (.head _))) fun c => c.2.1 (p _ (.head _))
    | exact absurd ((p _ (.head _)).symm.trans (q' _ (.head _))) (by simp)
    | exact absurd ((p' _ (.head _)).symm.trans (q _ (.head _))) (by simp)⟩
theorem answersCommand_or_checksCommand : Apart answersCommand checksCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k⟩
theorem answersCommand_or_derivesLocalContext : Apart answersCommand derivesLocalContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_derivesNewKamf : Apart answersCommand derivesNewKamf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_doesNotRegenerate : Apart answersCommand doesNotRegenerate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem answersCommand_or_handlesEapSuccess : Apart answersCommand handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2⟩
theorem answersCommand_or_ignoresReplayedS1 : Apart answersCommand ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2⟩
theorem answersCommand_or_processesNullCommand : Apart answersCommand processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_renewsKausf : Apart answersCommand renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem answersCommand_or_resetsUplinkCount : Apart answersCommand resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_setsDownlink : Apart answersCommand setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_takesContext : Apart answersCommand takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommand_or_usesEpsAlgorithms : Apart answersCommand usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem answersCommandOnlySo_or_checksCommand : Apart answersCommandOnlySo checksCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k⟩
theorem answersCommandOnlySo_or_derivesLocalContext : Apart answersCommandOnlySo derivesLocalContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_derivesNewKamf : Apart answersCommandOnlySo derivesNewKamf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_doesNotRegenerate : Apart answersCommandOnlySo doesNotRegenerate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem answersCommandOnlySo_or_handlesEapSuccess : Apart answersCommandOnlySo handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2⟩
theorem answersCommandOnlySo_or_ignoresReplayedS1 : Apart answersCommandOnlySo ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2⟩
theorem answersCommandOnlySo_or_processesNullCommand : Apart answersCommandOnlySo processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_renewsKausf : Apart answersCommandOnlySo renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem answersCommandOnlySo_or_resetsUplinkCount : Apart answersCommandOnlySo resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_setsDownlink : Apart answersCommandOnlySo setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_takesContext : Apart answersCommandOnlySo takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.deeds⟩
theorem answersCommandOnlySo_or_usesEpsAlgorithms : Apart answersCommandOnlySo usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.deeds k.2.2⟩
theorem asksForRetransmission_or_doesNotCipherCommand : Apart asksForRetransmission doesNotCipherCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem asksForRetransmission_or_givesEpsAlgorithms : Apart asksForRetransmission givesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem asksForRetransmission_or_givesSameKsi : Apart asksForRetransmission givesSameKsi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem asksForRetransmission_or_givesWhatGoesWith : Apart asksForRetransmission givesWhatGoesWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem asksForRetransmission_or_indicatesContext : Apart asksForRetransmission indicatesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem asksForRetransmission_or_indicatesNativeContext : Apart asksForRetransmission indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem asksForRetransmission_or_mayAskForImeisv : Apart asksForRetransmission mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem asksForRetransmission_or_protectsCommand : Apart asksForRetransmission protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem asksForRetransmission_or_rederivesKeys : Apart asksForRetransmission rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem asksForRetransmission_or_replaysCapabilities : Apart asksForRetransmission replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem asksForRetransmission_or_resetsDownlinkCount : Apart asksForRetransmission resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem asksForRetransmission_or_sendsNullAlgorithms : Apart asksForRetransmission sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem asksForRetransmission_or_sendsNullAlgorithmsOnlyThen : Apart asksForRetransmission sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem asksForRetransmission_or_setsKeyOfAun3 : Apart asksForRetransmission setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem authenticatesNoOther_or_relaysEap : Apart authenticatesNoOther relaysEap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem checksCommand_or_derivesLocalContext : Apart checksCommand derivesLocalContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_derivesNewKamf : Apart checksCommand derivesNewKamf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_doesNotRegenerate : Apart checksCommand doesNotRegenerate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem checksCommand_or_handlesEapSuccess : Apart checksCommand handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem checksCommand_or_ignoresReplayedS1 : Apart checksCommand ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem checksCommand_or_processesNullCommand : Apart checksCommand processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_renewsKausf : Apart checksCommand renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem checksCommand_or_resetsUplinkCount : Apart checksCommand resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_setsDownlink : Apart checksCommand setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_takesContext : Apart checksCommand takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem checksCommand_or_usesEpsAlgorithms : Apart checksCommand usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem checksInOrder_or_diagnosesNoContainer : Apart checksInOrder diagnosesNoContainer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem checksInOrder_or_mayReportError : Apart checksInOrder mayReportError := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkAnswersIdentities : Apart checksInOrder networkAnswersIdentities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkAnswersMandatoryFault : Apart checksInOrder networkAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkIgnoresElements : Apart checksInOrder networkIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkIgnoresMessage : Apart checksInOrder networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkMayReactItsWay : Apart checksInOrder networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkReturnsNoStatus : Apart checksInOrder networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem checksInOrder_or_networkShouldFollow : Apart checksInOrder networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkShouldIgnoreElements : Apart checksInOrder networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkShouldReturnStatus : Apart checksInOrder networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_networkTreatsOrIgnores : Apart checksInOrder networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_ueAnswersIdentities : Apart checksInOrder ueAnswersIdentities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_ueAnswersMandatoryFault : Apart checksInOrder ueAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_ueIgnoresElements : Apart checksInOrder ueIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_ueIgnoresMessage : Apart checksInOrder ueIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem checksInOrder_or_ueReactsAsForeseen : Apart checksInOrder ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem checksInOrder_or_ueReturnsStatus : Apart checksInOrder ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem commonDirections_or_configurationCommandDirection : Apart commonDirections configurationCommandDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_configurationCommandMandatory : Apart commonDirections configurationCommandMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_configurationCommandOptional : Apart commonDirections configurationCommandOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_configurationCompleteContent : Apart commonDirections configurationCompleteContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_configurationCompleteDirection : Apart commonDirections configurationCompleteDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_networkAcceptContent : Apart commonDirections networkAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_networkAcceptDirection : Apart commonDirections networkAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_networkRequestDirection : Apart commonDirections networkRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_networkRequestMandatory : Apart commonDirections networkRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_networkRequestOptional : Apart commonDirections networkRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_notificationContent : Apart commonDirections notificationContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_notificationDirection : Apart commonDirections notificationDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_notificationResponseDirection : Apart commonDirections notificationResponseDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_notificationResponseMandatory : Apart commonDirections notificationResponseMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_notificationResponseOptional : Apart commonDirections notificationResponseOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceAcceptDirection : Apart commonDirections serviceAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceAcceptMandatory : Apart commonDirections serviceAcceptMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceAcceptOptional : Apart commonDirections serviceAcceptOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRejectDirection : Apart commonDirections serviceRejectDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRejectMandatory : Apart commonDirections serviceRejectMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRejectOptional : Apart commonDirections serviceRejectOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRequestDirection : Apart commonDirections serviceRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRequestMandatory : Apart commonDirections serviceRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_serviceRequestOptional : Apart commonDirections serviceRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_ueAcceptContent : Apart commonDirections ueAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_ueAcceptDirection : Apart commonDirections ueAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_ueRequestDirection : Apart commonDirections ueRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_ueRequestMandatory : Apart commonDirections ueRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonDirections_or_ueRequestOptional : Apart commonDirections ueRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_configurationCommandDirection : Apart commonMandatory configurationCommandDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_configurationCommandMandatory : Apart commonMandatory configurationCommandMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_configurationCommandOptional : Apart commonMandatory configurationCommandOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_configurationCompleteContent : Apart commonMandatory configurationCompleteContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_configurationCompleteDirection : Apart commonMandatory configurationCompleteDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_networkAcceptContent : Apart commonMandatory networkAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_networkAcceptDirection : Apart commonMandatory networkAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_networkRequestDirection : Apart commonMandatory networkRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_networkRequestMandatory : Apart commonMandatory networkRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_networkRequestOptional : Apart commonMandatory networkRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_notificationContent : Apart commonMandatory notificationContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_notificationDirection : Apart commonMandatory notificationDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_notificationResponseDirection : Apart commonMandatory notificationResponseDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_notificationResponseMandatory : Apart commonMandatory notificationResponseMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_notificationResponseOptional : Apart commonMandatory notificationResponseOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceAcceptDirection : Apart commonMandatory serviceAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceAcceptMandatory : Apart commonMandatory serviceAcceptMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceAcceptOptional : Apart commonMandatory serviceAcceptOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRejectDirection : Apart commonMandatory serviceRejectDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRejectMandatory : Apart commonMandatory serviceRejectMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRejectOptional : Apart commonMandatory serviceRejectOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRequestDirection : Apart commonMandatory serviceRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRequestMandatory : Apart commonMandatory serviceRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_serviceRequestOptional : Apart commonMandatory serviceRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_ueAcceptContent : Apart commonMandatory ueAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_ueAcceptDirection : Apart commonMandatory ueAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_ueRequestDirection : Apart commonMandatory ueRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_ueRequestMandatory : Apart commonMandatory ueRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonMandatory_or_ueRequestOptional : Apart commonMandatory ueRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type h; simp [commonTables] at i; grind⟩
theorem commonOptional_or_configurationCommandDirection : Apart commonOptional configurationCommandDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_configurationCommandMandatory : Apart commonOptional configurationCommandMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_configurationCommandOptional : Apart commonOptional configurationCommandOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_configurationCompleteContent : Apart commonOptional configurationCompleteContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_configurationCompleteDirection : Apart commonOptional configurationCompleteDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_networkAcceptContent : Apart commonOptional networkAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_networkAcceptDirection : Apart commonOptional networkAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_networkRequestDirection : Apart commonOptional networkRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_networkRequestMandatory : Apart commonOptional networkRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_networkRequestOptional : Apart commonOptional networkRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_notificationContent : Apart commonOptional notificationContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_notificationDirection : Apart commonOptional notificationDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_notificationResponseDirection : Apart commonOptional notificationResponseDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_notificationResponseMandatory : Apart commonOptional notificationResponseMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_notificationResponseOptional : Apart commonOptional notificationResponseOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceAcceptDirection : Apart commonOptional serviceAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceAcceptMandatory : Apart commonOptional serviceAcceptMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceAcceptOptional : Apart commonOptional serviceAcceptOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRejectDirection : Apart commonOptional serviceRejectDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRejectMandatory : Apart commonOptional serviceRejectMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRejectOptional : Apart commonOptional serviceRejectOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRequestDirection : Apart commonOptional serviceRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRequestMandatory : Apart commonOptional serviceRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_serviceRequestOptional : Apart commonOptional serviceRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_ueAcceptContent : Apart commonOptional ueAcceptContent := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_ueAcceptDirection : Apart commonOptional ueAcceptDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_ueRequestDirection : Apart commonOptional ueRequestDirection := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_ueRequestMandatory : Apart commonOptional ueRequestMandatory := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonOptional_or_ueRequestOptional : Apart commonOptional ueRequestOptional := ⟨fun x h k => by obtain ⟨t, i, j⟩ := tableOf.type (commonOptional.table h); simp [commonTables] at i; grind⟩
theorem commonProcedureGoesOn_or_doesNotIgnoreNssaa : Apart commonProcedureGoesOn doesNotIgnoreNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
def commonProcedureGoesOn_with_ignoresNssaaCommand : Agree commonProcedureGoesOn ignoresNssaaCommand := ⟨{ facts := [(underWay, true), (isNssaaCommand, true), (over .gpp, true), (ownFor .gpp, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues ueDeregistration, done := true }, by decide +kernel⟩
def commonProcedureGoesOn_with_proceedsWithNssaa : Agree commonProcedureGoesOn proceedsWithNssaa := ⟨{ facts := [(underWay, true), (isNssaaCommand, true), (over .gpp, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false), (over .non, false), (ownFor .gpp, false)], deed := continues commonProcedure, done := true }, by decide +kernel⟩
theorem completesWithContained_or_initiatesSecondControl : Apart completesWithContained initiatesSecondControl := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem completesWithContained_or_shouldInitiateSecondSoon : Apart completesWithContained shouldInitiateSecondSoon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem derivesLocalContext_or_derivesNewKamf : Apart derivesLocalContext derivesNewKamf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesLocalContext_or_doesNotRegenerate : Apart derivesLocalContext doesNotRegenerate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem derivesLocalContext_or_handlesEapSuccess : Apart derivesLocalContext handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem derivesLocalContext_or_ignoresReplayedS1 : Apart derivesLocalContext ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem derivesLocalContext_or_processesNullCommand : Apart derivesLocalContext processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesLocalContext_or_renewsKausf : Apart derivesLocalContext renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem derivesLocalContext_or_resetsUplinkCount : Apart derivesLocalContext resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesLocalContext_or_setsDownlink : Apart derivesLocalContext setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesLocalContext_or_takesContext : Apart derivesLocalContext takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesLocalContext_or_usesEpsAlgorithms : Apart derivesLocalContext usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem derivesNewKamf_or_doesNotRegenerate : Apart derivesNewKamf doesNotRegenerate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem derivesNewKamf_or_handlesEapSuccess : Apart derivesNewKamf handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem derivesNewKamf_or_ignoresReplayedS1 : Apart derivesNewKamf ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem derivesNewKamf_or_processesNullCommand : Apart derivesNewKamf processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesNewKamf_or_renewsKausf : Apart derivesNewKamf renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem derivesNewKamf_or_resetsUplinkCount : Apart derivesNewKamf resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesNewKamf_or_setsDownlink : Apart derivesNewKamf setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesNewKamf_or_takesContext : Apart derivesNewKamf takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem derivesNewKamf_or_usesEpsAlgorithms : Apart derivesNewKamf usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem diagnosesNoContainer_or_mayReportError : Apart diagnosesNoContainer mayReportError := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkAnswersIdentities : Apart diagnosesNoContainer networkAnswersIdentities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkAnswersMandatoryFault : Apart diagnosesNoContainer networkAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkIgnoresElements : Apart diagnosesNoContainer networkIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkIgnoresMessage : Apart diagnosesNoContainer networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkMayReactItsWay : Apart diagnosesNoContainer networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkReturnsNoStatus : Apart diagnosesNoContainer networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2.2.2.2⟩
theorem diagnosesNoContainer_or_networkShouldFollow : Apart diagnosesNoContainer networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkShouldIgnoreElements : Apart diagnosesNoContainer networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkShouldReturnStatus : Apart diagnosesNoContainer networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem diagnosesNoContainer_or_networkTreatsOrIgnores : Apart diagnosesNoContainer networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem doesNotAbandonCommon_or_leavesSameRequest : Apart doesNotAbandonCommon leavesSameRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem doesNotAbandonCommon_or_mayAuthenticateAgain : Apart doesNotAbandonCommon mayAuthenticateAgain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩
theorem doesNotAbandonCommon_or_proceedsWithInitial : Apart doesNotAbandonCommon proceedsWithInitial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotAbandonCommon_or_progressesBoth : Apart doesNotAbandonCommon progressesBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotCipherCommand_or_givesEpsAlgorithms : Apart doesNotCipherCommand givesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem doesNotCipherCommand_or_givesSameKsi : Apart doesNotCipherCommand givesSameKsi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem doesNotCipherCommand_or_givesWhatGoesWith : Apart doesNotCipherCommand givesWhatGoesWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem doesNotCipherCommand_or_indicatesContext : Apart doesNotCipherCommand indicatesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem doesNotCipherCommand_or_indicatesNativeContext : Apart doesNotCipherCommand indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem doesNotCipherCommand_or_mayAskForImeisv : Apart doesNotCipherCommand mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem doesNotCipherCommand_or_protectsCommand : Apart doesNotCipherCommand protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem doesNotCipherCommand_or_rederivesKeys : Apart doesNotCipherCommand rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem doesNotCipherCommand_or_replaysCapabilities : Apart doesNotCipherCommand replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem doesNotCipherCommand_or_resetsDownlinkCount : Apart doesNotCipherCommand resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem doesNotCipherCommand_or_sendsNullAlgorithms : Apart doesNotCipherCommand sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem doesNotCipherCommand_or_sendsNullAlgorithmsOnlyThen : Apart doesNotCipherCommand sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem doesNotCipherCommand_or_setsKeyOfAun3 : Apart doesNotCipherCommand setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
def doesNotIgnoreCommon_with_doesNotIgnoreNssaa : Agree doesNotIgnoreCommon doesNotIgnoreNssaa := ⟨{ facts := [(underWay, true), (isNssaaCommand, true), (over .gpp, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false), (over .non, false), (ownFor .gpp, false)], deed := ignores theMessage, done := false }, by decide +kernel⟩
/-- After a DEREGISTRATION REQUEST without switch off, for the access over which a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND comes: 5.4.7.2.4 c) has the UE ignore the command, 5.5.2.2.6 has it go on with both procedures. -/
def doesNotIgnoreCommon_against_ignoresNssaaCommand : Clash doesNotIgnoreCommon ignoresNssaaCommand where
  situation := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (ownFor .gpp, true), (asksSwitchOff, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all
theorem doesNotIgnoreCommon_or_proceedsWithNssaa : Apart doesNotIgnoreCommon proceedsWithNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩
theorem doesNotIgnoreNssaa_or_doesNotIgnoreUpdate : Apart doesNotIgnoreNssaa doesNotIgnoreUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
/-- With switch off, and the command over another access than the one of the request: 5.5.2.2.6 has the UE ignore the command, 5.4.7.2.4 c) has it go on with both procedures. -/
def doesNotIgnoreNssaa_against_ignoresCommonWhileSwitchingOff : Clash doesNotIgnoreNssaa ignoresCommonWhileSwitchingOff where
  situation := { facts := [(isNssaaCommand, true), (underWay, true), (over .gpp, true), (asksSwitchOff, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all
theorem doesNotIgnoreNssaa_or_ignoresConfigurationUpdate : Apart doesNotIgnoreNssaa ignoresConfigurationUpdate := ⟨fun x h k => by simp [doesNotIgnoreNssaaCases, Step.inCase] at h k; grind⟩
theorem doesNotIgnoreNssaa_or_ignoresNssaaCommand : Apart doesNotIgnoreNssaa ignoresNssaaCommand := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem doesNotIgnoreNssaa_or_ignoresServiceLevelAa : Apart doesNotIgnoreNssaa ignoresServiceLevelAa := ⟨fun x h k => by simp [doesNotIgnoreNssaaCases, Step.inCase] at h k; grind⟩
theorem doesNotIgnoreNssaa_or_ignoresUpdateForRelease : Apart doesNotIgnoreNssaa ignoresUpdateForRelease := ⟨fun x h k => by simp [doesNotIgnoreNssaaCases, Step.inCase] at h k; grind⟩
theorem doesNotIgnoreNssaa_or_proceedsWithNssaa : Apart doesNotIgnoreNssaa proceedsWithNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotIgnoreNssaa_or_proceedsWithUpdate : Apart doesNotIgnoreNssaa proceedsWithUpdate := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotIgnoreUpdate_or_ignoresNssaaCommand : Apart doesNotIgnoreUpdate ignoresNssaaCommand := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem doesNotIgnoreUpdate_or_proceedsWithNssaa : Apart doesNotIgnoreUpdate proceedsWithNssaa := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem doesNotRegenerate_or_handlesEapSuccess : Apart doesNotRegenerate handlesEapSuccess := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem doesNotRegenerate_or_ignoresReplayedS1 : Apart doesNotRegenerate ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem doesNotRegenerate_or_processesNullCommand : Apart doesNotRegenerate processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem doesNotRegenerate_or_renewsKausf : Apart doesNotRegenerate renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem doesNotRegenerate_or_resetsUplinkCount : Apart doesNotRegenerate resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem doesNotRegenerate_or_setsDownlink : Apart doesNotRegenerate setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem doesNotRegenerate_or_takesContext : Apart doesNotRegenerate takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem doesNotRegenerate_or_usesEpsAlgorithms : Apart doesNotRegenerate usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem fallsBackToEutra_or_givesMismatch : Apart fallsBackToEutra givesMismatch := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem fallsBackToEutra_or_mayGiveRejectCauses : Apart fallsBackToEutra mayGiveRejectCauses := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem fillsNssaaMessage_or_retainsOutcome : Apart fillsNssaaMessage retainsOutcome := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem fillsNssaaMessage_or_setsAuthenticatorTimer : Apart fillsNssaaMessage setsAuthenticatorTimer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem givesEpsAlgorithms_or_givesSameKsi : Apart givesEpsAlgorithms givesSameKsi := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem givesEpsAlgorithms_or_givesWhatGoesWith : Apart givesEpsAlgorithms givesWhatGoesWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesEpsAlgorithms_or_indicatesContext : Apart givesEpsAlgorithms indicatesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesEpsAlgorithms_or_indicatesNativeContext : Apart givesEpsAlgorithms indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem givesEpsAlgorithms_or_mayAskForImeisv : Apart givesEpsAlgorithms mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesEpsAlgorithms_or_protectsCommand : Apart givesEpsAlgorithms protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesEpsAlgorithms_or_rederivesKeys : Apart givesEpsAlgorithms rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem givesEpsAlgorithms_or_replaysCapabilities : Apart givesEpsAlgorithms replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesEpsAlgorithms_or_resetsDownlinkCount : Apart givesEpsAlgorithms resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesEpsAlgorithms_or_sendsNullAlgorithms : Apart givesEpsAlgorithms sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesEpsAlgorithms_or_sendsNullAlgorithmsOnlyThen : Apart givesEpsAlgorithms sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem givesEpsAlgorithms_or_setsKeyOfAun3 : Apart givesEpsAlgorithms setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesIdentity_or_saysNoIdentity : Apart givesIdentity saysNoIdentity := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesItsIdentity_or_mayReturnUplinkStatus : Apart givesItsIdentity mayReturnUplinkStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem givesItsIdentity_or_protectsComplete : Apart givesItsIdentity protectsComplete := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesItsIdentity_or_returnsOnlyCleartext : Apart givesItsIdentity returnsOnlyCleartext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem givesItsIdentity_or_returnsRequest : Apart givesItsIdentity returnsRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesSameKsi_or_givesWhatGoesWith : Apart givesSameKsi givesWhatGoesWith := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem givesSameKsi_or_indicatesContext : Apart givesSameKsi indicatesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem givesSameKsi_or_indicatesNativeContext : Apart givesSameKsi indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem givesSameKsi_or_mayAskForImeisv : Apart givesSameKsi mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem givesSameKsi_or_protectsCommand : Apart givesSameKsi protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem givesSameKsi_or_rederivesKeys : Apart givesSameKsi rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem givesSameKsi_or_replaysCapabilities : Apart givesSameKsi replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem givesSameKsi_or_resetsDownlinkCount : Apart givesSameKsi resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem givesSameKsi_or_sendsNullAlgorithms : Apart givesSameKsi sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem givesSameKsi_or_sendsNullAlgorithmsOnlyThen : Apart givesSameKsi sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem givesSameKsi_or_setsKeyOfAun3 : Apart givesSameKsi setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem givesWhatGoesWith_or_indicatesContext : Apart givesWhatGoesWith indicatesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesWhatGoesWith_or_indicatesNativeContext : Apart givesWhatGoesWith indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem givesWhatGoesWith_or_mayAskForImeisv : Apart givesWhatGoesWith mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesWhatGoesWith_or_protectsCommand : Apart givesWhatGoesWith protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesWhatGoesWith_or_rederivesKeys : Apart givesWhatGoesWith rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem givesWhatGoesWith_or_replaysCapabilities : Apart givesWhatGoesWith replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem givesWhatGoesWith_or_resetsDownlinkCount : Apart givesWhatGoesWith resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesWhatGoesWith_or_sendsNullAlgorithms : Apart givesWhatGoesWith sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem givesWhatGoesWith_or_sendsNullAlgorithmsOnlyThen : Apart givesWhatGoesWith sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem givesWhatGoesWith_or_setsKeyOfAun3 : Apart givesWhatGoesWith setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem handlesEapSuccess_or_ignoresReplayedS1 : Apart handlesEapSuccess ignoresReplayedS1 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem handlesEapSuccess_or_processesNullCommand : Apart handlesEapSuccess processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem handlesEapSuccess_or_renewsKausf : Apart handlesEapSuccess renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem handlesEapSuccess_or_resetsUplinkCount : Apart handlesEapSuccess resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem handlesEapSuccess_or_setsDownlink : Apart handlesEapSuccess setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem handlesEapSuccess_or_takesContext : Apart handlesEapSuccess takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem handlesEapSuccess_or_usesEpsAlgorithms : Apart handlesEapSuccess usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
def ignoresCommonWhileSwitchingOff_with_ignoresNssaaCommand : Agree ignoresCommonWhileSwitchingOff ignoresNssaaCommand := ⟨{ facts := [(underWay, true), (asksSwitchOff, true), (isNssaaCommand, true), (over .gpp, true), (ownFor .gpp, true), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := ignores theMessage, done := true }, by decide +kernel⟩
def ignoresCommonWhileSwitchingOff_with_proceedsWithNssaa : Agree ignoresCommonWhileSwitchingOff proceedsWithNssaa := ⟨{ facts := [(underWay, true), (asksSwitchOff, true), (isNssaaCommand, true), (over .gpp, true), (over .non, false), (ownFor .gpp, false), (isConfigurationUpdate, false), (isServiceLevelAa, false)], deed := continues ueDeregistration, done := true }, by decide +kernel⟩
theorem ignoresConfigurationUpdate_or_ignoresNssaaCommand : Apart ignoresConfigurationUpdate ignoresNssaaCommand := ⟨fun x h k => by simp [ignoresNssaaCommandCases, Step.inCase] at h k; grind⟩
theorem ignoresConfigurationUpdate_or_proceedsWithNssaa : Apart ignoresConfigurationUpdate proceedsWithNssaa := ⟨fun x h k => by simp [proceedsWithNssaaCases, Step.inCase] at h k; grind⟩
theorem ignoresNssaaCommand_or_ignoresServiceLevelAa : Apart ignoresNssaaCommand ignoresServiceLevelAa := ⟨fun x h k => by simp [ignoresNssaaCommandCases, Step.inCase] at h k; grind⟩
theorem ignoresNssaaCommand_or_ignoresUpdateForRelease : Apart ignoresNssaaCommand ignoresUpdateForRelease := ⟨fun x h k => by simp [ignoresNssaaCommandCases, Step.inCase] at h k; grind⟩
theorem ignoresNssaaCommand_or_proceedsWithNssaa : Apart ignoresNssaaCommand proceedsWithNssaa := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem ignoresNssaaCommand_or_proceedsWithUpdate : Apart ignoresNssaaCommand proceedsWithUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem ignoresReplayedS1_or_processesNullCommand : Apart ignoresReplayedS1 processesNullCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem ignoresReplayedS1_or_renewsKausf : Apart ignoresReplayedS1 renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem ignoresReplayedS1_or_resetsUplinkCount : Apart ignoresReplayedS1 resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem ignoresReplayedS1_or_setsDownlink : Apart ignoresReplayedS1 setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem ignoresReplayedS1_or_takesContext : Apart ignoresReplayedS1 takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem ignoresReplayedS1_or_usesEpsAlgorithms : Apart ignoresReplayedS1 usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2.2⟩
theorem ignoresServiceLevelAa_or_proceedsWithNssaa : Apart ignoresServiceLevelAa proceedsWithNssaa := ⟨fun x h k => by simp [proceedsWithNssaaCases, Step.inCase] at h k; grind⟩
theorem ignoresUpdateForRelease_or_proceedsWithNssaa : Apart ignoresUpdateForRelease proceedsWithNssaa := ⟨fun x h k => by simp [proceedsWithNssaaCases, Step.inCase] at h k; grind⟩
theorem indicatesContext_or_indicatesNativeContext : Apart indicatesContext indicatesNativeContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem indicatesContext_or_mayAskForImeisv : Apart indicatesContext mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem indicatesContext_or_protectsCommand : Apart indicatesContext protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem indicatesContext_or_rederivesKeys : Apart indicatesContext rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem indicatesContext_or_replaysCapabilities : Apart indicatesContext replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k⟩
theorem indicatesContext_or_resetsDownlinkCount : Apart indicatesContext resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem indicatesContext_or_sendsNullAlgorithms : Apart indicatesContext sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem indicatesContext_or_sendsNullAlgorithmsOnlyThen : Apart indicatesContext sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem indicatesContext_or_setsKeyOfAun3 : Apart indicatesContext setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem indicatesNativeContext_or_mayAskForImeisv : Apart indicatesNativeContext mayAskForImeisv := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem indicatesNativeContext_or_protectsCommand : Apart indicatesNativeContext protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem indicatesNativeContext_or_rederivesKeys : Apart indicatesNativeContext rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem indicatesNativeContext_or_replaysCapabilities : Apart indicatesNativeContext replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem indicatesNativeContext_or_resetsDownlinkCount : Apart indicatesNativeContext resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem indicatesNativeContext_or_sendsNullAlgorithms : Apart indicatesNativeContext sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem indicatesNativeContext_or_sendsNullAlgorithmsOnlyThen : Apart indicatesNativeContext sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2⟩
theorem indicatesNativeContext_or_setsKeyOfAun3 : Apart indicatesNativeContext setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem initiatesSecondControl_or_shouldInitiateSecondSoon : Apart initiatesSecondControl shouldInitiateSecondSoon := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2.2.2⟩
theorem keepsCountsOfOther_or_sendsCommandOverOther : Apart keepsCountsOfOther sendsCommandOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem leavesSameRequest_or_mayAuthenticateAgain : Apart leavesSameRequest mayAuthenticateAgain := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.2.2.2⟩
theorem leavesSameRequest_or_proceedsWithInitial : Apart leavesSameRequest proceedsWithInitial := ⟨fun x h k => by simp [proceedsWithInitialCases, Step.inCase] at h k; grind⟩
theorem leavesSameRequest_or_progressesBoth : Apart leavesSameRequest progressesBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.deeds⟩
theorem mayAskForImeisv_or_protectsCommand : Apart mayAskForImeisv protectsCommand := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem mayAskForImeisv_or_rederivesKeys : Apart mayAskForImeisv rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayAskForImeisv_or_replaysCapabilities : Apart mayAskForImeisv replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem mayAskForImeisv_or_resetsDownlinkCount : Apart mayAskForImeisv resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem mayAskForImeisv_or_sendsNullAlgorithms : Apart mayAskForImeisv sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem mayAskForImeisv_or_sendsNullAlgorithmsOnlyThen : Apart mayAskForImeisv sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem mayAskForImeisv_or_setsKeyOfAun3 : Apart mayAskForImeisv setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem mayAuthenticateAgain_or_proceedsWithInitial : Apart mayAuthenticateAgain proceedsWithInitial := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem mayAuthenticateAgain_or_progressesBoth : Apart mayAuthenticateAgain progressesBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.deeds⟩
theorem mayAuthenticateSlice_or_retainsOutcome : Apart mayAuthenticateSlice retainsOutcome := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayAuthenticateSlice_or_setsAuthenticatorTimer : Apart mayAuthenticateSlice setsAuthenticatorTimer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2 k.2⟩
theorem mayReportError_or_networkAnswersIdentities : Apart mayReportError networkAnswersIdentities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkAnswersMandatoryFault : Apart mayReportError networkAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkIgnoresElements : Apart mayReportError networkIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkIgnoresMessage : Apart mayReportError networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkMayReactItsWay : Apart mayReportError networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkReturnsNoStatus : Apart mayReportError networkReturnsNoStatus := ⟨fun x h k => by
  exact Step.casesApart (by decide +kernel) h (Step.asCase (a := [hasFault semanticFault, passesUntil "7.8"]) (b := [atUe, thresholdReached, reactionForeseen]) ⟨by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨k.1, k.2.1⟩, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩, k.2.2.2.2.2⟩)⟩
theorem mayReportError_or_networkShouldFollow : Apart mayReportError networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_networkShouldIgnoreElements : Apart mayReportError networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
def mayReportError_with_networkShouldReturnStatus : Agree mayReportError networkShouldReturnStatus := ⟨{ facts := [(typeUnknown, true), (passesUntil "7.4", true), (atUe, false), (thresholdReached, false), (is5gsm, false), (unsolicited, false)], deed := comesToAnswer mmStatusName 97, done := true }, by decide +kernel⟩
theorem mayReportError_or_networkTreatsOrIgnores : Apart mayReportError networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_ueAnswersIdentities : Apart mayReportError ueAnswersIdentities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_ueAnswersMandatoryFault : Apart mayReportError ueAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_ueIgnoresElements : Apart mayReportError ueIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_ueIgnoresMessage : Apart mayReportError ueIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReportError_or_ueReactsAsForeseen : Apart mayReportError ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
def mayReportError_with_ueReturnsStatus : Agree mayReportError ueReturnsStatus := ⟨{ facts := [(atUe, true), (typeUnknown, true), (passesUntil "7.4", true), (is5gsm, false)], deed := comesToAnswer mmStatusName 97, done := true }, by decide +kernel⟩
theorem mayRerunTrigger_or_recoversLostAnswer : Apart mayRerunTrigger recoversLostAnswer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem mayReturnUplinkStatus_or_protectsComplete : Apart mayReturnUplinkStatus protectsComplete := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k⟩
theorem mayReturnUplinkStatus_or_returnsOnlyCleartext : Apart mayReturnUplinkStatus returnsOnlyCleartext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem mayReturnUplinkStatus_or_returnsRequest : Apart mayReturnUplinkStatus returnsRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem networkAnswersIdentities_or_networkAnswersMandatoryFault : Apart networkAnswersIdentities networkAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkIgnoresElements : Apart networkAnswersIdentities networkIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkIgnoresMessage : Apart networkAnswersIdentities networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkMayReactItsWay : Apart networkAnswersIdentities networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkReturnsNoStatus : Apart networkAnswersIdentities networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem networkAnswersIdentities_or_networkShouldFollow : Apart networkAnswersIdentities networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkShouldIgnoreElements : Apart networkAnswersIdentities networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkShouldReturnStatus : Apart networkAnswersIdentities networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersIdentities_or_networkTreatsOrIgnores : Apart networkAnswersIdentities networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkIgnoresElements : Apart networkAnswersMandatoryFault networkIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkIgnoresMessage : Apart networkAnswersMandatoryFault networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkMayReactItsWay : Apart networkAnswersMandatoryFault networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkReturnsNoStatus : Apart networkAnswersMandatoryFault networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem networkAnswersMandatoryFault_or_networkShouldFollow : Apart networkAnswersMandatoryFault networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkShouldIgnoreElements : Apart networkAnswersMandatoryFault networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkShouldReturnStatus : Apart networkAnswersMandatoryFault networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkAnswersMandatoryFault_or_networkTreatsOrIgnores : Apart networkAnswersMandatoryFault networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkIgnoresMessage : Apart networkIgnoresElements networkIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkMayReactItsWay : Apart networkIgnoresElements networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkReturnsNoStatus : Apart networkIgnoresElements networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem networkIgnoresElements_or_networkShouldFollow : Apart networkIgnoresElements networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkShouldIgnoreElements : Apart networkIgnoresElements networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkShouldReturnStatus : Apart networkIgnoresElements networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresElements_or_networkTreatsOrIgnores : Apart networkIgnoresElements networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresMessage_or_networkMayReactItsWay : Apart networkIgnoresMessage networkMayReactItsWay := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresMessage_or_networkReturnsNoStatus : Apart networkIgnoresMessage networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
def networkIgnoresMessage_with_networkShouldFollow : Agree networkIgnoresMessage networkShouldFollow := ⟨{ facts := [(tooShort, true), (hasFault semanticFault, true), (passesUntil "7.8", true), (atUe, false), (thresholdReached, false), (reactionForeseen, false)], deed := ignores theMessage, done := true }, by decide +kernel⟩
theorem networkIgnoresMessage_or_networkShouldIgnoreElements : Apart networkIgnoresMessage networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresMessage_or_networkShouldReturnStatus : Apart networkIgnoresMessage networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkIgnoresMessage_or_networkTreatsOrIgnores : Apart networkIgnoresMessage networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkMayReactItsWay_or_networkReturnsNoStatus : Apart networkMayReactItsWay networkReturnsNoStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2.2⟩
theorem networkMayReactItsWay_or_networkShouldFollow : Apart networkMayReactItsWay networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkMayReactItsWay_or_networkShouldIgnoreElements : Apart networkMayReactItsWay networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkMayReactItsWay_or_networkShouldReturnStatus : Apart networkMayReactItsWay networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkMayReactItsWay_or_networkTreatsOrIgnores : Apart networkMayReactItsWay networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkReturnsNoStatus_or_networkShouldFollow : Apart networkReturnsNoStatus networkShouldFollow := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.deeds⟩
theorem networkReturnsNoStatus_or_networkShouldIgnoreElements : Apart networkReturnsNoStatus networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.deeds⟩
theorem networkReturnsNoStatus_or_networkShouldReturnStatus : Apart networkReturnsNoStatus networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.deeds⟩
theorem networkReturnsNoStatus_or_networkTreatsOrIgnores : Apart networkReturnsNoStatus networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2.2 k.deeds⟩
theorem networkShouldFollow_or_networkShouldIgnoreElements : Apart networkShouldFollow networkShouldIgnoreElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkShouldFollow_or_networkShouldReturnStatus : Apart networkShouldFollow networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkShouldFollow_or_networkTreatsOrIgnores : Apart networkShouldFollow networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkShouldIgnoreElements_or_networkShouldReturnStatus : Apart networkShouldIgnoreElements networkShouldReturnStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkShouldIgnoreElements_or_networkTreatsOrIgnores : Apart networkShouldIgnoreElements networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem networkShouldReturnStatus_or_networkTreatsOrIgnores : Apart networkShouldReturnStatus networkTreatsOrIgnores := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem nssaaIsTransparent_or_passesEapUp : Apart nssaaIsTransparent passesEapUp := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem proceedsWithInitial_or_progressesBoth : Apart proceedsWithInitial progressesBoth := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem proceedsWithNssaa_or_proceedsWithUpdate : Apart proceedsWithNssaa proceedsWithUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩
theorem processesNullCommand_or_renewsKausf : Apart processesNullCommand renewsKausf := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem processesNullCommand_or_resetsUplinkCount : Apart processesNullCommand resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem processesNullCommand_or_setsDownlink : Apart processesNullCommand setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem processesNullCommand_or_takesContext : Apart processesNullCommand takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem processesNullCommand_or_usesEpsAlgorithms : Apart processesNullCommand usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem protectsCommand_or_rederivesKeys : Apart protectsCommand rederivesKeys := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem protectsCommand_or_replaysCapabilities : Apart protectsCommand replaysCapabilities := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem protectsCommand_or_resetsDownlinkCount : Apart protectsCommand resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem protectsCommand_or_sendsNullAlgorithms : Apart protectsCommand sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem protectsCommand_or_sendsNullAlgorithmsOnlyThen : Apart protectsCommand sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem protectsCommand_or_setsKeyOfAun3 : Apart protectsCommand setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem protectsComplete_or_returnsOnlyCleartext : Apart protectsComplete returnsOnlyCleartext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2.2⟩
theorem protectsComplete_or_returnsRequest : Apart protectsComplete returnsRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
def rederivesKeys_with_replaysCapabilities : Agree rederivesKeys replaysCapabilities := ⟨{ facts := [(changesAlgorithms, true)], deed := commandGives algorithmsAndKsi, done := true }, by decide +kernel⟩
theorem rederivesKeys_or_resetsDownlinkCount : Apart rederivesKeys resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem rederivesKeys_or_sendsNullAlgorithms : Apart rederivesKeys sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem rederivesKeys_or_sendsNullAlgorithmsOnlyThen : Apart rederivesKeys sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem rederivesKeys_or_setsKeyOfAun3 : Apart rederivesKeys setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem renewsKausf_or_resetsUplinkCount : Apart renewsKausf resetsUplinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem renewsKausf_or_setsDownlink : Apart renewsKausf setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem renewsKausf_or_takesContext : Apart renewsKausf takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem renewsKausf_or_usesEpsAlgorithms : Apart renewsKausf usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.2.2⟩
theorem replaysCapabilities_or_resetsDownlinkCount : Apart replaysCapabilities resetsDownlinkCount := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem replaysCapabilities_or_sendsNullAlgorithms : Apart replaysCapabilities sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem replaysCapabilities_or_sendsNullAlgorithmsOnlyThen : Apart replaysCapabilities sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.2⟩
theorem replaysCapabilities_or_setsKeyOfAun3 : Apart replaysCapabilities setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k.deeds⟩
theorem resetsDownlinkCount_or_sendsNullAlgorithms : Apart resetsDownlinkCount sendsNullAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem resetsDownlinkCount_or_sendsNullAlgorithmsOnlyThen : Apart resetsDownlinkCount sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2⟩
theorem resetsDownlinkCount_or_setsKeyOfAun3 : Apart resetsDownlinkCount setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem resetsUplinkCount_or_setsDownlink : Apart resetsUplinkCount setsDownlink := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem resetsUplinkCount_or_takesContext : Apart resetsUplinkCount takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem resetsUplinkCount_or_usesEpsAlgorithms : Apart resetsUplinkCount usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem retainsOutcome_or_setsAuthenticatorTimer : Apart retainsOutcome setsAuthenticatorTimer := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.2⟩
theorem returnsOnlyCleartext_or_returnsRequest : Apart returnsOnlyCleartext returnsRequest := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2 k.deeds⟩
theorem sendsNoCommandThen_or_takesContextOverOther : Apart sendsNoCommandThen takesContextOverOther := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h k⟩
theorem sendsNullAlgorithms_or_sendsNullAlgorithmsOnlyThen : Apart sendsNullAlgorithms sendsNullAlgorithmsOnlyThen := ⟨fun x h k => by simp [sendsNullAlgorithmsCases, sendsNullAlgorithmsOnlyThenCases, Step.inCase, Step.outside] at h k; grind⟩
theorem sendsNullAlgorithms_or_setsKeyOfAun3 : Apart sendsNullAlgorithms setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem sendsNullAlgorithmsOnlyThen_or_setsKeyOfAun3 : Apart sendsNullAlgorithmsOnlyThen setsKeyOfAun3 := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2 k.deeds⟩
theorem setsDownlink_or_takesContext : Apart setsDownlink takesContext := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem setsDownlink_or_usesEpsAlgorithms : Apart setsDownlink usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem statusChangesNothing_or_statusMayActLocally : Apart statusChangesNothing statusMayActLocally := ⟨fun x h k => by
  rcases h with h | h
  · exact Step.notVerb (by decide +kernel) h k
  · exact Step.notVerb (v := actsOverRadio.verb) (by decide +kernel) (by rw [h]) k⟩
theorem takesContext_or_usesEpsAlgorithms : Apart takesContext usesEpsAlgorithms := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2⟩
theorem ueAnswersIdentities_or_ueAnswersMandatoryFault : Apart ueAnswersIdentities ueAnswersMandatoryFault := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersIdentities_or_ueIgnoresElements : Apart ueAnswersIdentities ueIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersIdentities_or_ueIgnoresMessage : Apart ueAnswersIdentities ueIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersIdentities_or_ueReactsAsForeseen : Apart ueAnswersIdentities ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem ueAnswersIdentities_or_ueReturnsStatus : Apart ueAnswersIdentities ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersMandatoryFault_or_ueIgnoresElements : Apart ueAnswersMandatoryFault ueIgnoresElements := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersMandatoryFault_or_ueIgnoresMessage : Apart ueAnswersMandatoryFault ueIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueAnswersMandatoryFault_or_ueReactsAsForeseen : Apart ueAnswersMandatoryFault ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem ueAnswersMandatoryFault_or_ueReturnsStatus : Apart ueAnswersMandatoryFault ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueIgnoresElements_or_ueIgnoresMessage : Apart ueIgnoresElements ueIgnoresMessage := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueIgnoresElements_or_ueReactsAsForeseen : Apart ueIgnoresElements ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem ueIgnoresElements_or_ueReturnsStatus : Apart ueIgnoresElements ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueIgnoresMessage_or_ueReactsAsForeseen : Apart ueIgnoresMessage ueReactsAsForeseen := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩
theorem ueIgnoresMessage_or_ueReturnsStatus : Apart ueIgnoresMessage ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.deeds k.deeds⟩
theorem ueReactsAsForeseen_or_ueReturnsStatus : Apart ueReactsAsForeseen ueReturnsStatus := ⟨fun x h k => by exact Step.notBoth (by decide +kernel) h.2.2.2.2 k.deeds⟩

end FiveG.Nas
