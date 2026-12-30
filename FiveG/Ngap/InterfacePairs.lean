import FiveG.Ngap.MobilityPairs
import FiveG.Ngap.InterfaceSubjects

/-! Pairs of rules about paging, the NG-C interface, configuration transfer, warnings, trace, location and MBS sessions (38.413 8.5 and 8.7 to 8.19) that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Ngap

/-- Two lists of IEs to be ignored have none in common. -/
def IgnoreCase.disjoint (a b : List IgnoreCase) : Bool := a.all fun x => b.all fun y => x.message != y.message || x.path != y.path
theorem ignoredApart {a b : List IgnoreCase} (d : IgnoreCase.disjoint a b = true) (x : Use) : (∃ c ∈ a, c.covers x = true) → ¬ ∃ c ∈ b, c.covers x = true := by
  rintro ⟨c, hc, h⟩ ⟨e, he, k⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp d c hc) e he
  simp only [IgnoreCase.covers, Bool.and_eq_true, beq_iff_eq] at h k
  simp [h.1.1, h.1.2, k.1.1, k.1.2] at this
/-- No case is for this action. -/
theorem noSuchAction {a : List ActionCase} {action : String} (d : (a.all fun c => c.action != action) = true) (x : Doing) (h : ∃ c ∈ a, c.covers x = true) : x.action ≠ action := by
  obtain ⟨c, hc, h⟩ := h
  have := List.all_eq_true.mp d c hc
  simp only [ActionCase.covers, Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1.1.2] using this

theorem acceptsOnlyWhatIsProposed_or_mayRetainContexts : Apart acceptsOnlyWhatIsProposed mayRetainContexts := ⟨fun x h k => by simp_all⟩
theorem actsOnContextRequest_or_actsOnInterfaceMessage : Apart actsOnContextRequest actsOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnContextRequest_or_carriesOutReset : Apart actsOnContextRequest carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnContextRequest_or_contextsFollowRetention : Apart actsOnContextRequest contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem actsOnContextRequest_or_mayActOnInterfaceMessage : Apart actsOnContextRequest mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnContextRequest_or_shouldActOnInterfaceMessage : Apart actsOnContextRequest shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_actsOnMobility : Apart actsOnInterfaceMessage actsOnMobility := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_actsOnReleaseSuspendOrPaging : Apart actsOnInterfaceMessage actsOnReleaseSuspendOrPaging := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_carriesOutReset : Apart actsOnInterfaceMessage carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_contextsFollowRetention : Apart actsOnInterfaceMessage contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem actsOnInterfaceMessage_or_mayActOnContext : Apart actsOnInterfaceMessage mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_mayActOnInterfaceMessage : Apart actsOnInterfaceMessage mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_shouldActOnContext : Apart actsOnInterfaceMessage shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnInterfaceMessage_or_shouldActOnInterfaceMessage : Apart actsOnInterfaceMessage shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_carriesOutReset : Apart actsOnMobility carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_contextsFollowRetention : Apart actsOnMobility contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem actsOnMobility_or_mayActOnInterfaceMessage : Apart actsOnMobility mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnMobility_or_shouldActOnInterfaceMessage : Apart actsOnMobility shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnReleaseSuspendOrPaging_or_carriesOutReset : Apart actsOnReleaseSuspendOrPaging carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnReleaseSuspendOrPaging_or_contextsFollowRetention : Apart actsOnReleaseSuspendOrPaging contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem actsOnReleaseSuspendOrPaging_or_mayActOnInterfaceMessage : Apart actsOnReleaseSuspendOrPaging mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem actsOnReleaseSuspendOrPaging_or_shouldActOnInterfaceMessage : Apart actsOnReleaseSuspendOrPaging shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_amfActsOnInterfaceMessage : Apart amfActsAsDefined amfActsOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_carriesOutReset : Apart amfActsAsDefined carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_contextsFollowRetention : Apart amfActsAsDefined contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem amfActsAsDefined_or_mayActOnInterfaceMessage : Apart amfActsAsDefined mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsAsDefined_or_shouldActOnInterfaceMessage : Apart amfActsAsDefined shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsOnInterfaceMessage_or_carriesOutReset : Apart amfActsOnInterfaceMessage carriesOutReset := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsOnInterfaceMessage_or_contextsFollowRetention : Apart amfActsOnInterfaceMessage contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem amfActsOnInterfaceMessage_or_mayActOnContext : Apart amfActsOnInterfaceMessage mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsOnInterfaceMessage_or_mayActOnInterfaceMessage : Apart amfActsOnInterfaceMessage mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsOnInterfaceMessage_or_shouldActOnContext : Apart amfActsOnInterfaceMessage shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfActsOnInterfaceMessage_or_shouldActOnInterfaceMessage : Apart amfActsOnInterfaceMessage shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_amfMayUseIes : Apart amfIgnoresInterfaceIes amfMayUseIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_amfMayUseInterfaceIes : Apart amfIgnoresInterfaceIes amfMayUseInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_amfUsesIes : Apart amfIgnoresInterfaceIes amfUsesIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_amfUsesInterfaceIes : Apart amfIgnoresInterfaceIes amfUsesInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_considersAiotSupport : Apart amfIgnoresInterfaceIes considersAiotSupport := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_identifiesUeByTmsi : Apart amfIgnoresInterfaceIes identifiesUeByTmsi := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfIgnoresInterfaceIes_or_ignoresWhatAiotDoesNotNeed : Apart amfIgnoresInterfaceIes ignoresWhatAiotDoesNotNeed := ⟨ignoredApart (by decide +kernel)⟩
theorem amfIgnoresInterfaceIes_or_targetCellPrevails : Apart amfIgnoresInterfaceIes targetCellPrevails := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfMayUseIes_or_amfMayUseInterfaceIes : Apart amfMayUseIes amfMayUseInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseIes_or_amfUsesInterfaceIes : Apart amfMayUseIes amfUsesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseIes_or_considersAiotSupport : Apart amfMayUseIes considersAiotSupport := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseIes_or_identifiesUeByTmsi : Apart amfMayUseIes identifiesUeByTmsi := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfMayUseIes_or_ignoresWhatAiotDoesNotNeed : Apart amfMayUseIes ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k h⟩
theorem amfMayUseIes_or_targetCellPrevails : Apart amfMayUseIes targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfMayUseInterfaceIes_or_amfUsesIes : Apart amfMayUseInterfaceIes amfUsesIes := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseInterfaceIes_or_amfUsesInterfaceIes : Apart amfMayUseInterfaceIes amfUsesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseInterfaceIes_or_considersAiotSupport : Apart amfMayUseInterfaceIes considersAiotSupport := ⟨useCasesApart (by decide +kernel)⟩
theorem amfMayUseInterfaceIes_or_identifiesUeByTmsi : Apart amfMayUseInterfaceIes identifiesUeByTmsi := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfMayUseInterfaceIes_or_ignoresWhatAiotDoesNotNeed : Apart amfMayUseInterfaceIes ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k h⟩
theorem amfMayUseInterfaceIes_or_targetCellPrevails : Apart amfMayUseInterfaceIes targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfStoresIes_or_amfStoresInterfaceIes : Apart amfStoresIes amfStoresInterfaceIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem amfStoresIes_or_mayStoreNames : Apart amfStoresIes mayStoreNames := ⟨storeCasesApart (by decide +kernel)⟩
theorem amfStoresInterfaceIes_or_mayStoreNames : Apart amfStoresInterfaceIes mayStoreNames := ⟨storeCasesApart (by decide +kernel)⟩
theorem amfUsesIes_or_amfUsesInterfaceIes : Apart amfUsesIes amfUsesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem amfUsesIes_or_considersAiotSupport : Apart amfUsesIes considersAiotSupport := ⟨useCasesApart (by decide +kernel)⟩
theorem amfUsesIes_or_identifiesUeByTmsi : Apart amfUsesIes identifiesUeByTmsi := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfUsesIes_or_ignoresWhatAiotDoesNotNeed : Apart amfUsesIes ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k h⟩
theorem amfUsesIes_or_targetCellPrevails : Apart amfUsesIes targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfUsesInterfaceIes_or_considersAiotSupport : Apart amfUsesInterfaceIes considersAiotSupport := ⟨useCasesApart (by decide +kernel)⟩
theorem amfUsesInterfaceIes_or_identifiesUeByTmsi : Apart amfUsesInterfaceIes identifiesUeByTmsi := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem amfUsesInterfaceIes_or_ignoresWhatAiotDoesNotNeed : Apart amfUsesInterfaceIes ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k h⟩
theorem amfUsesInterfaceIes_or_targetCellPrevails : Apart amfUsesInterfaceIes targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem answersNgSetup_or_shouldRefuseNgSetup : Apart answersNgSetup shouldRefuseNgSetup := ⟨fun x h k => by simp_all⟩
theorem carriesOutReset_or_contextsFollowRetention : Apart carriesOutReset contextsFollowRetention := ⟨fun x h k => noSuchAction (by decide +kernel) x h k.1⟩
theorem carriesOutReset_or_mayActOnContext : Apart carriesOutReset mayActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem carriesOutReset_or_mayActOnInterfaceMessage : Apart carriesOutReset mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem carriesOutReset_or_shouldActOnContext : Apart carriesOutReset shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem carriesOutReset_or_shouldActOnInterfaceMessage : Apart carriesOutReset shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem commonNetworkInstancePrevails_or_identifiesUeByTmsi : Apart commonNetworkInstancePrevails identifiesUeByTmsi := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x ⟨_, List.mem_singleton_self _, k⟩ (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_ignoresInterfaceIes : Apart commonNetworkInstancePrevails ignoresInterfaceIes := ⟨fun x h k => ignoredNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_mayUseInterfaceIes : Apart commonNetworkInstancePrevails mayUseInterfaceIes := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem commonNetworkInstancePrevails_or_usesInterfaceIes : Apart commonNetworkInstancePrevails usesInterfaceIes := ⟨fun x h k => useCasesNotAt (p := [inSetup ["Network Instance"], inModify ["Network Instance"]]) (by decide +kernel) x k (by simpa using h.1)⟩
theorem considersAiotSupport_or_identifiesUeByTmsi : Apart considersAiotSupport identifiesUeByTmsi := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem considersAiotSupport_or_ignoresWhatAiotDoesNotNeed : Apart considersAiotSupport ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k h⟩
theorem considersAiotSupport_or_targetCellPrevails : Apart considersAiotSupport targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem contextsFollowRetention_or_mayActOnContext : Apart contextsFollowRetention mayActOnContext := ⟨fun x h k => noSuchAction (by decide +kernel) x k h.1⟩
theorem contextsFollowRetention_or_mayActOnInterfaceMessage : Apart contextsFollowRetention mayActOnInterfaceMessage := ⟨fun x h k => noSuchAction (by decide +kernel) x k h.1⟩
theorem contextsFollowRetention_or_shouldActOnContext : Apart contextsFollowRetention shouldActOnContext := ⟨fun x h k => noSuchAction (by decide +kernel) x k h.1⟩
theorem contextsFollowRetention_or_shouldActOnInterfaceMessage : Apart contextsFollowRetention shouldActOnInterfaceMessage := ⟨fun x h k => noSuchAction (by decide +kernel) x k h.1⟩
theorem coverageRestrictionPrevails_or_mayStoreNames : Apart coverageRestrictionPrevails mayStoreNames := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem coverageRestrictionPrevails_or_storesInterfaceIes : Apart coverageRestrictionPrevails storesInterfaceIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem extendedOldAmfPrevails_or_identifiesUeByTmsi : Apart extendedOldAmfPrevails identifiesUeByTmsi := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x ⟨_, List.mem_singleton_self _, k⟩ (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_ignoresInterfaceIes : Apart extendedOldAmfPrevails ignoresInterfaceIes := ⟨fun x h k => ignoredNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_mayUseInterfaceIes : Apart extendedOldAmfPrevails mayUseInterfaceIes := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem extendedOldAmfPrevails_or_usesInterfaceIes : Apart extendedOldAmfPrevails usesInterfaceIes := ⟨fun x h k => useCasesNotAt (p := [["Old AMF"]]) (by decide +kernel) x k (by simp [h.2.1])⟩
theorem identifiesUeByTmsi_or_ignoresContextIes : Apart identifiesUeByTmsi ignoresContextIes := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k ⟨_, List.mem_singleton_self _, h⟩⟩
theorem identifiesUeByTmsi_or_ignoresInterfaceIes : Apart identifiesUeByTmsi ignoresInterfaceIes := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k ⟨_, List.mem_singleton_self _, h⟩⟩
theorem identifiesUeByTmsi_or_ignoresWhatAiotDoesNotNeed : Apart identifiesUeByTmsi ignoresWhatAiotDoesNotNeed := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x k ⟨_, List.mem_singleton_self _, h⟩⟩
theorem identifiesUeByTmsi_or_mayUseIes : Apart identifiesUeByTmsi mayUseIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem identifiesUeByTmsi_or_mayUseInterfaceIes : Apart identifiesUeByTmsi mayUseInterfaceIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem identifiesUeByTmsi_or_targetCellPrevails : Apart identifiesUeByTmsi targetCellPrevails := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ ⟨_, List.mem_singleton_self _, k⟩⟩
theorem identifiesUeByTmsi_or_usesFlowIes : Apart identifiesUeByTmsi usesFlowIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem identifiesUeByTmsi_or_usesInterfaceIes : Apart identifiesUeByTmsi usesInterfaceIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem identifiesUeByTmsi_or_usesSessionIes : Apart identifiesUeByTmsi usesSessionIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem identifiesUeByTmsi_or_usesUeIes : Apart identifiesUeByTmsi usesUeIes := ⟨fun x h k => useCasesApart (by decide +kernel) x ⟨_, List.mem_singleton_self _, h⟩ k⟩
theorem ignoresContextIes_or_ignoresInterfaceIes : Apart ignoresContextIes ignoresInterfaceIes := ⟨ignoredApart (by decide +kernel)⟩
theorem ignoresContextIes_or_mayUseInterfaceIes : Apart ignoresContextIes mayUseInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresContextIes_or_usesInterfaceIes : Apart ignoresContextIes usesInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_mayUseIes : Apart ignoresInterfaceIes mayUseIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_mayUseInterfaceIes : Apart ignoresInterfaceIes mayUseInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_usesFlowIes : Apart ignoresInterfaceIes usesFlowIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_usesInterfaceIes : Apart ignoresInterfaceIes usesInterfaceIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_usesSessionIes : Apart ignoresInterfaceIes usesSessionIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresInterfaceIes_or_usesUeIes : Apart ignoresInterfaceIes usesUeIes := ⟨ignoredOrUsed (by decide +kernel)⟩
theorem ignoresWhatAiotDoesNotNeed_or_targetCellPrevails : Apart ignoresWhatAiotDoesNotNeed targetCellPrevails := ⟨fun x h k => ignoredOrUsed (by decide +kernel) x h ⟨_, List.mem_singleton_self _, k⟩⟩
theorem mayActOnContext_or_mayActOnInterfaceMessage : Apart mayActOnContext mayActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem mayActOnContext_or_shouldActOnInterfaceMessage : Apart mayActOnContext shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem mayActOnInterfaceMessage_or_shouldActOnContext : Apart mayActOnInterfaceMessage shouldActOnContext := ⟨actionCasesApart (by decide +kernel)⟩
theorem mayActOnInterfaceMessage_or_shouldActOnInterfaceMessage : Apart mayActOnInterfaceMessage shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
def mayOmitEmptyItems_with_mayReturnEmptyItems : Agree mayOmitEmptyItems mayReturnEmptyItems := ⟨⟨[(none, none), (none, none)], [(none, none)]⟩, by decide⟩
theorem mayStoreNames_or_overwritesFlowItem : Apart mayStoreNames overwritesFlowItem := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x h k.2.1⟩
theorem mayStoreNames_or_replacesSnssai : Apart mayStoreNames replacesSnssai := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x h k.2⟩
theorem mayStoreNames_or_storesFlowIes : Apart mayStoreNames storesFlowIes := ⟨storeCasesApart (by decide +kernel)⟩
def mayStoreNames_with_storesInterfaceIes : Agree mayStoreNames storesInterfaceIes := ⟨⟨amfUpdate, ["AMF Name"], [without_ "Extended AMF Name"], word "AMF Name" "B", some (word "AMF Name" "B")⟩, by decide +kernel⟩
theorem mayStoreNames_or_storesSessionIes : Apart mayStoreNames storesSessionIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem mayStoreNames_or_storesUeIes : Apart mayStoreNames storesUeIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem mayUseIes_or_mayUseInterfaceIes : Apart mayUseIes mayUseInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseIes_or_usesInterfaceIes : Apart mayUseIes usesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseInterfaceIes_or_usesFlowIes : Apart mayUseInterfaceIes usesFlowIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseInterfaceIes_or_usesInterfaceIes : Apart mayUseInterfaceIes usesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseInterfaceIes_or_usesSessionIes : Apart mayUseInterfaceIes usesSessionIes := ⟨useCasesApart (by decide +kernel)⟩
theorem mayUseInterfaceIes_or_usesUeIes : Apart mayUseInterfaceIes usesUeIes := ⟨useCasesApart (by decide +kernel)⟩
theorem overwritesFlowItem_or_storesInterfaceIes : Apart overwritesFlowItem storesInterfaceIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2.1⟩
theorem replacesSnssai_or_storesInterfaceIes : Apart replacesSnssai storesInterfaceIes := ⟨fun x h k => storeCasesNotAt (by decide +kernel) x k h.2⟩
theorem shouldActOnContext_or_shouldActOnInterfaceMessage : Apart shouldActOnContext shouldActOnInterfaceMessage := ⟨actionCasesApart (by decide +kernel)⟩
theorem storesFlowIes_or_storesInterfaceIes : Apart storesFlowIes storesInterfaceIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem storesInterfaceIes_or_storesSessionIes : Apart storesInterfaceIes storesSessionIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem storesInterfaceIes_or_storesUeIes : Apart storesInterfaceIes storesUeIes := ⟨storeCasesApart (by decide +kernel)⟩
theorem usesFlowIes_or_usesInterfaceIes : Apart usesFlowIes usesInterfaceIes := ⟨useCasesApart (by decide +kernel)⟩
theorem usesInterfaceIes_or_usesSessionIes : Apart usesInterfaceIes usesSessionIes := ⟨useCasesApart (by decide +kernel)⟩
theorem usesInterfaceIes_or_usesUeIes : Apart usesInterfaceIes usesUeIes := ⟨useCasesApart (by decide +kernel)⟩
/-- An occasion on which an IE is due is none of those on which the text does not ask for it. -/
theorem includesWhatIsDue_or_omitsWhatIsNotIndicated : Apart includesWhatIsDue omitsWhatIsNotIndicated := ⟨fun x h k => by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨a, ha, k⟩ := k
  have := List.all_eq_true.mp (List.all_eq_true.mp (show (iesDue.all fun d => iesNotIndicated.all fun a => d.2.1 != a.2.1) = true by decide +kernel) d hd) a ha
  simp [h.2.1, k.2.1] at this⟩

end FiveG.Ngap
