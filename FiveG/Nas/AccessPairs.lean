import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.SecurityContexts
import FiveG.Nas.ContextTransfer
import FiveG.Nas.SecureExchange
import FiveG.Nas.NasCount
import FiveG.Nas.IntegrityChecking
import FiveG.Nas.Ciphering
import FiveG.Nas.AccessIdentities
import FiveG.Nas.AccessCategories
import FiveG.Nas.AccessChecking
import FiveG.Nas.EstablishmentCause

/-! The pairs of rules of unified access control (24.501 4.5) that meet, or never meet. -/
namespace FiveG.Nas

theorem checksAccess_or_skipsCheck : Apart checksAccess skipsCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_mapsAttempt : Apart checksAccess mapsAttempt := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_givesForBarring : Apart checksAccess givesForBarring := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_mayGiveRrcCause : Apart checksAccess mayGiveRrcCause := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_identityApplies : Apart checksAccess identityApplies := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_identityDoesNotApply : Apart checksAccess identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_categoryByTable : Apart checksAccess categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_standardizedForSpecific : Apart checksAccess standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_secondCategory : Apart checksAccess secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_lowPriorityIgnored : Apart checksAccess lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_mapsDuringService : Apart checksAccess mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem checksAccess_or_proceedsUnchecked : Apart checksAccess proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_mapsAttempt : Apart skipsCheck mapsAttempt := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_givesForBarring : Apart skipsCheck givesForBarring := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_mayGiveRrcCause : Apart skipsCheck mayGiveRrcCause := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_identityApplies : Apart skipsCheck identityApplies := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_identityDoesNotApply : Apart skipsCheck identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_categoryByTable : Apart skipsCheck categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_standardizedForSpecific : Apart skipsCheck standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_secondCategory : Apart skipsCheck secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_lowPriorityIgnored : Apart skipsCheck lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_mapsDuringService : Apart skipsCheck mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem skipsCheck_or_proceedsUnchecked : Apart skipsCheck proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_givesForBarring : Apart mapsAttempt givesForBarring := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_mayGiveRrcCause : Apart mapsAttempt mayGiveRrcCause := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_identityApplies : Apart mapsAttempt identityApplies := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_identityDoesNotApply : Apart mapsAttempt identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_categoryByTable : Apart mapsAttempt categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_standardizedForSpecific : Apart mapsAttempt standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_secondCategory : Apart mapsAttempt secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_lowPriorityIgnored : Apart mapsAttempt lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_mapsDuringService : Apart mapsAttempt mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsAttempt_or_proceedsUnchecked : Apart mapsAttempt proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_identityDoesNotApply : Apart identityApplies identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_categoryByTable : Apart identityApplies categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_standardizedForSpecific : Apart identityApplies standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_secondCategory : Apart identityApplies secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_lowPriorityIgnored : Apart identityApplies lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_mapsDuringService : Apart identityApplies mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityApplies_or_proceedsUnchecked : Apart identityApplies proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_categoryByTable : Apart identityDoesNotApply categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_standardizedForSpecific : Apart identityDoesNotApply standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_secondCategory : Apart identityDoesNotApply secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_lowPriorityIgnored : Apart identityDoesNotApply lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_mapsDuringService : Apart identityDoesNotApply mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem identityDoesNotApply_or_proceedsUnchecked : Apart identityDoesNotApply proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCipheringNewPlmnDeletes_or_stopsOldDefinitions : Apart nullCipheringNewPlmnDeletes stopsOldDefinitions := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCipheringNewPlmnDeletes_or_shouldKeepOldDefinitions : Apart nullCipheringNewPlmnDeletes shouldKeepOldDefinitions := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem stopsOldDefinitions_or_shouldKeepOldDefinitions : Apart stopsOldDefinitions shouldKeepOldDefinitions := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem categoryByTable_or_standardizedForSpecific : Apart categoryByTable standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem categoryByTable_or_secondCategory : Apart categoryByTable secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem categoryByTable_or_lowPriorityIgnored : Apart categoryByTable lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def categoryByTable_with_mapsDuringService : Agree categoryByTable mapsDuringService := ⟨{ facts := [(emergencyAttempt, true), (emergencyServiceOn, true), (mmOrEmergencyPacket, true), (forMtAccess, false), (mappedBy455, false)], deed := selectsCategory 2, done := true }, by decide +kernel⟩

theorem categoryByTable_or_proceedsUnchecked : Apart categoryByTable proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem standardizedForSpecific_or_secondCategory : Apart standardizedForSpecific secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem standardizedForSpecific_or_lowPriorityIgnored : Apart standardizedForSpecific lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem standardizedForSpecific_or_mapsDuringService : Apart standardizedForSpecific mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem standardizedForSpecific_or_proceedsUnchecked : Apart standardizedForSpecific proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem secondCategory_or_lowPriorityIgnored : Apart secondCategory lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem secondCategory_or_mapsDuringService : Apart secondCategory mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem secondCategory_or_proceedsUnchecked : Apart secondCategory proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem lowPriorityIgnored_or_mapsDuringService : Apart lowPriorityIgnored mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem lowPriorityIgnored_or_proceedsUnchecked : Apart lowPriorityIgnored proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mapsDuringService_or_proceedsUnchecked : Apart mapsDuringService proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_mayGiveRrcCause : Apart givesForBarring mayGiveRrcCause := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_identityApplies : Apart givesForBarring identityApplies := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_identityDoesNotApply : Apart givesForBarring identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_categoryByTable : Apart givesForBarring categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_standardizedForSpecific : Apart givesForBarring standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_secondCategory : Apart givesForBarring secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_lowPriorityIgnored : Apart givesForBarring lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_mapsDuringService : Apart givesForBarring mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem givesForBarring_or_proceedsUnchecked : Apart givesForBarring proceedsUnchecked := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_identityApplies : Apart mayGiveRrcCause identityApplies := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_identityDoesNotApply : Apart mayGiveRrcCause identityDoesNotApply := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_categoryByTable : Apart mayGiveRrcCause categoryByTable := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_standardizedForSpecific : Apart mayGiveRrcCause standardizedForSpecific := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_secondCategory : Apart mayGiveRrcCause secondCategory := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_lowPriorityIgnored : Apart mayGiveRrcCause lowPriorityIgnored := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayGiveRrcCause_or_mapsDuringService : Apart mayGiveRrcCause mapsDuringService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def mayGiveRrcCause_with_proceedsUnchecked : Agree mayGiveRrcCause proceedsUnchecked := ⟨{ facts := [(iabNode, true), (connected .gpp, false), (exceptedBy455, false)], deed := givesRrcCause, done := true }, by decide +kernel⟩

theorem barredHolds_or_barredMayMove : Apart barredHolds barredMayMove := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem barredHolds_or_barredTold : Apart barredHolds barredTold := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem barredMayMove_or_barredTold : Apart barredMayMove barredTold := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem alleviationTold_or_alleviationMayRetry : Apart alleviationTold alleviationMayRetry := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem causeByTable_or_categoryForCause : Apart causeByTable categoryForCause := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem barredHolds_or_barredNotSent : Apart barredHolds barredNotSent := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredHolds_or_barredStays : Apart barredHolds barredStays := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredHolds_or_barredKeepsCoreNetwork : Apart barredHolds barredKeepsCoreNetwork := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredHolds_or_barredMayLeaveLocally : Apart barredHolds barredMayLeaveLocally := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredMayMove_or_barredNotSent : Apart barredMayMove barredNotSent := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredMayMove_or_barredStays : Apart barredMayMove barredStays := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredMayMove_or_barredKeepsCoreNetwork : Apart barredMayMove barredKeepsCoreNetwork := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredMayMove_or_barredMayLeaveLocally : Apart barredMayMove barredMayLeaveLocally := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredTold_or_barredNotSent : Apart barredTold barredNotSent := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredTold_or_barredStays : Apart barredTold barredStays := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredTold_or_barredKeepsCoreNetwork : Apart barredTold barredKeepsCoreNetwork := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem barredTold_or_barredMayLeaveLocally : Apart barredTold barredMayLeaveLocally := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem alleviationTold_or_signalsOnceUnbarred : Apart alleviationTold signalsOnceUnbarred := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem alleviationMayRetry_or_signalsOnceUnbarred : Apart alleviationMayRetry signalsOnceUnbarred := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem broadBarringMayMove_or_mostBarredNotSent : Apart broadBarringMayMove mostBarredNotSent := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredStays : Apart broadBarringMayMove mostBarredStays := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredKeepsCoreNetwork : Apart broadBarringMayMove mostBarredKeepsCoreNetwork := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredMayLeaveLocally : Apart broadBarringMayMove mostBarredMayLeaveLocally := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredOnceSentAborts : Apart broadBarringMayMove mostBarredOnceSentAborts := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2⟩

theorem broadBarringMayMove_or_mostBarredOnceSentEntersNull : Apart broadBarringMayMove mostBarredOnceSentEntersNull := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredOnceSentEntersDeregistered : Apart broadBarringMayMove mostBarredOnceSentEntersDeregistered := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2.2⟩

theorem broadBarringMayMove_or_mostBarredStopsT3521 : Apart broadBarringMayMove mostBarredStopsT3521 := ⟨fun x h k => Step.notBoth (by decide +kernel) h.deeds k.2.2.2⟩

end FiveG.Nas
