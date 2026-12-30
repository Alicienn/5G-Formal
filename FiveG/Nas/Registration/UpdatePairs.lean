import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Registration.Accepted
import FiveG.Nas.Registration.Accepting
import FiveG.Nas.Registration.Granting
import FiveG.Nas.Registration.Request
import FiveG.Nas.Registration.UpdateAbnormal
import FiveG.Nas.Registration.UpdateAccepted
import FiveG.Nas.Registration.UpdateAccepting
import FiveG.Nas.Registration.UpdateNetworkAbnormal
import FiveG.Nas.Registration.UpdateRequest
import FiveG.Nas.Registration.UpdateSessions

/-! Pairs of rules about the same cause, one of them written or widened for the registration for mobility and periodic registration update (24.501 5.5.1.3), that never meet. -/
namespace FiveG.Nas

theorem entersRegisteredAtAccept_or_entersNonAllowedOn28 : Apart entersRegisteredAtAccept entersNonAllowedOn28 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersRegisteredAtAccept_or_leavesOldNon3gpp : Apart entersRegisteredAtAccept leavesOldNon3gpp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersRegisteredAtAccept_or_restartsFallback : Apart entersRegisteredAtAccept restartsFallback := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersRegisteredAtAccept_or_takesReactivationAccess : Apart entersRegisteredAtAccept takesReactivationAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersRegisteredAtAccept_or_takesSessionStatus : Apart entersRegisteredAtAccept takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesNewGutiAtAccept_or_entersNonAllowedOn28 : Apart takesNewGutiAtAccept entersNonAllowedOn28 := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesNewGutiAtAccept_or_leavesOldNon3gpp : Apart takesNewGutiAtAccept leavesOldNon3gpp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesNewGutiAtAccept_or_restartsFallback : Apart takesNewGutiAtAccept restartsFallback := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesNewGutiAtAccept_or_takesReactivationAccess : Apart takesNewGutiAtAccept takesReactivationAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesNewGutiAtAccept_or_takesSessionStatus : Apart takesNewGutiAtAccept takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersNonAllowedOn28_or_leavesOldNon3gpp : Apart entersNonAllowedOn28 leavesOldNon3gpp := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersNonAllowedOn28_or_restartsFallback : Apart entersNonAllowedOn28 restartsFallback := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersNonAllowedOn28_or_takesReactivationAccess : Apart entersNonAllowedOn28 takesReactivationAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem entersNonAllowedOn28_or_takesSessionStatus : Apart entersNonAllowedOn28 takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesOldNon3gpp_or_restartsFallback : Apart leavesOldNon3gpp restartsFallback := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesOldNon3gpp_or_takesReactivationAccess : Apart leavesOldNon3gpp takesReactivationAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem leavesOldNon3gpp_or_takesSessionStatus : Apart leavesOldNon3gpp takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem restartsFallback_or_takesReactivationAccess : Apart restartsFallback takesReactivationAccess := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem restartsFallback_or_takesSessionStatus : Apart restartsFallback takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesReactivationAccess_or_takesSessionStatus : Apart takesReactivationAccess takesSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem notRegisteredToBoth_or_takesEmergencyBit : Apart notRegisteredToBoth takesEmergencyBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsRegistrationResult_or_takesEmergencyBit : Apart readsRegistrationResult takesEmergencyBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem smsAllowedForBoth_or_takesEmergencyBit : Apart smsAllowedForBoth takesEmergencyBit := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesAreaGiven_or_copiesListsAcrossPlmns : Apart takesAreaGiven copiesListsAcrossPlmns := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesAreaGiven_or_dropsForbiddenAfterEmergency : Apart takesAreaGiven dropsForbiddenAfterEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesAreaGiven_or_keepsTaiListWithoutNew : Apart takesAreaGiven keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesAreaGiven_or_takesLadnInUpdate : Apart takesAreaGiven takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesAreaGiven_or_takesServingNid : Apart takesAreaGiven takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesEquivalentNetworks_or_copiesListsAcrossPlmns : Apart takesEquivalentNetworks copiesListsAcrossPlmns := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesEquivalentNetworks_or_dropsForbiddenAfterEmergency : Apart takesEquivalentNetworks dropsForbiddenAfterEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesEquivalentNetworks_or_keepsTaiListWithoutNew : Apart takesEquivalentNetworks keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesEquivalentNetworks_or_takesLadnInUpdate : Apart takesEquivalentNetworks takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesEquivalentNetworks_or_takesServingNid : Apart takesEquivalentNetworks takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadn_or_copiesListsAcrossPlmns : Apart takesLadn copiesListsAcrossPlmns := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadn_or_dropsForbiddenAfterEmergency : Apart takesLadn dropsForbiddenAfterEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadn_or_keepsTaiListWithoutNew : Apart takesLadn keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadn_or_takesLadnInUpdate : Apart takesLadn takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadn_or_takesServingNid : Apart takesLadn takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem unforbidsAcceptingPlmn_or_copiesListsAcrossPlmns : Apart unforbidsAcceptingPlmn copiesListsAcrossPlmns := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem unforbidsAcceptingPlmn_or_dropsForbiddenAfterEmergency : Apart unforbidsAcceptingPlmn dropsForbiddenAfterEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem unforbidsAcceptingPlmn_or_keepsTaiListWithoutNew : Apart unforbidsAcceptingPlmn keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem unforbidsAcceptingPlmn_or_takesLadnInUpdate : Apart unforbidsAcceptingPlmn takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem unforbidsAcceptingPlmn_or_takesServingNid : Apart unforbidsAcceptingPlmn takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem copiesListsAcrossPlmns_or_dropsForbiddenAfterEmergency : Apart copiesListsAcrossPlmns dropsForbiddenAfterEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem copiesListsAcrossPlmns_or_keepsTaiListWithoutNew : Apart copiesListsAcrossPlmns keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem copiesListsAcrossPlmns_or_takesLadnInUpdate : Apart copiesListsAcrossPlmns takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem copiesListsAcrossPlmns_or_takesServingNid : Apart copiesListsAcrossPlmns takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsForbiddenAfterEmergency_or_keepsTaiListWithoutNew : Apart dropsForbiddenAfterEmergency keepsTaiListWithoutNew := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsForbiddenAfterEmergency_or_takesLadnInUpdate : Apart dropsForbiddenAfterEmergency takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsForbiddenAfterEmergency_or_takesServingNid : Apart dropsForbiddenAfterEmergency takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTaiListWithoutNew_or_takesLadnInUpdate : Apart keepsTaiListWithoutNew takesLadnInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTaiListWithoutNew_or_takesServingNid : Apart keepsTaiListWithoutNew takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesLadnInUpdate_or_takesServingNid : Apart takesLadnInUpdate takesServingNid := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesServiceGap_or_keepsTimersWithoutValue : Apart takesServiceGap keepsTimersWithoutValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesServiceGap_or_noT3324Without : Apart takesServiceGap noT3324Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesServiceGap_or_restartsT3512OnNewValue : Apart takesServiceGap restartsT3512OnNewValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesServiceGap_or_stopsT3448Without : Apart takesServiceGap stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesT3448_or_keepsTimersWithoutValue : Apart takesT3448 keepsTimersWithoutValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesT3448_or_noT3324Without : Apart takesT3448 noT3324Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesT3448_or_restartsT3512OnNewValue : Apart takesT3448 restartsT3512OnNewValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesT3448_or_stopsT3448Without : Apart takesT3448 stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usesTimersGiven_or_keepsTimersWithoutValue : Apart usesTimersGiven keepsTimersWithoutValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usesTimersGiven_or_noT3324Without : Apart usesTimersGiven noT3324Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usesTimersGiven_or_restartsT3512OnNewValue : Apart usesTimersGiven restartsT3512OnNewValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem usesTimersGiven_or_stopsT3448Without : Apart usesTimersGiven stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTimersWithoutValue_or_noT3324Without : Apart keepsTimersWithoutValue noT3324Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTimersWithoutValue_or_restartsT3512OnNewValue : Apart keepsTimersWithoutValue restartsT3512OnNewValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsTimersWithoutValue_or_stopsT3448Without : Apart keepsTimersWithoutValue stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noT3324Without_or_restartsT3512OnNewValue : Apart noT3324Without restartsT3512OnNewValue := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noT3324Without_or_stopsT3448Without : Apart noT3324Without stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem restartsT3512OnNewValue_or_stopsT3448Without : Apart restartsT3512OnNewValue stopsT3448Without := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayStoreDisasterList_or_readsDisasterUpdate : Apart mayStoreDisasterList readsDisasterUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsDisasterResult_or_readsDisasterUpdate : Apart readsDisasterResult readsDisasterUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesDisasterInformation_or_readsDisasterUpdate : Apart takesDisasterInformation readsDisasterUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayChooseUnavailability_or_takesForbiddenTaisInUpdate : Apart mayChooseUnavailability takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem readsUasAnswer_or_takesForbiddenTaisInUpdate : Apart readsUasAnswer takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesCoverageInformation_or_takesForbiddenTaisInUpdate : Apart takesCoverageInformation takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesIdentifiersAtAccept_or_takesForbiddenTaisInUpdate : Apart takesIdentifiersAtAccept takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesTechnologyControl_or_takesForbiddenTaisInUpdate : Apart takesTechnologyControl takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem tellsLowerLayersAtAccept_or_takesForbiddenTaisInUpdate : Apart tellsLowerLayersAtAccept takesForbiddenTaisInUpdate := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_answersAllowedStatus : Apart sendsAcceptWhenAccepted answersAllowedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_answersBearerStatus : Apart sendsAcceptWhenAccepted answersBearerStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_answersEmmRegistered : Apart sendsAcceptWhenAccepted answersEmmRegistered := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_dropsRadioCapabilityOnAsk : Apart sendsAcceptWhenAccepted dropsRadioCapabilityOnAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_dropsUnaskedSessions : Apart sendsAcceptWhenAccepted dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_explainsNoReactivation : Apart sendsAcceptWhenAccepted explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_holdsOldResources : Apart sendsAcceptWhenAccepted holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_keepsEmergencyInAccept : Apart sendsAcceptWhenAccepted keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_mayAcceptForEmergency : Apart sendsAcceptWhenAccepted mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_mayAnswerUnknownUe : Apart sendsAcceptWhenAccepted mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_mayExplainNoReactivation : Apart sendsAcceptWhenAccepted mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_mayReactivateForD : Apart sendsAcceptWhenAccepted mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_reactivatesOnUplinkStatus : Apart sendsAcceptWhenAccepted reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_sparesSwitchedSessions : Apart sendsAcceptWhenAccepted sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsAcceptWhenAccepted_or_syncsSessionStatus : Apart sendsAcceptWhenAccepted syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_answersAllowedStatus : Apart storesUeCapabilities answersAllowedStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_answersBearerStatus : Apart storesUeCapabilities answersBearerStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_answersEmmRegistered : Apart storesUeCapabilities answersEmmRegistered := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_dropsRadioCapabilityOnAsk : Apart storesUeCapabilities dropsRadioCapabilityOnAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_dropsUnaskedSessions : Apart storesUeCapabilities dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_explainsNoReactivation : Apart storesUeCapabilities explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_holdsOldResources : Apart storesUeCapabilities holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_keepsEmergencyInAccept : Apart storesUeCapabilities keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_mayAcceptForEmergency : Apart storesUeCapabilities mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_mayAnswerUnknownUe : Apart storesUeCapabilities mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_mayExplainNoReactivation : Apart storesUeCapabilities mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_mayReactivateForD : Apart storesUeCapabilities mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_reactivatesOnUplinkStatus : Apart storesUeCapabilities reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_sparesSwitchedSessions : Apart storesUeCapabilities sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem storesUeCapabilities_or_syncsSessionStatus : Apart storesUeCapabilities syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_answersBearerStatus : Apart answersAllowedStatus answersBearerStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_answersEmmRegistered : Apart answersAllowedStatus answersEmmRegistered := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_dropsRadioCapabilityOnAsk : Apart answersAllowedStatus dropsRadioCapabilityOnAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_dropsUnaskedSessions : Apart answersAllowedStatus dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_explainsNoReactivation : Apart answersAllowedStatus explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_holdsOldResources : Apart answersAllowedStatus holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_keepsEmergencyInAccept : Apart answersAllowedStatus keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_mayAcceptForEmergency : Apart answersAllowedStatus mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_mayAnswerUnknownUe : Apart answersAllowedStatus mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_mayExplainNoReactivation : Apart answersAllowedStatus mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_mayReactivateForD : Apart answersAllowedStatus mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_reactivatesOnUplinkStatus : Apart answersAllowedStatus reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_sparesSwitchedSessions : Apart answersAllowedStatus sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersAllowedStatus_or_syncsSessionStatus : Apart answersAllowedStatus syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_answersEmmRegistered : Apart answersBearerStatus answersEmmRegistered := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_dropsRadioCapabilityOnAsk : Apart answersBearerStatus dropsRadioCapabilityOnAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_dropsUnaskedSessions : Apart answersBearerStatus dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_explainsNoReactivation : Apart answersBearerStatus explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_holdsOldResources : Apart answersBearerStatus holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_keepsEmergencyInAccept : Apart answersBearerStatus keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_mayAcceptForEmergency : Apart answersBearerStatus mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_mayAnswerUnknownUe : Apart answersBearerStatus mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_mayExplainNoReactivation : Apart answersBearerStatus mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_mayReactivateForD : Apart answersBearerStatus mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_reactivatesOnUplinkStatus : Apart answersBearerStatus reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_sparesSwitchedSessions : Apart answersBearerStatus sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersBearerStatus_or_syncsSessionStatus : Apart answersBearerStatus syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_dropsRadioCapabilityOnAsk : Apart answersEmmRegistered dropsRadioCapabilityOnAsk := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_dropsUnaskedSessions : Apart answersEmmRegistered dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_explainsNoReactivation : Apart answersEmmRegistered explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_holdsOldResources : Apart answersEmmRegistered holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_keepsEmergencyInAccept : Apart answersEmmRegistered keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_mayAcceptForEmergency : Apart answersEmmRegistered mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_mayAnswerUnknownUe : Apart answersEmmRegistered mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_mayExplainNoReactivation : Apart answersEmmRegistered mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_mayReactivateForD : Apart answersEmmRegistered mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_reactivatesOnUplinkStatus : Apart answersEmmRegistered reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_sparesSwitchedSessions : Apart answersEmmRegistered sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersEmmRegistered_or_syncsSessionStatus : Apart answersEmmRegistered syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_dropsUnaskedSessions : Apart dropsRadioCapabilityOnAsk dropsUnaskedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_explainsNoReactivation : Apart dropsRadioCapabilityOnAsk explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_holdsOldResources : Apart dropsRadioCapabilityOnAsk holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_keepsEmergencyInAccept : Apart dropsRadioCapabilityOnAsk keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_mayAcceptForEmergency : Apart dropsRadioCapabilityOnAsk mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_mayAnswerUnknownUe : Apart dropsRadioCapabilityOnAsk mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_mayExplainNoReactivation : Apart dropsRadioCapabilityOnAsk mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_mayReactivateForD : Apart dropsRadioCapabilityOnAsk mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_reactivatesOnUplinkStatus : Apart dropsRadioCapabilityOnAsk reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_sparesSwitchedSessions : Apart dropsRadioCapabilityOnAsk sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsRadioCapabilityOnAsk_or_syncsSessionStatus : Apart dropsRadioCapabilityOnAsk syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_explainsNoReactivation : Apart dropsUnaskedSessions explainsNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_holdsOldResources : Apart dropsUnaskedSessions holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_keepsEmergencyInAccept : Apart dropsUnaskedSessions keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_mayAcceptForEmergency : Apart dropsUnaskedSessions mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_mayAnswerUnknownUe : Apart dropsUnaskedSessions mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_mayExplainNoReactivation : Apart dropsUnaskedSessions mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_mayReactivateForD : Apart dropsUnaskedSessions mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_reactivatesOnUplinkStatus : Apart dropsUnaskedSessions reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_sparesSwitchedSessions : Apart dropsUnaskedSessions sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem dropsUnaskedSessions_or_syncsSessionStatus : Apart dropsUnaskedSessions syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_holdsOldResources : Apart explainsNoReactivation holdsOldResources := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_keepsEmergencyInAccept : Apart explainsNoReactivation keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_mayAcceptForEmergency : Apart explainsNoReactivation mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_mayAnswerUnknownUe : Apart explainsNoReactivation mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_mayReactivateForD : Apart explainsNoReactivation mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_reactivatesOnUplinkStatus : Apart explainsNoReactivation reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_sparesSwitchedSessions : Apart explainsNoReactivation sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem explainsNoReactivation_or_syncsSessionStatus : Apart explainsNoReactivation syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_keepsEmergencyInAccept : Apart holdsOldResources keepsEmergencyInAccept := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_mayAcceptForEmergency : Apart holdsOldResources mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_mayAnswerUnknownUe : Apart holdsOldResources mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_mayExplainNoReactivation : Apart holdsOldResources mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_mayReactivateForD : Apart holdsOldResources mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_reactivatesOnUplinkStatus : Apart holdsOldResources reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_sparesSwitchedSessions : Apart holdsOldResources sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem holdsOldResources_or_syncsSessionStatus : Apart holdsOldResources syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_mayAcceptForEmergency : Apart keepsEmergencyInAccept mayAcceptForEmergency := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_mayAnswerUnknownUe : Apart keepsEmergencyInAccept mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_mayExplainNoReactivation : Apart keepsEmergencyInAccept mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_mayReactivateForD : Apart keepsEmergencyInAccept mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_reactivatesOnUplinkStatus : Apart keepsEmergencyInAccept reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_sparesSwitchedSessions : Apart keepsEmergencyInAccept sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem keepsEmergencyInAccept_or_syncsSessionStatus : Apart keepsEmergencyInAccept syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_mayAnswerUnknownUe : Apart mayAcceptForEmergency mayAnswerUnknownUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_mayExplainNoReactivation : Apart mayAcceptForEmergency mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_mayReactivateForD : Apart mayAcceptForEmergency mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_reactivatesOnUplinkStatus : Apart mayAcceptForEmergency reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_sparesSwitchedSessions : Apart mayAcceptForEmergency sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAcceptForEmergency_or_syncsSessionStatus : Apart mayAcceptForEmergency syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_mayExplainNoReactivation : Apart mayAnswerUnknownUe mayExplainNoReactivation := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_mayReactivateForD : Apart mayAnswerUnknownUe mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_reactivatesOnUplinkStatus : Apart mayAnswerUnknownUe reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_sparesSwitchedSessions : Apart mayAnswerUnknownUe sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayAnswerUnknownUe_or_syncsSessionStatus : Apart mayAnswerUnknownUe syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_mayReactivateForD : Apart mayExplainNoReactivation mayReactivateForD := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_reactivatesOnUplinkStatus : Apart mayExplainNoReactivation reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_sparesSwitchedSessions : Apart mayExplainNoReactivation sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayExplainNoReactivation_or_syncsSessionStatus : Apart mayExplainNoReactivation syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReactivateForD_or_reactivatesOnUplinkStatus : Apart mayReactivateForD reactivatesOnUplinkStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReactivateForD_or_sparesSwitchedSessions : Apart mayReactivateForD sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayReactivateForD_or_syncsSessionStatus : Apart mayReactivateForD syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem reactivatesOnUplinkStatus_or_sparesSwitchedSessions : Apart reactivatesOnUplinkStatus sparesSwitchedSessions := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem reactivatesOnUplinkStatus_or_syncsSessionStatus : Apart reactivatesOnUplinkStatus syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sparesSwitchedSessions_or_syncsSessionStatus : Apart sparesSwitchedSessions syncsSessionStatus := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem assignsTaiList_or_mayGiveNewTaiList : Apart assignsTaiList mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem assignsTaiList_or_namesServingSnpn : Apart assignsTaiList namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem assignsTaiList_or_renewsGutiInMobility : Apart assignsTaiList renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem assignsTaiList_or_shouldRenewGutiPeriodic : Apart assignsTaiList shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesCagListWhenNeeded_or_mayGiveNewTaiList : Apart givesCagListWhenNeeded mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesCagListWhenNeeded_or_namesServingSnpn : Apart givesCagListWhenNeeded namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesCagListWhenNeeded_or_renewsGutiInMobility : Apart givesCagListWhenNeeded renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesCagListWhenNeeded_or_shouldRenewGutiPeriodic : Apart givesCagListWhenNeeded shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsTaiList_or_mayGiveNewTaiList : Apart limitsTaiList mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsTaiList_or_namesServingSnpn : Apart limitsTaiList namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsTaiList_or_renewsGutiInMobility : Apart limitsTaiList renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem limitsTaiList_or_shouldRenewGutiPeriodic : Apart limitsTaiList shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAreaLists_or_mayGiveNewTaiList : Apart mayGiveAreaLists mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAreaLists_or_namesServingSnpn : Apart mayGiveAreaLists namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAreaLists_or_renewsGutiInMobility : Apart mayGiveAreaLists renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAreaLists_or_shouldRenewGutiPeriodic : Apart mayGiveAreaLists shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noExtendedCagWithoutSupport_or_mayGiveNewTaiList : Apart noExtendedCagWithoutSupport mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noExtendedCagWithoutSupport_or_namesServingSnpn : Apart noExtendedCagWithoutSupport namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noExtendedCagWithoutSupport_or_renewsGutiInMobility : Apart noExtendedCagWithoutSupport renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noExtendedCagWithoutSupport_or_shouldRenewGutiPeriodic : Apart noExtendedCagWithoutSupport shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noWrongEquivalents_or_mayGiveNewTaiList : Apart noWrongEquivalents mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noWrongEquivalents_or_namesServingSnpn : Apart noWrongEquivalents namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noWrongEquivalents_or_renewsGutiInMobility : Apart noWrongEquivalents renewsGutiInMobility := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noWrongEquivalents_or_shouldRenewGutiPeriodic : Apart noWrongEquivalents shouldRenewGutiPeriodic := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem renewsGuti_or_mayGiveNewTaiList : Apart renewsGuti mayGiveNewTaiList := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem renewsGuti_or_namesServingSnpn : Apart renewsGuti namesServingSnpn := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def explainsNoReactivation_with_mayExplainNoReactivation : Agree explainsNoReactivation mayExplainNoReactivation := ⟨{ facts := [(cannotReactivate, true), (forUpdate, true), (outsideSliceArea, true), (smfSaysNsac, true)], deed := givesCause69, done := true }, by decide +kernel⟩
def mayDetailMico_with_timerOfTheAccess : Agree mayDetailMico timerOfTheAccess := ⟨{ facts := [(forUpdate, true), (micoCame, true), (strictTimerCame, true), (takesMico, true), (cameOverNon3gpp, false)], deed := givesT3512, done := true }, by decide +kernel⟩
def settlesSmsRefused_with_smsRefusedInUpdate : Agree settlesSmsRefused smsRefusedInUpdate := ⟨{ facts := [(forUpdate, true), (allowsSmsNas, false), (registrationRequestHad "SMS over NAS supported", false)], deed := saysSmsNotAllowed, done := true }, by decide +kernel⟩
def asksKeysWhenNeeded_with_shouldAskKeys : Agree asksKeysWhenNeeded shouldAskKeys := ⟨{ facts := [(forUpdate, true), (keyNotForTai, true), (needsCipheringKeys, true), (taiNotInList, true), (onlyPeriodic, false)], deed := asksCipheringKeys, done := true }, by decide +kernel⟩
def fallbackUplinkStatus_with_marksAlwaysOn : Agree fallbackUplinkStatus marksAlwaysOn := ⟨{ facts := [(alwaysOnWithoutResources, true), (fallbackNoSignalling, true), (forUpdate, true), (fallbackPending, false), (liftsPagingRestriction, false), (musimAsksRelease, false), (nonAllowedArea, false), (onlyPeriodic, false), (unavailabilityWithoutStart, false)], deed := givesUplinkStatus, done := true }, by decide +kernel⟩
def fallbackUplinkStatus_with_mayGiveUplinkStatus : Agree fallbackUplinkStatus mayGiveUplinkStatus := ⟨{ facts := [(fallbackNoSignalling, true), (forUpdate, true), (fallbackPending, false), (liftsPagingRestriction, false), (musimAsksRelease, false), (nonAllowedArea, false), (onlyPeriodic, false), (unavailabilityWithoutStart, false)], deed := givesUplinkStatus, done := true }, by decide +kernel⟩
def marksAlwaysOn_with_mayGiveUplinkStatus : Agree marksAlwaysOn mayGiveUplinkStatus := ⟨{ facts := [(alwaysOnWithoutResources, true), (forUpdate, true), (fallbackPending, false), (liftsPagingRestriction, false), (musimAsksRelease, false), (nonAllowedArea, false), (onlyPeriodic, false), (unavailabilityWithoutStart, false)], deed := givesUplinkStatus, done := true }, by decide +kernel⟩
def mayAskReleaseOrRestriction_with_releaseAskedInRequest : Agree mayAskReleaseOrRestriction releaseAskedInRequest := ⟨{ facts := [(forUpdate, true), (gmmIdle, true), (liftsPagingRestriction, true), (musimAsksRelease, true), (networkSupportsRelease, true)], deed := asksConnectionRelease, done := true }, by decide +kernel⟩
def mayGiveSessionStatus_with_s1ChangeItems : Agree mayGiveSessionStatus s1ChangeItems := ⟨{ facts := [(forUpdate, true), (fromS1Idle, true), (singleRegistration, true), (toldN26, true), (toldNoN26, true)], deed := includesTauRequest, done := true }, by decide +kernel⟩
def noFallbackStatusHere_with_noUplinkStatusHere : Agree noFallbackStatusHere noUplinkStatusHere := ⟨{ facts := [(fallbackNoSignalling, true), (forUpdate, true), (musimAsksRelease, true), (nonAllowedArea, true), (fallbackEmergencyWasActive, false), (highPriority, false)], deed := givesUplinkStatus, done := false }, by decide +kernel⟩
def releaseAskedInRequest_with_reportsUnavailability : Agree releaseAskedInRequest reportsUnavailability := ⟨{ facts := [(forUpdate, true), (musimAsksRelease, true), (networkSupportsRelease, true), (unavailabilityWithoutStart, true)], deed := saysNoFollowOn, done := true }, by decide +kernel⟩
def emergencyUpdateFails_with_fallbackUpdateFails : Agree emergencyUpdateFails fallbackUpdateFails := ⟨{ facts := [(failedByReject, true), (forUpdate, true), (updatesForEmergencyFallback, true), (updatesForEmergencySession, true)], deed := handlesAsIn "5.5.1.3.5", done := true }, by decide +kernel⟩
def givesUpUpdateForNow_with_retriesUpdateLater : Agree givesUpUpdateForNow retriesUpdateLater := ⟨{ facts := [(attemptsAtFive, true), (attemptsBelowFive, true), (forUpdate, true), (servingTaiOutside, true)], deed := setsUpdateStatus notUpdated, done := true }, by decide +kernel⟩
def checksAfterIdleChange_with_mayFailWithoutAdditional : Agree checksAfterIdleChange mayFailWithoutAdditional := ⟨{ facts := [(forUpdate, true), (fromS1Idle, true), (ngksiProtects, true), (contextFound, false), (registrationRequestHad "an additional GUTI", false)], deed := treatsAsCheckFailed, done := true }, by decide +kernel⟩
def mayUpdateAfterAnswer_with_updatesAfterAnswer : Agree mayUpdateAfterAnswer updatesAfterAnswer := ⟨{ facts := [(answeredInBothLists, true), (forUpdate, true)], deed := startsGenericUcu, done := true }, by decide +kernel⟩

end FiveG.Nas
